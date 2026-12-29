module

public import AISafetyAtlas.Knowledge.Ambiguity
public import AISafetyAtlas.Knowledge.SpotChecks
public import AISafetyAtlas.Knowledge.UniformAction

import Mathlib.Probability.Distributions.Uniform

/-!
# What random audits are worth

In `Knowledge.SpotChecks` a look brings a closer check with a fixed chance. Here the result is a factor: if a check shows an
answer without loss, `n` looks with checks at the chance `q` multiply every loss by `(1 - q) ^ n`, and nothing does better.

* `mul_risk_le_risk_audited` -- **no check beats the factor.** Whatever a check shows, each rule has a rule without checks
  whose loss, times `(1 - q) ^ n`, is at most as large in every situation.
* `exists_risk_audited_eq` -- **a check that shows an answer without loss reaches it**, in every situation at once.
* `isLeast_risk_audited` -- so the least worst-case loss with checks is `(1 - q) ^ n` times the least worst-case loss without.
* `isLeast_error_audited` -- **the number for a question.** If the most ambiguous observation leaves `m` answers open
  (`worstAmbiguity`), the least worst-case error after at least one look is `(1 - q) ^ n * (1 - 1 / m)`.
* `isLeast_error_audited_of_not_knowable` -- for a yes-or-no question that the observation does not settle it is
  `(1 - q) ^ n / 2`, also with infinitely many situations and without any look.
* `isLeast_error_audited_of_no_common_answer` -- if arbitrarily many situations look the same and no two of them have a common
  good answer, it is `(1 - q) ^ n`: the usual view is worth nothing.
* `audits_needed_of_not_uniformlyActionable` -- if no single action works for all situations that look the same, there is one
  situation for each action such that the chances of a bad action add up to at least `(1 - q) ^ n`.
* `ncard_good_lt_of_few_groups`, `audits_needed_of_few_groups` -- tests of small groups of situations, for instance pairs,
  limit in how many situations one answer can be good, and so give a floor on the errors.

So better observation and more checks multiply: `m` sets the error without checks, and checks scale it.

## Scope

* A check comes with the same chance at each look, whatever is seen or done. Choosing when to check is in
  `Knowledge.AimedChecks`.
* Looking does not change the situation.
* The factor is reached only if a check shows an answer that has no loss in that situation. For checks that show less it is a
  floor; `Knowledge.CheckDetail` has a ceiling on right answers from the number of outcomes of a check.
* The usual view may be random and the looks may be steered, by the checks as well. The comparison without checks steers in the
  same way after records without a check.
* `isLeast_error_audited` needs finitely many situations and an observation that is a function of the situation.

## Provenance

A look with a check that shows everything is an erasure channel, and the chance that nothing was checked multiplies over looks.
That a channel is a degraded erasure channel exactly if its rows share enough mass (`Decision.sharedAll`, the Doeblin
coefficient) is Lemma 1 of A. Makur and J. Singh, *Doeblin coefficients and related measures*, IEEE Transactions on Information
Theory 70(7) (2024), after A. Gohari, O. Günlü and G. Kramer. The theorems follow by the same reasoning; no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.AuditFactor

open AISafetyAtlas.Decision AISafetyAtlas.Learning.Decoys AISafetyAtlas.Knowledge.SpotChecks
open scoped ENNReal

variable {Ω O Y Q Z R : Type*}

/-! ## The factor -/

/-- The record of looks in which nothing was checked. -/
@[expose] public def unaudited (l : List O) : List (O × Option Z) := l.map fun o => (o, none)

/-- The expected loss in the situation `x` of a rule that answers from the record. -/
@[expose] public noncomputable def risk (loss : Ω → Y → ℝ≥0∞) (record : Ω → PMF R) (guess : R → PMF Y) (x : Ω) : ℝ≥0∞ :=
  lexp ((record x).bind guess) (loss x)

private theorem lexp_eq_zero {X : Type*} (p : PMF X) {f : X → ℝ≥0∞} (h : ∀ x ∈ p.support, f x = 0) : lexp p f = 0 :=
  le_antisymm ((lexp_mono p (g := fun _ => 0) fun x hx => (h x hx).le).trans_eq (lexp_const p 0)) bot_le

private theorem lexp_audited (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (x : Ω) (a : Q)
    (F : O × Option Z → ℝ≥0∞) : lexp (audited q view check x a) F =
      lexp (view x a) fun o => q true * lexp (check x a) (fun z => F (o, some z)) + q false * F (o, none) := by
  rw [audited, lexp_bind]
  congr 1; funext o
  rw [lexp_bind, lexp, tsum_bool]
  simp [lexp_pure, lexp_map, add_comm]

/-- Whatever a check brings, the part of the loss without any check stays. -/
private theorem unaudited_le (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) (x : Ω) (n : ℕ) (f : List (O × Option Z) → ℝ≥0∞) :
    q false ^ n * lexp (looks (fun l => next (unaudited l)) view x n) (fun l => f (unaudited l)) ≤
      lexp (looks next (audited q view check) x n) f := by
  induction n generalizing f with
  | zero => simp [looks, lexp_pure, unaudited]
  | succ n ih =>
      rw [looks, looks, lexp_bind, lexp_bind]
      refine le_trans ?_ (ih _)
      rw [pow_succ, mul_assoc, ← lexp_const_mul]
      refine mul_le_mul_right (lexp_mono _ fun l _ => ?_) _
      rw [lexp_bind, lexp_bind, ← lexp_const_mul]
      refine lexp_mono _ fun a _ => ?_
      rw [lexp_map, lexp_map, lexp_audited, ← lexp_const_mul]
      refine lexp_mono _ fun o _ => ?_
      simp [unaudited]

/-- If there is no loss once something was checked, nothing else is left. -/
private theorem unaudited_eq (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) (x : Ω) (n : ℕ) (f : List (O × Option Z) → ℝ≥0∞)
    (hf : ∀ l, (∃ e ∈ l, e.2 ≠ none) → (∀ e ∈ l, ∀ z, e.2 = some z → ∃ a, check x a z ≠ 0) → f l = 0) :
    lexp (looks next (audited q view check) x n) f =
      q false ^ n * lexp (looks (fun l => next (unaudited l)) view x n) (fun l => f (unaudited l)) := by
  induction n generalizing f with
  | zero => simp [looks, lexp_pure, unaudited]
  | succ n ih =>
      have checked : ∀ l : List (O × Option Z), (∀ e ∈ l, ∀ z, e.2 = some z → ∃ a, check x a z ≠ 0) → ∀ a o,
          lexp (check x a) (fun z => f (l ++ [(o, some z)])) = 0 := by
        refine fun l h a o => lexp_eq_zero _ fun z hz => hf _ ⟨(o, some z), by simp, by simp⟩ fun e he z' hz' => ?_
        rcases List.mem_append.1 he with h' | h'
        · exact h e h' z' hz'
        · rw [List.mem_singleton.1 h'] at hz'
          exact ⟨a, by rw [← Option.some.inj hz']; exact hz⟩
      rw [looks, looks, lexp_bind, lexp_bind, ih]
      · rw [pow_succ, mul_assoc]
        congr 1
        rw [← lexp_const_mul]
        congr 1; funext l
        rw [lexp_bind, lexp_bind, ← lexp_const_mul]
        congr 1; funext a
        rw [lexp_map, lexp_map, lexp_audited, ← lexp_const_mul]
        congr 1; funext o
        rw [checked _ (fun e he z hz => ?_)]
        · simp [unaudited]
        · obtain ⟨o', _, rfl⟩ := List.mem_map.1 he
          simp at hz
      · rintro l ⟨e, he, he'⟩ h
        rw [lexp_bind]
        refine lexp_eq_zero _ fun a _ => ?_
        rw [lexp_map, lexp_audited]
        refine lexp_eq_zero _ fun o _ => ?_
        rw [checked l h, hf _ ⟨e, by simp [he], he'⟩ fun e he z hz => ?_]
        · simp
        · rcases List.mem_append.1 he with h' | h'
          · exact h e h' z hz
          · rw [List.mem_singleton.1 h'] at hz; simp at hz

/-- **No check beats the factor.** Take any rule for records with checks, and use it as if nothing had been checked. Its loss
without checks, times `(1 - q) ^ n`, is at most the loss with checks, in every situation, whatever a check shows. -/
public theorem mul_risk_le_risk_audited (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (loss : Ω → Y → ℝ≥0∞) (next : List (O × Option Z) → PMF Q) (n : ℕ) (guess : List (O × Option Z) → PMF Y) (x : Ω) :
    q false ^ n * risk loss (fun x => looks (fun l => next (unaudited l)) view x n) (fun l => guess (unaudited l)) x ≤
      risk loss (fun x => looks next (audited q view check) x n) guess x := by
  simp only [risk, lexp_bind]
  exact unaudited_le q view check next x n fun l => lexp (guess l) (loss x)

/-- **A check that shows an answer without loss reaches the factor**, in every situation at once and for every number of looks:
answer by the first check if there was one, and otherwise as without checks. -/
public theorem exists_risk_audited_eq (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (loss : Ω → Y → ℝ≥0∞)
    (read : Z → Y) (h : ∀ x a z, check x a z ≠ 0 → loss x (read z) = 0) (next : List (O × Option Z) → PMF Q)
    (guess : List O → PMF Y) : ∃ rule : List (O × Option Z) → PMF Y, ∀ x n,
      risk loss (fun x => looks next (audited q view check) x n) rule x =
        q false ^ n * risk loss (fun x => looks (fun l => next (unaudited l)) view x n) guess x := by
  let rule : List (O × Option Z) → PMF Y := fun l =>
    match (l.filterMap Prod.snd).head? with
    | some z => PMF.pure (read z)
    | none => guess (l.map Prod.fst)
  have hb : ∀ l : List O, rule (unaudited l) = guess l := fun l => by
    have h1 : (unaudited l : List (O × Option Z)).filterMap Prod.snd = [] := by simp [unaudited, List.filterMap_map]
    have h2 : (unaudited l : List (O × Option Z)).map Prod.fst = l := by simp [unaudited, Function.comp_def]
    simp only [rule, h1, h2, List.head?_nil]
  refine ⟨rule, fun x n => ?_⟩
  simp only [risk, lexp_bind]
  rw [unaudited_eq q view check next x n (fun l => lexp (rule l) (loss x))]
  · simp only [hb]
  · rintro l ⟨e, he, he'⟩ h2
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 he'
    have hm : z ∈ l.filterMap Prod.snd := List.mem_filterMap.2 ⟨e, he, hz⟩
    cases hh : l.filterMap Prod.snd with
    | nil => rw [hh] at hm; simp at hm
    | cons z' t =>
        obtain ⟨e', h3, h4⟩ := List.mem_filterMap.1 (show z' ∈ l.filterMap Prod.snd by rw [hh]; simp)
        obtain ⟨a, ha⟩ := h2 e' h3 z' h4
        simp only [rule, hh, List.head?_cons, lexp_pure]
        exact h x a z' ha

/-- **The least worst-case loss with checks is `(1 - q) ^ n` times the least worst-case loss without.** -/
public theorem isLeast_risk_audited (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (loss : Ω → Y → ℝ≥0∞)
    (read : Z → Y) (h : ∀ x a z, check x a z ≠ 0 → loss x (read z) = 0) (next : List (O × Option Z) → PMF Q) (n : ℕ)
    {δ : ℝ≥0∞} (hδ : IsLeast
      {ε | ∃ guess, ∀ x, risk loss (fun x => looks (fun l => next (unaudited l)) view x n) guess x ≤ ε} δ) :
    IsLeast {ε | ∃ guess, ∀ x, risk loss (fun x => looks next (audited q view check) x n) guess x ≤ ε}
      (q false ^ n * δ) := by
  obtain ⟨⟨g, hg⟩, hl⟩ := hδ
  constructor
  · obtain ⟨rule, hr⟩ := exists_risk_audited_eq q view check loss read h next g
    exact ⟨rule, fun x => (hr x n).trans_le (mul_le_mul_right (hg x) _)⟩
  · rintro ε ⟨guess, hb⟩
    refine (mul_le_mul_right (hl ⟨fun l => guess (unaudited l), fun x => le_iSup (fun x =>
      risk loss (fun x => looks (fun l => next (unaudited l)) view x n) (fun l => guess (unaudited l)) x) x⟩) _).trans ?_
    rw [ENNReal.mul_iSup]
    exact iSup_le fun x => (mul_risk_le_risk_audited q view check loss next n guess x).trans (hb x)

/-! ## Questions -/

open Classical in
/-- The loss of a wrong answer: its `risk` is the chance of being wrong. -/
@[expose] public noncomputable def wrong (ask : Ω → Y) (x : Ω) (y : Y) : ℝ≥0∞ := if y = ask x then 0 else 1

/-- The `risk` for `wrong` is the chance of a wrong answer. -/
public theorem risk_wrong (ask : Ω → Y) (record : Ω → PMF R) (guess : R → PMF Y) (x : Ω) :
    risk (wrong ask) record guess x = ((record x).bind guess).toOuterMeasure {ask x}ᶜ := by
  classical
  rw [risk, lexp, PMF.toOuterMeasure_apply]
  exact tsum_congr fun y => by by_cases h : y = ask x <;> simp [wrong, h]

private theorem apply_add_wrong (ask : Ω → Y) (x : Ω) (p : PMF Y) : p (ask x) + lexp p (wrong ask x) = 1 := by
  classical
  have : p (ask x) = lexp p (fun y => if y = ask x then 1 else 0) := by
    rw [lexp, tsum_eq_single (ask x)] <;> simp +contextual
  rw [this, ← lexp_add]
  convert lexp_const p 1 using 2
  funext y; by_cases h : y = ask x <;> simp [wrong, h]

private theorem wrong_read (ask : Ω → Y) (x : Ω) (_ : Q) (y : Y) (h : PMF.pure (ask x) y ≠ 0) : wrong ask x (id y) = 0 := by
  have : y = ask x := by by_contra h'; exact h (by simp [PMF.pure_apply, h'])
  simp [wrong, this]

private theorem looks_pure (next : List O → PMF Q) (obs : Ω → O) (x : Ω) (n : ℕ) :
    looks next (fun x _ => PMF.pure (obs x)) x n = PMF.pure (List.replicate n (obs x)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [looks, ih]; simp [PMF.pure_map, List.replicate_succ']

/-- **Without checks**, the least worst-case error after at least one look is `1 - 1 / m`, where the most ambiguous observation
leaves `m` answers open: name one of them at random. -/
public theorem isLeast_error_unaudited [Fintype Ω] [Nonempty Ω] [DecidableEq O] [DecidableEq Y] (obs : Ω → O) (ask : Ω → Y)
    (next : List O → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x,
      risk (wrong ask) (fun x => looks next (fun x _ => PMF.pure (obs x)) x (n + 1)) guess x ≤ ε}
      (1 - (worstAmbiguity obs ask : ℝ≥0∞)⁻¹) := by
  classical
  constructor
  · let S := fun i => (fibre obs i).image ask
    let x₀ := Classical.arbitrary Ω
    refine ⟨fun l => match l with
      | [] => PMF.pure (ask x₀)
      | i :: _ => if h : (S i).Nonempty then PMF.uniformOfFinset (S i) h else PMF.pure (ask x₀), fun x => ?_⟩
    have hm : ask x ∈ S (obs x) := Finset.mem_image.2 ⟨x, by simp [fibre], rfl⟩
    have hS : (S (obs x)).Nonempty := ⟨_, hm⟩
    simp only [risk, looks_pure, PMF.pure_bind, List.replicate_succ, dif_pos hS]
    have h1 := apply_add_wrong ask x (PMF.uniformOfFinset (S (obs x)) hS)
    rw [PMF.uniformOfFinset_apply_of_mem hS hm] at h1
    have h2 : (worstAmbiguity obs ask : ℝ≥0∞)⁻¹ ≤ ((S (obs x)).card : ℝ≥0∞)⁻¹ :=
      ENNReal.inv_le_inv.2 (by exact_mod_cast ambiguity_le_worstAmbiguity obs ask (obs x))
    refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top (h2.trans (h1 ▸ le_self_add))) ?_
    exact (add_le_add_left h2 _).trans h1.le
  · rintro ε ⟨guess, hb⟩
    obtain ⟨i, hi, hs⟩ := Finset.exists_mem_eq_sup _ (Finset.univ_nonempty.image obs) (ambiguity obs ask)
    let p := guess (List.replicate (n + 1) i)
    let S := (fibre obs i).image ask
    have hc : S.card = worstAmbiguity obs ask := hs.symm
    have hy : ∀ y ∈ S, 1 ≤ p y + ε := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      have hx' : obs x = i := by simpa [fibre] using hx
      have := hb x
      simp only [risk, looks_pure, PMF.pure_bind, hx'] at this
      rw [← apply_add_wrong ask x p]
      exact add_le_add_right this _
    have h1 : (S.card : ℝ≥0∞) ≤ 1 + S.card * ε := by
      calc (S.card : ℝ≥0∞) = ∑ y ∈ S, 1 := by simp
        _ ≤ ∑ y ∈ S, (p y + ε) := Finset.sum_le_sum hy
        _ = ∑ y ∈ S, p y + S.card * ε := by simp [Finset.sum_add_distrib]
        _ ≤ _ := add_le_add_left ((ENNReal.sum_le_tsum S).trans p.tsum_coe.le) _
    have hpos : (S.card : ℝ≥0∞) ≠ 0 := by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hi
      have : 0 < S.card := Finset.card_pos.2 ⟨ask x, Finset.mem_image.2 ⟨x, by simp [fibre], rfl⟩⟩
      exact_mod_cast this.ne'
    rw [← hc, tsub_le_iff_right]
    have h2 := mul_le_mul_right h1 (S.card : ℝ≥0∞)⁻¹
    rwa [mul_add, mul_one, ← mul_assoc, ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _), one_mul, add_comm] at h2

/-- **With checks that show the answer**, the least worst-case error after at least one look is `(1 - q) ^ n * (1 - 1 / m)`, where
the most ambiguous observation leaves `m` answers open. -/
public theorem isLeast_error_audited [Fintype Ω] [Nonempty Ω] [DecidableEq O] [DecidableEq Y] (obs : Ω → O) (ask : Ω → Y)
    (q : PMF Bool) (next : List (O × Option Y) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => PMF.pure (ask x)) x (n + 1)) guess x ≤ ε}
      (q false ^ (n + 1) * (1 - (worstAmbiguity obs ask : ℝ≥0∞)⁻¹)) :=
  isLeast_risk_audited q _ _ _ id (wrong_read ask) next _ (isLeast_error_unaudited obs ask _ n)

/-- **Yes-or-no questions.** If the observation does not settle the question and a check does, the least worst-case error is
`(1 - q) ^ n / 2`. There may be infinitely many situations. -/
public theorem isLeast_error_audited_of_not_knowable {obs : Ω → O} {ask : Ω → Bool} (h : ¬ Knowable obs ask) (q : PMF Bool)
    (next : List (O × Option Bool) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, risk (wrong ask)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) fun x _ => PMF.pure (ask x)) x n) guess x ≤ ε}
      (q false ^ n * 2⁻¹) := by
  refine isLeast_risk_audited q _ _ _ id (wrong_read ask) next n ⟨⟨fun _ => PMF.uniformOfFintype Bool, fun x => ?_⟩, ?_⟩
  · have := apply_add_wrong ask x (PMF.uniformOfFintype Bool)
    rw [PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat] at this
    simp only [risk, PMF.bind_const]
    exact (ENNReal.eq_sub_of_add_eq' (by simp) (by rwa [add_comm])).trans ENNReal.one_sub_inv_two |>.le
  · rintro ε ⟨guess, hb⟩
    obtain ⟨w⟩ := exists_witness_of_not_knowable h
    have hx := hb w.left
    have hy := hb w.right
    simp only [risk, looks_pure, PMF.pure_bind, ← w.sameObservation] at hx hy
    set p := guess (List.replicate n (obs w.left))
    have h1 := apply_add_wrong ask w.left p
    have h2 := apply_add_wrong ask w.right p
    have h3 : p (ask w.left) + p (ask w.right) = 1 := by
      rw [← p.tsum_coe, tsum_bool]
      have := w.propertyDiffers
      cases h4 : ask w.left <;> cases h5 : ask w.right <;> simp_all [add_comm]
    have h4 : lexp p (wrong ask w.left) = p (ask w.right) :=
      (ENNReal.add_right_inj (p.apply_ne_top _)).1 (h1.trans h3.symm)
    have h5 : lexp p (wrong ask w.right) = p (ask w.left) :=
      (ENNReal.add_right_inj (p.apply_ne_top _)).1 (h2.trans (h3.symm.trans (add_comm _ _)))
    rw [h4] at hx; rw [h5] at hy
    rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp), two_mul, ← h3]
    exact add_le_add hy hx

/-! ## Arbitrarily many answers -/

open Classical in
private noncomputable def bad (good : Ω → Set Y) (x : Ω) (y : Y) : ℝ≥0∞ := if y ∈ good x then 0 else 1

private theorem risk_bad (good : Ω → Set Y) (record : Ω → PMF R) (guess : R → PMF Y) (x : Ω) :
    risk (bad good) record guess x = ((record x).bind guess).toOuterMeasure (good x)ᶜ := by
  classical
  rw [risk, lexp, PMF.toOuterMeasure_apply]
  exact tsum_congr fun y => by by_cases h : y ∈ good x <;> simp [bad, h]

/-- **If arbitrarily many answers stay open, only the checks count.** For each `k` there are `k + 1` situations that look the
same, and no answer is good in two of them. A check shows a good answer. Then the least worst-case chance of a bad answer is
exactly `(1 - q) ^ n`. A rule that ignores the usual view does as well. -/
public theorem isLeast_error_audited_of_no_common_answer [Nonempty Y] (obs : Ω → O) (good : Ω → Set Y)
    (many : ∀ k : ℕ, ∃ x : Fin (k + 1) → Ω, (∀ i j, obs (x i) = obs (x j)) ∧ ∀ y, {i | y ∈ good (x i)}.ncard ≤ 1)
    (q : PMF Bool) (check : Ω → Q → PMF Z) (read : Z → Y) (h : ∀ x a z, check x a z ≠ 0 → read z ∈ good x)
    (next : List (O × Option Z) → PMF Q) (n : ℕ) : IsLeast {ε | ∃ guess, ∀ x, ((looks next
      (audited q (fun x _ => PMF.pure (obs x)) check) x n).bind guess).toOuterMeasure (good x)ᶜ ≤ ε} (q false ^ n) := by
  suffices IsLeast {ε | ∃ guess, ∀ x, risk (bad good)
      (fun x => looks next (audited q (fun x _ => PMF.pure (obs x)) check) x n) guess x ≤ ε} (q false ^ n) by
    simpa only [risk_bad] using this
  classical
  rw [← mul_one (q false ^ n)]
  refine isLeast_risk_audited q _ _ _ read (fun x a z hz => by simp [bad, h x a z hz]) next n ⟨?_, ?_⟩
  · refine ⟨fun _ => PMF.pure (Classical.arbitrary Y), fun x => ?_⟩
    refine (lexp_mono _ (g := fun _ => 1) fun y _ => ?_).trans (lexp_const _ _).le
    unfold bad; split_ifs <;> simp
  · rintro ε ⟨guess, hb⟩
    by_contra! hε
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 < ((k : ℝ≥0∞) + 1) * (1 - ε) := by
      have h0 : 1 - ε ≠ 0 := (tsub_pos_of_lt hε).ne'
      obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt h0 ENNReal.one_ne_top
      exact ⟨k, hk.trans_le (by gcongr; exact le_self_add)⟩
    obtain ⟨x, same, few⟩ := many k
    have := error_ge_of_alike (fun l => next (unaudited l)) (fun x _ => PMF.pure (obs x)) x (κ := 1)
      (fun a => by simp only [same _ 0]; rw [sharedAll_const]) good few guess n
    simp only [Fintype.card_fin, Nat.add_sub_cancel, one_pow, mul_one] at this
    have h2 : (k : ℝ≥0∞) ≤ (k + 1) * ε := this.trans ((Finset.sum_le_sum fun i _ => (risk_bad good _ guess
        (x i)).symm.trans_le (hb (x i))).trans
      (by simp))
    have h3 : ((k : ℝ≥0∞) + 1) * (1 - ε) + (k + 1) * ε = k + 1 := by rw [← mul_add, tsub_add_cancel_of_le hε.le, mul_one]
    have hf : ((k : ℝ≥0∞) + 1) * ε ≠ ⊤ := ENNReal.mul_ne_top (by simp) (hε.trans ENNReal.one_lt_top).ne
    have : (k : ℝ≥0∞) + 1 < ((k : ℝ≥0∞) + 1) * (1 - ε) + (k + 1) * ε := by
      calc (k : ℝ≥0∞) + 1 ≤ (k + 1) * ε + 1 := by gcongr
        _ = 1 + (k + 1) * ε := add_comm _ _
        _ < _ := ENNReal.add_lt_add_right hf hk
    exact absurd h3 this.ne'

/-! ## Actions and groups of situations -/

/-- **If no single action works for all situations that look the same**, there is one situation for each action, all of them look
the same, and the chances of a bad action add up to at least `(1 - q) ^ n` over them, whatever a check shows. The same situation
may stand for several actions. -/
public theorem audits_needed_of_not_uniformlyActionable {A : Type*} [Fintype A] [Nonempty A] {obs : Ω → O} {good : Ω → A → Prop}
    (h : ¬ UniformlyActionable obs good) : ∃ x : A → Ω, (∀ a b, obs (x a) = obs (x b)) ∧ (∀ a, ¬ good (x a) a) ∧
      ∀ (q : PMF Bool) (check : Ω → Q → PMF Z) (next : List (O × Option Z) → PMF Q) (guess : List (O × Option Z) → PMF A)
        (n : ℕ), q false ^ n ≤ ∑ i, ((looks next (audited q (fun x _ => PMF.pure (obs x)) check) (x i) n).bind
          guess).toOuterMeasure {a | good (x i) a}ᶜ := by
  obtain ⟨w, hw⟩ := (not_uniformlyActionable_iff_exists_unservable obs good).1 h
  choose x hx using hw
  have same : ∀ a b, obs (x a) = obs (x b) := fun a b => (hx a).1.trans (hx b).1.symm
  refine ⟨x, same, fun a => (hx a).2, fun q check next guess n => ?_⟩
  have few : ∀ a, {i | a ∈ {a | good (x i) a}}.ncard ≤ Fintype.card A - 1 := fun a => by
    have := Set.ncard_lt_ncard (s := {i | good (x i) a}) (t := Set.univ)
      ⟨Set.subset_univ _, fun hall => (hx a).2 (hall (Set.mem_univ a))⟩ (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at this
    exact Nat.le_sub_one_of_lt this
  have := spot_checks_needed q (fun x _ => PMF.pure (obs x)) check next x (fun i j _ => congrArg PMF.pure (same i j))
    (fun x => {a | good x a}) few guess n
  have pos := Fintype.card_pos (α := A)
  rwa [show Fintype.card A - (Fintype.card A - 1) = 1 by omega, Nat.cast_one, one_mul] at this

/-- **Tests of small groups limit how far one answer reaches.** If fewer than `k.choose d` of the groups of `d` situations have an
answer that is good in the whole group, then every answer is good in fewer than `k` situations. -/
public theorem ncard_good_lt_of_few_groups {ι : Type*} [Fintype ι] (good : ι → Set Y)
    [DecidablePred fun g : Finset ι => ∃ y, ∀ i ∈ g, y ∈ good i] {d k : ℕ}
    (few : ((Finset.univ.powersetCard d).filter fun g : Finset ι => ∃ y, ∀ i ∈ g, y ∈ good i).card < k.choose d) (y : Y) :
    {i | y ∈ good i}.ncard < k := by
  classical
  by_contra! h
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h
  refine absurd few (not_lt.2 ((Nat.choose_le_choose d h).trans ?_))
  rw [← Finset.card_powersetCard]
  refine Finset.card_le_card fun g hg => Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨Finset.subset_univ _,
    (Finset.mem_powersetCard.1 hg).2⟩, y, fun i hi => ?_⟩
  simpa using (Finset.mem_powersetCard.1 hg).1 hi

/-- **From tests of small groups to a floor on errors.** The situations `x i` look the same, and fewer than `(r + 1).choose d` of
the groups of `d` of them have a common good answer. Then the chances of a bad answer add up to at least `(m - r) * (1 - q) ^ n`
over the `m` situations, whatever a check shows. -/
public theorem audits_needed_of_few_groups {ι : Type*} [Fintype ι] [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O)
    (check : Ω → Q → PMF Z) (next : List (O × Option Z) → PMF Q) (x : ι → Ω) (h : ∀ i j a, view (x i) a = view (x j) a)
    (good : Ω → Set Y) [DecidablePred fun g : Finset ι => ∃ y, ∀ i ∈ g, y ∈ good (x i)] {d r : ℕ}
    (few : ((Finset.univ.powersetCard d).filter fun g : Finset ι => ∃ y, ∀ i ∈ g, y ∈ good (x i)).card < (r + 1).choose d)
    (guess : List (O × Option Z) → PMF Y) (n : ℕ) : ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * q false ^ n ≤
      ∑ i, ((looks next (audited q view check) (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ :=
  spot_checks_needed q view check next x h good
    (fun y => Nat.lt_succ_iff.1 (ncard_good_lt_of_few_groups (fun i => good (x i)) few y)) guess n

end AISafetyAtlas.Knowledge.AuditFactor
