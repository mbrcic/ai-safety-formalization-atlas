module

public import AISafetyAtlas.Learning.LanguageFeedback.Dimension
public import AISafetyAtlas.Decision.ExpectENNReal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.List.GetD

/-!
# The regret of HELiX, with a repaired proof

HELiX (Algorithm 1 of Xu et al., ICML 2026) keeps the hypotheses that still fit. If they agree on a best action it
takes it, and otherwise it takes the action with the highest reward that any of them promises.

* `Problem.IsHELiX`, `Problem.exists_isHELiX` -- the algorithm, as a property of an agent.
* `Problem.regret_le_of_cover` -- its regret after `T` steps, for any scale, any cover and any failure probability.
* `Problem.regret_le_of_dimAt` -- **Theorem 1, repaired**: the bound of the paper at the scale `1 / T ^ 2`, with the
  dimension measured at the truth. `Problem.regret_le_of_dim` has the dimension of the paper.

## What was repaired

The paper takes the larger of `1 / T ^ 2` and the smallest difference in reward as its scale. With that scale the
theorem is false: `AISafetyAtlas.Learning.LanguageFeedback.not_printedTheorem`. At `1 / T ^ 2` it holds.
The bound has `2` where the paper has `1`, because the first action is taken at random and may cost up to `1`.
Proposition 3 of the paper controls one hypothesis at a time; here all of them are controlled at once, by the cover.

## Scope

The algorithm is stated for the actions that it may take. The paper optimizes over mixed policies;
`consensus_of_mixed` and `optimistic_of_mixed` show that such a policy only takes these actions. The faster rate for
squared losses (Theorem 3 of the paper) and the extensions in its appendix E are not here.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision
open scoped ENNReal

universe u v w

variable {H : Type u} {A : Type v} {O : Type w}

namespace Problem

variable (P : Problem H A O)

/-! ## The algorithm -/

/-- **The hypotheses not yet ruled out**: at each time so far, the total loss was within `β` of the least. -/
@[expose] public def Plausible (β : ℕ → ℝ) (l : List (A × Option O)) (η : H) : Prop :=
  ∀ k ≤ l.length, ∀ η', P.total η (l.take k) ≤ P.total η' (l.take k) + β k

/-- The action is best under every hypothesis not yet ruled out. -/
@[expose] public def Consensus (β : ℕ → ℝ) (l : List (A × Option O)) (a : A) : Prop :=
  ∀ η, P.Plausible β l η → ∀ b, P.reward η b ≤ P.reward η a

/-- The action has the highest reward that any hypothesis not yet ruled out promises. -/
@[expose] public def Optimistic (β : ℕ → ℝ) (l : List (A × Option O)) (a : A) : Prop :=
  ∃ η, P.Plausible β l η ∧ ∀ η', P.Plausible β l η' → ∀ b, P.reward η' b ≤ P.reward η a

/-- **HELiX** (Algorithm 1): from the second action on, take a consensus action if there is one, and
otherwise an optimistic one. The first action is free. -/
@[expose] public def IsHELiX (β : ℕ → ℝ) (σ : Policy (Option O) A) : Prop :=
  ∀ l : List (A × Option O), l ≠ [] → ∀ a ∈ (σ (none, l)).support,
    ((∃ b, P.Consensus β l b) → P.Consensus β l a) ∧
      ((¬ ∃ b, P.Consensus β l b) → P.Optimistic β l a)

/-- A finite set of hypotheses such that each hypothesis has nearly the same loss as one of them. -/
@[expose] public def IsCover (α : ℝ) (C : Finset H) : Prop :=
  ∀ η, ∃ c ∈ C, ∀ a o, |P.loss a o η - P.loss a o c| ≤ α

/-- **The confidence width** of the paper, equation (3), for a cover of size `N` at scale `α`. -/
@[expose] public noncomputable def width (N : ℕ) (α δ : ℝ) (t : ℕ) : ℝ :=
  √(2 * t * Real.log (10 * N * t ^ 2 / (3 * δ))) + 2 * α * t

variable {P}

/-- A mixture reaches an upper bound only if all that it takes reaches it. -/
private theorem eq_of_le_expect (p : PMF A) {f : A → ℝ} {K M : ℝ} (hf : ∀ a, |f a| ≤ K)
    (hM : ∀ a, f a ≤ M) (h : M ≤ expect p f) {a : A} (ha : a ∈ p.support) : f a = M := by
  by_contra hne
  have hlt := lt_of_le_of_ne (hM a) hne
  have h1 : expect p f < ∑' b, (p b).toReal * M := by
    refine Summable.tsum_lt_tsum (i := a) (fun b => ?_) ?_ (summable_of_abs_le p hf)
      ((summable_prob p).mul_right M)
    · exact mul_le_mul_of_nonneg_left (hM b) ENNReal.toReal_nonneg
    · exact mul_lt_mul_of_pos_left hlt
        (ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 ha) (PMF.apply_ne_top _ _))
  rw [tsum_mul_right, tsum_prob, one_mul] at h1
  exact absurd h (not_le.2 h1)

/-- **A mixed policy that no remaining hypothesis can improve** takes only consensus actions (Lemma 5). -/
public theorem consensus_of_mixed (hb : P.Bounded) {β : ℕ → ℝ} {l : List (A × Option O)} {p : PMF A}
    (h : ∀ η, P.Plausible β l η → ∀ b, P.reward η b ≤ expect p (P.reward η)) {a : A} (ha : a ∈ p.support) :
    P.Consensus β l a := fun η hη b => by
  rw [eq_of_le_expect (K := 1) p (fun a => abs_le.2 ⟨by linarith [(hb.reward_mem η a).1],
    (hb.reward_mem η a).2⟩) (h η hη) le_rfl ha]
  exact h η hη b

/-- **A mixed policy with the highest promised reward** takes only optimistic actions. -/
public theorem optimistic_of_mixed (hb : P.Bounded) {β : ℕ → ℝ} {l : List (A × Option O)} {p : PMF A} {η : H}
    (hη : P.Plausible β l η)
    (h : ∀ η', P.Plausible β l η' → ∀ b, P.reward η' b ≤ expect p (P.reward η)) {a : A} (ha : a ∈ p.support) :
    P.Optimistic β l a := ⟨η, hη, fun η' hη' b => by
  rw [eq_of_le_expect (K := 1) p (fun a => abs_le.2 ⟨by linarith [(hb.reward_mem η a).1],
    (hb.reward_mem η a).2⟩) (h η hη) le_rfl ha]
  exact h η' hη' b⟩

/-- **One more step of a run**: what happened, then the action, then the feedback. -/
public theorem expect_run_succ (η : H) (σ : Policy (Option O) A) (n : ℕ)
    {g : Option O × History (Option O) A → ℝ} {C : ℝ} (hg : ∀ p, |g p| ≤ C) :
    expect (P.world.run η σ (n + 1)) g = expect (P.world.run η σ n) fun p => expect (σ p.2) fun a =>
      expect (P.feedback η a) fun o => g (some o, (p.2.1, p.2.2 ++ [(a, some o)])) := by
  change expect (PMF.bind _ _) g = _
  rw [expect_bind_of_abs_le _ _ hg]
  refine congrArg _ (funext fun p => ?_)
  rw [expect_bind_of_abs_le _ _ hg]
  refine congrArg _ (funext fun a => ?_)
  rw [expect_bind_of_abs_le _ _ hg]
  change expect (PMF.map some _) _ = _
  rw [expect_map (C := C) _ _ fun s => by rw [expect_pure]; exact hg _]
  exact congrArg _ (funext fun o => expect_pure _ _)

/-- **The algorithm can be run**, with any first action, if hypotheses and actions are finitely many. -/
public theorem exists_isHELiX [Finite H] [Finite A] (β : ℕ → ℝ) (first : PMF A) :
    ∃ σ : Policy (Option O) A, P.IsHELiX β σ ∧ ∀ o, σ (o, []) = first := by
  classical
  obtain ⟨a₀, -⟩ := first.support_nonempty
  have : Nonempty A := ⟨a₀⟩
  have h : ∀ l : List (A × Option O), ∃ a, ((∃ b, P.Consensus β l b) → P.Consensus β l a) ∧
      ((¬ ∃ b, P.Consensus β l b) → P.Optimistic β l a) := fun l => by
    by_cases hc : ∃ b, P.Consensus β l b
    · obtain ⟨b, hb⟩ := hc
      exact ⟨b, fun _ => hb, fun h => absurd ⟨b, hb⟩ h⟩
    · obtain ⟨η, hη⟩ : ∃ η, P.Plausible β l η := by
        by_contra hno
        exact hc ⟨a₀, fun η hη => absurd ⟨η, hη⟩ hno⟩
      have : Nonempty {η // P.Plausible β l η} := ⟨⟨η, hη⟩⟩
      obtain ⟨⟨⟨η₁, h1⟩, a₁⟩, hmax⟩ :=
        Finite.exists_max fun q : {η // P.Plausible β l η} × A => P.reward q.1 q.2
      exact ⟨a₁, fun h => absurd h hc, fun _ => ⟨η₁, h1, fun η' h' b => hmax (⟨η', h'⟩, b)⟩⟩
  choose act hact using h
  refine ⟨fun h => if h.2 = [] then first else PMF.pure (act h.2), fun l hl a ha => ?_, fun o => if_pos rfl⟩
  simp only [if_neg hl] at ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  exact hact l

/-! ## Concentration -/

/-- The error of the observed loss difference at one step. -/
private noncomputable def noiseAt (P : Problem H A O) (ηs c : H) (p : A × Option O) : ℝ :=
  p.2.elim 0 fun o => (P.risk ηs p.1 c - P.risk ηs p.1 ηs) - (P.loss p.1 o c - P.loss p.1 o ηs)

private noncomputable def noise (P : Problem H A O) (ηs c : H) (l : List (A × Option O)) : ℝ :=
  (l.map (noiseAt P ηs c)).sum

private theorem expect_diff (hb : P.Bounded) (ηs c : H) (a : A) :
    expect (P.feedback ηs a) (fun o => P.loss a o c - P.loss a o ηs)
      = P.risk ηs a c - P.risk ηs a ηs := by
  have h1 : ∀ c o, |P.loss a o c| ≤ 1 := fun c o =>
    abs_le.2 ⟨by linarith [(hb.loss_mem a o c).1], (hb.loss_mem a o c).2⟩
  have h2 := expect_add_of_abs_le (P.feedback ηs a)
    (f := fun o => P.loss a o c - P.loss a o ηs) (g := fun o => P.loss a o ηs) (C := 1)
    (fun o => abs_le.2 ⟨by linarith [(hb.loss_mem a o c).1, (hb.loss_mem a o ηs).2],
      by linarith [(hb.loss_mem a o c).2, (hb.loss_mem a o ηs).1]⟩) (h1 ηs)
  simp only [sub_add_cancel] at h2
  rw [risk, risk, h2]; ring

private theorem lexp_noise_le (hb : P.Bounded) (ηs c : H) (σ : Policy (Option O) A) (x : ℝ) (n : ℕ) :
    lexp (P.world.run ηs σ n) (fun p => ENNReal.ofReal
      (Real.exp (x * noise P ηs c p.2.2 - p.2.2.length * (x ^ 2 / 2)))) ≤ 1 := by
  induction n with
  | zero =>
      change lexp (PMF.pure _) _ ≤ 1
      rw [lexp_pure]; simp [noise]
  | succ n ih =>
      rw [lexp_run_succ]
      refine le_trans (lexp_mono _ fun p _ => ?_) ih
      refine le_trans (lexp_mono _ fun a _ => ?_) (lexp_const _ _).le
      have h1 : ∀ o : O, ENNReal.ofReal (Real.exp (x * noise P ηs c (p.2.2 ++ [(a, some o)])
            - (p.2.2 ++ [(a, some o)]).length * (x ^ 2 / 2)))
          = ENNReal.ofReal (Real.exp (x * noise P ηs c p.2.2 - p.2.2.length * (x ^ 2 / 2)))
            * (ENNReal.ofReal (Real.exp (-(x ^ 2 / 2))) * ENNReal.ofReal (Real.exp (x *
              (expect (P.feedback ηs a) (fun o => P.loss a o c - P.loss a o ηs)
                - (P.loss a o c - P.loss a o ηs))))) := fun o => by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
          ← Real.exp_add, ← Real.exp_add, expect_diff hb]
        congr 2
        simp only [noise, noiseAt, List.map_append, List.sum_append, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Option.elim_some, List.length_append, List.length_cons,
          List.length_nil]
        push_cast
        ring
      simp only [h1, lexp_const_mul]
      refine mul_le_of_le_one_right (zero_le) ?_
      refine (mul_le_mul_right (lexp_exp_le (P.feedback ηs a)
        (f := fun o => P.loss a o c - P.loss a o ηs) (fun o =>
          ⟨by linarith [(hb.loss_mem a o c).1, (hb.loss_mem a o ηs).2],
            by linarith [(hb.loss_mem a o c).2, (hb.loss_mem a o ηs).1]⟩) x) _).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      simp

/-- One of the hypotheses in `C` looks better than it is by more than the width. -/
private def Bad (P : Problem H A O) (ηs : H) (C : Finset H) (δ : ℝ) (l : List (A × Option O)) : Prop :=
  ∃ c ∈ C, √(2 * l.length * Real.log (10 * C.card * l.length ^ 2 / (3 * δ))) < noise P ηs c l

private theorem log_nonneg_aux {N t : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N) (ht : 0 < t) :
    1 ≤ 10 * (N : ℝ) * t ^ 2 / (3 * δ) := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h2 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul h1 (one_le_pow₀ (n := 2) h2) (by norm_num) (by linarith)]

private theorem lexp_bad_le (hb : P.Bounded) (ηs : H) (σ : Policy (Option O) A) {C : Finset H} {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ} (hn : 0 < n) :
    lexp (P.world.run ηs σ n) ({p | Bad P ηs C δ p.2.2}.indicator fun _ => 1)
      ≤ ENNReal.ofReal (3 * δ / 10 * (1 / (n : ℝ) ^ 2)) := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hC
  · refine le_trans (lexp_mono _ (g := fun _ => 0) fun p _ => ?_) (by rw [lexp_const]; exact zero_le)
    simp [Bad]
  set y := Real.log (10 * C.card * (n : ℝ) ^ 2 / (3 * δ)) with hy
  have harg := log_nonneg_aux hδ hδ1 hC.card_pos hn
  have hy0 : 0 ≤ y := Real.log_nonneg harg
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set z := √(2 * n * y)
  have hz : z ^ 2 = 2 * n * y := Real.sq_sqrt (by positivity)
  have hstep : ∀ p ∈ (P.world.run ηs σ n).support,
      ({p | Bad P ηs C δ p.2.2}.indicator (fun _ => 1) p : ℝ≥0∞)
        ≤ ∑ c ∈ C, ENNReal.ofReal (Real.exp (-y)) * ENNReal.ofReal
          (Real.exp (z / n * noise P ηs c p.2.2 - p.2.2.length * ((z / n) ^ 2 / 2))) := fun p hp => by
    have hlen := P.world.length_of_mem_support_run hp
    by_cases hB : Bad P ηs C δ p.2.2
    · rw [Set.indicator_of_mem (s := {p : Option O × History (Option O) A | Bad P ηs C δ p.2.2}) hB]
      obtain ⟨c, hc, h1⟩ := hB
      rw [hlen] at h1
      refine le_trans ?_ (Finset.single_le_sum (f := fun c => ENNReal.ofReal (Real.exp (-y)) *
        ENNReal.ofReal (Real.exp (z / n * noise P ηs c p.2.2
          - p.2.2.length * ((z / n) ^ 2 / 2)))) (fun _ _ => zero_le) hc)
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hlen, ENNReal.one_le_ofReal,
        Real.one_le_exp_iff]
      have h2 : z / n * z ≤ z / n * noise P ηs c p.2.2 :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      have h3 : z / n * z = 2 * y := by
        rw [div_mul_eq_mul_div, ← sq, hz]; field_simp
      have h4 : (n : ℝ) * ((z / n) ^ 2 / 2) = y := by
        rw [div_pow, hz]; field_simp
      linarith
    · rw [Set.indicator_of_notMem (s := {p : Option O × History (Option O) A | Bad P ηs C δ p.2.2}) hB]; exact zero_le
  refine (lexp_mono _ hstep).trans ?_
  rw [lexp_sum]
  simp only [lexp_const_mul]
  calc ∑ c ∈ C, ENNReal.ofReal (Real.exp (-y)) * _
      ≤ ∑ _c ∈ C, ENNReal.ofReal (Real.exp (-y)) :=
        Finset.sum_le_sum fun c _ => mul_le_of_le_one_right (zero_le) (lexp_noise_le hb ηs c σ _ n)
    _ = ENNReal.ofReal (C.card * Real.exp (-y)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ = _ := by
        congr 1
        have hc0 : (0 : ℝ) < C.card := by exact_mod_cast hC.card_pos
        rw [Real.exp_neg, hy, Real.exp_log (by linarith)]
        field_simp

/-- At some time so far something was bad. -/
private def EverBad (P : Problem H A O) (ηs : H) (C : Finset H) (δ : ℝ) (l : List (A × Option O)) : Prop :=
  ∃ k, 0 < k ∧ k ≤ l.length ∧ Bad P ηs C δ (l.take k)

private theorem sum_inv_sq_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), 1 / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : 1 / (((n + 1 + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith

private theorem lexp_everBad_le (hb : P.Bounded) (ηs : H) (σ : Policy (Option O) A) {C : Finset H}
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (n : ℕ) :
    lexp (P.world.run ηs σ n) ({p | EverBad P ηs C δ p.2.2}.indicator fun _ => 1)
      ≤ ENNReal.ofReal δ := by
  classical
  have h : lexp (P.world.run ηs σ n) ({p | EverBad P ηs C δ p.2.2}.indicator fun _ => 1)
      ≤ ∑ k ∈ Finset.range n, ENNReal.ofReal (3 * δ / 10 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    induction n with
    | zero =>
        change lexp (PMF.pure _) _ ≤ _
        rw [lexp_pure, Set.indicator_of_notMem]
        · simp
        · rintro ⟨k, hk, hk', -⟩; simp at hk'; omega
    | succ n ih =>
        rw [Finset.sum_range_succ]
        refine le_trans ?_ (add_le_add ih (lexp_bad_le hb ηs σ (C := C) hδ hδ1 n.succ_pos))
        have h1 : lexp (P.world.run ηs σ n) ({p | EverBad P ηs C δ p.2.2}.indicator fun _ => 1)
            = lexp (P.world.run ηs σ (n + 1)) fun p =>
              {l | EverBad P ηs C δ l}.indicator (fun _ => 1) p.2.2.dropLast := by
          rw [lexp_run_succ]
          refine congrArg _ (funext fun p => ?_)
          simp only [List.dropLast_concat, lexp_const]
          rfl
        rw [h1, ← lexp_add]
        refine lexp_mono _ fun p _ => ?_
        by_cases hE : EverBad P ηs C δ p.2.2
        · rw [Set.indicator_of_mem (s := {p : Option O × History (Option O) A | EverBad P ηs C δ p.2.2}) hE]
          obtain ⟨k, hk, hkl, hB⟩ := hE
          rcases hkl.eq_or_lt with rfl | hlt
          · rw [List.take_length] at hB
            rw [Set.indicator_of_mem (s := {p : Option O × History (Option O) A | Bad P ηs C δ p.2.2}) hB]
            exact le_add_self
          · have : EverBad P ηs C δ p.2.2.dropLast := by
              refine ⟨k, hk, by rw [List.length_dropLast]; omega, ?_⟩
              rwa [List.dropLast_eq_take, List.take_take, min_eq_left (by omega)]
            rw [Set.indicator_of_mem (s := {l | EverBad P ηs C δ l}) this]
            exact le_self_add
        · rw [Set.indicator_of_notMem (s := {p : Option O × History (Option O) A | EverBad P ηs C δ p.2.2}) hE]
          exact zero_le
  refine h.trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases n with _ | n
  · simpa using hδ.le
  · have h2 := sum_inv_sq_le n
    have h3 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    nlinarith

/-! ## One run of the algorithm -/

/-- What every run of `σ` looks like: its actions are possible, and each had feedback. -/
private def Legal (σ : Policy (Option O) A) (l : List (A × Option O)) : Prop :=
  ∀ k p, l[k]? = some p → p.1 ∈ (σ (none, l.take k)).support ∧ p.2.isSome

private theorem legal_of_mem (ηs : H) (σ : Policy (Option O) A) (n : ℕ)
    (p : Option O × History (Option O) A) (hp : p ∈ (P.world.run ηs σ n).support) :
    p.2.1 = none ∧ Legal σ p.2.2 := by
  induction n generalizing p with
  | zero =>
      obtain rfl := (P.world.mem_support_run_zero ηs σ p).1 hp
      exact ⟨rfl, fun k q hq => by simp at hq⟩
  | succ n ih =>
      obtain ⟨p₀, h0, a, ha, s, hs, rfl⟩ := (P.world.mem_support_run_succ ηs σ n p).1 hp
      obtain ⟨h1, h2⟩ := ih p₀ h0
      refine ⟨h1, fun k q hq => ?_⟩
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
      dsimp only at hq ⊢
      rcases lt_trichotomy k p₀.2.2.length with hk | rfl | hk
      · rw [List.getElem?_append_left hk] at hq
        rw [List.take_append_of_le_length hk.le]
        exact h2 k q hq
      · rw [List.getElem?_concat_length] at hq
        obtain rfl := Option.some.inj hq
        rw [List.take_append_of_le_length le_rfl, List.take_length]
        refine ⟨?_, rfl⟩
        rw [show ((none : Option O), p₀.2.2) = p₀.2 from Prod.ext h1.symm rfl]
        exact ha
      · rw [List.getElem?_eq_none (by simp; omega)] at hq
        exact absurd hq (by simp)

private theorem sum_map_eq (x₀ : A × Option O) (g : A × Option O → ℝ) (l : List (A × Option O)) :
    (l.map g).sum = ∑ t ∈ Finset.range l.length, g (l.getD t x₀) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
      rw [List.map_append, List.sum_append, ih, List.length_append, List.length_singleton,
        Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        rw [List.getD_append _ _ _ _ (Finset.mem_range.1 ht)]
      · simp

private theorem noise_eq (hP : P.Unbiased) (ηs c : H) {l : List (A × Option O)}
    (h : ∀ p ∈ l, p.2.isSome) :
    noise P ηs c l = (l.map fun p => P.gap c ηs p.1).sum - (P.total c l - P.total ηs l) := by
  induction l with
  | nil => simp [noise, total]
  | cons p l ih =>
      have h1 := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (h p List.mem_cons_self)
      simp only [noise, total, List.map_cons, List.sum_cons] at h1 ⊢
      rw [h1, noiseAt, ho, P.gap_eq hP]
      simp only [Option.elim_some]
      ring

private theorem noise_close (hb : P.Bounded) {ηs η c : H} {α : ℝ}
    (hc : ∀ a o, |P.loss a o η - P.loss a o c| ≤ α) (l : List (A × Option O)) :
    noise P ηs η l ≤ noise P ηs c l + 2 * α * l.length := by
  have hbd : ∀ η a o, |P.loss a o η| ≤ 1 := fun η a o =>
    abs_le.2 ⟨by linarith [(hb.loss_mem a o η).1], (hb.loss_mem a o η).2⟩
  induction l with
  | nil => simp [noise]
  | cons p l ih =>
      simp only [noise, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      push_cast
      have h1 : noiseAt P ηs η p ≤ noiseAt P ηs c p + 2 * α := by
        rcases p with ⟨a, _ | o⟩
        · obtain ⟨o, -⟩ := (P.feedback ηs a).support_nonempty
          have := (abs_nonneg _).trans (hc a o)
          simp only [noiseAt, Option.elim_none]; linarith
        · have h2 : P.risk ηs a η ≤ P.risk ηs a c + α := by
            rw [risk, risk, ← expect_add_const _ (hbd c a)]
            refine expect_mono (C := 1 + |α|) _ (fun o => (hbd η a o).trans (by
              linarith [abs_nonneg α])) (fun o => (abs_add_le _ _).trans (by
              linarith [hbd c a o])) fun o => ?_
            linarith [(abs_le.1 (hc a o)).2]
          have h3 := (abs_le.1 (hc a o)).1
          simp only [noiseAt, Option.elim_some]; linarith
      linarith

private theorem width_mono {N : ℕ} {α δ : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN : 0 < N)
    {s t : ℕ} (h : s ≤ t) : width N α δ s ≤ width N α δ t := by
  rcases s.eq_zero_or_pos with rfl | hs
  · simp only [width, Nat.cast_zero, mul_zero, zero_mul, Real.sqrt_zero, add_zero]
    positivity
  · have h1 := log_nonneg_aux hδ hδ1 hN hs
    have h2 := Real.log_nonneg h1
    unfold width
    gcongr

/-- What a run with no bad step gives. -/
private theorem run_regret_le (hP : P.Unbiased) (hb : P.Bounded) {ηs : H} {C : Finset H} {α δ ε : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hC : P.IsCover α C)
    {σ : Policy (Option O) A} (hσ : P.IsHELiX (width C.card α δ) σ) {d : ℕ} (hd : P.dimAt ηs ε ≤ d)
    {l : List (A × Option O)} (hl : Legal σ l) (hgood : ¬ EverBad P ηs C δ l) :
    (l.map fun p => (⨆ b, P.reward ηs b) - P.reward ηs p.1).sum
      ≤ 1 + (ε * l.length + min (d : ℝ) l.length
        + 2 * √(2 * width C.card α δ l.length * d * l.length)) := by
  classical
  obtain ⟨a₀, -⟩ := (σ (none, [])).support_nonempty
  have : Nonempty A := ⟨a₀⟩
  have : Nonempty H := ⟨ηs⟩
  have hN : 0 < C.card := Finset.card_pos.2 ((hC ηs).imp fun c h => h.1)
  set β := width C.card α δ
  have hβ0 : ∀ t, 0 ≤ β t := fun t => by unfold β width; positivity
  have hsome : ∀ p ∈ l, p.2.isSome := fun p hp => by
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hp
    exact (hl k p hk).2
  -- no hypothesis looks better than it is by more than the width
  have hnoise : ∀ k ≤ l.length, ∀ η, noise P ηs η (l.take k) ≤ β k := fun k hk η => by
    rcases k.eq_zero_or_pos with rfl | hk0
    · simpa [noise] using hβ0 0
    · obtain ⟨c, hc, hcl⟩ := hC η
      have h1 : ¬ Bad P ηs C δ (l.take k) := fun h => hgood ⟨k, hk0, hk, h⟩
      simp only [Bad, not_exists, not_and, not_lt] at h1
      have h2 := h1 c hc
      have h3 := noise_close hb (ηs := ηs) hcl (l.take k)
      rw [List.length_take, min_eq_left hk] at h2 h3
      exact h3.trans (by unfold β width; linarith)
  have hfit : ∀ k ≤ l.length, ∀ η, ((l.take k).map fun p => P.gap η ηs p.1).sum
      ≤ β k + (P.total η (l.take k) - P.total ηs (l.take k)) := fun k hk η => by
    have h1 := hnoise k hk η
    rw [noise_eq hP ηs η fun p hp => hsome p (List.mem_of_mem_take hp)] at h1
    linarith
  have htrue : ∀ t ≤ l.length, P.Plausible β (l.take t) ηs := fun t ht k hk η => by
    rw [List.length_take, min_eq_left ht] at hk
    rw [List.take_take, min_eq_left hk]
    have h1 := hfit k (hk.trans ht) η
    have h2 : 0 ≤ ((l.take k).map fun p => P.gap η ηs p.1).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact P.gap_nonneg hP _ _ _
    linarith
  set a : ℕ → A := fun t => (l.getD t (a₀, none)).1
  have hget : ∀ t < l.length, l[t]? = some (l.getD t (a₀, none)) := fun t ht => by
    rw [List.getD_eq_getElem _ _ ht, List.getElem?_eq_getElem ht]
  -- at each time some hypothesis that still fits promised at least what the best action gives
  have hη : ∀ t < l.length, ∃ η, ((l.take t).map fun p => P.gap η ηs p.1).sum ≤ 2 * β l.length ∧
      (⨆ b, P.reward ηs b) - P.reward ηs (a t)
        ≤ (if t = 0 then 1 else 0) + |P.reward η (a t) - P.reward ηs (a t)| := fun t ht => by
    have hβt : β t ≤ β l.length := width_mono hα hδ hδ1 hN ht.le
    have hself : ((l.take t).map fun p => P.gap ηs ηs p.1).sum ≤ 2 * β l.length :=
      (hfit t ht.le ηs).trans (by linarith [hβ0 l.length])
    have hbest : (⨆ b, P.reward ηs b) ≤ 1 := ciSup_le fun b => (hb.reward_mem ηs b).2
    rcases eq_or_ne t 0 with rfl | ht0
    · exact ⟨ηs, hself, by simp; linarith [(hb.reward_mem ηs (a 0)).1]⟩
    · have hne : l.take t ≠ [] := by
        rw [Ne, List.take_eq_nil_iff]
        rintro (h | h)
        · exact ht0 h
        · simp [h] at ht
      obtain ⟨h1, h2⟩ := hσ (l.take t) hne (a t) (hl t _ (hget t ht)).1
      by_cases hcon : ∃ b, P.Consensus β (l.take t) b
      · refine ⟨ηs, hself, ?_⟩
        have := ciSup_le (h1 hcon ηs (htrue t ht.le))
        simp [ht0]; linarith
      · obtain ⟨η, hpl, hopt⟩ := h2 hcon
        refine ⟨η, ?_, ?_⟩
        · have h3 := hpl t (by rw [List.length_take]; omega) ηs
          rw [List.take_take, min_self] at h3
          exact (hfit t ht.le η).trans (by linarith)
        · have := ciSup_le (hopt ηs (htrue t ht.le))
          simp only [ht0, if_false, zero_add]
          exact le_trans (by linarith) (le_abs_self _)
  choose! η hη1 hη2 using hη
  have hsum : ∀ (g : A → ℝ), ∀ t ≤ l.length, ((l.take t).map fun p => g p.1).sum
      = ∑ s ∈ Finset.range t, g (a s) := fun g t ht => by
    rw [sum_map_eq (a₀, none), List.length_take, min_eq_left ht]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    simp only [a, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hs']
  have h1 := hsum (fun b => (⨆ b, P.reward ηs b) - P.reward ηs b) l.length le_rfl
  rw [List.take_length] at h1
  rw [h1]
  have h2 := sum_errors_le (R := fun _ η' => η' = ηs) hP hb (a := a) (η := η) (ηs := ηs)
    (B := 2 * β l.length) (T := l.length) hε (by linarith [hβ0 l.length]) (fun _ _ => rfl) hd
    fun t ht => by rw [← hsum (P.gap (η t) ηs) t ht.le]; exact hη1 t ht
  calc _ ≤ ∑ t ∈ Finset.range l.length,
        ((if t = 0 then 1 else 0) + |P.reward (η t) (a t) - P.reward ηs (a t)|) :=
        Finset.sum_le_sum fun t ht => hη2 t (Finset.mem_range.1 ht)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        refine add_le_add ?_ h2
        rw [Finset.sum_ite_eq']
        split_ifs <;> norm_num

/-! ## The regret -/

private theorem reward_gap_mem (hb : P.Bounded) (η : H) (a : A) :
    0 ≤ (⨆ b, P.reward η b) - P.reward η a ∧ (⨆ b, P.reward η b) - P.reward η a ≤ 1 := by
  have : Nonempty A := ⟨a⟩
  have h1 : P.reward η a ≤ ⨆ b, P.reward η b :=
    le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact (hb.reward_mem η b).2⟩ a
  have h2 : (⨆ b, P.reward η b) ≤ 1 := ciSup_le fun b => (hb.reward_mem η b).2
  exact ⟨by linarith, by linarith [(hb.reward_mem η a).1]⟩

private theorem ofReal_regret (hb : P.Bounded) (η : H) (σ : Policy (Option O) A) (T : ℕ) :
    ENNReal.ofReal (P.regret η σ T) = lexp (P.world.run η σ T) fun p =>
      ENNReal.ofReal (p.2.2.map fun q => (⨆ b, P.reward η b) - P.reward η q.1).sum := by
  have h0 := reward_gap_mem hb η
  have hin : ∀ p : Option O × History (Option O) A, 0 ≤ expect (σ p.2) fun a =>
      (⨆ b, P.reward η b) - P.reward η a := fun p => expect_nonneg _ fun a => (h0 a).1
  have hin1 : ∀ p : Option O × History (Option O) A, (expect (σ p.2) fun a =>
      (⨆ b, P.reward η b) - P.reward η a) ≤ 1 := fun p =>
    expect_le _ (fun a => (abs_of_nonneg (h0 a).1).le.trans (h0 a).2) 1 fun a => (h0 a).2
  induction T with
  | zero =>
      change _ = lexp (PMF.pure _) _
      rw [lexp_pure]; simp [regret]
  | succ n ih =>
      rw [regret, Finset.sum_range_succ, ENNReal.ofReal_add
        (Finset.sum_nonneg fun t _ => expect_nonneg _ hin) (expect_nonneg _ hin), ← regret, ih,
        ← lexp_ofReal _ hin hin1, ← lexp_add, lexp_run_succ]
      refine congrArg _ (funext fun p => ?_)
      rw [← lexp_ofReal _ (fun a => (h0 a).1) (fun a => (h0 a).2)]
      have h1 : 0 ≤ (p.2.2.map fun q => (⨆ b, P.reward η b) - P.reward η q.1).sum :=
        List.sum_nonneg fun x hx => by
          obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
          exact (h0 _).1
      simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, lexp_const, ENNReal.ofReal_add h1 (h0 _).1, lexp_add]

/-- **The regret of HELiX**, at any scale `ε`, any cover at scale `α`, and any failure probability `δ`,
with the dimension at the true hypothesis. -/
public theorem regret_le_of_cover (hP : P.Unbiased) (hb : P.Bounded) {ηs : H} {C : Finset H} {α δ ε : ℝ}
    (hα : 0 ≤ α) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hC : P.IsCover α C)
    {σ : Policy (Option O) A} (hσ : P.IsHELiX (width C.card α δ) σ) {d : ℕ} (hd : P.dimAt ηs ε ≤ d)
    (T : ℕ) :
    P.regret ηs σ T ≤ 1 + δ * T + ε * T + min (d : ℝ) T
      + 2 * √(2 * width C.card α δ T * d * T) := by
  classical
  set G := 1 + (ε * T + min (d : ℝ) T + 2 * √(2 * width C.card α δ T * d * T))
  have hG : 0 ≤ G := by positivity
  have h1 : ENNReal.ofReal (P.regret ηs σ T) ≤ ENNReal.ofReal (G + T * δ) := by
    rw [ofReal_regret hb]
    calc _ ≤ lexp (P.world.run ηs σ T) (fun p => ENNReal.ofReal G + (T : ℝ≥0∞) *
          ({p : Option O × History (Option O) A | EverBad P ηs C δ p.2.2}.indicator
            (fun _ => 1) p)) := by
          refine lexp_mono _ fun p hp => ?_
          have hlen := P.world.length_of_mem_support_run hp
          by_cases hE : EverBad P ηs C δ p.2.2
          · rw [Set.indicator_of_mem
              (s := {p : Option O × History (Option O) A | EverBad P ηs C δ p.2.2}) hE, mul_one]
            refine le_trans ?_ le_add_self
            rw [← ENNReal.ofReal_natCast, ← hlen]
            refine ENNReal.ofReal_le_ofReal ?_
            simpa using List.sum_le_card_nsmul
              (p.2.2.map fun q => (⨆ b, P.reward ηs b) - P.reward ηs q.1) 1 fun x hx => by
                obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
                exact (reward_gap_mem hb ηs _).2
          · refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_self_add
            have := run_regret_le hP hb hα hδ hδ1 hε hC hσ hd (legal_of_mem ηs σ T p hp).2 hE
            rwa [hlen] at this
      _ ≤ ENNReal.ofReal G + T * ENNReal.ofReal δ := by
          rw [lexp_add, lexp_const, lexp_const_mul]
          gcongr
          exact lexp_everBad_le hb ηs σ hδ hδ1 T
      _ = _ := by
          rw [ENNReal.ofReal_add hG (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  linarith

/-- **Theorem 1, repaired**: at the scale `1 / T ^ 2`, with the constants of the paper's expanded
statement. The regret grows like `T ^ (3 / 4)`. -/
public theorem regret_le_of_dimAt (hP : P.Unbiased) (hb : P.Bounded) {ηs : H} {C : Finset H} {T : ℕ}
    (hT : 0 < T) (hC : P.IsCover (1 / (T : ℝ) ^ 2) C) {σ : Policy (Option O) A}
    (hσ : P.IsHELiX (width C.card (1 / (T : ℝ) ^ 2) (1 / T)) σ) {d : ℕ}
    (hd : P.dimAt ηs (1 / (T : ℝ) ^ 2) ≤ d) :
    P.regret ηs σ T ≤ 2 + 1 / T + min (d : ℝ) T
      + 2 * √(3 * √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T + 6 * d) := by
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h := regret_le_of_cover hP hb (by positivity) (by positivity) ((div_le_one hT0).2 hT1)
    (by positivity) hC hσ hd T
  have h1 : 1 / (T : ℝ) * T = 1 := by field_simp
  have h2 : 1 / (T : ℝ) ^ 2 * T = 1 / T := by field_simp
  rw [h1, h2] at h
  refine h.trans ?_
  have h3 : 10 * (C.card : ℝ) * T ^ 2 / (3 * (1 / T)) = 10 * C.card * T ^ 3 / 3 := by field_simp
  have h4 : 2 * width C.card (1 / (T : ℝ) ^ 2) (1 / T) T * d * T
      ≤ 3 * √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T + 6 * d := by
    rw [width, h3]
    have h5 : 2 * (√(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) + 2 * (1 / (T : ℝ) ^ 2) * T) * d * T
        = 2 * √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T + 4 * d := by field_simp; ring
    rw [h5]
    have : 0 ≤ √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T := by positivity
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have := Real.sqrt_le_sqrt h4
  linarith

/-- **The same with the paper's own dimension.** -/
public theorem regret_le_of_dim (hP : P.Unbiased) (hb : P.Bounded) {ηs : H} {C : Finset H} {T : ℕ}
    (hT : 0 < T) (hC : P.IsCover (1 / (T : ℝ) ^ 2) C) {σ : Policy (Option O) A}
    (hσ : P.IsHELiX (width C.card (1 / (T : ℝ) ^ 2) (1 / T)) σ) {d : ℕ}
    (hd : P.dim (1 / (T : ℝ) ^ 2) ≤ d) :
    P.regret ηs σ T ≤ 2 + 1 / T + min (d : ℝ) T
      + 2 * √(3 * √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T + 6 * d) :=
  regret_le_of_dimAt hP hb hT hC hσ ((dimAt_le_dim ηs).trans hd)

end Problem

end AISafetyAtlas.Learning.LanguageFeedback
