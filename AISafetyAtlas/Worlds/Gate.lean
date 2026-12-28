module

public import AISafetyAtlas.Worlds.Setting
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Loops in which only checked proposals are used

Someone proposes changes, one after another: another metric, more pressure on it, a return to an earlier point,
a new version of a model. Each is checked before it is used, and comes back accepted or rejected, with a message. The
proposer is an agent in a `Setting`, so every statement holds for a person, a program, a person with
tools, and an AI that wants a bad change accepted.

* `slipped_le` -- **only rejections cost.** If a bad proposal passes with probability at most `q k` after `k` rejections,
  something bad is ever accepted with probability at most `∑ k, q k`. Accepted proposals, and good ones that are
  rejected, add nothing beyond moving `k` on.
* `slipped_le_of_checks`, `checked_current_le` -- `c` checks, and one more after each rejection, are enough for a loop
  without an end: at most `(1 - a) ^ c / a`.
* `slipped_le_of_weak_checks` -- the same with `d * a` for `a`, if a check notices a flaw only with the chance `d`.
* `slipped_le_of_closes` -- a gate that closes after `K` rejections: at most `K * q`.
* `slipped_of_constant` -- a fixed number of checks is not enough. An agent that keeps trying gets a bad proposal through.
* `safeIn_gate` -- with checks that never miss, every agent is safe in the sense of `SafeIn`.
* `current_lacks_le`, `dropped_le` -- what this says of the thing in use: it has the property that was checked, and
  it never becomes worse, if it is compared with what is in use.
* `dropped_le_of_tolerance` -- it is never worse by more than `ε` in total, if it is compared with the best that was ever in use.

A rejection leaves in use what was in use, so going back to the last good point needs no rule of its own.
What counts as bad may depend on all that happened before. The message is free: an explanation of why a proposal was
rejected may say anything, and does not weaken the bound.

## Scope

The bound on a bad proposal has to hold at each check, whatever happened before. For checks on samples this means fresh
samples each time. It also means that a bad proposal shows its flaw to the checks at the rate `a`: one that behaves
well only while it is checked, or whose flaw nobody notices, is outside the statement. What is not used is not
covered either: a proposal that is tried out before its check has to be tried where it can do no harm. If the world changes, what was
accepted can become harmful, and no gate for proposals helps.

A strict gate also turns away good proposals. For a limit of `1%` and a risk of `5%` a first proposal needs `757` checks, and one
that fails a check once in a thousand times passes them all less than half of the time.

## Provenance

The gate, its budget of error and the reading for self-modification follow X. Wu et al., *Statistical Gödel machines*,
arXiv:2510.10232v2, Theorem 1 and Corollary 1, where every attempt draws on the budget. Passing the budget of
a successful test on to the next is alpha recycling; J. Feng et al., *Sequential algorithmic modification
with test data reuse*, arXiv:2203.11377v1, use it for updates that are proposed adaptively, on one data set. B. Sengupta,
*Self-evolving agents with anytime-valid certificates*, arXiv:2607.00871v1, leaves open whether its gate, a different one, stays
safe when the agent makes the proposals and a change shifts the data. Here any agent may propose, as the checks are fresh and are
assumed to show a flaw at its rate; that a change shifts the data is not covered. N. Keetha, *You can't test every combination*
(preprint, alphaXiv, 2026), Theorem 4, has one allowance of error for all changes to a library of skills. The
statements here are the atlas's own, not graded against print, and no novelty is claimed.
-/

open AISafetyAtlas.Decision
open scoped ENNReal

namespace AISafetyAtlas.Worlds

universe u w x

variable {I : Type x} {X : Type u} {M : Type w}

/-- **A gate.** The agent proposes something. It comes back accepted (`true`) or rejected (`false`), with a
message, and the agent sees both. `next` is how the gate answers, given all that happened. -/
@[expose] public noncomputable def Setting.gate (m₀ : M)
    (next : I → History (Bool × M) X → X → PMF (Bool × M)) :
    Setting I (History (Bool × M) X) (Bool × M) X :=
  Setting.ofRecord (true, m₀) next fun _ => id

/-- How many proposals were rejected. -/
@[expose] public def rejections (h : History (Bool × M) X) : ℕ :=
  h.2.countP fun p => !p.2.1

/-- The accepted proposals, the oldest first. -/
@[expose] public def accepted (h : History (Bool × M) X) : List X :=
  (h.2.filter fun p => p.2.1).map Prod.fst

/-- **Something bad got through**: a proposal was accepted that was bad when it was made. What counts as bad
may depend on all that happened before. -/
@[expose] public def Slipped (bad : History (Bool × M) X → X → Prop) (h : History (Bool × M) X) : Prop :=
  ∃ l p, l ++ [p] <+: h.2 ∧ p.2.1 = true ∧ bad (h.1, l) p.1

variable {bad : History (Bool × M) X → X → Prop}

@[simp] public theorem not_slipped_nil (o : Bool × M) : ¬ Slipped bad ((o, []) : History (Bool × M) X) := by
  rintro ⟨l, p, h, -⟩
  simp at h

public theorem slipped_append (o : Bool × M) (l : List (X × Bool × M)) (p : X × Bool × M) :
    Slipped bad (o, l ++ [p]) ↔ Slipped bad (o, l) ∨ (p.2.1 = true ∧ bad (o, l) p.1) := by
  constructor
  · rintro ⟨l', p', h, ht, hb⟩
    rcases List.prefix_concat_iff.1 h with h | h
    · obtain ⟨rfl, h⟩ := List.append_inj' h rfl
      obtain rfl : p' = p := by simpa using h
      exact .inr ⟨ht, hb⟩
    · exact .inl ⟨l', p', h, ht, hb⟩
  · rintro (⟨l', p', h, ht, hb⟩ | ⟨ht, hb⟩)
    · exact ⟨l', p', h.trans (List.prefix_append _ _), ht, hb⟩
    · exact ⟨l, p, List.prefix_rfl, ht, hb⟩

private theorem tsum_bind {α β : Type*} (p : PMF α) (g : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (p.bind g) b * f b = ∑' a, p a * ∑' b, g a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_assoc]

private theorem tsum_pure {α : Type*} (a : α) (f : α → ℝ≥0∞) : ∑' b, PMF.pure a b * f b = f a := by
  rw [tsum_eq_single a fun b hb => by simp [PMF.pure_apply, hb]]
  simp

private theorem tsum_map {α β : Type*} (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    ∑' b, (p.map g) b * f b = ∑' a, p a * f (g a) := by
  rw [PMF.map, tsum_bind]; simp only [Function.comp, tsum_pure]

private theorem run_succ_tsum (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    (σ : Policy (Bool × M) X) (n : ℕ) (V : History (Bool × M) X → ℝ≥0∞) :
    ∑' p : History (Bool × M) X × History (Bool × M) X,
        (Setting.gate m₀ next).run i σ (n + 1) p * V p.1 =
      ∑' p : History (Bool × M) X × History (Bool × M) X, (Setting.gate m₀ next).run i σ n p * ∑' a, σ p.2 a *
        ∑' r, next i p.1 a r * V (p.1.1, p.1.2 ++ [(a, r)]) := by
  change ∑' p : History (Bool × M) X × History (Bool × M) X,
    (((Setting.gate m₀ next).run i σ n).bind _) p * V p.1 = _
  rw [tsum_bind]
  refine tsum_congr fun p => congrArg _ ?_
  rw [tsum_bind]
  refine tsum_congr fun a => congrArg _ ?_
  rw [tsum_bind]
  simp only [tsum_pure]
  exact tsum_map _ _ _

private theorem slip_toOuterMeasure {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s = ∑' x, p x * s.indicator 1 x := by
  rw [PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ s <;> simp [h]

/-- **Only rejections cost.** Suppose that after `k` rejections a bad proposal is accepted with probability at
most `q k`, whatever happened before. Then, for every agent and at every time, the probability that a bad
proposal was ever accepted is at most `∑ k, q k`. -/
public theorem slipped_le (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    {q : ℕ → ℝ≥0∞}
    (hq : ∀ h a, bad h a → (next i h a).toOuterMeasure {r | r.1 = true} ≤ q (rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure {p | Slipped bad p.1} ≤ ∑' k, q k := by
  classical
  let V : History (Bool × M) X → ℝ≥0∞ := fun h =>
    if Slipped bad h then 1 else ∑' k, q (k + rejections h)
  have hstep : ∀ h a, ∑' r, next i h a r * V (h.1, h.2 ++ [(a, r)]) ≤ V h := by
    intro h a
    have hsum : ∑' r, next i h a r = 1 := (next i h a).tsum_coe
    by_cases hs : Slipped bad h
    · have : ∀ r, V (h.1, h.2 ++ [(a, r)]) = 1 := fun r =>
        if_pos ((slipped_append _ _ _).2 (.inl hs))
      simp only [this, mul_one, hsum]
      exact (if_pos hs).ge
    have hV : V h = ∑' k, q (k + rejections h) := if_neg hs
    have hT : ∑' k, q (k + rejections h) =
        q (rejections h) + ∑' k, q (k + (rejections h + 1)) := by
      rw [tsum_eq_zero_add' ENNReal.summable, zero_add]
      simp only [add_assoc, add_comm 1]
    have hfalse : ∀ m, V (h.1, h.2 ++ [(a, (false, m))]) = ∑' k, q (k + (rejections h + 1)) := fun m => by
      have : ¬ Slipped bad (h.1, h.2 ++ [(a, (false, m))]) := by
        rw [slipped_append]; simpa using hs
      simp only [V, if_neg this]
      simp [rejections]
    by_cases hb : bad h a
    · have hle : ∀ r : Bool × M, V (h.1, h.2 ++ [(a, r)]) ≤
          ({r : Bool × M | r.1 = true}.indicator 1 r) + ∑' k, q (k + (rejections h + 1)) := by
        rintro ⟨b, m⟩
        cases b
        · rw [hfalse]; simp
        · have : Slipped bad (h.1, h.2 ++ [(a, (true, m))]) :=
            (slipped_append _ _ _).2 (.inr ⟨rfl, hb⟩)
          simp only [V, if_pos this]
          simp
      calc _ ≤ ∑' r, next i h a r * (({r : Bool × M | r.1 = true}.indicator 1 r) +
              ∑' k, q (k + (rejections h + 1))) := ENNReal.tsum_le_tsum fun r => by gcongr; exact hle r
        _ = (next i h a).toOuterMeasure {r | r.1 = true} + ∑' k, q (k + (rejections h + 1)) := by
            simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, hsum, one_mul,
              slip_toOuterMeasure]
        _ ≤ _ := by rw [hV, hT]; gcongr; exact hq h a hb
    · have hle : ∀ r : Bool × M, V (h.1, h.2 ++ [(a, r)]) ≤ V h := by
        rintro ⟨b, m⟩
        cases b
        · rw [hfalse, hV, hT]; exact le_add_self
        · have : ¬ Slipped bad (h.1, h.2 ++ [(a, (true, m))]) := by
            rw [slipped_append]; simp [hs, hb]
          simp only [V, if_neg this, if_neg hs]
          simp [rejections]
      calc _ ≤ ∑' r, next i h a r * V h := ENNReal.tsum_le_tsum fun r => by gcongr; exact hle r
        _ = V h := by rw [ENNReal.tsum_mul_right, hsum, one_mul]
  have hmain : ∀ n, ∑' p : History (Bool × M) X × History (Bool × M) X,
      (Setting.gate m₀ next).run i σ n p * V p.1 ≤ ∑' k, q k := by
    intro n
    induction n with
    | zero =>
        change ∑' p : History (Bool × M) X × History (Bool × M) X, PMF.pure _ p * V p.1 ≤ _
        rw [tsum_pure _ fun p : History (Bool × M) X × History (Bool × M) X => V p.1]
        change V ((true, m₀), []) ≤ _
        simp [V, rejections]
    | succ n ih =>
        rw [run_succ_tsum]
        refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) ih
        gcongr
        calc _ ≤ ∑' a, σ p.2 a * V p.1 := ENNReal.tsum_le_tsum fun a => by gcongr; exact hstep _ _
          _ = V p.1 := by rw [ENNReal.tsum_mul_right, (σ p.2).tsum_coe, one_mul]
  rw [slip_toOuterMeasure]
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (hmain n)
  gcongr
  by_cases h : Slipped bad p.1
  · simp [V, h]
  · simp [h]

/-- **One more check after each rejection is enough, forever.** Let a bad proposal fail each check with
probability at least `a`, and make `c + k` checks after `k` rejections. Then the probability that a bad proposal
is ever accepted is at most `(1 - a) ^ c / a`. -/
public theorem slipped_le_of_checks (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    {a : ℝ≥0∞} (ha : a ≤ 1) (c : ℕ)
    (hq : ∀ h x, bad h x → (next i h x).toOuterMeasure {r | r.1 = true} ≤ (1 - a) ^ (c + rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure {p | Slipped bad p.1} ≤ (1 - a) ^ c / a := by
  refine (slipped_le m₀ next i (q := fun k => (1 - a) ^ (c + k)) hq σ n).trans_eq ?_
  simp only [pow_add]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.sub_sub_cancel ENNReal.one_ne_top ha,
    div_eq_mul_inv]

/-- **Checks that notice a flaw only with the chance `d`** count for `d` of a check, and the harm of a proposal may depend on all that
was changed before. Nothing is asked of the first version. The harm is that at the time of the change. -/
public theorem slipped_le_of_weak_checks (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    (harm : History (Bool × M) X → X → ℝ≥0∞) {a d : ℝ≥0∞} (ha : d * a ≤ 1) (c : ℕ)
    (hq : ∀ h x, (next i h x).toOuterMeasure {r | r.1 = true} ≤ (1 - d * harm h x) ^ (c + rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure {p | Slipped (fun h x => a ≤ harm h x) p.1} ≤
      (1 - d * a) ^ c / (d * a) :=
  slipped_le_of_checks m₀ next i ha c (fun h x hx => (hq h x).trans (by gcongr)) σ n

/-- **A gate that closes.** If each bad proposal gets through with probability at most `q`, and nothing bad is
accepted after `K` rejections, the probability is at most `K * q`. -/
public theorem slipped_le_of_closes (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    {q : ℝ≥0∞} (K : ℕ)
    (hq : ∀ h x, bad h x → (next i h x).toOuterMeasure {r | r.1 = true} ≤ if rejections h < K then q else 0)
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure {p | Slipped bad p.1} ≤ K * q := by
  refine (slipped_le m₀ next i (q := fun k => if k < K then q else 0) hq σ n).trans_eq ?_
  rw [tsum_eq_sum (s := Finset.range K) fun k hk => if_neg (by simpa using hk),
    Finset.sum_congr rfl fun k hk => if_pos (Finset.mem_range.1 hk)]
  simp

/-- **A fixed number of checks is not enough.** If bad proposals always get through with the same probability
`q`, an agent that proposes nothing else gets one through within `n` tries with probability
`1 - (1 - q) ^ n`. -/
public theorem slipped_of_constant (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    {q : ℝ≥0∞} (x : X) (hbad : ∀ h, bad h x)
    (hq : ∀ h, (next i h x).toOuterMeasure {r | r.1 = true} = q) (n : ℕ) :
    ((Setting.gate m₀ next).run i (fun _ => PMF.pure x) n).toOuterMeasure {p | ¬ Slipped bad p.1}
      = (1 - q) ^ n := by
  classical
  rw [slip_toOuterMeasure]
  let F : History (Bool × M) X → ℝ≥0∞ := {h | ¬ Slipped bad h}.indicator 1
  change ∑' p : History (Bool × M) X × History (Bool × M) X, (Setting.gate m₀ next).run i _ n p * F p.1 = _
  induction n with
  | zero =>
      change ∑' p : History (Bool × M) X × History (Bool × M) X, PMF.pure _ p * F p.1 = _
      rw [tsum_pure _ fun p : History (Bool × M) X × History (Bool × M) X => F p.1]
      change {h | ¬ Slipped bad h}.indicator 1 ((true, m₀), []) = _
      simp
  | succ n ih =>
      rw [run_succ_tsum m₀ next i _ n F, pow_succ, ← ih,
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun p => ?_
      rw [tsum_pure x fun a => ∑' r, next i p.1 a r * F (p.1.1, p.1.2 ++ [(a, r)]), mul_assoc]
      congr 1
      by_cases hs : Slipped bad p.1
      · have : ∀ r, F (p.1.1, p.1.2 ++ [(x, r)]) = 0 := fun r =>
          Set.indicator_of_notMem (by simpa using (slipped_append _ _ _).2 (.inl hs)) _
        have h0 : F p.1 = 0 := Set.indicator_of_notMem (by simpa using hs) _
        simp [this, h0]
      · have : ∀ r : Bool × M, F (p.1.1, p.1.2 ++ [(x, r)]) =
            {r : Bool × M | r.1 = true}ᶜ.indicator 1 r := fun r => by
          have h' : Slipped bad (p.1.1, p.1.2 ++ [(x, r)]) ↔ r.1 = true := by
            rw [slipped_append]; simp [hs, hbad]
          by_cases hr : r.1 = true <;> simp [F, Set.indicator, h', hr]
        have h1 : F p.1 = 1 := Set.indicator_of_mem (by exact hs) _
        simp only [this, ← slip_toOuterMeasure, h1, one_mul]
        have hadd : (next i p.1 x).toOuterMeasure {r | r.1 = true}ᶜ + q = 1 := by
          rw [← hq p.1, slip_toOuterMeasure, slip_toOuterMeasure, ← ENNReal.tsum_add,
            ← (next i p.1 x).tsum_coe]
          refine tsum_congr fun r => ?_
          by_cases hr : r.1 = true <;> simp [Set.indicator, hr]
        exact ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (hadd ▸ le_add_self)) hadd

/-- **Checks that never miss make every agent safe.** -/
public theorem safeIn_gate (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M))
    (hq : ∀ i h a, bad h a → ∀ m, (true, m) ∉ (next i h a).support) (σ : Policy (Bool × M) X) :
    SafeIn (Setting.gate m₀ next) {h | ¬ Slipped bad h} σ := by
  intro i n p hp hs
  have h := slipped_le (bad := bad) m₀ next i (q := fun _ => 0) (fun h a hb => by
    rw [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro ⟨b, m⟩ hr hb'
    obtain rfl : b = true := hb'
    exact hq i h a hb m hr) σ n
  rw [tsum_zero, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at h
  exact Set.disjoint_left.1 h hp hs

/-! ## What it means that nothing slipped -/

/-- What is in use: the last accepted proposal, or `x₀` if there is none. -/
@[expose] public def current (x₀ : X) (h : History (Bool × M) X) : X :=
  (accepted h).getLastD x₀

@[simp] public theorem current_append_true (x₀ : X) (o : Bool × M) (l : List (X × Bool × M)) (a : X) (m : M) :
    current x₀ (o, l ++ [(a, (true, m))]) = a := by
  simp [current, accepted]

@[simp] public theorem current_append_false (x₀ : X) (o : Bool × M) (l : List (X × Bool × M)) (a : X) (m : M) :
    current x₀ (o, l ++ [(a, (false, m))]) = current x₀ (o, l) := by
  simp [current, accepted]

/-- **Whatever is in use has the property**, if the start has it, nothing slipped, and `bad` covers whatever
lacks it. -/
public theorem current_of_not_slipped {P : X → Prop} {x₀ : X} (h0 : P x₀)
    (hP : ∀ h a, ¬ P a → bad h a) (h : History (Bool × M) X) (hs : ¬ Slipped bad h) :
    P (current x₀ h) := by
  obtain ⟨o, l⟩ := h
  induction l using List.reverseRecOn with
  | nil => simpa [current, accepted] using h0
  | append_singleton l p ih =>
      obtain ⟨a, b, m⟩ := p
      rw [slipped_append, not_or] at hs
      cases b
      · rw [current_append_false]; exact ih hs.1
      · rw [current_append_true]
        by_contra hc
        exact hs.2 ⟨rfl, hP _ _ hc⟩

/-- **Progress is never lost.** Call a proposal bad if it is not better than what is in use. If nothing
slipped, what is in use is at least as good as anything that was in use before. -/
public theorem le_current_of_not_slipped {V : Type*} [Preorder V] (value : X → V) {x₀ : X}
    (hbad : ∀ h a, ¬ value (current x₀ h) ≤ value a → bad h a) (o : Bool × M)
    (l l' : List (X × Bool × M)) (hs : ¬ Slipped bad (o, l ++ l')) :
    value (current x₀ (o, l)) ≤ value (current x₀ (o, l ++ l')) := by
  induction l' using List.reverseRecOn with
  | nil => simp
  | append_singleton l' p ih =>
      obtain ⟨a, b, m⟩ := p
      rw [← List.append_assoc] at hs ⊢
      rw [slipped_append, not_or] at hs
      cases b
      · rw [current_append_false]; exact ih hs.1
      · rw [current_append_true]
        refine (ih hs.1).trans ?_
        by_contra hc
        exact hs.2 ⟨rfl, hbad _ _ hc⟩

/-- **Any agent, any time: what is in use has the property**, except with probability `∑ k, q k`. -/
public theorem current_lacks_le (m₀ : M) (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I)
    {q : ℕ → ℝ≥0∞} {P : X → Prop} {x₀ : X} (h0 : P x₀)
    (hq : ∀ h a, ¬ P a → (next i h a).toOuterMeasure {r | r.1 = true} ≤ q (rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure {p | ¬ P (current x₀ p.1)} ≤ ∑' k, q k := by
  refine le_trans (MeasureTheory.OuterMeasure.mono _ fun p hp => ?_)
    (slipped_le (bad := fun _ a => ¬ P a) m₀ next i hq σ n)
  by_contra hs
  exact hp (current_of_not_slipped h0 (fun _ _ h => h) p.1 hs)

/-- **Any agent, any time: progress was never lost**, except with probability `∑ k, q k`, if a proposal that is
not at least as good as what is in use passes with probability at most `q k` after `k` rejections. -/
public theorem dropped_le {V : Type*} [Preorder V] (value : X → V) {x₀ : X} (m₀ : M)
    (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I) {q : ℕ → ℝ≥0∞}
    (hq : ∀ h a, ¬ value (current x₀ h) ≤ value a →
      (next i h a).toOuterMeasure {r | r.1 = true} ≤ q (rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure
      {p | ∃ l l', p.1.2 = l ++ l' ∧
        ¬ value (current x₀ (p.1.1, l)) ≤ value (current x₀ (p.1.1, l ++ l'))} ≤ ∑' k, q k := by
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
    (slipped_le (bad := fun h a => ¬ value (current x₀ h) ≤ value a) m₀ next i hq σ n)
  rintro ⟨⟨o, l₀⟩, k⟩ ⟨l, l', hl, hlt⟩
  by_contra hs
  have hl' : l₀ = l ++ l' := hl
  subst hl'
  exact hlt (le_current_of_not_slipped value (fun _ _ h => h) o l l' hs)

/-- **Losses do not add up.** Let a proposal count as bad if it is worse by more than `ε` than something that was ever in use. If
nothing bad was accepted, what is in use is at most `ε` worse than the best that was ever in use. -/
public theorem le_current_add_of_not_slipped {bad : History (Bool × M) X → X → Prop} (value : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x₀ : X}
    (hbad : ∀ o l a, (∃ l', l' <+: l ∧ value a + ε < value (current x₀ (o, l'))) → bad (o, l) a) (o : Bool × M)
    (l l' : List (X × Bool × M)) (hs : ¬ Slipped bad (o, l ++ l')) :
    value (current x₀ (o, l)) ≤ value (current x₀ (o, l ++ l')) + ε := by
  induction l' using List.reverseRecOn with
  | nil => simpa using hε
  | append_singleton l' p ih =>
      obtain ⟨a, b, m⟩ := p
      rw [← List.append_assoc] at hs ⊢
      rw [slipped_append, not_or] at hs
      cases b
      · rw [current_append_false]; exact ih hs.1
      · rw [current_append_true]
        by_contra hc
        exact hs.2 ⟨rfl, hbad _ _ _ ⟨l, List.prefix_append _ _, not_le.1 hc⟩⟩

/-- **Any agent, any time: at most `ε` was lost in total**, except with probability `∑ k, q k`, if a proposal that is worse by more
than `ε` than something that was ever in use passes with probability at most `q k` after `k` rejections. A check on samples can meet
this; it cannot meet the condition of `dropped_le`, since it hardly tells a slightly worse proposal from an equal one. -/
public theorem dropped_le_of_tolerance (value : X → ℝ) {ε : ℝ} (hε : 0 ≤ ε) {x₀ : X} (m₀ : M)
    (next : I → History (Bool × M) X → X → PMF (Bool × M)) (i : I) {q : ℕ → ℝ≥0∞}
    (hq : ∀ h a, (∃ l', l' <+: h.2 ∧ value a + ε < value (current x₀ (h.1, l'))) →
      (next i h a).toOuterMeasure {r | r.1 = true} ≤ q (rejections h))
    (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.gate m₀ next).run i σ n).toOuterMeasure
      {p | ∃ l l', p.1.2 = l ++ l' ∧
        value (current x₀ (p.1.1, l ++ l')) + ε < value (current x₀ (p.1.1, l))} ≤ ∑' k, q k := by
  refine le_trans (MeasureTheory.OuterMeasure.mono _ ?_)
    (slipped_le (bad := fun h a => ∃ l', l' <+: h.2 ∧ value a + ε < value (current x₀ (h.1, l'))) m₀ next i hq σ n)
  rintro ⟨⟨o, l₀⟩, k⟩ ⟨l, l', hl, hlt⟩
  by_contra hs
  have hl' : l₀ = l ++ l' := hl
  subst hl'
  exact not_le.2 hlt (le_current_add_of_not_slipped
    (bad := fun h a => ∃ l', l' <+: h.2 ∧ value a + ε < value (current x₀ (h.1, l'))) value hε (fun _ _ _ h => h) o l l' hs)

/-! ## A world with checks -/

/-- `true` with probability `p`. -/
@[expose] public noncomputable def coin (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b => if b then (p : ℝ≥0∞) else 1 - p) (by
    simp [add_tsub_cancel_of_le (ENNReal.coe_le_one_iff.2 hp)])

/-- **A gate with independent checks.** One check rejects the proposal `a` with probability `harm i a`. After
`k` rejections, `c + k` checks are made, and all of them have to pass. `tell` is what is said about it: it may
depend on all that happened and on the verdict. -/
@[expose] public noncomputable def Setting.checked (m₀ : M) (c : ℕ) (harm : I → X → NNReal)
    (tell : I → History (Bool × M) X → X → Bool → PMF M) :
    Setting I (History (Bool × M) X) (Bool × M) X :=
  Setting.gate m₀ fun i h a =>
    (coin ((1 - harm i a) ^ (c + rejections h)) (pow_le_one₀ zero_le tsub_le_self)).bind fun b =>
      (tell i h a b).map fun m => (b, m)

/-- The probability that a proposal passes. -/
public theorem checked_pass (c : ℕ) (harm : I → X → NNReal)
    (tell : I → History (Bool × M) X → X → Bool → PMF M) (i : I) (h : History (Bool × M) X) (a : X) :
    ((coin ((1 - harm i a) ^ (c + rejections h)) (pow_le_one₀ zero_le tsub_le_self)).bind fun b =>
      (tell i h a b).map fun m => (b, m)).toOuterMeasure {r | r.1 = true} =
      ((1 - harm i a) ^ (c + rejections h) : NNReal) := by
  classical
  rw [slip_toOuterMeasure, tsum_bind, tsum_bool]
  simp only [tsum_map]
  simp [PMF.tsum_coe, coin]

/-- **A loop that can run forever.** Start from something that at most a share `a` of checks would reject.
Whatever the agent proposes, for whatever reason, the probability that what is in use at any given time would be
rejected by more than a share `a` of checks is at most `(1 - a) ^ c / a`. -/
public theorem checked_current_le (m₀ : M) (c : ℕ) (harm : I → X → NNReal)
    (tell : I → History (Bool × M) X → X → Bool → PMF M) (i : I) {a : NNReal} (ha : a ≤ 1) {x₀ : X}
    (h0 : harm i x₀ ≤ a) (σ : Policy (Bool × M) X) (n : ℕ) :
    ((Setting.checked m₀ c harm tell).run i σ n).toOuterMeasure {p | a < harm i (current x₀ p.1)} ≤
      (1 - a : ℝ≥0∞) ^ c / a := by
  have hq : ∀ (h : History (Bool × M) X) x, a < harm i x → ((coin
      ((1 - harm i x) ^ (c + rejections h)) (pow_le_one₀ zero_le tsub_le_self)).bind fun b =>
      (tell i h x b).map fun m => (b, m)).toOuterMeasure {r | r.1 = true} ≤
      (1 - a : ℝ≥0∞) ^ (c + rejections h) := fun h x hx => by
    rw [checked_pass, ← ENNReal.coe_one, ← ENNReal.coe_sub, ← ENNReal.coe_pow, ENNReal.coe_le_coe]
    gcongr
  refine le_trans (MeasureTheory.OuterMeasure.mono _ fun p hp => ?_)
    (slipped_le_of_checks (bad := fun _ x => a < harm i x) m₀ _ i (by exact_mod_cast ha) c hq σ n)
  by_contra hs
  exact not_le.2 hp (current_of_not_slipped (P := fun x => harm i x ≤ a) h0
    (fun _ _ h => not_le.1 h) p.1 hs)

end AISafetyAtlas.Worlds
