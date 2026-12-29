module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every good regulator of a system must be a model of that system

R. C. Conant and W. R. Ashby (1970). A system is in the state `s` with a known chance, a regulator sees it and acts, and the action and the
state together give the outcome. A regulator is good if the outcome varies as little as possible: its Shannon entropy is the least.

* `conant_ashby_lemma` -- **the lemma in print.** All actions that a best regulator uses in one state lead to the same outcome there.
* `conant_ashby` -- **the theorem in print.** A best regulator that is also the simplest, with the least entropy of its actions, acts by a
  function of the state.
* `conant_ashby_common_input` -- equation (8) in print: with a common input `i`, a best regulator can act by `h (σ i)`.
* `exists_mapping` -- without the word "simplest": some function of the state is a best regulator. By `law_act_eq`, picking any one of the
  actions that a best regulator uses gives one.

So print's lemma needs only that the regulator is best, and "simplest" is needed only to say that the regulator *is* a function.

The word "model" says little there: the regulator sees the state, and any function of it counts, also a constant one. J. Wentworth
(*Fixing the good regulator theorem*, 2021) asks for more. The regulator sees a signal `x`, keeps only `m x`, and only then learns which
task it has. If the tasks are rich enough, it must keep what `x` says about the state. That post treats expected utility, and supposes that
the tasks are rich enough. Here is the same for entropy, and two actions and two outcomes are rich enough:

* `memory_as_good_iff` -- **the memory must hold a model.** A regulator that keeps `m x` can do as well as one that keeps all of `x`, in
  every task with two actions and two outcomes, if and only if the chances of the states, given `x`, can be read off from `m x`.
* `exists_law_eq_of_model` -- and then it can produce the same outcomes as any regulator, in every task with any number of actions and
  outcomes.
* `exists_mapping_of_model` -- the best regulator can then be a function of the memory. With the chances of the states as the memory,
  this is what A. Harwood showed for a regulator that sees only a signal (*A generalization of the good regulator theorem*, 2025).

## Scope

* All sets are finite. The chances of the states and the effects of the actions are known.
* Everything holds for each cost that is strictly concave in the chances of the outcomes. Entropy is one (`strictConcaveOn_entropy`).
  Expected cost is not: it is linear, and then a best regulator can use actions with different outcomes.
* Print supposes that the outcome chances of the best regulators are unique. This is not needed.
* The tasks of `memory_as_good_iff` include actions whose outcome is a coin toss. A regulator that is good at one task need not have a
  model.
-/

namespace AISafetyAtlas.Control.GoodRegulator

open Finset

variable {X S R Z M : Type*} [Fintype X] [Fintype S] [Fintype R] [Fintype Z]

/-- The chance of the outcome `z`. The regulator sees `x` while the state is `s` with the chance `w x s`, it takes the action `r` with the
chance `π x r`, and then the outcome is `z` with the chance `W r s z`. -/
@[expose] public def law (w : X → S → ℝ) (W : R → S → Z → ℝ) (π : X → R → ℝ) (z : Z) : ℝ :=
  ∑ x, ∑ r, π x r * ∑ s, w x s * W r s z

/-- For each signal, the chances of the actions. -/
@[expose] public def Policies (X R : Type*) [Fintype R] : Set (X → R → ℝ) := {π | ∀ x, π x ∈ stdSimplex ℝ R}

/-- No regulator has a lower cost. -/
@[expose] public def IsBest (F : (Z → ℝ) → ℝ) (w : X → S → ℝ) (W : R → S → Z → ℝ) (π : X → R → ℝ) : Prop :=
  IsMinOn (fun π => F (law w W π)) (Policies X R) π

/-- The regulator that takes the action `h x`. -/
@[expose] public def act [DecidableEq R] (h : X → R) (x : X) : R → ℝ := Pi.single (h x) 1

/-- Shannon entropy, in nats. -/
@[expose] public noncomputable def entropy (p : Z → ℝ) : ℝ := ∑ z, Real.negMulLog (p z)

/-- The chances of states and signals. -/
@[expose] public def Joint (w : X → S → ℝ) : Prop := (∀ x s, 0 ≤ w x s) ∧ ∑ x, ∑ s, w x s = 1

/-- For each action and state, the chances of the outcomes. -/
@[expose] public def Effects (W : R → S → Z → ℝ) : Prop := ∀ r s, W r s ∈ stdSimplex ℝ Z

variable {F : (Z → ℝ) → ℝ} {w : X → S → ℝ} {W : R → S → Z → ℝ} {π : X → R → ℝ}

omit [Fintype X] in
public theorem act_mem [DecidableEq R] (h : X → R) : act h ∈ Policies X R := fun x => single_mem_stdSimplex ℝ (h x)

omit [Fintype Z] in
public theorem law_act [DecidableEq R] (h : X → R) (z : Z) : law w W (act h) z = ∑ x, ∑ s, w x s * W (h x) s z := by
  simp [law, act, Pi.single_apply, ite_mul]

public theorem law_mem (hw : Joint w) (hW : Effects W) (hπ : π ∈ Policies X R) : law w W π ∈ stdSimplex ℝ Z := by
  refine ⟨fun z => sum_nonneg fun x _ => sum_nonneg fun r _ => mul_nonneg ((hπ x).1 r) (sum_nonneg fun s _ =>
    mul_nonneg (hw.1 x s) ((hW r s).1 z)), ?_⟩
  have e (x : X) (r : R) : ∑ z, ∑ s, w x s * W r s z = ∑ s, w x s := by
    rw [sum_comm]; exact sum_congr rfl fun s _ => by rw [← mul_sum, (hW r s).2, mul_one]
  calc ∑ z, law w W π z = ∑ x, ∑ r, π x r * ∑ z, ∑ s, w x s * W r s z := by
        simp only [law]; rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]; exact sum_congr rfl fun r _ => by rw [mul_sum]
    _ = 1 := by simp only [e, ← sum_mul, (hπ _).2, one_mul, hw.2]

/-- Entropy is strictly concave in the chances. -/
public theorem strictConcaveOn_entropy : StrictConcaveOn ℝ (stdSimplex ℝ Z) entropy := by
  refine ⟨convex_stdSimplex ℝ Z, fun p hp q hq hne a b ha hb hab => ?_⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hne
  simp only [entropy, smul_eq_mul, mul_sum, ← sum_add_distrib, Pi.add_apply, Pi.smul_apply]
  exact sum_lt_sum (fun y _ => Real.concaveOn_negMulLog.2 (hp.1 y) (hq.1 y) ha.le hb.le hab)
    ⟨z, mem_univ z, Real.strictConcaveOn_negMulLog.2 (hp.1 z) (hq.1 z) hz ha hb hab⟩

public theorem continuous_entropy : Continuous (entropy : (Z → ℝ) → ℝ) := by
  unfold entropy; fun_prop

/-! ## A best regulator does not mix outcomes -/

/-- If the chances of a best regulator can be pushed both ways along `e`, then `e = 0`. -/
private theorem no_push (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F) {L L₁ L₂ e : Z → ℝ} (h₁ : L₁ ∈ stdSimplex ℝ Z)
    (h₂ : L₂ ∈ stdSimplex ℝ Z) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (e₁ : ∀ z, L₁ z = L z + a * e z) (e₂ : ∀ z, L₂ z = L z - b * e z)
    (l₁ : F L ≤ F L₁) (l₂ : F L ≤ F L₂) : e = 0 := by
  by_contra hne
  have hL : L₁ ≠ L₂ := by
    intro h
    refine hne (funext fun z => ?_)
    have : (a + b) * e z = 0 := by linear_combination congrFun h z - e₁ z + e₂ z
    simpa [(add_pos ha hb).ne'] using this
  have hab := add_pos ha hb
  have c := hF.2 h₁ h₂ hL (div_pos hb hab) (div_pos ha hab) (by field_simp; ring)
  have m : (b / (a + b)) • L₁ + (a / (a + b)) • L₂ = L := by
    funext z; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₁, e₂]; field_simp; ring
  rw [m] at c
  simp only [smul_eq_mul] at c
  have s : b / (a + b) + a / (a + b) = 1 := by field_simp; ring
  have t := add_le_add (mul_le_mul_of_nonneg_left l₁ (div_pos hb hab).le) (mul_le_mul_of_nonneg_left l₂ (div_pos ha hab).le)
  rw [← add_mul, s, one_mul] at t
  exact absurd c t.not_gt

omit [Fintype Z] in
private theorem law_update [DecidableEq X] (q : R → ℝ) (x : X) (z : Z) :
    law w W (Function.update π x q) z = law w W π z + ∑ r, (q r - π x r) * ∑ s, w x s * W r s z := by
  simp only [law]
  rw [← add_sum_erase _ _ (mem_univ x), ← add_sum_erase univ (fun x => ∑ r, π x r * ∑ s, w x s * W r s z) (mem_univ x)]
  have o : ∑ y ∈ univ.erase x, ∑ r, Function.update π x q y r * ∑ s, w y s * W r s z =
      ∑ y ∈ univ.erase x, ∑ r, π y r * ∑ s, w y s * W r s z :=
    sum_congr rfl fun y hy => by rw [Function.update_of_ne (ne_of_mem_erase hy)]
  rw [o]
  simp only [Function.update_self, sub_mul, sum_sub_distrib]
  ring

omit [Fintype X] in
private theorem update_mem [DecidableEq X] (hπ : π ∈ Policies X R) {q : R → ℝ} (hq : q ∈ stdSimplex ℝ R) (x : X) :
    Function.update π x q ∈ Policies X R := fun y => by
  by_cases h : y = x
  · subst h; simpa using hq
  · simpa [h] using hπ y

/-- Give the share of `r'` to `r`. -/
private def shift [DecidableEq R] (q : R → ℝ) (r r' : R) : R → ℝ := q + Pi.single r (q r') - Pi.single r' (q r')

private theorem shift_mem [DecidableEq R] {q : R → ℝ} (hq : q ∈ stdSimplex ℝ R) (r r' : R) : shift q r r' ∈ stdSimplex ℝ R := by
  refine ⟨fun t => ?_, by simp [shift, sum_sub_distrib, sum_add_distrib, hq.2]⟩
  have a := hq.1 t; have b := hq.1 r'
  simp only [shift, Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  split_ifs <;> subst_vars <;> linarith

omit [Fintype Z] in
private theorem law_shift [DecidableEq X] [DecidableEq R] (x : X) (r r' : R) (z : Z) :
    law w W (Function.update π x (shift (π x) r r')) z =
      law w W π z + π x r' * (∑ s, w x s * W r s z - ∑ s, w x s * W r' s z) := by
  rw [law_update]
  have e (t : R) : shift (π x) r r' t - π x t = (if t = r then π x r' else 0) - if t = r' then π x r' else 0 := by
    simp only [shift, Pi.sub_apply, Pi.add_apply, Pi.single_apply]; ring
  simp only [e, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
  ring

/-- **A best regulator does not mix.** All actions that it uses at one signal lead to the same chances of the outcomes there. -/
public theorem effect_eq_of_isBest (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F) (hw : Joint w) (hW : Effects W)
    (hπ : π ∈ Policies X R) (best : IsBest F w W π) {x : X} {r r' : R} (hr : 0 < π x r) (hr' : 0 < π x r') (z : Z) :
    ∑ s, w x s * W r s z = ∑ s, w x s * W r' s z := by
  classical
  have a := update_mem hπ (shift_mem (hπ x) r r') x
  have b := update_mem hπ (shift_mem (hπ x) r' r) x
  have := no_push hF (e := fun z => ∑ s, w x s * W r s z - ∑ s, w x s * W r' s z) (law_mem hw hW a) (law_mem hw hW b) hr' hr
    (law_shift x r r') (fun z => by rw [law_shift]; ring) (best a) (best b)
  exact sub_eq_zero.1 (congrFun this z)

/-- **Picking one used action for each signal** gives a function that produces the same outcomes. -/
public theorem law_act_eq [DecidableEq R] (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F) (hw : Joint w) (hW : Effects W)
    (hπ : π ∈ Policies X R) (best : IsBest F w W π) {h : X → R} (hh : ∀ x, 0 < π x (h x)) : law w W (act h) = law w W π := by
  funext z
  rw [law_act, law]
  refine sum_congr rfl fun x _ => ?_
  rw [← one_mul (∑ s, w x s * W (h x) s z), ← (hπ x).2, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rcases ((hπ x).1 r).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  · rw [effect_eq_of_isBest hF hw hW hπ best (hh x) e z]

/-- There is a best regulator. -/
public theorem exists_isBest [Nonempty R] (hc : ContinuousOn F (stdSimplex ℝ Z)) (hw : Joint w) (hW : Effects W) :
    ∃ π ∈ Policies X R, IsBest F w W π := by
  classical
  have k : IsCompact (Policies X R) := by
    have : Policies X R = Set.univ.pi fun _ : X => stdSimplex ℝ R := by ext; simp [Policies]
    rw [this]; exact isCompact_univ_pi fun _ => isCompact_stdSimplex ℝ R
  refine k.exists_isMinOn ⟨_, act_mem fun _ : X => Classical.arbitrary R⟩ (hc.comp (Continuous.continuousOn ?_) fun π hπ => law_mem hw hW hπ)
  unfold law; fun_prop

/-- **A function is as good as any regulator.** There is a function of the signal that is a best regulator. -/
public theorem exists_mapping [DecidableEq R] [Nonempty R] (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F)
    (hc : ContinuousOn F (stdSimplex ℝ Z)) (hw : Joint w) (hW : Effects W) : ∃ h : X → R, IsBest F w W (act h) := by
  obtain ⟨π, hπ, best⟩ := exists_isBest hc hw hW
  have : ∀ x, ∃ r, 0 < π x r := fun x => by
    obtain ⟨r, -, hr⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : R => (0 : ℝ)) (g := π x) (by simp [(hπ x).2])
    exact ⟨r, hr⟩
  choose h hh using this
  refine ⟨h, fun π' hπ' => ?_⟩
  have := best hπ'
  simpa only [Set.mem_ofPred_eq, law_act_eq hF hw hW hπ best hh] using this

/-- The chances of the actions. -/
@[expose] public def actions (w : X → S → ℝ) (π : X → R → ℝ) (r : R) : ℝ := ∑ x, π x r * ∑ s, w x s

/-- **The simplest best regulator is a function.** Among the best regulators, let `π` have the least entropy of its actions, or the least
value of another strictly concave `G`. Then it takes one action for each signal that occurs. -/
public theorem eq_act_of_simplest [DecidableEq R] {G : (R → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F)
    (hG : StrictConcaveOn ℝ (stdSimplex ℝ R) G) (hw : Joint w) (hW : Effects W) (hπ : π ∈ Policies X R) (best : IsBest F w W π)
    (simplest : ∀ π' ∈ Policies X R, IsBest F w W π' → G (actions w π) ≤ G (actions w π')) :
    ∃ h : X → R, ∀ x, 0 < ∑ s, w x s → π x = act h x := by
  classical
  have ex (x : X) : ∃ r, 0 < π x r := by
    obtain ⟨r, -, hr⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ : R => (0 : ℝ)) (g := π x) (by simp [(hπ x).2])
    exact ⟨r, hr⟩
  choose h hh using ex
  -- the actions are the outcomes of the task in which each action leads to itself
  let D : R → S → R → ℝ := fun r _ => Pi.single r 1
  have hD : Effects D := fun r _ => single_mem_stdSimplex ℝ r
  have eD (π : X → R → ℝ) : actions w π = law w D π := by
    funext r
    refine sum_congr rfl fun x _ => ?_
    simp only [D, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [sum_ite_eq]
  refine ⟨h, fun x hx => ?_⟩
  have one : ∀ r, 0 < π x r → r = h x := by
    intro r hr
    by_contra hne
    have same := effect_eq_of_isBest hF hw hW hπ best hr (hh x)
    have k (t t' : R) (e : ∀ z, ∑ s, w x s * W t s z = ∑ s, w x s * W t' s z) :
        IsBest F w W (Function.update π x (shift (π x) t t')) := by
      intro π' hπ'
      have l : law w W (Function.update π x (shift (π x) t t')) = law w W π := by
        funext z; rw [law_shift, e z, sub_self, mul_zero, add_zero]
      have := best hπ'
      simpa only [Set.mem_ofPred_eq, l] using this
    have a := update_mem hπ (shift_mem (hπ x) r (h x)) x
    have b := update_mem hπ (shift_mem (hπ x) (h x) r) x
    have l₁ := simplest _ a (k _ _ same)
    have l₂ := simplest _ b (k _ _ fun z => (same z).symm)
    rw [eD, eD] at l₁ l₂
    have := congrFun (no_push hG (e := fun z => ∑ s, w x s * D r s z - ∑ s, w x s * D (h x) s z) (law_mem hw hD a) (law_mem hw hD b)
      (hh x) hr (law_shift x r (h x)) (fun z => by rw [law_shift]; ring) l₁ l₂) r
    simp [D, hne] at this
    exact hx.ne' this
  funext r
  by_cases e : r = h x
  · subst e
    have := (hπ x).2
    rw [sum_eq_single (h x) (fun t _ ht => ((hπ x).1 t).eq_or_lt.elim Eq.symm fun p => absurd (one t p) ht) (by simp)] at this
    simp [act, this]
  · simp only [act, Pi.single_apply, if_neg e]
    exact ((hπ x).1 r).eq_or_lt.elim Eq.symm fun p => absurd (one r p) e

/-! ## The theorem in print -/

section Print

variable [DecidableEq S] [DecidableEq Z] {p : S → ℝ} {ψ : R → S → Z} {ρ : S → R → ℝ}

/-- Print's regulator sees the state itself. -/
@[expose] public def seen (p : S → ℝ) (x s : S) : ℝ := if x = s then p s else 0

/-- Print's outcome is a function `ψ` of the action and the state. -/
@[expose] public def table (ψ : R → S → Z) (r : R) (s : S) : Z → ℝ := Pi.single (ψ r s) 1

public theorem joint_seen (hp : p ∈ stdSimplex ℝ S) : Joint (seen p) :=
  ⟨fun x s => by unfold seen; split_ifs; exacts [hp.1 s, le_rfl], by simp [seen, hp.2]⟩

omit [Fintype S] [Fintype R] [DecidableEq S] in
public theorem effects_table : Effects (table ψ) := fun _ _ => single_mem_stdSimplex ℝ _

/-- **Lemma of Conant and Ashby (1970).** Let the regulator `ρ` have the least entropy of the outcome. If it uses `r` and `r'` in the state
`s`, which occurs, then both lead to the same outcome. -/
public theorem conant_ashby_lemma (hp : p ∈ stdSimplex ℝ S) (hρ : ρ ∈ Policies S R) (best : IsBest entropy (seen p) (table ψ) ρ)
    {s : S} (hs : 0 < p s) {r r' : R} (hr : 0 < ρ s r) (hr' : 0 < ρ s r') : ψ r s = ψ r' s := by
  have := effect_eq_of_isBest strictConcaveOn_entropy (joint_seen hp) effects_table hρ best hr hr' (ψ r s)
  by_contra h
  simp [seen, table, ite_mul, h] at this
  exact hs.ne' this

/-- **Theorem of Conant and Ashby (1970).** The simplest best regulator is a function `h` of the state: it has the least entropy of the
outcome, and among all such regulators the least entropy of its actions. In print "simplest" is not defined; `exists_mapping` does without
it. -/
public theorem conant_ashby [DecidableEq R] (hp : p ∈ stdSimplex ℝ S) (hρ : ρ ∈ Policies S R)
    (best : IsBest entropy (seen p) (table ψ) ρ)
    (simplest : ∀ ρ' ∈ Policies S R, IsBest entropy (seen p) (table ψ) ρ' → entropy (actions (seen p) ρ) ≤ entropy (actions (seen p) ρ')) :
    ∃ h : S → R, ∀ s, 0 < p s → ρ s = act h s := by
  obtain ⟨h, hh⟩ := eq_act_of_simplest strictConcaveOn_entropy strictConcaveOn_entropy (joint_seen hp) effects_table hρ best simplest
  exact ⟨h, fun s hs => hh s (by simpa [seen] using hs)⟩

end Print

/-! ## The memory must hold a model -/

/-- The memory `m x` tells the chances of the states, given `x`: they are `model (m x)`. -/
@[expose] public def HoldsModel (w : X → S → ℝ) (m : X → M) : Prop := ∃ model : M → S → ℝ, ∀ x s, w x s = (∑ t, w x t) * model (m x) s

omit [Fintype Z] in
/-- **A memory that holds a model is enough.** For every task and every regulator that uses the whole signal, some regulator that uses only
the memory has the same chances of the outcomes. -/
public theorem exists_law_eq_of_model [Nonempty R] {m : X → M} (hw : ∀ x s, 0 ≤ w x s) (hm : HoldsModel w m) (W : R → S → Z → ℝ)
    (hπ : π ∈ Policies X R) : ∃ σ ∈ Policies M R, law w W (σ ∘ m) = law w W π := by
  classical
  obtain ⟨model, hm⟩ := hm
  let P : X → ℝ := fun x => ∑ t, w x t
  have hP : ∀ x, 0 ≤ P x := fun x => sum_nonneg fun t _ => hw x t
  let C : M → ℝ := fun μ => ∑ x with m x = μ, P x
  have hC : ∀ μ, 0 ≤ C μ := fun μ => sum_nonneg fun x _ => hP x
  let σ : M → R → ℝ := fun μ => if C μ = 0 then act (fun _ => Classical.arbitrary R) μ else fun r => (∑ x with m x = μ, P x * π x r) / C μ
  have cell (x : X) (r : R) : ∑ y with m y = m x, P y * σ (m y) r = ∑ y with m y = m x, P y * π y r := by
    have e : ∑ y with m y = m x, P y * σ (m y) r = C (m x) * σ (m x) r := by
      rw [sum_mul]; exact sum_congr rfl fun y hy => by rw [(mem_filter.1 hy).2]
    rw [e]
    by_cases h : C (m x) = 0
    · rw [h, zero_mul]
      have z := (sum_eq_zero_iff_of_nonneg fun y _ => hP y).1 h
      exact (sum_eq_zero fun y hy => by rw [z y hy, zero_mul]).symm
    · simp only [σ, if_neg h]; field_simp
  refine ⟨σ, fun μ => ?_, funext fun z => ?_⟩
  · by_cases h : C μ = 0
    · simp only [σ, if_pos h]; exact single_mem_stdSimplex ℝ _
    · simp only [σ, if_neg h]
      refine ⟨fun r => div_nonneg (sum_nonneg fun x _ => mul_nonneg (hP x) ((hπ x).1 r)) (hC μ), ?_⟩
      rw [← sum_div, sum_comm, div_eq_one_iff_eq h]
      exact sum_congr rfl fun x _ => by rw [← mul_sum, (hπ x).2, mul_one]
  · have e (τ : X → R → ℝ) : law w W τ z = ∑ r, ∑ μ ∈ univ.image m, (∑ x with m x = μ, P x * τ x r) * ∑ s, model μ s * W r s z := by
      rw [law, sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [← sum_fiberwise_of_maps_to (g := m) (t := univ.image m) (fun x _ => mem_image_of_mem m (mem_univ x))]
      refine sum_congr rfl fun μ _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun x hx => ?_
      rw [← (mem_filter.1 hx).2, mul_sum, mul_sum]
      exact sum_congr rfl fun s _ => by rw [hm x s]; ring
    rw [e, e]
    refine sum_congr rfl fun r _ => sum_congr rfl fun μ hμ => ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hμ
    simp only [Function.comp_apply]
    rw [cell x r]

/-- **The best regulator can be a function of the memory** if the memory holds a model. -/
public theorem exists_mapping_of_model [Fintype M] [DecidableEq R] [Nonempty R] {m : X → M} (hF : StrictConcaveOn ℝ (stdSimplex ℝ Z) F)
    (hc : ContinuousOn F (stdSimplex ℝ Z)) (hw : Joint w) (hW : Effects W) (hm : HoldsModel w m) :
    ∃ h : M → R, IsBest F w W (act (h ∘ m)) := by
  classical
  let v : M → S → ℝ := fun μ s => ∑ x with m x = μ, w x s
  have e (σ : M → R → ℝ) : law v W σ = law w W (σ ∘ m) := by
    funext z
    simp only [law, v]
    rw [← sum_fiberwise (s := univ) (g := m)]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [sum_mul]
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun x hx => by rw [Function.comp_apply, (mem_filter.1 hx).2]
  have hv : Joint v := by
    refine ⟨fun μ s => sum_nonneg fun x _ => hw.1 x s, ?_⟩
    simp only [v]
    rw [← hw.2, ← sum_fiberwise (s := univ) (g := m)]
    exact sum_congr rfl fun μ _ => sum_comm
  obtain ⟨h, best⟩ := exists_mapping hF hc hv hW
  refine ⟨h, fun π hπ => ?_⟩
  obtain ⟨σ, hσ, l⟩ := exists_law_eq_of_model hw.1 hm W hπ
  have := best hσ
  simp only [Set.mem_ofPred_eq, e, l] at this ⊢
  exact this

/-- **Equation (8) of Conant and Ashby (1970).** The system and the regulator have a common input `i`, and the state is `σ i`. Then there is a
best regulator that takes the action `h (σ i)`. -/
public theorem conant_ashby_common_input [DecidableEq S] [DecidableEq R] [DecidableEq Z] [Nonempty R] {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X)
    (σ : X → S) (ψ : R → S → Z) :
    ∃ h : S → R, IsBest entropy (fun i s => if σ i = s then p i else 0) (table ψ) (act (h ∘ σ)) :=
  exists_mapping_of_model strictConcaveOn_entropy continuous_entropy.continuousOn
    ⟨fun i s => by dsimp only; split_ifs; exacts [hp.1 i, le_rfl], by simp [hp.2]⟩ effects_table
    ⟨fun t s => if t = s then 1 else 0, fun i s => by simp⟩

/-- The task of betting on the state `t`. The action `0` gives the outcome `1` if the state is `t`, and the outcome `0` otherwise. The action
`1` tosses a coin that gives `1` with the chance `b`. -/
@[expose] public def bet [DecidableEq S] (t : S) (b : ℝ) (r : Fin 2) (s : S) : Fin 2 → ℝ :=
  if r = 0 then Pi.single (if s = t then 1 else 0) 1 else ![1 - b, b]

omit [Fintype S] in
public theorem effects_bet [DecidableEq S] (t : S) {b : ℝ} (h0 : 0 ≤ b) (h1 : b ≤ 1) : Effects (bet t b) := by
  intro r s
  unfold bet
  split_ifs
  · exact single_mem_stdSimplex ℝ _
  · exact single_mem_stdSimplex ℝ _
  · refine ⟨fun i => ?_, by simp [Fin.sum_univ_two]⟩
    fin_cases i
    · simpa using h1
    · simpa using h0

/-- **The memory must hold a model.** The cost is entropy, or another cost that is continuous and strictly concave. A regulator that keeps only
`m x` can do as well as any that keeps the whole signal, in every task with two actions and two outcomes, if and only if the memory holds a
model: the chances of the states, given `x`, are a function of `m x`. -/
public theorem memory_as_good_iff {F : (Fin 2 → ℝ) → ℝ} (hF : StrictConcaveOn ℝ (stdSimplex ℝ (Fin 2)) F)
    (hc : ContinuousOn F (stdSimplex ℝ (Fin 2))) (hw : Joint w) (m : X → M) :
    (∀ W : Fin 2 → S → Fin 2 → ℝ, Effects W → ∀ π ∈ Policies X (Fin 2), ∃ σ ∈ Policies M (Fin 2), F (law w W (σ ∘ m)) ≤ F (law w W π)) ↔
      HoldsModel w m := by
  classical
  constructor
  swap
  · intro hm W _ π hπ
    obtain ⟨σ, hσ, e⟩ := exists_law_eq_of_model hw.1 hm W hπ
    exact ⟨σ, hσ, by rw [e]⟩
  intro good
  let P : X → ℝ := fun x => ∑ t, w x t
  have hP : ∀ x, 0 ≤ P x := fun x => sum_nonneg fun t _ => hw.1 x t
  have key : ∀ x y, m x = m y → 0 < P x → 0 < P y → ∀ t, w x t / P x ≤ w y t / P y := by
    intro x y hxy hx hy t
    by_contra! lt
    obtain ⟨b, h1, h2⟩ := exists_between lt
    have b0 : 0 ≤ b := (div_nonneg (hw.1 y t) hy.le).trans h1.le
    have b1 : b ≤ 1 := h2.le.trans ((div_le_one hx).2 (single_le_sum (f := w x) (fun s _ => hw.1 x s) (mem_univ t)))
    have dx : 0 < w x t - b * P x := by rw [lt_div_iff₀ hx] at h2; linarith
    have dy : 0 < b * P y - w y t := by rw [div_lt_iff₀ hy] at h1; linarith
    have hW := effects_bet t b0 b1
    obtain ⟨π, hπ, best⟩ := exists_isBest (w := w) hc hw hW
    obtain ⟨σ, hσ, le⟩ := good _ hW π hπ
    have hτ : σ ∘ m ∈ Policies X (Fin 2) := fun x => hσ (m x)
    -- what the two actions do at a signal
    let e : Fin 2 → ℝ := ![-1, 1]
    have a1 (u : X) (z : Fin 2) : ∑ s, w u s * bet t b 0 s z - ∑ s, w u s * bet t b 1 s z = (w u t - b * P u) * e z := by
      have t1 : ∑ s, w u s * bet t b 0 s 1 = w u t := by simp [bet, Pi.single_apply, apply_ite]
      have t0 : ∑ s, w u s * bet t b 0 s 0 = P u - w u t := by
        have : ∀ s, w u s * bet t b 0 s 0 = w u s - if s = t then w u s else 0 := fun s => by
          by_cases h : s = t <;> simp [bet, h]
        rw [sum_congr rfl fun s _ => this s, sum_sub_distrib]; simp [P]
      fin_cases z
      · simp only [Fin.zero_eta, t0]; simp [bet, e, ← sum_mul, P]; ring
      · simp only [Fin.mk_one, t1]; simp [bet, e, ← sum_mul, P]; ring
    have up (u : X) (q : Fin 2 → ℝ) (hq : q ∈ stdSimplex ℝ (Fin 2)) (z : Fin 2) :
        law w (bet t b) (Function.update (σ ∘ m) u q) z =
          law w (bet t b) (σ ∘ m) z + (q 0 - σ (m u) 0) * (w u t - b * P u) * e z := by
      rw [law_update, mul_assoc, ← a1, Fin.sum_univ_two]
      have s1 := hq.2; have s2 := (hσ (m u)).2
      rw [Fin.sum_univ_two] at s1 s2
      simp only [Function.comp_apply]
      rw [show q 1 - σ (m u) 1 = -(q 0 - σ (m u) 0) by linarith]; ring
    have low (u : X) (q : Fin 2 → ℝ) (hq : q ∈ stdSimplex ℝ (Fin 2)) :
        F (law w (bet t b) (σ ∘ m)) ≤ F (law w (bet t b) (Function.update (σ ∘ m) u q)) := le.trans (best (update_mem hτ hq u))
    have ne : e ≠ 0 := fun h => by simpa [e] using congrFun h 1
    have mem (i : Fin 2) : (Pi.single i 1 : Fin 2 → ℝ) ∈ stdSimplex ℝ (Fin 2) := single_mem_stdSimplex ℝ i
    have lm (u : X) (i : Fin 2) := law_mem hw hW (update_mem hτ (mem i) u)
    have le1 : σ (m x) 0 ≤ 1 := by
      rw [← (hσ (m x)).2]; exact single_le_sum (f := σ (m x)) (fun i _ => (hσ (m x)).1 i) (mem_univ 0)
    rcases le1.eq_or_lt with q1 | q1
    · -- the bet is always taken: leave it at one of the two signals
      refine ne (no_push hF (lm y 1) (lm x 1) dy dx (fun z => ?_) (fun z => ?_) (low y _ (mem 1)) (low x _ (mem 1)))
      · rw [up y _ (mem 1), ← hxy, q1]; simp
      · rw [up x _ (mem 1), q1]; simp; ring
    · have g : 0 < 1 - σ (m x) 0 := by linarith
      refine ne (no_push hF (lm x 0) (lm y 0) (mul_pos g dx) (mul_pos g dy) (fun z => ?_) (fun z => ?_) (low x _ (mem 0)) (low y _ (mem 0)))
      · rw [up x _ (mem 0)]; simp
      · rw [up y _ (mem 0), ← hxy]; simp; ring
  refine ⟨fun μ => if h : ∃ x, m x = μ ∧ 0 < P x then fun s => w h.choose s / P h.choose else 0, fun x s => ?_⟩
  rcases (hP x).eq_or_lt with h | h
  · have : w x s = 0 := (sum_eq_zero_iff_of_nonneg fun t _ => hw.1 x t).1 h.symm s (mem_univ s)
    rw [this]; change 0 = P x * _; rw [← h, zero_mul]
  · have ex : ∃ y, m y = m x ∧ 0 < P y := ⟨x, rfl, h⟩
    have c := ex.choose_spec
    change _ = P x * (dite _ _ _ : S → ℝ) s
    rw [dif_pos ex, le_antisymm (key _ _ c.1 c.2 h s) (key _ _ c.1.symm h c.2 s)]
    exact (mul_div_cancel₀ _ h.ne').symm

end AISafetyAtlas.Control.GoodRegulator
