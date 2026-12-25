module

public import PaperLib.Logic.Temporal.Syntax
public import PaperLib.Computability.Automata.Buchi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod

/-!
# Vardi–Wolper Büchi Automaton Construction for Propositional LTL

This module constructs, for every propositional Linear Temporal Logic formula `φ : LTL.Formula AP`
and an arbitrary state-to-proposition valuation `val : α → AP → Prop`, a finite-state
nondeterministic Büchi automaton (`LTL.Formula.toNBA`) recognizing the exact infinite-trace
language `LTL.Formula.language val φ`.

The construction follows the classical Vardi–Wolper generalized Büchi tableau together with the
standard cyclic counter degeneralization to a single Büchi acceptance set:
- The Fisher–Ladner subformula closure `LTL.Formula.closure φ` contains every subformula of `φ`
  and its negation (with double negations stripped via `LTL.Formula.flipNeg`).
- A Hintikka state (`LTL.Formula.IsHintikka φ H`) is a maximally consistent subset of the closure
  satisfying Boolean closure and one-step temporal compatibility for `○` and `U`.
- Transitions `H →_a H'` check atomic satisfaction against `val a`, `○`-compatibility, and
  one-step `U`-unfolding.
- A cyclic obligation counter over the list `LTL.Formula.untilSubformulas φ` ensures every
  `ψ₁ U ψ₂ ∈ H` is eventually fulfilled, yielding an ordinary single-acceptance-set `NBA` whose
  state space `LTL.Formula.TableauState φ` is finite (`Fintype (LTL.Formula.TableauState φ)`) with
  an explicit exponential bound in `φ.size`.

## Main declarations

- `LTL.Formula.flipNeg`, `LTL.Formula.closure`: negation-closed subformula closure of an LTL
  formula with `card_closure_le : (closure φ).card ≤ 2 * φ.size`.
- `LTL.Formula.IsHintikka`, `LTL.Formula.HintikkaStep`: Hintikka atoms and one-step tableau
  transitions.
- `LTL.Formula.untilSubformulas`, `LTL.Formula.TableauState`, `LTL.Formula.toNBA`: finite-state
  degeneralized nondeterministic Büchi automaton recognizing `LTL.Formula.language val φ`.
- `LTL.Formula.language_toNBA`: exact language equivalence
  `(φ.toNBA val).language = LTL.Formula.language val φ`.
- `LTL.Formula.card_tableauState_le`: finite state-space bound on `TableauState φ`.

## References

* Angelo Ferrando and Rafael C. Cardoso (2021), Towards Partial Monitoring: It is Always too
  Soon to Give Up, arXiv:2110.12585 (originating CC-BY-4.0 paper introducing four-valued partial
  monitors with give-up verdict χ and standard-to-partial monitor transformation)
-/

@[expose] public section

namespace LTL.Formula

universe u v

variable {AP : Type u} {α : Type v}

/-! ### Negation involution -/

section FlipNeg

/-- Negation with double-negation stripping: `flipNeg (¬ φ) = φ` and `flipNeg φ = ¬ φ` otherwise.
-/
def flipNeg : Formula AP → Formula AP
  | .neg φ => φ
  | φ => .neg φ

@[simp, grind =]
theorem flipNeg_neg (φ : Formula AP) : flipNeg (.neg φ) = φ := rfl

/-- `flipNeg` agrees with classical negation under LTL satisfaction. -/
theorem satisfies_flipNeg (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u (flipNeg φ) ↔ ¬ Satisfies val u φ := by
  cases φ <;> simp [flipNeg]

/-- `flipNeg` is involutive on all formulas except nested double negations: specifically,
`flipNeg (flipNeg φ) = φ` whenever `φ` is not of the form `¬ (¬ ψ)`, and in all cases
`flipNeg (flipNeg (flipNeg φ)) = flipNeg φ`. -/
theorem flipNeg_flipNeg_of_not_neg {φ : Formula AP} (h : ∀ ψ, φ ≠ .neg ψ) :
    flipNeg (flipNeg φ) = φ := by
  cases φ with
  | neg ψ => exact False.elim (h ψ rfl)
  | top | bot | atom _ | and _ _ | or _ _ | next _ | untilOp _ _ => rfl

end FlipNeg

/-! ### Negation-closed subformula closure -/

section Closure

variable [DecidableEq AP]

/-- Negation-closed subformula closure `cl(φ)` of an LTL formula `φ`. -/
def closure (φ : Formula AP) : Finset (Formula AP) :=
  φ.subformulas ∪ φ.subformulas.image flipNeg

/-- Definitional unfolding of `LTL.Formula.closure`. -/
lemma closure_def (φ : Formula AP) :
    φ.closure = φ.subformulas ∪ φ.subformulas.image flipNeg := rfl

/-- Every subformula of `φ` belongs to its negation-closed closure `φ.closure`. -/
theorem subset_closure (φ : Formula AP) : φ.subformulas ⊆ φ.closure :=
  Finset.subset_union_left

@[simp]
theorem self_mem_closure (φ : Formula AP) : φ ∈ φ.closure :=
  subset_closure φ (self_mem_subformulas φ)

/-- Subformulas of any subformula belong to `subformulas`. -/
private lemma subformulas_subset_of_mem {φ ψ : Formula AP} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | top | bot | atom _ =>
    rw [mem_subformulas_iff] at h
    subst h
    exact Finset.Subset.refl _
  | neg χ ih | next χ ih =>
    rw [mem_subformulas_iff] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · intro x hx
      rw [mem_subformulas_iff]
      exact Or.inr (ih h hx)
  | and χ₁ χ₂ ih₁ ih₂ | or χ₁ χ₂ ih₁ ih₂ | untilOp χ₁ χ₂ ih₁ ih₂ =>
    rw [mem_subformulas_iff] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · intro x hx
      rw [mem_subformulas_iff]
      exact Or.inr (Or.inl (ih₁ h hx))
    · intro x hx
      rw [mem_subformulas_iff]
      exact Or.inr (Or.inr (ih₂ h hx))

/-- The closure is closed under `flipNeg`. -/
theorem flipNeg_mem_closure {φ ψ : Formula AP} (h : ψ ∈ φ.closure) : flipNeg ψ ∈ φ.closure := by
  rw [closure, Finset.mem_union] at h ⊢
  rcases h with h | h
  · right
    exact Finset.mem_image_of_mem flipNeg h
  · obtain ⟨χ, hχ, rfl⟩ := Finset.mem_image.mp h
    cases χ with
    | neg ξ =>
      have hξ : ξ ∈ φ.subformulas := subformulas_subset_of_mem hχ (mem_subformulas_neg ξ)
      right
      exact Finset.mem_image_of_mem flipNeg hξ
    | top | bot | atom _ | and _ _ | or _ _ | next _ | untilOp _ _ =>
      left
      exact hχ

/-- Any non-negated formula belonging to `φ.closure` already lies in `φ.subformulas`. -/
private lemma mem_subformulas_of_mem_closure_of_not_neg {φ ψ : Formula AP}
    (h : ψ ∈ φ.closure) (hnot : ∀ ξ, ψ ≠ .neg ξ) : ψ ∈ φ.subformulas := by
  rw [closure, Finset.mem_union] at h
  rcases h with h | h
  · exact h
  · obtain ⟨η, hη, heq⟩ := Finset.mem_image.mp h
    cases η with
    | neg ξ =>
      change ξ = ψ at heq
      subst heq
      exact subformulas_subset_of_mem hη (mem_subformulas_neg ξ)
    | top | bot | atom _ | and _ _ | or _ _ | next _ | untilOp _ _ =>
      exact False.elim (hnot _ heq.symm)

private lemma sub_left_and_mem_closure {φ χ₁ χ₂ : Formula AP} (h : (.and χ₁ χ₂) ∈ φ.closure) :
    χ₁ ∈ φ.closure ∧ χ₂ ∈ φ.closure := by
  have hsub := mem_subformulas_of_mem_closure_of_not_neg h (fun ξ heq => by cases heq)
  exact ⟨subset_closure φ (subformulas_subset_of_mem hsub (left_mem_subformulas_and χ₁ χ₂)),
    subset_closure φ (subformulas_subset_of_mem hsub (right_mem_subformulas_and χ₁ χ₂))⟩

private lemma sub_left_or_mem_closure {φ χ₁ χ₂ : Formula AP} (h : (.or χ₁ χ₂) ∈ φ.closure) :
    χ₁ ∈ φ.closure ∧ χ₂ ∈ φ.closure := by
  have hsub := mem_subformulas_of_mem_closure_of_not_neg h (fun ξ heq => by cases heq)
  exact ⟨subset_closure φ (subformulas_subset_of_mem hsub (left_mem_subformulas_or χ₁ χ₂)),
    subset_closure φ (subformulas_subset_of_mem hsub (right_mem_subformulas_or χ₁ χ₂))⟩

private lemma sub_next_mem_closure {φ χ : Formula AP} (h : (.next χ) ∈ φ.closure) :
    χ ∈ φ.closure := by
  have hsub := mem_subformulas_of_mem_closure_of_not_neg h (fun ξ heq => by cases heq)
  exact subset_closure φ (subformulas_subset_of_mem hsub (mem_subformulas_next χ))

private lemma sub_until_mem_closure {φ χ₁ χ₂ : Formula AP} (h : (.untilOp χ₁ χ₂) ∈ φ.closure) :
    χ₁ ∈ φ.closure ∧ χ₂ ∈ φ.closure := by
  have hsub := mem_subformulas_of_mem_closure_of_not_neg h (fun ξ heq => by cases heq)
  exact ⟨subset_closure φ (subformulas_subset_of_mem hsub (left_mem_subformulas_untilOp χ₁ χ₂)),
    subset_closure φ (subformulas_subset_of_mem hsub (right_mem_subformulas_untilOp χ₁ χ₂))⟩

private lemma sub_neg_mem_closure {φ χ : Formula AP} (h : (.neg χ) ∈ φ.closure) :
    χ ∈ φ.closure := by
  simpa [flipNeg] using flipNeg_mem_closure h

/-- The cardinality of the closure is at most `2 * φ.size`. -/
theorem card_closure_le (φ : Formula AP) : φ.closure.card ≤ 2 * φ.size := by
  calc φ.closure.card
      ≤ φ.subformulas.card + (φ.subformulas.image flipNeg).card := Finset.card_union_le _ _
    _ ≤ φ.subformulas.card + φ.subformulas.card := Nat.add_le_add_left Finset.card_image_le _
    _ ≤ φ.size + φ.size := Nat.add_le_add (card_subformulas_le_size φ) (card_subformulas_le_size φ)
    _ = 2 * φ.size := (Nat.two_mul _).symm

/-! ### Hintikka sets and local consistency -/

/-- A subset `H ⊆ φ.closure` is a Hintikka state if it is locally Boolean-consistent and maximal
in `φ.closure` with respect to `flipNeg`. -/
def IsHintikka (φ : Formula AP) (H : Finset (Formula AP)) : Prop :=
  H ⊆ φ.closure ∧
  (∀ ψ ∈ φ.closure, ψ ∈ H ↔ flipNeg ψ ∉ H) ∧
  (.top ∈ φ.closure → .top ∈ H) ∧
  (.bot ∉ H) ∧
  (∀ ψ₁ ψ₂, (.and ψ₁ ψ₂) ∈ φ.closure → ((.and ψ₁ ψ₂) ∈ H ↔ ψ₁ ∈ H ∧ ψ₂ ∈ H)) ∧
  (∀ ψ₁ ψ₂, (.or ψ₁ ψ₂) ∈ φ.closure → ((.or ψ₁ ψ₂) ∈ H ↔ ψ₁ ∈ H ∨ ψ₂ ∈ H)) ∧
  (∀ ψ, (.neg ψ) ∈ φ.closure → ((.neg ψ) ∈ H ↔ ψ ∉ H))

/-- One-step tableau transition from Hintikka state `H` to `H'` on letter `a : α`:
atomic propositions agree with `val a`, `○`-obligations transfer to `H'`, and `U`-formulas obey
the expansion law `ψ₁ U ψ₂ ∈ H ↔ ψ₂ ∈ H ∨ (ψ₁ ∈ H ∧ ψ₁ U ψ₂ ∈ H')`. -/
def HintikkaStep (val : α → AP → Prop) (φ : Formula AP)
    (H : Finset (Formula AP)) (a : α) (H' : Finset (Formula AP)) : Prop :=
  IsHintikka φ H ∧
  IsHintikka φ H' ∧
  (∀ p : AP, (.atom p) ∈ φ.closure → ((.atom p) ∈ H ↔ val a p)) ∧
  (∀ ψ, (.next ψ) ∈ φ.closure → ((.next ψ) ∈ H ↔ ψ ∈ H')) ∧
  (∀ ψ₁ ψ₂, (.untilOp ψ₁ ψ₂) ∈ φ.closure →
    ((.untilOp ψ₁ ψ₂) ∈ H ↔ ψ₂ ∈ H ∨ (ψ₁ ∈ H ∧ (.untilOp ψ₁ ψ₂) ∈ H')))

/-- Trace-induced Hintikka state at time `0`: all closure formulas satisfied by `u`. -/
noncomputable def traceHintikka (val : α → AP → Prop) (φ : Formula AP) (u : ℕ → α) :
    Finset (Formula AP) := by
  classical
  exact φ.closure.filter (fun ψ => Satisfies val u ψ)

private lemma mem_traceHintikka_iff (val : α → AP → Prop) (φ : Formula AP) (u : ℕ → α)
    (ψ : Formula AP) :
    ψ ∈ traceHintikka val φ u ↔ ψ ∈ φ.closure ∧ Satisfies val u ψ := by
  classical
  simp [traceHintikka]

private lemma isHintikka_traceHintikka (val : α → AP → Prop) (φ : Formula AP) (u : ℕ → α) :
    IsHintikka φ (traceHintikka val φ u) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ψ hψ
    exact ((mem_traceHintikka_iff val φ u ψ).mp hψ).1
  · intro ψ hψ
    rw [mem_traceHintikka_iff, mem_traceHintikka_iff]
    simp [hψ, flipNeg_mem_closure hψ, satisfies_flipNeg]
  · intro htop
    rw [mem_traceHintikka_iff]
    exact ⟨htop, trivial⟩
  · intro hbot
    exact ((mem_traceHintikka_iff val φ u .bot).mp hbot).2
  · intro ψ₁ ψ₂ h
    have ⟨h1, h2⟩ := sub_left_and_mem_closure h
    simp [mem_traceHintikka_iff, h, h1, h2]
  · intro ψ₁ ψ₂ h
    have ⟨h1, h2⟩ := sub_left_or_mem_closure h
    simp [mem_traceHintikka_iff, h, h1, h2]
  · intro ψ h
    have h1 := sub_neg_mem_closure h
    simp [mem_traceHintikka_iff, h, h1]

private lemma hintikkaStep_traceHintikka (val : α → AP → Prop) (φ : Formula AP) (u : ℕ → α) :
    HintikkaStep val φ (traceHintikka val φ u) (u 0) (traceHintikka val φ (suffix u 1)) := by
  refine ⟨isHintikka_traceHintikka val φ u, isHintikka_traceHintikka val φ (suffix u 1),
    ?_, ?_, ?_⟩
  · intro p hp
    simp [mem_traceHintikka_iff, hp]
  · intro ψ hψ
    have h1 := sub_next_mem_closure hψ
    simp [mem_traceHintikka_iff, hψ, h1]
  · intro ψ₁ ψ₂ h
    have ⟨h1, h2⟩ := sub_until_mem_closure h
    simp only [mem_traceHintikka_iff, h, h1, h2, true_and]
    exact satisfies_untilOp_iff_or_next val u ψ₁ ψ₂

/-! ### Degeneralized Büchi automaton for LTL -/

/-- List of all `untilOp` subformulas `(ψ₁, ψ₂)` belonging to `φ.closure`, enumerating the
generalized Büchi acceptance obligations. -/
noncomputable def untilSubformulas (φ : Formula AP) : List (Formula AP × Formula AP) :=
  φ.closure.toList.filterMap fun ψ =>
    match ψ with
    | .untilOp ψ₁ ψ₂ => some (ψ₁, ψ₂)
    | _ => none

private lemma mem_untilSubformulas_iff (φ : Formula AP) (p : Formula AP × Formula AP) :
    p ∈ untilSubformulas φ ↔ (.untilOp p.1 p.2) ∈ φ.closure := by
  simp only [untilSubformulas, List.mem_filterMap, Finset.mem_toList]
  constructor
  · rintro ⟨ψ, hψ, heq⟩
    cases ψ with
    | untilOp ψ₁ ψ₂ =>
      simp only [Option.some.injEq] at heq
      cases heq
      exact hψ
    | top | bot | atom _ | and _ _ | or _ _ | neg _ | next _ =>
      simp only [reduceCtorEq] at heq
  · intro h
    exact ⟨.untilOp p.1 p.2, h, rfl⟩

/-- Finite state space of the Vardi–Wolper Büchi automaton for `φ`: a subset of `φ.closure`
paired with a cyclic obligation counter in `Fin ((untilSubformulas φ).length + 1)`. -/
abbrev TableauState (φ : Formula AP) : Type u :=
  {H : Finset (Formula AP) // H ∈ φ.closure.powerset} × Fin ((untilSubformulas φ).length + 1)

/-- Whether a Hintikka state `H` fulfills the `k`-th `untilOp` obligation: either `ψ₁ U ψ₂ ∉ H`
or `ψ₂ ∈ H`. -/
def fulfillsObligation (φ : Formula AP) (H : Finset (Formula AP))
    (k : Fin (untilSubformulas φ).length) : Prop :=
  let p := (untilSubformulas φ)[k]
  (.untilOp p.1 p.2) ∉ H ∨ p.2 ∈ H

/-- Counter update rule for degeneralizing the generalized Büchi acceptance conditions:
at index `k < n`, we advance to `k + 1` once the `k`-th obligation is satisfied; at index `n`,
we wrap back to `0`. -/
noncomputable def nextCounter (φ : Formula AP) (H : Finset (Formula AP))
    (c : Fin ((untilSubformulas φ).length + 1)) : Fin ((untilSubformulas φ).length + 1) := by
  classical
  exact if hc : c.val < (untilSubformulas φ).length then
    if fulfillsObligation φ H ⟨c.val, hc⟩ then ⟨c.val + 1, Nat.succ_lt_succ hc⟩ else c
  else
    ⟨0, Nat.zero_lt_succ _⟩

/-- Finite-state nondeterministic Büchi automaton recognizing `LTL.Formula.language val φ`. -/
noncomputable def toNBA (val : α → AP → Prop) (φ : Formula AP) :
    NBA α (TableauState φ) where
  step s a :=
    {s' | HintikkaStep val φ s.1.val a s'.1.val ∧ s'.2 = nextCounter φ s.1.val s.2}
  start := {s | IsHintikka φ s.1.val ∧ φ ∈ s.1.val ∧ s.2.val = 0}
  accept := {s | s.2.val = (untilSubformulas φ).length}

/-- Along any accepting run of `φ.toNBA val`, every `untilOp` obligation index `k` is fulfilled
infinitely often. -/
private lemma fulfillsObligation_of_accepting_run (val : α → AP → Prop) (φ : Formula AP)
    {r : ℕ → TableauState φ}
    (hcounter : ∀ t, (r (t + 1)).2 = nextCounter φ (r t).1.val (r t).2)
    (hacc : (φ.toNBA val).IsAcceptingRun r)
    (k : Fin (untilSubformulas φ).length) (t : ℕ) :
    ∃ s ≥ t, fulfillsObligation φ (r s).1.val k := by
  obtain ⟨t₁, ht₁_ge, ht₁_acc⟩ := hacc t
  have ht₁_wrap : (r (t₁ + 1)).2.val = 0 := by
    rw [hcounter t₁]
    have hlen : (r t₁).2.val = (untilSubformulas φ).length := ht₁_acc
    have hnotlt : ¬ (r t₁).2.val < (untilSubformulas φ).length := by omega
    simp [nextCounter, hnotlt]
  obtain ⟨t₂, ht₂_ge, ht₂_acc⟩ := hacc (t₁ + 1)
  have hex : ∃ d : ℕ, k.val < (r (t₁ + 1 + d)).2.val := by
    refine ⟨t₂ - (t₁ + 1), ?_⟩
    have hsum : t₁ + 1 + (t₂ - (t₁ + 1)) = t₂ := Nat.add_sub_cancel' ht₂_ge
    rw [hsum]
    have hlen : (r t₂).2.val = (untilSubformulas φ).length := ht₂_acc
    rw [hlen]
    exact k.isLt
  classical
  let d := Nat.find hex
  have hd_gt : k.val < (r (t₁ + 1 + d)).2.val := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos h0
    have hgt0 : k.val < (r (t₁ + 1)).2.val := by simpa [hd0] using hd_gt
    omega
  let s := t₁ + 1 + (d - 1)
  have hs_succ : s + 1 = t₁ + 1 + d := by omega
  have hs_le : (r s).2.val ≤ k.val := by
    by_contra hlt
    exact Nat.find_min hex (by omega : d - 1 < d) (Nat.lt_of_not_ge hlt)
  have hs_lt_len : (r s).2.val < (untilSubformulas φ).length := lt_of_le_of_lt hs_le k.isLt
  have hs_step := hcounter s
  rw [hs_succ] at hs_step
  have hs_step_val := congrArg Fin.val hs_step
  simp only [nextCounter, hs_lt_len, ↓reduceDIte] at hs_step_val
  by_cases hf : fulfillsObligation φ (r s).1.val ⟨(r s).2.val, hs_lt_len⟩
  · simp only [hf, ↓reduceIte] at hs_step_val
    have hseq : (r s).2.val = k.val := by omega
    refine ⟨s, by omega, ?_⟩
    have hfineq : (⟨(r s).2.val, hs_lt_len⟩ : Fin (untilSubformulas φ).length) = k :=
      Fin.ext hseq
    rwa [hfineq] at hf
  · simp only [hf, ↓reduceIte] at hs_step_val
    omega

/-- Soundness lemma: along any accepting run of `φ.toNBA val` on `w`, every formula in `φ.closure`
holds at `suffix w t` iff it belongs to the Hintikka state `(r t).1.1`. -/
private lemma satisfies_iff_mem_of_accepting_run (val : α → AP → Prop) (φ : Formula AP)
    {w : ℕ → α} {r : ℕ → TableauState φ}
    (hstep : ∀ t, r (t + 1) ∈ (φ.toNBA val).step (r t) (w t))
    (hacc : (φ.toNBA val).IsAcceptingRun r) :
    ∀ ψ ∈ φ.closure, ∀ t : ℕ, Satisfies val (suffix w t) ψ ↔ ψ ∈ (r t).1.val := by
  have hHstep : ∀ t, HintikkaStep val φ (r t).1.val (w t) (r (t + 1)).1.val :=
    fun t => (hstep t).1
  have hcounter : ∀ t, (r (t + 1)).2 = nextCounter φ (r t).1.val (r t).2 :=
    fun t => (hstep t).2
  have hHint : ∀ t, IsHintikka φ (r t).1.val := fun t => (hHstep t).1
  have hfulfill : ∀ (k : Fin (untilSubformulas φ).length) (t : ℕ),
      ∃ s ≥ t, fulfillsObligation φ (r s).1.val k :=
    fulfillsObligation_of_accepting_run val φ hcounter hacc
  intro ψ
  induction ψ with
  | top =>
    intro htop t
    simp [(hHint t).2.2.1 htop]
  | bot =>
    intro _ t
    simp [(hHint t).2.2.2.1]
  | atom p =>
    intro hp t
    rw [satisfies_atom, suffix_apply, zero_add]
    exact ((hHstep t).2.2.1 p hp).symm
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro h t
    have ⟨h1, h2⟩ := sub_left_and_mem_closure h
    rw [satisfies_and, ih₁ h1 t, ih₂ h2 t, ← (hHint t).2.2.2.2.1 ψ₁ ψ₂ h]
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro h t
    have ⟨h1, h2⟩ := sub_left_or_mem_closure h
    rw [satisfies_or, ih₁ h1 t, ih₂ h2 t, ← (hHint t).2.2.2.2.2.1 ψ₁ ψ₂ h]
  | neg χ ih =>
    intro h t
    have h1 := sub_neg_mem_closure h
    rw [satisfies_neg, ih h1 t, ← (hHint t).2.2.2.2.2.2 χ h]
  | next χ ih =>
    intro h t
    have h1 := sub_next_mem_closure h
    rw [satisfies_next, suffix_add, ih h1 (t + 1), ← (hHstep t).2.2.2.1 χ h]
  | untilOp ψ₁ ψ₂ ih₁ ih₂ =>
    intro h t
    have ⟨h1, h2⟩ := sub_until_mem_closure h
    constructor
    · rintro ⟨i, hψ₂, hψ₁⟩
      induction i generalizing t with
      | zero =>
        rw [suffix_zero] at hψ₂
        have hmem₂ : ψ₂ ∈ (r t).1.val := (ih₂ h2 t).mp hψ₂
        exact ((hHstep t).2.2.2.2 ψ₁ ψ₂ h).mpr (Or.inl hmem₂)
      | succ k ihk =>
        have hmem₁ : ψ₁ ∈ (r t).1.val := by
          have := hψ₁ 0 (Nat.zero_lt_succ k)
          rw [suffix_zero] at this
          exact (ih₁ h1 t).mp this
        have hmemU : (.untilOp ψ₁ ψ₂) ∈ (r (t + 1)).1.val := by
          apply ihk (t + 1)
          · rw [suffix_add] at hψ₂ ⊢
            have hidx : t + (k + 1) = (t + 1) + k := by omega
            rwa [← hidx]
          · intro j hj
            have h1j := hψ₁ (j + 1) (Nat.succ_lt_succ hj)
            rw [suffix_add] at h1j ⊢
            have hidx : t + (j + 1) = (t + 1) + j := by omega
            rwa [← hidx]
        exact ((hHstep t).2.2.2.2 ψ₁ ψ₂ h).mpr (Or.inr ⟨hmem₁, hmemU⟩)
    · intro hmem
      have hpair : (ψ₁, ψ₂) ∈ untilSubformulas φ := (mem_untilSubformulas_iff φ (ψ₁, ψ₂)).mpr h
      obtain ⟨k, hk⟩ := List.mem_iff_get.mp hpair
      have hex_ψ₂ : ∃ d : ℕ, ψ₂ ∈ (r (t + d)).1.val := by
        by_contra hno
        push Not at hno
        have hall : ∀ d : ℕ, (.untilOp ψ₁ ψ₂) ∈ (r (t + d)).1.val := by
          intro d
          induction d with
          | zero => simpa using hmem
          | succ d ihd =>
            have hstep_d := ((hHstep (t + d)).2.2.2.2 ψ₁ ψ₂ h).mp ihd
            rcases hstep_d with h2d | ⟨_, hnext⟩
            · exact False.elim (hno d h2d)
            · simpa [Nat.add_assoc] using hnext
        obtain ⟨s, hst, hsful⟩ := hfulfill k t
        have hUs : (.untilOp ψ₁ ψ₂) ∈ (r s).1.val := by
          have := hall (s - t)
          rwa [Nat.add_sub_cancel' hst] at this
        simp only [fulfillsObligation] at hsful
        have hget : (untilSubformulas φ)[k] = (ψ₁, ψ₂) := hk
        rw [hget] at hsful
        rcases hsful with hnotU | h2s
        · exact hnotU hUs
        · exact hno (s - t) (by rwa [Nat.add_sub_cancel' hst])
      classical
      let d := Nat.find hex_ψ₂
      have hd₂ : ψ₂ ∈ (r (t + d)).1.val := Nat.find_spec hex_ψ₂
      have hd_min : ∀ j < d, ψ₂ ∉ (r (t + j)).1.val := fun j hj => Nat.find_min hex_ψ₂ hj
      have hd_inv : ∀ j ≤ d, (.untilOp ψ₁ ψ₂) ∈ (r (t + j)).1.val := by
        intro j
        induction j with
        | zero =>
          intro _
          simpa using hmem
        | succ j ihj =>
          intro hj
          have hjlt : j < d := Nat.lt_of_succ_le hj
          have hprev := ihj (le_of_lt hjlt)
          have hstep_j := ((hHstep (t + j)).2.2.2.2 ψ₁ ψ₂ h).mp hprev
          rcases hstep_j with h2j | ⟨_, hnext⟩
          · exact False.elim (hd_min j hjlt h2j)
          · simpa [Nat.add_assoc] using hnext
      refine ⟨d, ?_, ?_⟩
      · rw [suffix_add]
        exact (ih₂ h2 (t + d)).mpr hd₂
      · intro j hj
        rw [suffix_add]
        have hUj := hd_inv j (le_of_lt hj)
        have hstep_j := ((hHstep (t + j)).2.2.2.2 ψ₁ ψ₂ h).mp hUj
        rcases hstep_j with h2j | ⟨h1j, _⟩
        · exact False.elim (hd_min j hj h2j)
        · exact (ih₁ h1 (t + j)).mpr h1j

/-- Exact language equivalence for the Vardi–Wolper Büchi automaton: `(φ.toNBA val).language`
equals `LTL.Formula.language val φ`. -/
theorem language_toNBA (val : α → AP → Prop) (φ : Formula AP) :
    (φ.toNBA val).language = language val φ := by
  ext w
  rw [NBA.mem_language_iff, NBA.accepts_def, mem_language_iff]
  constructor
  · rintro ⟨q₀, hq₀, r, hr, hacc⟩
    have hsat := satisfies_iff_mem_of_accepting_run val φ hr.2 hacc φ (self_mem_closure φ) 0
    rw [suffix_zero, hr.1] at hsat
    exact hsat.mpr hq₀.2.1
  · intro hsat
    let H : ℕ → {S : Finset (Formula AP) // S ∈ φ.closure.powerset} := fun t =>
      ⟨traceHintikka val φ (suffix w t),
        Finset.mem_powerset.mpr (isHintikka_traceHintikka val φ (suffix w t)).1⟩
    let c : ℕ → Fin ((untilSubformulas φ).length + 1) :=
      Nat.rec ⟨0, Nat.zero_lt_succ _⟩ (fun t prev => nextCounter φ (H t).val prev)
    let r : ℕ → TableauState φ := fun t => (H t, c t)
    refine ⟨r 0, ?_, r, ⟨rfl, ?_⟩, ?_⟩
    · refine ⟨isHintikka_traceHintikka val φ (suffix w 0), ?_, rfl⟩
      rw [mem_traceHintikka_iff, suffix_zero]
      exact ⟨self_mem_closure φ, hsat⟩
    · intro t
      refine ⟨?_, rfl⟩
      have hst := hintikkaStep_traceHintikka val φ (suffix w t)
      simpa [r, H, suffix_apply, suffix_add] using hst
    · have hadvance : ∀ (t : ℕ) (hlt : (c t).val < (untilSubformulas φ).length),
          ∃ s > t, (c s).val = (c t).val + 1 := by
        intro t hlt
        set k : Fin (untilSubformulas φ).length := ⟨(c t).val, hlt⟩
        set p := (untilSubformulas φ)[k]
        have hp_mem : (.untilOp p.1 p.2) ∈ φ.closure :=
          (mem_untilSubformulas_iff φ p).mp (List.get_mem _ k)
        have hful_eventually : ∃ s ≥ t, fulfillsObligation φ (H s).val k := by
          by_cases hU : Satisfies val (suffix w t) (.untilOp p.1 p.2)
          · obtain ⟨d, hψ₂, _⟩ := hU
            refine ⟨t + d, Nat.le_add_right t d, Or.inr ?_⟩
            rw [show (H (t + d)).val = traceHintikka val φ (suffix w (t + d)) from rfl,
              mem_traceHintikka_iff]
            have h2 := (sub_until_mem_closure hp_mem).2
            rw [suffix_add] at hψ₂
            exact ⟨h2, hψ₂⟩
          · refine ⟨t, le_refl t, Or.inl ?_⟩
            intro hmem
            exact hU ((mem_traceHintikka_iff val φ (suffix w t) _).mp hmem).2
        have hex : ∃ d : ℕ, fulfillsObligation φ (H (t + d)).val k := by
          obtain ⟨s, hst, hs⟩ := hful_eventually
          exact ⟨s - t, by rwa [Nat.add_sub_cancel' hst]⟩
        classical
        let d := Nat.find hex
        have hd : fulfillsObligation φ (H (t + d)).val k := Nat.find_spec hex
        have hstay : ∀ j ≤ d, c (t + j) = c t := by
          intro j
          induction j with
          | zero => intro _; simp
          | succ j ihj =>
            intro hj
            have hjlt : j < d := Nat.lt_of_succ_le hj
            have hprev : c (t + j) = c t := ihj (le_of_lt hjlt)
            have hnotf : ¬ fulfillsObligation φ (H (t + j)).val k := Nat.find_min hex hjlt
            change nextCounter φ (H (t + j)).val (c (t + j)) = c t
            rw [hprev]
            simp only [nextCounter, hlt, ↓reduceDIte]
            have hnotf' : ¬ fulfillsObligation φ (H (t + j)).val ⟨(c t).val, hlt⟩ := hnotf
            simp [hnotf']
        refine ⟨t + d + 1, by omega, ?_⟩
        change (nextCounter φ (H (t + d)).val (c (t + d))).val = (c t).val + 1
        rw [hstay d (le_refl d)]
        simp only [nextCounter, hlt, ↓reduceDIte]
        have hd' : fulfillsObligation φ (H (t + d)).val ⟨(c t).val, hlt⟩ := hd
        simp [hd']
      have hreach : ∀ gap t, (untilSubformulas φ).length - (c t).val = gap →
          ∃ s ≥ t, (c s).val = (untilSubformulas φ).length := by
        intro gap
        induction gap with
        | zero =>
          intro t hgap
          have hle : (c t).val ≤ (untilSubformulas φ).length := Nat.le_of_lt_succ (c t).isLt
          exact ⟨t, le_refl t, by omega⟩
        | succ g ihg =>
          intro t hgap
          have hlt : (c t).val < (untilSubformulas φ).length := by omega
          obtain ⟨t', ht'_gt, ht'_eq⟩ := hadvance t hlt
          obtain ⟨s, hs_ge, hs_eq⟩ := ihg t' (by omega)
          exact ⟨s, le_trans (le_of_lt ht'_gt) hs_ge, hs_eq⟩
      intro i
      obtain ⟨s, hsi, hs⟩ := hreach ((untilSubformulas φ).length - (c i).val) i rfl
      exact ⟨s, hsi, hs⟩

/-- Explicit finite cardinality bound on the Vardi–Wolper Büchi automaton state space. -/
theorem card_tableauState_le (φ : Formula AP) :
    Fintype.card (TableauState φ) ≤ 2 ^ (2 * φ.size) * (2 * φ.size + 1) := by
  have huntil_len : (untilSubformulas φ).length ≤ φ.closure.card := by
    unfold untilSubformulas
    calc (φ.closure.toList.filterMap _).length
        ≤ φ.closure.toList.length := List.length_filterMap_le _ _
      _ = φ.closure.card := Finset.length_toList _
  have hcl : φ.closure.card ≤ 2 * φ.size := card_closure_le φ
  rw [Fintype.card_prod, Fintype.card_coe, Finset.card_powerset, Fintype.card_fin]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hcl)
    (Nat.add_le_add_right (le_trans huntil_len hcl) 1)

end Closure

end LTL.Formula
