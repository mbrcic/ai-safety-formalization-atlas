module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Basic

import Mathlib.Tactic.Ring

/-!
# Linear Temporal Logic: Syntax, Trace Operations, and Infinite-Trace Semantics

This module develops propositional Linear Temporal Logic (LTL) over an arbitrary type of atomic
propositions `AP` and infinite traces `ℕ → α` evaluated via an arbitrary state-to-proposition
valuation `val : α → AP → Prop`.

Specializing `val` to equality `Eq : α → α → Prop` yields single-event traces where an event
`a : α` holds at the head of a trace `u : ℕ → α` iff `u 0 = a`; specializing `val` to set
membership `fun s p => p ∈ s` on `α = Set AP` yields standard powerset-alphabet LTL semantics.

## Main declarations

- `LTL.concat`, `LTL.suffix`, `LTL.take`: finite-prefix/infinite-suffix concatenation, suffix
  shifting, and finite prefix extraction for infinite traces `ℕ → α`, with a complete `@[simp]`
  algebra (`concat_nil`, `concat_append`, `suffix_zero`, `suffix_add`, `suffix_concat_length`,
  `concat_take_suffix`, `take_concat_length`).
- `LTL.Formula`: inductive syntax of propositional LTL (`top`, `bot`, `atom`, `and`, `or`, `neg`,
  `next`, `untilOp`) together with derived operators `imp`, `release`, `always`, `eventually`,
  structural size `size`, and finite subformula sets `subformulas`.
- `LTL.Formula.Satisfies`, `LTL.Formula.SatisfiesEvent`, `LTL.Formula.language`,
  `LTL.Formula.eventLanguage`: infinite-trace satisfaction semantics, single-event specialization,
  and trace languages, together with equivalence characterizations for all derived operators
  (`satisfies_imp`, `satisfies_release`, `satisfies_always`, `satisfies_eventually`,
  `satisfies_always_eventually`, `satisfies_eventually_always`) and one-step temporal expansion
  laws (`satisfies_untilOp_iff_or_next`, `satisfies_always_iff_and_next`,
  `satisfies_eventually_iff_or_next`).

## References

* Angelo Ferrando and Rafael C. Cardoso (2021), Towards Partial Monitoring: It is Always too
  Soon to Give Up, arXiv:2110.12585 (originating CC-BY-4.0 paper introducing four-valued partial
  monitors with give-up verdict χ and standard-to-partial monitor transformation)
-/

@[expose] public section

namespace LTL

universe u v

/-! ### Finite and infinite trace operations -/

section Traces

variable {α : Type u}

/-- Concatenate a finite trace `σ : List α` with an infinite continuation `u : ℕ → α`. -/
def concat (σ : List α) (u : ℕ → α) : ℕ → α :=
  fun i => if h : i < σ.length then σ[i] else u (i - σ.length)

/-- Definitional unfolding of `LTL.concat`. -/
lemma concat_def (σ : List α) (u : ℕ → α) (i : ℕ) :
    concat σ u i = if h : i < σ.length then σ[i] else u (i - σ.length) := rfl

/-- Suffix of an infinite trace `u : ℕ → α` starting at index `k`. -/
def suffix (u : ℕ → α) (k : ℕ) : ℕ → α :=
  fun i => u (i + k)

/-- Definitional unfolding of `LTL.suffix`. -/
lemma suffix_def (u : ℕ → α) (k i : ℕ) : suffix u k i = u (i + k) := rfl

/-- Finite prefix of length `n` extracted from an infinite trace `u : ℕ → α`. -/
def take (u : ℕ → α) (n : ℕ) : List α :=
  List.ofFn (fun i : Fin n => u i)

/-- Definitional unfolding of `LTL.take`. -/
lemma take_def (u : ℕ → α) (n : ℕ) : take u n = List.ofFn (fun i : Fin n => u i) := rfl

@[simp, grind =]
theorem concat_nil (u : ℕ → α) : concat [] u = u := by
  funext i
  simp [concat]

@[simp, grind =]
theorem concat_get_of_lt {σ : List α} {u : ℕ → α} {i : ℕ} (h : i < σ.length) :
    concat σ u i = σ[i] := by
  simp [concat, h]

@[simp, grind =]
theorem concat_get_of_le {σ : List α} {u : ℕ → α} {i : ℕ} (h : σ.length ≤ i) :
    concat σ u i = u (i - σ.length) := by
  have hlt : ¬ i < σ.length := Nat.not_lt.mpr h
  simp [concat, hlt]

/-- Evaluating `concat σ u` at index `σ.length + i` accesses `u i`. -/
@[grind =]
theorem concat_length_add (σ : List α) (u : ℕ → α) (i : ℕ) :
    concat σ u (σ.length + i) = u i := by
  rw [concat_get_of_le (Nat.le_add_right σ.length i), Nat.add_sub_cancel_left]

/-- Evaluating `concat σ u` at index `i + σ.length` accesses `u i`. -/
@[grind =]
theorem concat_add_length (σ : List α) (u : ℕ → α) (i : ℕ) :
    concat σ u (i + σ.length) = u i := by
  rw [Nat.add_comm, concat_length_add]

/-- Evaluating `concat (a :: σ) u` at index `0` returns the head event `a`. -/
@[grind =]
theorem concat_cons_zero (a : α) (σ : List α) (u : ℕ → α) :
    concat (a :: σ) u 0 = a := by
  simp [concat]

@[simp, grind =]
theorem concat_cons_succ (a : α) (σ : List α) (u : ℕ → α) (i : ℕ) :
    concat (a :: σ) u (i + 1) = concat σ u i := by
  by_cases h : i < σ.length
  · simp [concat, h]
  · simp [concat, h]

@[simp, grind =]
theorem concat_append (σ τ : List α) (u : ℕ → α) :
    concat (σ ++ τ) u = concat σ (concat τ u) := by
  funext i
  by_cases h₁ : i < σ.length
  · have h₁₂ : i < (σ ++ τ).length := by simp; omega
    rw [concat_get_of_lt h₁₂, concat_get_of_lt h₁, List.getElem_append_left h₁]
  · have hge₁ : σ.length ≤ i := Nat.le_of_not_lt h₁
    rw [concat_get_of_le hge₁]
    by_cases h₂ : i - σ.length < τ.length
    · have h₁₂ : i < (σ ++ τ).length := by simp; omega
      rw [concat_get_of_lt h₁₂, concat_get_of_lt h₂, List.getElem_append_right hge₁]
    · have hge₂ : τ.length ≤ i - σ.length := Nat.le_of_not_lt h₂
      have hge₁₂ : (σ ++ τ).length ≤ i := by simp; omega
      rw [concat_get_of_le hge₁₂, concat_get_of_le hge₂, List.length_append, Nat.sub_sub]

@[simp, grind =]
theorem suffix_zero (u : ℕ → α) : suffix u 0 = u := by
  funext i
  simp [suffix]

@[simp, grind =]
theorem suffix_apply (u : ℕ → α) (k i : ℕ) : suffix u k i = u (i + k) := rfl

@[simp, grind =]
theorem suffix_add (u : ℕ → α) (m n : ℕ) : suffix (suffix u m) n = suffix u (m + n) := by
  funext i
  simp only [suffix]
  congr 1
  omega

@[simp, grind =]
theorem suffix_concat_cons (a : α) (σ : List α) (u : ℕ → α) :
    suffix (concat (a :: σ) u) 1 = concat σ u := by
  funext i
  exact concat_cons_succ a σ u i

@[simp, grind =]
theorem suffix_concat_length (σ : List α) (u : ℕ → α) :
    suffix (concat σ u) σ.length = u := by
  funext i
  exact concat_add_length σ u i

/-- Taking the `k`-th suffix of `concat σ u` for `k ≤ σ.length` drops `k` elements from `σ`. -/
theorem suffix_concat_of_le {σ : List α} {u : ℕ → α} {k : ℕ} (hk : k ≤ σ.length) :
    suffix (concat σ u) k = concat (σ.drop k) u := by
  funext i
  simp only [suffix]
  by_cases h : i + k < σ.length
  · have h' : i < (σ.drop k).length := by simp; omega
    rw [concat_get_of_lt h, concat_get_of_lt h', List.getElem_drop]
    congr 1
    omega
  · have hge : σ.length ≤ i + k := Nat.le_of_not_lt h
    have hge' : (σ.drop k).length ≤ i := by simp; omega
    rw [concat_get_of_le hge, concat_get_of_le hge', List.length_drop]
    congr 1
    omega

/-- Taking the `k`-th suffix of `concat σ u` for `σ.length ≤ k` shifts into `u`. -/
theorem suffix_concat_of_ge {σ : List α} {u : ℕ → α} {k : ℕ} (hk : σ.length ≤ k) :
    suffix (concat σ u) k = suffix u (k - σ.length) := by
  funext i
  simp only [suffix]
  have hge : σ.length ≤ i + k := le_trans hk (Nat.le_add_left k i)
  rw [concat_get_of_le hge]
  congr 1
  omega

@[simp, grind =]
theorem take_zero (u : ℕ → α) : take u 0 = [] := by
  simp [take]

@[simp, grind =]
theorem length_take (u : ℕ → α) (n : ℕ) : (take u n).length = n := by
  simp [take]

@[simp, grind =]
theorem getElem_take (u : ℕ → α) {n i : ℕ} (hi : i < (take u n).length) :
    (take u n)[i] = u i := by
  simp [take]

@[simp, grind =]
theorem concat_take_suffix (u : ℕ → α) (n : ℕ) :
    concat (take u n) (suffix u n) = u := by
  funext i
  by_cases h : i < n
  · have h' : i < (take u n).length := by simp [h]
    rw [concat_get_of_lt h', getElem_take]
  · have hge : (take u n).length ≤ i := by simp; omega
    rw [concat_get_of_le hge, length_take, suffix_apply, Nat.sub_add_cancel (Nat.le_of_not_lt h)]

@[simp, grind =]
theorem take_concat_length (σ : List α) (u : ℕ → α) :
    take (concat σ u) σ.length = σ := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [getElem_take, concat_get_of_lt h₂]

/-- Splitting a prefix of length `m + n` into the prefix of length `m` and the next `n` events. -/
theorem take_add (u : ℕ → α) (m n : ℕ) :
    take u (m + n) = take u m ++ take (suffix u m) n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [getElem_take]
    by_cases h : i < m
    · have h' : i < (take u m).length := by simp [h]
      rw [List.getElem_append_left h', getElem_take]
    · have hge : (take u m).length ≤ i := by simp; omega
      rw [List.getElem_append_right hge, getElem_take, length_take, suffix_apply,
        Nat.sub_add_cancel (Nat.le_of_not_lt h)]

/-- Taking the prefix of length `n` of `concat σ u` when `n ≤ σ.length` equals `σ.take n`. -/
theorem take_concat_of_le (σ : List α) (u : ℕ → α) {n : ℕ} (hn : n ≤ σ.length) :
    take (concat σ u) n = σ.take n := by
  apply List.ext_getElem
  · simp [hn]
  · intro i h₁ h₂
    rw [getElem_take, List.getElem_take]
    have hi : i < σ.length := lt_of_lt_of_le (by simpa using h₁) hn
    exact concat_get_of_lt hi

/-- Two traces with the same prefix `σ` agree on indices `< σ.length` and factor as `concat σ u`. -/
theorem exists_concat_eq_iff (σ : List α) (w : ℕ → α) :
    (∃ u : ℕ → α, concat σ u = w) ↔ ∀ (i : ℕ) (h : i < σ.length), w i = σ[i] := by
  constructor
  · rintro ⟨u, rfl⟩ i hi
    exact concat_get_of_lt hi
  · intro h
    refine ⟨suffix w σ.length, ?_⟩
    funext i
    by_cases hi : i < σ.length
    · rw [concat_get_of_lt hi, h i hi]
    · have hge : σ.length ≤ i := Nat.le_of_not_lt hi
      rw [concat_get_of_le hge, suffix_apply, Nat.sub_add_cancel hge]

end Traces

/-! ### Propositional Linear Temporal Logic syntax -/

/-- Propositional Linear Temporal Logic (LTL) formulas over atomic propositions `AP`. -/
inductive Formula (AP : Type u) : Type u where
  /-- Logical truth (`true`). -/
  | top : Formula AP
  /-- Logical falsehood (`false`). -/
  | bot : Formula AP
  /-- Atomic proposition (`ev`). -/
  | atom : AP → Formula AP
  /-- Conjunction (`φ ∧ ψ`). -/
  | and : Formula AP → Formula AP → Formula AP
  /-- Disjunction (`φ ∨ ψ`). -/
  | or : Formula AP → Formula AP → Formula AP
  /-- Negation (`¬ φ`). -/
  | neg : Formula AP → Formula AP
  /-- Next-time (`○ φ`). -/
  | next : Formula AP → Formula AP
  /-- Until (`φ U ψ`). -/
  | untilOp : Formula AP → Formula AP → Formula AP
  deriving DecidableEq, Repr

namespace Formula

variable {AP : Type u} {α : Type v}

/-- Material implication `φ → ψ`, defined as `¬ φ ∨ ψ`. -/
def imp (φ ψ : Formula AP) : Formula AP :=
  φ.neg.or ψ

/-- Definitional unfolding of `LTL.Formula.imp`. -/
lemma imp_def (φ ψ : Formula AP) : φ.imp ψ = φ.neg.or ψ := rfl

/-- Release operator `φ R ψ`, defined as `¬ (¬ φ U ¬ ψ)`. -/
def release (φ ψ : Formula AP) : Formula AP :=
  (φ.neg.untilOp ψ.neg).neg

/-- Definitional unfolding of `LTL.Formula.release`. -/
lemma release_def (φ ψ : Formula AP) : φ.release ψ = (φ.neg.untilOp ψ.neg).neg := rfl

/-- Always (globally) operator `□ φ`, defined as `false R φ`. -/
def always (φ : Formula AP) : Formula AP :=
  Formula.bot.release φ

/-- Definitional unfolding of `LTL.Formula.always`. -/
lemma always_def (φ : Formula AP) : φ.always = Formula.bot.release φ := rfl

/-- Eventually (finally) operator `◇ φ`, defined as `true U φ`. -/
def eventually (φ : Formula AP) : Formula AP :=
  Formula.top.untilOp φ

/-- Definitional unfolding of `LTL.Formula.eventually`. -/
lemma eventually_def (φ : Formula AP) : φ.eventually = Formula.top.untilOp φ := rfl

/-- Finite disjunction of a list of LTL formulas, folding with `Formula.bot` as empty unit. -/
def disjList : List (Formula AP) → Formula AP
  | [] => .bot
  | [φ] => φ
  | φ :: ψ :: rest => φ.or (disjList (ψ :: rest))

/-- Finite conjunction of a list of LTL formulas, folding with `Formula.top` as empty unit. -/
def conjList : List (Formula AP) → Formula AP
  | [] => .top
  | [φ] => φ
  | φ :: ψ :: rest => φ.and (conjList (ψ :: rest))

/-- Structural size `|φ|` of an LTL formula (number of syntax-tree nodes). -/
def size : Formula AP → ℕ
  | .top => 1
  | .bot => 1
  | .atom _ => 1
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .neg φ => 1 + φ.size
  | .next φ => 1 + φ.size
  | .untilOp φ ψ => 1 + φ.size + ψ.size

@[simp, grind =]
theorem size_top : (Formula.top : Formula AP).size = 1 := rfl

@[simp, grind =]
theorem size_bot : (Formula.bot : Formula AP).size = 1 := rfl

@[simp, grind =]
theorem size_atom (p : AP) : (Formula.atom p).size = 1 := rfl

@[simp, grind =]
theorem size_and (φ ψ : Formula AP) : (φ.and ψ).size = 1 + φ.size + ψ.size := rfl

@[simp, grind =]
theorem size_or (φ ψ : Formula AP) : (φ.or ψ).size = 1 + φ.size + ψ.size := rfl

@[simp, grind =]
theorem size_neg (φ : Formula AP) : φ.neg.size = 1 + φ.size := rfl

@[simp, grind =]
theorem size_next (φ : Formula AP) : φ.next.size = 1 + φ.size := rfl

@[simp, grind =]
theorem size_untilOp (φ ψ : Formula AP) : (φ.untilOp ψ).size = 1 + φ.size + ψ.size := rfl

/-- Every LTL formula has strictly positive structural size. -/
theorem size_pos (φ : Formula AP) : 0 < φ.size := by
  cases φ <;> simp [size]

/-- Finite set of all subformulas of an LTL formula `φ`. -/
def subformulas [DecidableEq AP] : Formula AP → Finset (Formula AP)
  | .top => {.top}
  | .bot => {.bot}
  | .atom a => {.atom a}
  | .and φ ψ => insert (.and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .or φ ψ => insert (.or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | .neg φ => insert (.neg φ) φ.subformulas
  | .next φ => insert (.next φ) φ.subformulas
  | .untilOp φ ψ => insert (.untilOp φ ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Every formula belongs to its own set of subformulas. -/
@[simp]
theorem self_mem_subformulas [DecidableEq AP] (φ : Formula AP) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Negation subformula belongs to `(neg φ).subformulas`. -/
@[simp]
theorem mem_subformulas_neg [DecidableEq AP] (φ : Formula AP) :
    φ ∈ (Formula.neg φ).subformulas := by
  simp [subformulas]

/-- Immediate child belongs to `(next φ).subformulas`. -/
@[simp]
theorem mem_subformulas_next [DecidableEq AP] (φ : Formula AP) :
    φ ∈ (Formula.next φ).subformulas := by
  simp [subformulas]

/-- Left and right children belong to `(and φ ψ).subformulas`. -/
@[simp]
theorem left_mem_subformulas_and [DecidableEq AP] (φ ψ : Formula AP) :
    φ ∈ (Formula.and φ ψ).subformulas := by
  simp [subformulas]

@[simp]
theorem right_mem_subformulas_and [DecidableEq AP] (φ ψ : Formula AP) :
    ψ ∈ (Formula.and φ ψ).subformulas := by
  simp [subformulas]

/-- Left and right children belong to `(or φ ψ).subformulas`. -/
@[simp]
theorem left_mem_subformulas_or [DecidableEq AP] (φ ψ : Formula AP) :
    φ ∈ (Formula.or φ ψ).subformulas := by
  simp [subformulas]

@[simp]
theorem right_mem_subformulas_or [DecidableEq AP] (φ ψ : Formula AP) :
    ψ ∈ (Formula.or φ ψ).subformulas := by
  simp [subformulas]

/-- Left and right children belong to `(untilOp φ ψ).subformulas`. -/
@[simp]
theorem left_mem_subformulas_untilOp [DecidableEq AP] (φ ψ : Formula AP) :
    φ ∈ (Formula.untilOp φ ψ).subformulas := by
  simp [subformulas]

@[simp]
theorem right_mem_subformulas_untilOp [DecidableEq AP] (φ ψ : Formula AP) :
    ψ ∈ (Formula.untilOp φ ψ).subformulas := by
  simp [subformulas]

/-- Inversion lemma for `ψ ∈ φ.subformulas`. -/
theorem mem_subformulas_iff [DecidableEq AP] (φ ψ : Formula AP) :
    ψ ∈ φ.subformulas ↔
      match φ with
      | .top => ψ = .top
      | .bot => ψ = .bot
      | .atom a => ψ = .atom a
      | .and χ₁ χ₂ => ψ = .and χ₁ χ₂ ∨ ψ ∈ χ₁.subformulas ∨ ψ ∈ χ₂.subformulas
      | .or χ₁ χ₂ => ψ = .or χ₁ χ₂ ∨ ψ ∈ χ₁.subformulas ∨ ψ ∈ χ₂.subformulas
      | .neg χ => ψ = .neg χ ∨ ψ ∈ χ.subformulas
      | .next χ => ψ = .next χ ∨ ψ ∈ χ.subformulas
      | .untilOp χ₁ χ₂ => ψ = .untilOp χ₁ χ₂ ∨ ψ ∈ χ₁.subformulas ∨ ψ ∈ χ₂.subformulas := by
  cases φ <;> simp [subformulas]

/-- The number of subformulas of `φ` is bounded above by `φ.size`. -/
theorem card_subformulas_le_size [DecidableEq AP] (φ : Formula AP) :
    φ.subformulas.card ≤ φ.size := by
  induction φ with
  | top | bot | atom _ => simp [subformulas, size]
  | neg φ ih | next φ ih =>
    calc (insert _ φ.subformulas).card
        ≤ φ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ φ.size + 1 := Nat.add_le_add_right ih 1
      _ = 1 + φ.size := Nat.add_comm _ _
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ | untilOp φ ψ ih₁ ih₂ =>
    calc (insert _ (φ.subformulas ∪ ψ.subformulas)).card
        ≤ (φ.subformulas ∪ ψ.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ (φ.subformulas.card + ψ.subformulas.card) + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
      _ ≤ (φ.size + ψ.size) + 1 := Nat.add_le_add_right (Nat.add_le_add ih₁ ih₂) 1
      _ = 1 + φ.size + ψ.size := by ring

/-! ### Infinite-trace semantics of LTL -/

/-- Satisfaction relation `u ⊨ φ` for an infinite trace `u : ℕ → α` and valuation
`val : α → AP → Prop`. -/
def Satisfies (val : α → AP → Prop) : (ℕ → α) → Formula AP → Prop
  | _, .top => True
  | _, .bot => False
  | u, .atom p => val (u 0) p
  | u, .and φ ψ => Satisfies val u φ ∧ Satisfies val u ψ
  | u, .or φ ψ => Satisfies val u φ ∨ Satisfies val u ψ
  | u, .neg φ => ¬ Satisfies val u φ
  | u, .next φ => Satisfies val (suffix u 1) φ
  | u, .untilOp φ ψ =>
      ∃ i : ℕ, Satisfies val (suffix u i) ψ ∧ ∀ j < i, Satisfies val (suffix u j) φ

@[simp, grind =]
theorem satisfies_top (val : α → AP → Prop) (u : ℕ → α) : Satisfies val u .top ↔ True := Iff.rfl

@[simp, grind =]
theorem satisfies_bot (val : α → AP → Prop) (u : ℕ → α) : Satisfies val u .bot ↔ False := Iff.rfl

@[simp, grind =]
theorem satisfies_atom (val : α → AP → Prop) (u : ℕ → α) (p : AP) :
    Satisfies val u (.atom p) ↔ val (u 0) p := Iff.rfl

@[simp, grind =]
theorem satisfies_and (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.and ψ) ↔ Satisfies val u φ ∧ Satisfies val u ψ := Iff.rfl

@[simp, grind =]
theorem satisfies_or (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.or ψ) ↔ Satisfies val u φ ∨ Satisfies val u ψ := Iff.rfl

@[simp, grind =]
theorem satisfies_neg (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.neg ↔ ¬ Satisfies val u φ := Iff.rfl

@[simp, grind =]
theorem satisfies_next (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.next ↔ Satisfies val (suffix u 1) φ := Iff.rfl

@[simp, grind =]
theorem satisfies_untilOp (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.untilOp ψ) ↔
      ∃ i : ℕ, Satisfies val (suffix u i) ψ ∧ ∀ j < i, Satisfies val (suffix u j) φ := Iff.rfl

/-- Semantics of material implication `φ → ψ`. -/
@[simp, grind =]
theorem satisfies_imp (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.imp ψ) ↔ (Satisfies val u φ → Satisfies val u ψ) := by
  simp only [imp, satisfies_or, satisfies_neg, imp_iff_not_or]

/-- Semantics of the dual release operator `φ R ψ`. -/
theorem satisfies_release (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.release ψ) ↔
      (∀ i : ℕ, Satisfies val (suffix u i) ψ) ∨
        ∃ i : ℕ, Satisfies val (suffix u i) φ ∧ ∀ j ≤ i, Satisfies val (suffix u j) ψ := by
  simp only [release, satisfies_neg, satisfies_untilOp, not_exists, not_and, not_forall,
    not_not]
  constructor
  · intro h
    by_cases hall : ∀ i, Satisfies val (suffix u i) ψ
    · exact Or.inl hall
    · right
      classical
      have hex : ∃ i, ¬ Satisfies val (suffix u i) ψ := by
        push Not at hall
        exact hall
      let m := Nat.find hex
      have hm : ¬ Satisfies val (suffix u m) ψ := Nat.find_spec hex
      have hmin : ∀ j < m, Satisfies val (suffix u j) ψ := fun j hj =>
        by_contra fun hnj => Nat.find_min hex hj hnj
      obtain ⟨k, hk, hφk⟩ := h m hm
      exact ⟨k, hφk, fun j hj => hmin j (lt_of_le_of_lt hj hk)⟩
  · rintro (hall | ⟨k, hφk, hψ⟩) i hi
    · exact False.elim (hi (hall i))
    · by_cases hlt : k < i
      · exact ⟨k, hlt, hφk⟩
      · exact False.elim (hi (hψ i (Nat.le_of_not_lt hlt)))

/-- Semantics of the always operator `□ φ`: `φ` holds at every suffix. -/
@[simp, grind =]
theorem satisfies_always (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.always ↔ ∀ i : ℕ, Satisfies val (suffix u i) φ := by
  rw [always, satisfies_release]
  simp

/-- Semantics of the eventually operator `◇ φ`: `φ` holds at some suffix. -/
@[simp, grind =]
theorem satisfies_eventually (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.eventually ↔ ∃ i : ℕ, Satisfies val (suffix u i) φ := by
  simp [eventually]

/-- Infinitely-often semantics of `□ ◇ φ`. -/
theorem satisfies_always_eventually (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.eventually.always ↔ ∀ i : ℕ, ∃ j ≥ i, Satisfies val (suffix u j) φ := by
  simp only [satisfies_always, satisfies_eventually, suffix_add]
  constructor
  · intro h i
    obtain ⟨k, hk⟩ := h i
    exact ⟨i + k, Nat.le_add_right i k, hk⟩
  · intro h i
    obtain ⟨j, hij, hj⟩ := h i
    refine ⟨j - i, ?_⟩
    rwa [Nat.add_sub_cancel' hij]

/-- Eventually-always semantics of `◇ □ φ`. -/
theorem satisfies_eventually_always (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.always.eventually ↔ ∃ i : ℕ, ∀ j ≥ i, Satisfies val (suffix u j) φ := by
  simp only [satisfies_eventually, satisfies_always, suffix_add]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun j hij => ?_⟩
    have := hi (j - i)
    rwa [Nat.add_sub_cancel' hij] at this
  · rintro ⟨i, hi⟩
    exact ⟨i, fun k => hi (i + k) (Nat.le_add_right i k)⟩

/-- Semantics of finite list disjunctions `disjList`. -/
theorem satisfies_disjList (val : α → AP → Prop) (u : ℕ → α) (fs : List (Formula AP)) :
    Satisfies val u (disjList fs) ↔ ∃ φ ∈ fs, Satisfies val u φ := by
  induction fs with
  | nil => simp [disjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [disjList]
    | cons ψ rest' =>
      simp only [disjList, satisfies_or, ih, List.mem_cons, exists_eq_or_imp]

/-- Semantics of finite list conjunctions `conjList`. -/
theorem satisfies_conjList (val : α → AP → Prop) (u : ℕ → α) (fs : List (Formula AP)) :
    Satisfies val u (conjList fs) ↔ ∀ φ ∈ fs, Satisfies val u φ := by
  induction fs with
  | nil => simp [conjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [conjList]
    | cons ψ rest' =>
      simp only [conjList, satisfies_and, ih, List.mem_cons, forall_eq_or_imp]

/-- One-step temporal expansion law `φ U ψ ↔ ψ ∨ (φ ∧ ○ (φ U ψ))`. -/
theorem satisfies_untilOp_iff_or_next (val : α → AP → Prop) (u : ℕ → α) (φ ψ : Formula AP) :
    Satisfies val u (φ.untilOp ψ) ↔
      Satisfies val u ψ ∨ (Satisfies val u φ ∧ Satisfies val u (φ.untilOp ψ).next) := by
  simp only [satisfies_untilOp, satisfies_next, suffix_add]
  constructor
  · rintro ⟨i, hψ, hφ⟩
    cases i with
    | zero =>
      left
      simpa using hψ
    | succ k =>
      right
      refine ⟨by simpa using hφ 0 (Nat.zero_lt_succ k), k, ?_, ?_⟩
      · simpa [Nat.add_comm] using hψ
      · intro j hj
        simpa [Nat.add_comm] using hφ (j + 1) (Nat.succ_lt_succ hj)
  · rintro (hψ | ⟨hφ₀, k, hψ, hφ⟩)
    · exact ⟨0, by simpa using hψ, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
    · refine ⟨k + 1, by simpa [Nat.add_comm] using hψ, ?_⟩
      intro j hj
      cases j with
      | zero => simpa using hφ₀
      | succ m => simpa [Nat.add_comm] using hφ m (Nat.lt_of_succ_lt_succ hj)

/-- One-step temporal expansion law `□ φ ↔ φ ∧ ○ (□ φ)`. -/
theorem satisfies_always_iff_and_next (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.always ↔ Satisfies val u φ ∧ Satisfies val u φ.always.next := by
  simp only [satisfies_always, satisfies_next, suffix_add]
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun i => by simpa [Nat.add_comm] using h (i + 1)⟩
  · rintro ⟨h0, hs⟩ i
    cases i with
    | zero => simpa using h0
    | succ k => simpa [Nat.add_comm] using hs k

/-- One-step temporal expansion law `◇ φ ↔ φ ∨ ○ (◇ φ)`. -/
theorem satisfies_eventually_iff_or_next (val : α → AP → Prop) (u : ℕ → α) (φ : Formula AP) :
    Satisfies val u φ.eventually ↔ Satisfies val u φ ∨ Satisfies val u φ.eventually.next := by
  rw [eventually, satisfies_untilOp_iff_or_next]
  simp

/-- Single-event trace satisfaction: atomic event `a : α` holds at the head of `u` iff `u 0 = a`. -/
def SatisfiesEvent (u : ℕ → α) (φ : Formula α) : Prop :=
  Satisfies Eq u φ

/-- Definitional unfolding of `LTL.Formula.SatisfiesEvent`. -/
lemma satisfiesEvent_def (u : ℕ → α) (φ : Formula α) :
    SatisfiesEvent u φ = Satisfies Eq u φ := rfl

@[simp, grind =]
theorem satisfiesEvent_top (u : ℕ → α) : SatisfiesEvent u .top ↔ True := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_bot (u : ℕ → α) : SatisfiesEvent u .bot ↔ False := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_atom (u : ℕ → α) (a : α) : SatisfiesEvent u (.atom a) ↔ u 0 = a := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_and (u : ℕ → α) (φ ψ : Formula α) :
    SatisfiesEvent u (φ.and ψ) ↔ SatisfiesEvent u φ ∧ SatisfiesEvent u ψ := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_or (u : ℕ → α) (φ ψ : Formula α) :
    SatisfiesEvent u (φ.or ψ) ↔ SatisfiesEvent u φ ∨ SatisfiesEvent u ψ := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_neg (u : ℕ → α) (φ : Formula α) :
    SatisfiesEvent u φ.neg ↔ ¬ SatisfiesEvent u φ := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_next (u : ℕ → α) (φ : Formula α) :
    SatisfiesEvent u φ.next ↔ SatisfiesEvent (suffix u 1) φ := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_untilOp (u : ℕ → α) (φ ψ : Formula α) :
    SatisfiesEvent u (φ.untilOp ψ) ↔
      ∃ i : ℕ, SatisfiesEvent (suffix u i) ψ ∧ ∀ j < i, SatisfiesEvent (suffix u j) φ := Iff.rfl

@[simp, grind =]
theorem satisfiesEvent_imp (u : ℕ → α) (φ ψ : Formula α) :
    SatisfiesEvent u (φ.imp ψ) ↔ (SatisfiesEvent u φ → SatisfiesEvent u ψ) :=
  satisfies_imp Eq u φ ψ

@[simp, grind =]
theorem satisfiesEvent_always (u : ℕ → α) (φ : Formula α) :
    SatisfiesEvent u φ.always ↔ ∀ i : ℕ, SatisfiesEvent (suffix u i) φ :=
  satisfies_always Eq u φ

@[simp, grind =]
theorem satisfiesEvent_eventually (u : ℕ → α) (φ : Formula α) :
    SatisfiesEvent u φ.eventually ↔ ∃ i : ℕ, SatisfiesEvent (suffix u i) φ :=
  satisfies_eventually Eq u φ

/-- Powerset-alphabet trace satisfaction: `p : AP` holds at `u : ℕ → Set AP` iff `p ∈ u 0`. -/
def SatisfiesSet (u : ℕ → Set AP) (φ : Formula AP) : Prop :=
  Satisfies (fun s p => p ∈ s) u φ

/-- Definitional unfolding of `LTL.Formula.SatisfiesSet`. -/
lemma satisfiesSet_def (u : ℕ → Set AP) (φ : Formula AP) :
    SatisfiesSet u φ = Satisfies (fun s p => p ∈ s) u φ := rfl

@[simp, grind =]
theorem satisfiesSet_atom (u : ℕ → Set AP) (p : AP) :
    SatisfiesSet u (.atom p) ↔ p ∈ u 0 := Iff.rfl

/-! ### Trace languages of LTL formulas -/

/-- Language `⟦φ⟧` of infinite traces over `α` satisfying `φ` under valuation `val`. -/
def language (val : α → AP → Prop) (φ : Formula AP) : Set (ℕ → α) :=
  {u | Satisfies val u φ}

/-- Definitional unfolding of `LTL.Formula.language`. -/
lemma language_def (val : α → AP → Prop) (φ : Formula AP) :
    language val φ = {u | Satisfies val u φ} := rfl

@[simp, grind =]
theorem mem_language_iff (val : α → AP → Prop) (φ : Formula AP) (u : ℕ → α) :
    u ∈ language val φ ↔ Satisfies val u φ := Iff.rfl

@[simp, grind =]
theorem language_top (val : α → AP → Prop) : language val .top = Set.univ := rfl

@[simp, grind =]
theorem language_bot (val : α → AP → Prop) : language val .bot = ∅ := rfl

@[simp, grind =]
theorem language_neg (val : α → AP → Prop) (φ : Formula AP) :
    language val φ.neg = (language val φ)ᶜ := rfl

@[simp, grind =]
theorem language_and (val : α → AP → Prop) (φ ψ : Formula AP) :
    language val (φ.and ψ) = language val φ ∩ language val ψ := rfl

@[simp, grind =]
theorem language_or (val : α → AP → Prop) (φ ψ : Formula AP) :
    language val (φ.or ψ) = language val φ ∪ language val ψ := rfl

/-- Single-event language `⟦φ⟧` of infinite traces over `α` satisfying `φ`. -/
def eventLanguage (φ : Formula α) : Set (ℕ → α) :=
  language Eq φ

/-- Definitional unfolding of `LTL.Formula.eventLanguage`. -/
lemma eventLanguage_def (φ : Formula α) : eventLanguage φ = language Eq φ := rfl

@[simp, grind =]
theorem mem_eventLanguage_iff (φ : Formula α) (u : ℕ → α) :
    u ∈ eventLanguage φ ↔ SatisfiesEvent u φ := Iff.rfl

@[simp, grind =]
theorem eventLanguage_neg (φ : Formula α) :
    eventLanguage φ.neg = (eventLanguage φ)ᶜ := rfl

@[simp, grind =]
theorem eventLanguage_and (φ ψ : Formula α) :
    eventLanguage (φ.and ψ) = eventLanguage φ ∩ eventLanguage ψ := rfl

@[simp, grind =]
theorem eventLanguage_or (φ ψ : Formula α) :
    eventLanguage (φ.or ψ) = eventLanguage φ ∪ eventLanguage ψ := rfl

end Formula

end LTL
