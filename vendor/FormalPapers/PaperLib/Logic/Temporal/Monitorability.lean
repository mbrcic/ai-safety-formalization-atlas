module

public import PaperLib.Logic.Temporal.Syntax
public import PaperLib.Logic.Temporal.BuchiTranslation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Runtime Verification Monitors, Pnueli–Zaks Monitorability, and Partial Monitors

This module develops the general theory of three-valued runtime verification monitors,
Pnueli–Zaks monitorability classes (existential, universal, safety, co-safety, and
non-monitorable properties), four-valued partial monitors with explicit give-up verdicts, and the
Bauer–Leucker–Schallhart finite-state Moore-machine synthesis pipeline together with
reachability-based partial-monitor synthesis.

All semantic notions are stated at natural generality for an arbitrary trace property
`L : Set (ℕ → α)` over an alphabet `α`, and specialized to propositional LTL formulas via
`LTL.Formula.language` and `LTL.Formula.toNBA`:

- **Three-valued and four-valued verdicts**: `MonitorVerdict3` (`⊤`, `⊥`, `?`) and
  `MonitorVerdict4` (`⊤`, `⊥`, `?`, `χ`).
- **Good, bad, and ugly prefixes**: `LTL.IsGoodPrefix`, `LTL.IsBadPrefix`,
  `LTL.IsDecisivePrefix`, `LTL.IsMonitorableAt`, `LTL.IsUglyPrefix`.
- **Standard monitor & partial monitor functions**: `LTL.standardMonitor` and
  `LTL.partialMonitor`, together with exact `@[simp]` / `_iff` characterizations for every verdict.
- **Monitorability hierarchy**: `LTL.IsExistentiallyPZMonitorable`,
  `LTL.IsUniversallyPZMonitorable`, `LTL.IsSafetyProperty`, `LTL.IsCoSafetyProperty`,
  `LTL.IsNonMonitorable`, with the full inclusion chain and partition theorems
  (`IsSafetyProperty.isUniversallyPZMonitorable`,
  `IsCoSafetyProperty.isUniversallyPZMonitorable`,
  `IsUniversallyPZMonitorable.isExistentiallyPZMonitorable`,
  `isNonMonitorable_iff_not_existentiallyPZMonitorable`, and
  `isUniversallyPZMonitorable_iff_partialMonitor_ne_giveUp`).
- **Moore-machine synthesis & partial-monitor post-processing**:
  - `LTL.mooreMonitorOfNBAs`: Bauer–Leucker–Schallhart product Moore machine from a pair of
    complementary NBAs `(A⁺, A⁻)`, proved exact (`LTL.mooreMonitorOfNBAs_output_eval`).
  - `LTL.Formula.mooreMonitor`: concrete finite-state Moore machine synthesized from an LTL
    formula `φ` via `φ.toNBA val` and `φ.neg.toNBA val`, proved exact
    (`LTL.Formula.mooreMonitor_output_eval`).
  - `LTL.toPartialMooreMonitor`: reachability-based transformation from any three-valued Moore
    machine `M : TauCeti.DFAO α σ MonitorVerdict3` to a four-valued Moore machine
    `TauCeti.DFAO α σ MonitorVerdict4`, together with its computable finite-state counterpart
    `LTL.toPartialMooreMonitorComputable` (`toPartialMooreMonitorComputable_eq`), proved exact for
    any sound three-valued monitor (`LTL.toPartialMooreMonitor_output_eval_eq_partialMonitor`) and
    in particular for `LTL.Formula.partialMooreMonitor`.

## Main declarations

- `MonitorVerdict3`, `MonitorVerdict4`.
- `LTL.IsGoodPrefix`, `LTL.IsBadPrefix`, `LTL.IsDecisivePrefix`, `LTL.IsMonitorableAt`,
  `LTL.IsUglyPrefix`.
- `LTL.standardMonitor`, `LTL.partialMonitor`.
- `LTL.IsExistentiallyPZMonitorable`, `LTL.IsUniversallyPZMonitorable`, `LTL.IsSafetyProperty`,
  `LTL.IsCoSafetyProperty`, `LTL.IsNonMonitorable`.
- `LTL.mooreMonitorOfNBAs`, `LTL.toPartialMooreMonitor`, `LTL.toPartialMooreMonitorComputable`,
  `LTL.toPartialMooreMonitorComputable_eq`, `LTL.Formula.mooreMonitor`,
  `LTL.Formula.partialMooreMonitor`, `LTL.toPartialMooreMonitor_output_eval_eq_partialMonitor`,
  `LTL.Formula.partialMooreMonitor_output_eval`.

## References

* Angelo Ferrando and Rafael C. Cardoso (2021), Towards Partial Monitoring: It is Always too
  Soon to Give Up, arXiv:2110.12585 (originating CC-BY-4.0 paper introducing four-valued partial
  monitors with give-up verdict χ and standard-to-partial monitor transformation)
-/

@[expose] public section

universe u v w

/-! ### Monitor verdict domains -/

/-- Three-valued runtime verification verdict domain `𝔹₃ = {⊤, ⊥, ?}`. -/
inductive MonitorVerdict3 : Type where
  /-- Positively determined (`⊤`): all infinite continuations satisfy the property. -/
  | tt : MonitorVerdict3
  /-- Negatively determined (`⊥`): all infinite continuations violate the property. -/
  | ff : MonitorVerdict3
  /-- Inconclusive (`?`): neither satisfied nor violated by all continuations. -/
  | unknown : MonitorVerdict3
  deriving DecidableEq, Repr

/-- Four-valued partial-monitoring verdict domain `𝔹₄ = {⊤, ⊥, ?, χ}`. -/
inductive MonitorVerdict4 : Type where
  /-- Positively determined (`⊤`). -/
  | tt : MonitorVerdict4
  /-- Negatively determined (`⊥`). -/
  | ff : MonitorVerdict4
  /-- Inconclusive with some decisive future continuation (`?`). -/
  | unknown : MonitorVerdict4
  /-- Give up (`χ`): ugly prefix with no decisive finite continuation. -/
  | giveUp : MonitorVerdict4
  deriving DecidableEq, Repr

/-- Decisive verdict set `{⊤, ⊥}` inside `MonitorVerdict3`. -/
def MonitorVerdict3.decisiveSet : Set MonitorVerdict3 :=
  {.tt, .ff}

/-- Boolean predicate testing whether a three-valued verdict is decisive (`⊤` or `⊥`). -/
def MonitorVerdict3.isDecisive : MonitorVerdict3 → Bool
  | .tt => true
  | .ff => true
  | .unknown => false

/-- Embedding of `MonitorVerdict3` into `MonitorVerdict4`. -/
def MonitorVerdict3.toVerdict4 : MonitorVerdict3 → MonitorVerdict4
  | .tt => .tt
  | .ff => .ff
  | .unknown => .unknown

@[simp, grind =]
theorem MonitorVerdict3.mem_decisiveSet_iff (v : MonitorVerdict3) :
    v ∈ MonitorVerdict3.decisiveSet ↔ v = .tt ∨ v = .ff := Iff.rfl

@[simp, grind =]
theorem MonitorVerdict3.isDecisive_eq_true_iff (v : MonitorVerdict3) :
    v.isDecisive = true ↔ v ∈ MonitorVerdict3.decisiveSet := by
  cases v <;> simp [MonitorVerdict3.isDecisive]

@[simp, grind =]
theorem MonitorVerdict3.toVerdict4_tt : MonitorVerdict3.tt.toVerdict4 = .tt := rfl

@[simp, grind =]
theorem MonitorVerdict3.toVerdict4_ff : MonitorVerdict3.ff.toVerdict4 = .ff := rfl

@[simp, grind =]
theorem MonitorVerdict3.toVerdict4_unknown : MonitorVerdict3.unknown.toVerdict4 = .unknown := rfl

namespace LTL

/-! ### Prefix determination and monitorability predicates -/

section Monitorability

variable {α : Type u}

/-- `σ` is a *good prefix* (positively determines `L`) if every infinite continuation satisfies
`L`. -/
def IsGoodPrefix (L : Set (ℕ → α)) (σ : List α) : Prop :=
  ∀ u : ℕ → α, concat σ u ∈ L

/-- Definitional unfolding of `LTL.IsGoodPrefix`. -/
lemma isGoodPrefix_def (L : Set (ℕ → α)) (σ : List α) :
    IsGoodPrefix L σ = ∀ u : ℕ → α, concat σ u ∈ L := rfl

/-- `σ` is a *bad prefix* (negatively determines `L`) if every infinite continuation violates `L`.
-/
def IsBadPrefix (L : Set (ℕ → α)) (σ : List α) : Prop :=
  ∀ u : ℕ → α, concat σ u ∉ L

/-- Definitional unfolding of `LTL.IsBadPrefix`. -/
lemma isBadPrefix_def (L : Set (ℕ → α)) (σ : List α) :
    IsBadPrefix L σ = ∀ u : ℕ → α, concat σ u ∉ L := rfl

/-- `σ` is a *decisive prefix* for `L` if it determines `L` either positively or negatively. -/
def IsDecisivePrefix (L : Set (ℕ → α)) (σ : List α) : Prop :=
  IsGoodPrefix L σ ∨ IsBadPrefix L σ

/-- Definitional unfolding of `LTL.IsDecisivePrefix`. -/
lemma isDecisivePrefix_def (L : Set (ℕ → α)) (σ : List α) :
    IsDecisivePrefix L σ = (IsGoodPrefix L σ ∨ IsBadPrefix L σ) := rfl

/-- Pnueli–Zaks `σ`-monitorability: `L` is `σ`-monitorable if some finite continuation `τ` makes
`σ ++ τ` positively or negatively determine `L`. -/
def IsMonitorableAt (L : Set (ℕ → α)) (σ : List α) : Prop :=
  ∃ τ : List α, IsDecisivePrefix L (σ ++ τ)

/-- Definitional unfolding of `LTL.IsMonitorableAt`. -/
lemma isMonitorableAt_def (L : Set (ℕ → α)) (σ : List α) :
    IsMonitorableAt L σ = ∃ τ : List α, IsDecisivePrefix L (σ ++ τ) := rfl

/-- `σ` is an *ugly prefix* for `L` if no finite continuation determines `L`. -/
def IsUglyPrefix (L : Set (ℕ → α)) (σ : List α) : Prop :=
  ¬ IsMonitorableAt L σ

/-- Definitional unfolding of `LTL.IsUglyPrefix`. -/
lemma isUglyPrefix_def (L : Set (ℕ → α)) (σ : List α) :
    IsUglyPrefix L σ = ¬ IsMonitorableAt L σ := rfl

/-- Good prefixes are preserved under finite extension. -/
theorem IsGoodPrefix.append {L : Set (ℕ → α)} {σ : List α} (h : IsGoodPrefix L σ) (τ : List α) :
    IsGoodPrefix L (σ ++ τ) := by
  intro u
  rw [concat_append]
  exact h (concat τ u)

/-- Bad prefixes are preserved under finite extension. -/
theorem IsBadPrefix.append {L : Set (ℕ → α)} {σ : List α} (h : IsBadPrefix L σ) (τ : List α) :
    IsBadPrefix L (σ ++ τ) := by
  intro u
  rw [concat_append]
  exact h (concat τ u)

/-- Decisive prefixes are preserved under finite extension. -/
theorem IsDecisivePrefix.append {L : Set (ℕ → α)} {σ : List α} (h : IsDecisivePrefix L σ)
    (τ : List α) : IsDecisivePrefix L (σ ++ τ) :=
  h.elim (fun hg => Or.inl (hg.append τ)) (fun hb => Or.inr (hb.append τ))

/-- Every decisive prefix is immediately `σ`-monitorable (via the empty continuation `[]`). -/
theorem IsDecisivePrefix.isMonitorableAt {L : Set (ℕ → α)} {σ : List α}
    (h : IsDecisivePrefix L σ) : IsMonitorableAt L σ :=
  ⟨[], by simpa using h⟩

/-- Ugly prefixes are preserved under finite extension. -/
theorem IsUglyPrefix.append {L : Set (ℕ → α)} {σ : List α} (h : IsUglyPrefix L σ) (τ : List α) :
    IsUglyPrefix L (σ ++ τ) := by
  rintro ⟨υ, hdec⟩
  exact h ⟨τ ++ υ, by simpa [List.append_assoc] using hdec⟩

/-- Over a nonempty alphabet, no finite prefix can be simultaneously good and bad. -/
theorem not_isGoodPrefix_and_isBadPrefix [Nonempty α] {L : Set (ℕ → α)} {σ : List α} :
    ¬ (IsGoodPrefix L σ ∧ IsBadPrefix L σ) := by
  rintro ⟨hg, hb⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact hb (fun _ => a) (hg (fun _ => a))

/-! ### Standard three-valued monitor and four-valued partial monitor -/

/-- Standard three-valued monitor function `Mon_L : α* → 𝔹₃` returning `.tt` on good prefixes,
`.ff` on bad prefixes, and `.unknown` otherwise. -/
noncomputable def standardMonitor (L : Set (ℕ → α)) (σ : List α) : MonitorVerdict3 := by
  classical
  exact if IsGoodPrefix L σ then .tt
    else if IsBadPrefix L σ then .ff
    else .unknown

/-- Definitional unfolding of `LTL.standardMonitor`. -/
lemma standardMonitor_def (L : Set (ℕ → α)) (σ : List α) :
    standardMonitor L σ =
      @ite _ (IsGoodPrefix L σ) (Classical.propDecidable _) .tt
        (@ite _ (IsBadPrefix L σ) (Classical.propDecidable _) .ff .unknown) := rfl

/-- Four-valued partial monitor function `Mon_L : α* → 𝔹₄` returning `.tt` on good prefixes,
`.ff` on bad prefixes, `.unknown` on non-decisive `σ`-monitorable prefixes, and `.giveUp` on ugly
prefixes. -/
noncomputable def partialMonitor (L : Set (ℕ → α)) (σ : List α) : MonitorVerdict4 := by
  classical
  exact if IsGoodPrefix L σ then .tt
    else if IsBadPrefix L σ then .ff
    else if IsMonitorableAt L σ then .unknown
    else .giveUp

/-- Definitional unfolding of `LTL.partialMonitor`. -/
lemma partialMonitor_def (L : Set (ℕ → α)) (σ : List α) :
    partialMonitor L σ =
      @ite _ (IsGoodPrefix L σ) (Classical.propDecidable _) .tt
        (@ite _ (IsBadPrefix L σ) (Classical.propDecidable _) .ff
          (@ite _ (IsMonitorableAt L σ) (Classical.propDecidable _) .unknown .giveUp)) := rfl

@[simp, grind =]
theorem standardMonitor_eq_tt_iff (L : Set (ℕ → α)) (σ : List α) :
    standardMonitor L σ = .tt ↔ IsGoodPrefix L σ := by
  classical
  unfold standardMonitor
  by_cases hg : IsGoodPrefix L σ
  · simp [hg]
  · by_cases hb : IsBadPrefix L σ <;> simp [hg, hb]

@[simp, grind =]
theorem standardMonitor_eq_ff_iff [Nonempty α] (L : Set (ℕ → α)) (σ : List α) :
    standardMonitor L σ = .ff ↔ IsBadPrefix L σ := by
  classical
  unfold standardMonitor
  by_cases hg : IsGoodPrefix L σ
  · have hnb : ¬ IsBadPrefix L σ := fun hb => not_isGoodPrefix_and_isBadPrefix ⟨hg, hb⟩
    simp [hg, hnb]
  · by_cases hb : IsBadPrefix L σ <;> simp [hg, hb]

@[simp, grind =]
theorem standardMonitor_eq_unknown_iff (L : Set (ℕ → α)) (σ : List α) :
    standardMonitor L σ = .unknown ↔ ¬ IsDecisivePrefix L σ := by
  classical
  unfold standardMonitor IsDecisivePrefix
  by_cases hg : IsGoodPrefix L σ
  · simp [hg]
  · by_cases hb : IsBadPrefix L σ <;> simp [hg, hb]

theorem standardMonitor_mem_decisiveSet_iff (L : Set (ℕ → α)) (σ : List α) :
    standardMonitor L σ ∈ MonitorVerdict3.decisiveSet ↔ IsDecisivePrefix L σ := by
  classical
  unfold standardMonitor IsDecisivePrefix
  by_cases hg : IsGoodPrefix L σ
  · simp [hg]
  · by_cases hb : IsBadPrefix L σ <;> simp [hg, hb]

@[simp, grind =]
theorem partialMonitor_eq_tt_iff (L : Set (ℕ → α)) (σ : List α) :
    partialMonitor L σ = .tt ↔ IsGoodPrefix L σ := by
  classical
  unfold partialMonitor
  by_cases hg : IsGoodPrefix L σ
  · simp [hg]
  · by_cases hb : IsBadPrefix L σ
    · simp [hg, hb]
    · by_cases hm : IsMonitorableAt L σ <;> simp [hg, hb, hm]

@[simp, grind =]
theorem partialMonitor_eq_ff_iff [Nonempty α] (L : Set (ℕ → α)) (σ : List α) :
    partialMonitor L σ = .ff ↔ IsBadPrefix L σ := by
  classical
  unfold partialMonitor
  by_cases hg : IsGoodPrefix L σ
  · have hnb : ¬ IsBadPrefix L σ := fun hb => not_isGoodPrefix_and_isBadPrefix ⟨hg, hb⟩
    simp [hg, hnb]
  · by_cases hb : IsBadPrefix L σ
    · simp [hg, hb]
    · by_cases hm : IsMonitorableAt L σ <;> simp [hg, hb, hm]

@[simp, grind =]
theorem partialMonitor_eq_unknown_iff (L : Set (ℕ → α)) (σ : List α) :
    partialMonitor L σ = .unknown ↔ ¬ IsDecisivePrefix L σ ∧ IsMonitorableAt L σ := by
  classical
  unfold partialMonitor IsDecisivePrefix
  by_cases hg : IsGoodPrefix L σ
  · simp [hg]
  · by_cases hb : IsBadPrefix L σ
    · simp [hg, hb]
    · by_cases hm : IsMonitorableAt L σ <;> simp [hg, hb, hm]

@[simp, grind =]
theorem partialMonitor_eq_giveUp_iff (L : Set (ℕ → α)) (σ : List α) :
    partialMonitor L σ = .giveUp ↔ IsUglyPrefix L σ := by
  classical
  unfold partialMonitor IsUglyPrefix
  by_cases hg : IsGoodPrefix L σ
  · have hm : IsMonitorableAt L σ := IsDecisivePrefix.isMonitorableAt (Or.inl hg)
    simp [hg, hm]
  · by_cases hb : IsBadPrefix L σ
    · have hm : IsMonitorableAt L σ := IsDecisivePrefix.isMonitorableAt (Or.inr hb)
      simp [hg, hb, hm]
    · by_cases hm : IsMonitorableAt L σ <;> simp [hg, hb, hm]

/-- Once `partialMonitor L σ` returns `.tt`, it retains `.tt` on every finite extension `σ ++ τ`. -/
theorem partialMonitor_append_of_tt {L : Set (ℕ → α)} {σ : List α}
    (h : partialMonitor L σ = .tt) (τ : List α) : partialMonitor L (σ ++ τ) = .tt :=
  (partialMonitor_eq_tt_iff L (σ ++ τ)).mpr (((partialMonitor_eq_tt_iff L σ).mp h).append τ)

/-- Once `partialMonitor L σ` returns `.ff` over a nonempty alphabet, it retains `.ff` on every
finite extension `σ ++ τ`. -/
theorem partialMonitor_append_of_ff [Nonempty α] {L : Set (ℕ → α)} {σ : List α}
    (h : partialMonitor L σ = .ff) (τ : List α) : partialMonitor L (σ ++ τ) = .ff :=
  (partialMonitor_eq_ff_iff L (σ ++ τ)).mpr (((partialMonitor_eq_ff_iff L σ).mp h).append τ)

/-- Once `partialMonitor L σ` returns `.giveUp`, it retains `.giveUp` on every finite extension
`σ ++ τ`. -/
theorem partialMonitor_append_of_giveUp {L : Set (ℕ → α)} {σ : List α}
    (h : partialMonitor L σ = .giveUp) (τ : List α) : partialMonitor L (σ ++ τ) = .giveUp :=
  (partialMonitor_eq_giveUp_iff L (σ ++ τ)).mpr
    (((partialMonitor_eq_giveUp_iff L σ).mp h).append τ)

/-! ### Pnueli–Zaks monitorability classes and hierarchy -/

/-- Existentially Pnueli–Zaks monitorable (`∃_PZ`): `σ`-monitorable for some finite trace `σ`. -/
def IsExistentiallyPZMonitorable (L : Set (ℕ → α)) : Prop :=
  ∃ σ : List α, IsMonitorableAt L σ

/-- Definitional unfolding of `LTL.IsExistentiallyPZMonitorable`. -/
lemma isExistentiallyPZMonitorable_def (L : Set (ℕ → α)) :
    IsExistentiallyPZMonitorable L = ∃ σ : List α, IsMonitorableAt L σ := rfl

/-- Universally Pnueli–Zaks monitorable (`∀_PZ`): `σ`-monitorable for every finite trace `σ`. -/
def IsUniversallyPZMonitorable (L : Set (ℕ → α)) : Prop :=
  ∀ σ : List α, IsMonitorableAt L σ

/-- Definitional unfolding of `LTL.IsUniversallyPZMonitorable`. -/
lemma isUniversallyPZMonitorable_def (L : Set (ℕ → α)) :
    IsUniversallyPZMonitorable L = ∀ σ : List α, IsMonitorableAt L σ := rfl

/-- Safety property (`Safe`): every violating infinite trace `u ∉ L` has a bad finite prefix. -/
def IsSafetyProperty (L : Set (ℕ → α)) : Prop :=
  ∀ u : ℕ → α, u ∉ L → ∃ n : ℕ, IsBadPrefix L (take u n)

/-- Definitional unfolding of `LTL.IsSafetyProperty`. -/
lemma isSafetyProperty_def (L : Set (ℕ → α)) :
    IsSafetyProperty L = ∀ u : ℕ → α, u ∉ L → ∃ n : ℕ, IsBadPrefix L (take u n) := rfl

/-- Co-safety property (`CoSafe`): every satisfying infinite trace `u ∈ L` has a good finite
prefix. -/
def IsCoSafetyProperty (L : Set (ℕ → α)) : Prop :=
  ∀ u : ℕ → α, u ∈ L → ∃ n : ℕ, IsGoodPrefix L (take u n)

/-- Definitional unfolding of `LTL.IsCoSafetyProperty`. -/
lemma isCoSafetyProperty_def (L : Set (ℕ → α)) :
    IsCoSafetyProperty L = ∀ u : ℕ → α, u ∈ L → ∃ n : ℕ, IsGoodPrefix L (take u n) := rfl

/-- Non-monitorable property: every finite prefix is ugly (no finite trace determines `L`). -/
def IsNonMonitorable (L : Set (ℕ → α)) : Prop :=
  ∀ σ : List α, IsUglyPrefix L σ

/-- Definitional unfolding of `LTL.IsNonMonitorable`. -/
lemma isNonMonitorable_def (L : Set (ℕ → α)) :
    IsNonMonitorable L = ∀ σ : List α, IsUglyPrefix L σ := rfl

/-- A property is existentially Pnueli–Zaks monitorable iff it admits at least one decisive finite
prefix (equivalently, it is `[]`-monitorable). -/
theorem isExistentiallyPZMonitorable_iff_exists_decisive (L : Set (ℕ → α)) :
    IsExistentiallyPZMonitorable L ↔ ∃ σ : List α, IsDecisivePrefix L σ := by
  constructor
  · rintro ⟨σ, τ, hdec⟩
    exact ⟨σ ++ τ, hdec⟩
  · rintro ⟨σ, hdec⟩
    exact ⟨[], σ, by simpa using hdec⟩

/-- Non-monitorable properties are the exact complement of `∃_PZ`. -/
theorem isNonMonitorable_iff_not_existentiallyPZMonitorable (L : Set (ℕ → α)) :
    IsNonMonitorable L ↔ ¬ IsExistentiallyPZMonitorable L := by
  simp only [IsNonMonitorable, IsUglyPrefix, IsExistentiallyPZMonitorable, not_exists]

/-- Every universally monitorable property is existentially monitorable (`∀_PZ ⊆ ∃_PZ`). -/
theorem IsUniversallyPZMonitorable.isExistentiallyPZMonitorable {L : Set (ℕ → α)}
    (h : IsUniversallyPZMonitorable L) : IsExistentiallyPZMonitorable L :=
  ⟨[], h []⟩

/-- Every safety property is universally Pnueli–Zaks monitorable (`Safe ⊆ ∀_PZ`). -/
theorem IsSafetyProperty.isUniversallyPZMonitorable {L : Set (ℕ → α)}
    (h : IsSafetyProperty L) : IsUniversallyPZMonitorable L := by
  intro σ
  by_cases hg : IsGoodPrefix L σ
  · exact IsDecisivePrefix.isMonitorableAt (Or.inl hg)
  · unfold IsGoodPrefix at hg
    push Not at hg
    obtain ⟨u, hu⟩ := hg
    obtain ⟨n, hbad⟩ := h (concat σ u) hu
    by_cases hle : n ≤ σ.length
    · refine ⟨[], ?_⟩
      rw [List.append_nil]
      right
      have htake : take (concat σ u) n = σ.take n := take_concat_of_le σ u hle
      rw [htake] at hbad
      have hsplit : σ.take n ++ σ.drop n = σ := List.take_append_drop n σ
      rw [← hsplit]
      exact hbad.append (σ.drop n)
    · have hge : σ.length ≤ n := Nat.le_of_not_le hle
      refine ⟨take u (n - σ.length), Or.inr ?_⟩
      have htake : take (concat σ u) n = σ ++ take u (n - σ.length) := by
        have hsum : σ.length + (n - σ.length) = n := Nat.add_sub_cancel' hge
        calc take (concat σ u) n
            = take (concat σ u) (σ.length + (n - σ.length)) := by rw [hsum]
          _ = take (concat σ u) σ.length ++ take (suffix (concat σ u) σ.length) (n - σ.length) :=
              take_add _ _ _
          _ = σ ++ take u (n - σ.length) := by rw [take_concat_length, suffix_concat_length]
      rwa [htake] at hbad

/-- Every co-safety property is universally Pnueli–Zaks monitorable (`CoSafe ⊆ ∀_PZ`). -/
theorem IsCoSafetyProperty.isUniversallyPZMonitorable {L : Set (ℕ → α)}
    (h : IsCoSafetyProperty L) : IsUniversallyPZMonitorable L := by
  intro σ
  by_cases hb : IsBadPrefix L σ
  · exact IsDecisivePrefix.isMonitorableAt (Or.inr hb)
  · unfold IsBadPrefix at hb
    push Not at hb
    obtain ⟨u, hu⟩ := hb
    obtain ⟨n, hgood⟩ := h (concat σ u) hu
    by_cases hle : n ≤ σ.length
    · refine ⟨[], ?_⟩
      rw [List.append_nil]
      left
      have htake : take (concat σ u) n = σ.take n := take_concat_of_le σ u hle
      rw [htake] at hgood
      have hsplit : σ.take n ++ σ.drop n = σ := List.take_append_drop n σ
      rw [← hsplit]
      exact hgood.append (σ.drop n)
    · have hge : σ.length ≤ n := Nat.le_of_not_le hle
      refine ⟨take u (n - σ.length), Or.inl ?_⟩
      have htake : take (concat σ u) n = σ ++ take u (n - σ.length) := by
        have hsum : σ.length + (n - σ.length) = n := Nat.add_sub_cancel' hge
        calc take (concat σ u) n
            = take (concat σ u) (σ.length + (n - σ.length)) := by rw [hsum]
          _ = take (concat σ u) σ.length ++ take (suffix (concat σ u) σ.length) (n - σ.length) :=
              take_add _ _ _
          _ = σ ++ take u (n - σ.length) := by rw [take_concat_length, suffix_concat_length]
      rwa [htake] at hgood

/-- Safety and co-safety are dual under language complementation. -/
theorem isSafetyProperty_compl_iff (L : Set (ℕ → α)) :
    IsSafetyProperty Lᶜ ↔ IsCoSafetyProperty L := by
  simp only [IsSafetyProperty, IsCoSafetyProperty, Set.mem_compl_iff, not_not,
    IsBadPrefix, IsGoodPrefix]

/-- `L` is universally monitorable iff its partial monitor never emits `giveUp`. -/
theorem isUniversallyPZMonitorable_iff_partialMonitor_ne_giveUp (L : Set (ℕ → α)) :
    IsUniversallyPZMonitorable L ↔ ∀ σ : List α, partialMonitor L σ ≠ .giveUp := by
  simp only [IsUniversallyPZMonitorable, ne_eq, partialMonitor_eq_giveUp_iff, IsUglyPrefix,
    not_not]

/-- `L` is non-monitorable iff its partial monitor emits `giveUp` on every finite trace. -/
theorem isNonMonitorable_iff_partialMonitor_eq_giveUp (L : Set (ℕ → α)) :
    IsNonMonitorable L ↔ ∀ σ : List α, partialMonitor L σ = .giveUp := by
  simp only [IsNonMonitorable, partialMonitor_eq_giveUp_iff]

/-- A property is strictly partially monitorable (`∃_PZ \ ∀_PZ`) iff its partial monitor has both
a trace where it does not give up and a trace where it gives up. -/
theorem exists_partialMonitor_eq_giveUp_and_ne_iff (L : Set (ℕ → α)) :
    (IsExistentiallyPZMonitorable L ∧ ¬ IsUniversallyPZMonitorable L) ↔
      (∃ σ : List α, partialMonitor L σ ≠ .giveUp) ∧
      (∃ σ : List α, partialMonitor L σ = .giveUp) := by
  simp only [IsExistentiallyPZMonitorable, IsUniversallyPZMonitorable, not_forall,
    ne_eq, partialMonitor_eq_giveUp_iff, IsUglyPrefix, not_not]

end Monitorability

/-! ### Bauer–Leucker–Schallhart Moore-machine synthesis and partial-monitor conversion -/

section MooreSynthesis

variable {α : Type u}

/-- Given NBAs `Apos` and `Aneg` recognizing complementary languages `L` and `Lᶜ`, construct the
three-valued synchronous product Moore machine from their determinized prefix DFAs `Apos.prefixDFA`
and `Aneg.prefixDFA`: output `⊤` when `q⁻ ∉ F⁻`, `⊥` when `q⁺ ∉ F⁺`, and `?` otherwise. -/
noncomputable def mooreMonitorOfNBAs {σ₁ σ₂ : Type v}
    (Apos : NBA α σ₁) (Aneg : NBA α σ₂) :
    TauCeti.DFAO α (Set σ₁ × Set σ₂) MonitorVerdict3 :=
  Apos.prefixDFA.prodDFAO Aneg.prefixDFA fun q₁ q₂ => by
    classical
    exact if q₂ ∉ Aneg.prefixDFA.accept then .tt
      else if q₁ ∉ Apos.prefixDFA.accept then .ff
      else .unknown

/-- Definitional unfolding of `LTL.mooreMonitorOfNBAs`. -/
lemma mooreMonitorOfNBAs_def {σ₁ σ₂ : Type v} (Apos : NBA α σ₁) (Aneg : NBA α σ₂) :
    mooreMonitorOfNBAs Apos Aneg =
      (Apos.prefixDFA.prodDFAO Aneg.prefixDFA fun q₁ q₂ => by
        classical
        exact if q₂ ∉ Aneg.prefixDFA.accept then .tt
          else if q₁ ∉ Apos.prefixDFA.accept then .ff
          else .unknown) := rfl

/-- Exactness of the Bauer–Leucker–Schallhart Moore-machine construction: whenever `Apos`
recognizes `L` and `Aneg` recognizes `Lᶜ`, `mooreMonitorOfNBAs Apos Aneg` computes
`standardMonitor L` on every finite trace `σ`. -/
theorem mooreMonitorOfNBAs_output_eval {σ₁ σ₂ : Type v}
    (Apos : NBA α σ₁) (Aneg : NBA α σ₂) {L : Set (ℕ → α)}
    (hpos : Apos.language = L) (hneg : Aneg.language = Lᶜ) (σ : List α) :
    (mooreMonitorOfNBAs Apos Aneg).output ((mooreMonitorOfNBAs Apos Aneg).eval σ) =
      standardMonitor L σ := by
  classical
  have hmem_pos : Apos.prefixDFA.eval σ ∈ Apos.prefixDFA.accept ↔ ¬ IsBadPrefix L σ := by
    change σ ∈ Apos.prefixDFA.accepts ↔ ¬ IsBadPrefix L σ
    rw [NBA.mem_accepts_prefixDFA_iff, hpos]
    constructor
    · rintro ⟨w, hwL, hpref⟩ hbad
      obtain ⟨u, rfl⟩ := (exists_concat_eq_iff σ w).mpr hpref
      exact hbad u hwL
    · intro hnb
      unfold IsBadPrefix at hnb
      push Not at hnb
      obtain ⟨u, hu⟩ := hnb
      exact ⟨concat σ u, hu, fun i hi => concat_get_of_lt hi⟩
  have hmem_neg : Aneg.prefixDFA.eval σ ∈ Aneg.prefixDFA.accept ↔ ¬ IsGoodPrefix L σ := by
    change σ ∈ Aneg.prefixDFA.accepts ↔ ¬ IsGoodPrefix L σ
    rw [NBA.mem_accepts_prefixDFA_iff, hneg]
    constructor
    · rintro ⟨w, hwLc, hpref⟩ hgood
      obtain ⟨u, rfl⟩ := (exists_concat_eq_iff σ w).mpr hpref
      exact hwLc (hgood u)
    · intro hng
      unfold IsGoodPrefix at hng
      push Not at hng
      obtain ⟨u, hu⟩ := hng
      exact ⟨concat σ u, hu, fun i hi => concat_get_of_lt hi⟩
  simp only [mooreMonitorOfNBAs, DFA.output_eval_prodDFAO, standardMonitor]
  by_cases hg : IsGoodPrefix L σ
  · have h2 : Aneg.prefixDFA.eval σ ∉ Aneg.prefixDFA.accept := fun h => hmem_neg.mp h hg
    simp [hg, h2]
  · have h2 : Aneg.prefixDFA.eval σ ∈ Aneg.prefixDFA.accept := hmem_neg.mpr hg
    by_cases hb : IsBadPrefix L σ
    · have h1 : Apos.prefixDFA.eval σ ∉ Apos.prefixDFA.accept := fun h => hmem_pos.mp h hb
      simp [hg, hb, h2, h1]
    · have h1 : Apos.prefixDFA.eval σ ∈ Apos.prefixDFA.accept := hmem_pos.mpr hb
      simp [hg, hb, h2, h1]

/-- Post-processing transformation from any three-valued Moore-machine monitor `M` to a four-valued
partial Moore-machine monitor: states with decisive output `{⊤, ⊥}` preserve their verdict;
inconclusive states that can reach a decisive state remain `?`; dead-end inconclusive states that
cannot reach any decisive state are relabeled to `χ` (`giveUp`). -/
noncomputable def toPartialMooreMonitor {σ : Type v}
    (M : TauCeti.DFAO α σ MonitorVerdict3) :
    TauCeti.DFAO α σ MonitorVerdict4 :=
  M.classifyByReachability MonitorVerdict3.decisiveSet MonitorVerdict3.toVerdict4 .unknown .giveUp

/-- Definitional unfolding of `LTL.toPartialMooreMonitor`. -/
lemma toPartialMooreMonitor_def {σ : Type v} (M : TauCeti.DFAO α σ MonitorVerdict3) :
    toPartialMooreMonitor M =
      M.classifyByReachability MonitorVerdict3.decisiveSet MonitorVerdict3.toVerdict4
        .unknown .giveUp := rfl

/-- Computable finite-state transformation from any finite three-valued Moore machine `M` over a
finite alphabet to its four-valued partial Moore machine via `M.backwardReachSet`. -/
def toPartialMooreMonitorComputable {σ : Type v} [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ MonitorVerdict3) :
    TauCeti.DFAO α σ MonitorVerdict4 :=
  M.classifyByBackwardReach MonitorVerdict3.isDecisive MonitorVerdict3.toVerdict4 .unknown .giveUp

/-- Definitional unfolding of `LTL.toPartialMooreMonitorComputable`. -/
lemma toPartialMooreMonitorComputable_def {σ : Type v} [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ MonitorVerdict3) :
    toPartialMooreMonitorComputable M =
      M.classifyByBackwardReach MonitorVerdict3.isDecisive MonitorVerdict3.toVerdict4
        .unknown .giveUp := rfl

/-- On any finite-state Moore machine over a finite alphabet, `toPartialMooreMonitorComputable M`
coincides identically with `toPartialMooreMonitor M`. -/
theorem toPartialMooreMonitorComputable_eq {σ : Type v} [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ MonitorVerdict3) :
    toPartialMooreMonitorComputable M = toPartialMooreMonitor M := by
  rw [toPartialMooreMonitorComputable_def, toPartialMooreMonitor_def,
    TauCeti.DFAO.classifyByBackwardReach_eq]
  have hset : {d : MonitorVerdict3 | d.isDecisive = true} = MonitorVerdict3.decisiveSet := by
    ext d
    exact MonitorVerdict3.isDecisive_eq_true_iff d
  rw [hset]

/-- Core correctness theorem for monitor-level partial monitoring: for *any* formalism-agnostic
three-valued Moore machine `M` implementing `standardMonitor L`, applying the reachability-based
transformation `toPartialMooreMonitor M` yields a four-valued Moore machine implementing
`partialMonitor L` on every finite trace `σ`. -/
theorem toPartialMooreMonitor_output_eval_eq_partialMonitor {σ : Type v}
    (M : TauCeti.DFAO α σ MonitorVerdict3) (L : Set (ℕ → α))
    (hM : ∀ w : List α, M.output (M.eval w) = standardMonitor L w) (w : List α) :
    (toPartialMooreMonitor M).output ((toPartialMooreMonitor M).eval w) = partialMonitor L w := by
  classical
  rw [toPartialMooreMonitor, TauCeti.DFAO.classifyByReachability_output_eval]
  have hw := hM w
  have hdec : M.output (M.eval w) ∈ MonitorVerdict3.decisiveSet ↔ IsDecisivePrefix L w := by
    rw [hw]
    exact standardMonitor_mem_decisiveSet_iff L w
  have hreach :
      (∃ u : List α, M.output (M.eval (w ++ u)) ∈ MonitorVerdict3.decisiveSet) ↔
        IsMonitorableAt L w := by
    constructor
    · rintro ⟨u, hu⟩
      rw [hM (w ++ u), standardMonitor_mem_decisiveSet_iff] at hu
      exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨u, by rw [hM (w ++ u), standardMonitor_mem_decisiveSet_iff]; exact hu⟩
  by_cases hg : IsGoodPrefix L w
  · have htt : M.output (M.eval w) = .tt := by
      rw [hw]
      exact (standardMonitor_eq_tt_iff L w).mpr hg
    simp [htt, partialMonitor, hg]
  · by_cases hb : IsBadPrefix L w
    · have hff : M.output (M.eval w) = .ff := by
        rw [hw]
        unfold standardMonitor
        simp [hg, hb]
      simp [hff, partialMonitor, hg, hb]
    · have hnd : M.output (M.eval w) ∉ MonitorVerdict3.decisiveSet := by
        rw [hdec]
        rintro (h | h)
        · exact hg h
        · exact hb h
      simp only [hnd, ↓reduceIte, partialMonitor, hg, hb]
      by_cases hm : IsMonitorableAt L w
      · have hpos : ∃ u : List α, M.output (M.eval (w ++ u)) ∈ MonitorVerdict3.decisiveSet :=
          hreach.mpr hm
        simp only [hpos, hm, ↓reduceIte]
      · have hneg : ¬ ∃ u : List α, M.output (M.eval (w ++ u)) ∈ MonitorVerdict3.decisiveSet :=
          mt hreach.mp hm
        simp only [hneg, hm, ↓reduceIte]

/-! ### Complete LTL-to-Moore and LTL-to-Partial-Moore synthesis -/

namespace Formula

/-- Three-valued finite-state Moore machine synthesized from an LTL formula `φ` via the
Bauer–Leucker–Schallhart product of determinized Vardi–Wolper prefix DFAs. -/
noncomputable def mooreMonitor {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) :
    TauCeti.DFAO α (Set (TableauState φ) × Set (TableauState φ.neg)) MonitorVerdict3 :=
  mooreMonitorOfNBAs (φ.toNBA val) (φ.neg.toNBA val)

/-- Definitional unfolding of `LTL.Formula.mooreMonitor`. -/
lemma mooreMonitor_def {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) :
    φ.mooreMonitor val = mooreMonitorOfNBAs (φ.toNBA val) (φ.neg.toNBA val) := rfl

/-- Exact correctness of the synthesized three-valued LTL Moore machine. -/
theorem mooreMonitor_output_eval {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) (σ : List α) :
    (φ.mooreMonitor val).output ((φ.mooreMonitor val).eval σ) =
      standardMonitor (language val φ) σ :=
  mooreMonitorOfNBAs_output_eval (φ.toNBA val) (φ.neg.toNBA val)
    (language_toNBA val φ) (by rw [language_toNBA, language_neg]) σ

/-- Four-valued finite-state partial Moore machine synthesized from an LTL formula `φ` by applying
reachability post-processing to `φ.mooreMonitor val`. -/
noncomputable def partialMooreMonitor {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) :
    TauCeti.DFAO α (Set (TableauState φ) × Set (TableauState φ.neg)) MonitorVerdict4 :=
  toPartialMooreMonitor (φ.mooreMonitor val)

/-- Definitional unfolding of `LTL.Formula.partialMooreMonitor`. -/
lemma partialMooreMonitor_def {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) :
    φ.partialMooreMonitor val = toPartialMooreMonitor (φ.mooreMonitor val) := rfl

/-- Exact correctness of the synthesized four-valued LTL partial Moore machine. -/
theorem partialMooreMonitor_output_eval {AP : Type u} [DecidableEq AP]
    (val : α → AP → Prop) (φ : Formula AP) (σ : List α) :
    (φ.partialMooreMonitor val).output ((φ.partialMooreMonitor val).eval σ) =
      partialMonitor (language val φ) σ :=
  toPartialMooreMonitor_output_eval_eq_partialMonitor
    (φ.mooreMonitor val) (language val φ) (mooreMonitor_output_eval val φ) σ

/-- Finiteness of the synthesized Moore-machine state space for any LTL formula `φ`. -/
theorem finite_mooreMonitor_states {AP : Type u} [DecidableEq AP] (φ : Formula AP) :
    Finite (Set (TableauState φ) × Set (TableauState φ.neg)) :=
  inferInstance

/-- Doubly-exponential upper bound on the number of states of the synthesized Moore machine
`φ.mooreMonitor val`: each prefix DFA has `2^{|Q|}` states with `|Q|` singly exponential in
`φ.size`. -/
theorem natCard_mooreMonitor_states_le {AP : Type u} [DecidableEq AP] (φ : Formula AP) :
    Nat.card (Set (TableauState φ) × Set (TableauState φ.neg)) ≤
      2 ^ (2 ^ (2 * φ.size) * (2 * φ.size + 1)) *
      2 ^ (2 ^ (2 * (1 + φ.size)) * (2 * (1 + φ.size) + 1)) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_set, Fintype.card_set]
  have h1 : Fintype.card (TableauState φ) ≤ 2 ^ (2 * φ.size) * (2 * φ.size + 1) :=
    card_tableauState_le φ
  have h2 : Fintype.card (TableauState φ.neg) ≤
      2 ^ (2 * (1 + φ.size)) * (2 * (1 + φ.size) + 1) := by
    simpa using card_tableauState_le φ.neg
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) h1) (Nat.pow_le_pow_right (by omega) h2)

end Formula

end MooreSynthesis

end LTL
