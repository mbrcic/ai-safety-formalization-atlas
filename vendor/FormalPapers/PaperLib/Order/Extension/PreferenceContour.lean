module

public import PaperLib.Order.Extension.LexicographicRefinement
public import Mathlib.Data.Real.Basic

/-!
# Preference Relations, Contour Sets, and Ordinal Utility Representations

This module develops complete and transitive binary preference relations on types and subsets,
their weak and strict upper and lower contour sets, preference-lower sets, and real-valued utility
representations together with invariance under strictly increasing transformations and ordinal
uniqueness on the utility range, built on Mathlib's `AntisymmRel`, `InvImage`, and
`Order.StrictPart`.

## Main declarations

- `Order.IsPreferenceRel`, `Order.IsPreferenceRelOn`: complete and transitive preference relations
  on a type or subset, bridged to `Std.Total`, `IsTrans`, `Std.Refl`, `IsPreorder`, `IsEquiv`, and
  `IsStrictWeakOrder`.
- `Order.upperContourSet`, `Order.lowerContourSet`, `Order.strictUpperContourSet`,
  `Order.strictLowerContourSet`, `Order.upperContourSetOn`, `Order.lowerContourSetOn`,
  `Order.IsPrefLowerSet`: weak, strict, and subset-restricted contour sets and preference-lower
  sets with converse duality, complement identities under totality, and relation/basepoint
  monotonicity.
- `Order.RepresentsPreference`, `Order.RepresentsPreferenceOn`: real-valued utility representations
  on a type or subset, with `StrictMonoOn` invariance, constant-shift invariance, and ordinal
  comparison and uniqueness theorems.

## References

* Dipankar Das, *Measurement of Trustworthiness of the Online Reviews*, arXiv:2210.00815 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

open Set

section PreferenceRelations

variable {X E : Type*}

/-- A binary relation $R$ on $X$ is a preference relation if it is complete
($\forall x, y,\, R(x, y) \vee R(y, x)$) and transitive
($\forall x, y, z,\, R(x, y) \to R(y, z) \to R(x, z)$). -/
def IsPreferenceRel (R : X → X → Prop) : Prop :=
  (∀ x y : X, R x y ∨ R y x) ∧ (∀ x y z : X, R x y → R y z → R x z)

/-- Definitional equality expanding `Order.IsPreferenceRel`. -/
lemma isPreferenceRel_def (R : X → X → Prop) :
    IsPreferenceRel R = ((∀ x y : X, R x y ∨ R y x) ∧ (∀ x y z : X, R x y → R y z → R x z)) := rfl

/-- Characterization of `Order.IsPreferenceRel` as completeness and transitivity. -/
@[simp, grind =] lemma isPreferenceRel_iff {R : X → X → Prop} :
    IsPreferenceRel R ↔ (∀ x y : X, R x y ∨ R y x) ∧ (∀ x y z : X, R x y → R y z → R x z) := Iff.rfl

/-- Completeness of a preference relation $R$ on $X$. -/
lemma IsPreferenceRel.complete {R : X → X → Prop} (hR : IsPreferenceRel R) (x y : X) :
    R x y ∨ R y x := hR.1 x y

/-- Transitivity of a preference relation $R$ on $X$. -/
lemma IsPreferenceRel.trans {R : X → X → Prop} (hR : IsPreferenceRel R) {x y z : X}
    (hxy : R x y) (hyz : R y z) : R x z := hR.2 x y z hxy hyz

/-- Reflexivity of a preference relation $R$ on $X$. -/
lemma IsPreferenceRel.refl {R : X → X → Prop} (hR : IsPreferenceRel R) (x : X) : R x x :=
  (hR.complete x x).elim id id

/-- Extraction of a `Std.Total` proof from a preference relation $R$. -/
lemma IsPreferenceRel.stdTotal {R : X → X → Prop} (hR : IsPreferenceRel R) : Std.Total R :=
  ⟨hR.complete⟩

/-- Extraction of an `IsTrans` proof from a preference relation $R$. -/
lemma IsPreferenceRel.isTrans {R : X → X → Prop} (hR : IsPreferenceRel R) : IsTrans X R :=
  ⟨fun _ _ _ ↦ hR.trans⟩

/-- Extraction of a `Std.Refl` proof from a preference relation $R$. -/
lemma IsPreferenceRel.stdRefl {R : X → X → Prop} (hR : IsPreferenceRel R) : Std.Refl R := ⟨hR.refl⟩

/-- Extraction of an `IsPreorder` proof from a preference relation $R$. -/
lemma IsPreferenceRel.isPreorder {R : X → X → Prop} (hR : IsPreferenceRel R) : IsPreorder X R :=
  have := hR.stdRefl
  have := hR.isTrans
  {}

/-- Every total and transitive binary relation is a preference relation. -/
lemma IsPreferenceRel.of_stdTotal_of_isTrans (R : X → X → Prop) [Std.Total R] [IsTrans X R] :
    IsPreferenceRel R := ⟨Std.Total.total, IsTrans.trans⟩

/-- A binary relation $R$ is a preference relation if and only if $R$ is total and transitive. -/
lemma isPreferenceRel_iff_stdTotal_and_isTrans {R : X → X → Prop} :
    IsPreferenceRel R ↔ Std.Total R ∧ IsTrans X R :=
  ⟨fun hR ↦ ⟨hR.stdTotal, hR.isTrans⟩, fun ⟨htot, htr⟩ ↦ ⟨htot.total, htr.trans⟩⟩

/-- A binary relation $R$ is a preference relation if and only if $R$ is a total preorder. -/
lemma isPreferenceRel_iff_isPreorder_and_stdTotal {R : X → X → Prop} :
    IsPreferenceRel R ↔ IsPreorder X R ∧ Std.Total R :=
  ⟨fun hR ↦ ⟨hR.isPreorder, hR.stdTotal⟩, fun ⟨hpre, htot⟩ ↦ ⟨htot.total, hpre.trans⟩⟩

/-- On any linearly ordered type, `(· ≤ ·)` is a preference relation. -/
lemma isPreferenceRel_le [LinearOrder X] : IsPreferenceRel (· ≤ · : X → X → Prop) :=
  IsPreferenceRel.of_stdTotal_of_isTrans (· ≤ ·)

/-- On any linearly ordered type, `(· ≥ ·)` is a preference relation. -/
lemma isPreferenceRel_ge [LinearOrder X] : IsPreferenceRel (· ≥ · : X → X → Prop) :=
  ⟨fun x y ↦ le_total y x, fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩

/-- Being a preference relation is invariant under `flip`. -/
@[grind =] lemma isPreferenceRel_flip_iff {R : X → X → Prop} :
    IsPreferenceRel (flip R) ↔ IsPreferenceRel R :=
  ⟨fun ⟨hc, ht⟩ ↦ ⟨fun x y ↦ hc y x, fun _ _ _ h₁ h₂ ↦ ht _ _ _ h₂ h₁⟩,
    fun ⟨hc, ht⟩ ↦ ⟨fun x y ↦ hc y x, fun _ _ _ h₁ h₂ ↦ ht _ _ _ h₂ h₁⟩⟩

/-- A binary relation $R$ on $E$ is a preference relation on a subset $S \subseteq E$ if it is
complete and transitive when restricted to elements of $S$. -/
def IsPreferenceRelOn (S : Set E) (R : E → E → Prop) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)

/-- Definitional equality expanding `Order.IsPreferenceRelOn`. -/
lemma isPreferenceRelOn_def (S : Set E) (R : E → E → Prop) :
    IsPreferenceRelOn S R = ((∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z)) := rfl

/-- Characterization of `Order.IsPreferenceRelOn` as completeness and transitivity on $S$. -/
@[simp, grind =] lemma isPreferenceRelOn_iff {S : Set E} {R : E → E → Prop} :
    IsPreferenceRelOn S R ↔
      (∀ x ∈ S, ∀ y ∈ S, R x y ∨ R y x) ∧ (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z) :=
  Iff.rfl

/-- Completeness of a subset-restricted preference relation on $S$. -/
lemma IsPreferenceRelOn.complete {S : Set E} {R : E → E → Prop} (hR : IsPreferenceRelOn S R)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : R x y ∨ R y x := hR.1 x hx y hy

/-- Transitivity of a subset-restricted preference relation on $S$. -/
lemma IsPreferenceRelOn.trans {S : Set E} {R : E → E → Prop} (hR : IsPreferenceRelOn S R)
    {x y z : E} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hxy : R x y) (hyz : R y z) : R x z :=
  hR.2 x hx y hy z hz hxy hyz

/-- Reflexivity of a subset-restricted preference relation on $S$. -/
lemma IsPreferenceRelOn.refl {S : Set E} {R : E → E → Prop} (hR : IsPreferenceRelOn S R)
    {x : E} (hx : x ∈ S) : R x x := (hR.complete hx hx).elim id id

/-- A relation $R$ is a preference relation on $S \subseteq E$ if and only if its pullback along
the subtype inclusion $S \hookrightarrow E$ is a preference relation on $S$. -/
lemma isPreferenceRelOn_iff_invImage_subtypeVal {S : Set E} {R : E → E → Prop} :
    IsPreferenceRelOn S R ↔ IsPreferenceRel (InvImage R (Subtype.val : S → E)) := by
  simp only [isPreferenceRelOn_iff, isPreferenceRel_iff, InvImage, Subtype.forall]

/-- Being a preference relation on $S$ is invariant under `flip`. -/
@[grind =] lemma isPreferenceRelOn_flip_iff {S : Set E} {R : E → E → Prop} :
    IsPreferenceRelOn S (flip R) ↔ IsPreferenceRelOn S R := by
  simp only [isPreferenceRelOn_iff_invImage_subtypeVal]
  exact isPreferenceRel_flip_iff (R := InvImage R (Subtype.val : S → E))

/-- On `Set.univ`, subset-restricted and global preference relations coincide. -/
@[simp high, grind =] lemma isPreferenceRelOn_univ {R : E → E → Prop} :
    IsPreferenceRelOn univ R ↔ IsPreferenceRel R := by
  simp only [isPreferenceRelOn_iff, isPreferenceRel_iff, mem_univ, forall_const]

/-- Every binary relation is vacuously a preference relation on the empty set. -/
@[simp high] lemma isPreferenceRelOn_empty (R : E → E → Prop) : IsPreferenceRelOn ∅ R :=
  ⟨fun _ hx ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩

/-- Preference relations on subsets restrict monotonically along $S_1 \subseteq S_2$. -/
lemma IsPreferenceRelOn.mono {S₁ S₂ : Set E} {R : E → E → Prop}
    (hR : IsPreferenceRelOn S₂ R) (hS : S₁ ⊆ S₂) : IsPreferenceRelOn S₁ R :=
  ⟨fun _ hx _ hy ↦ hR.complete (hS hx) (hS hy),
    fun _ hx _ hy _ hz ↦ hR.trans (hS hx) (hS hy) (hS hz)⟩

/-- Every global preference relation on $E$ restricts to a preference relation on any subset
$S \subseteq E$. -/
lemma IsPreferenceRel.isPreferenceRelOn {R : E → E → Prop} (hR : IsPreferenceRel R) (S : Set E) :
    IsPreferenceRelOn S R := (isPreferenceRelOn_univ.mpr hR).mono (subset_univ S)

/-- Reflexivity of the symmetric indifference relation of a preference relation $R$. -/
lemma IsPreferenceRel.antisymmRel_refl {R : X → X → Prop} (hR : IsPreferenceRel R) (x : X) :
    AntisymmRel R x x := ⟨hR.refl x, hR.refl x⟩

/-- Transitivity of the symmetric indifference relation of a preference relation $R$. -/
lemma IsPreferenceRel.antisymmRel_trans {R : X → X → Prop} (hR : IsPreferenceRel R) {x y z : X}
    (hxy : AntisymmRel R x y) (hyz : AntisymmRel R y z) : AntisymmRel R x z :=
  ⟨hR.trans hxy.1 hyz.1, hR.trans hyz.2 hxy.2⟩

/-- For a preference relation $R$, the indifference relation `AntisymmRel R` satisfies `IsEquiv`. -/
lemma IsPreferenceRel.isEquiv_antisymmRel {R : X → X → Prop} (hR : IsPreferenceRel R) :
    IsEquiv X (AntisymmRel R) := have := hR.stdRefl
  have := hR.isTrans
  {}

/-- For a preference relation $R$, the indifference relation `AntisymmRel R` is an equivalence
relation. -/
lemma IsPreferenceRel.equivalence_antisymmRel {R : X → X → Prop} (hR : IsPreferenceRel R) :
    Equivalence (AntisymmRel R) :=
  ⟨hR.antisymmRel_refl, fun h ↦ h.symm, fun h₁ h₂ ↦ hR.antisymmRel_trans h₁ h₂⟩

/-- For a preference relation $R$, its strict part is a strict weak order. -/
lemma IsPreferenceRel.isStrictWeakOrder_strictPart {R : X → X → Prop} (hR : IsPreferenceRel R) :
    IsStrictWeakOrder X (StrictPart R) := have := hR.isTrans
  have := hR.stdTotal
  inferInstance

/-- For a preference relation $R$, strict preference holds at $(x, y)$ iff $\neg R(y, x)$. -/
lemma IsPreferenceRel.strictPart_iff_not {R : X → X → Prop} (hR : IsPreferenceRel R) {x y : X} :
    StrictPart R x y ↔ ¬ R y x := have := hR.stdTotal
  strictPart_iff_not_swap

/-- For a preference relation $R$, strict preference fails at $(x, y)$ iff $R(y, x)$ holds. -/
lemma IsPreferenceRel.not_strictPart_iff {R : X → X → Prop} (hR : IsPreferenceRel R) {x y : X} :
    ¬ StrictPart R x y ↔ R y x := by rw [hR.strictPart_iff_not, not_not]

/-- Right mixed transitivity of strict preference with weak preference under `IsPreferenceRel`. -/
lemma IsPreferenceRel.strictPart_of_strictPart_of_rel {R : X → X → Prop} (hR : IsPreferenceRel R)
    {x y z : X} (hxy : StrictPart R x y) (hyz : R y z) : StrictPart R x z := have := hR.isTrans
  hxy.trans_rel hyz

/-- Left mixed transitivity of weak preference with strict preference under `IsPreferenceRel`. -/
lemma IsPreferenceRel.strictPart_of_rel_of_strictPart {R : X → X → Prop} (hR : IsPreferenceRel R)
    {x y z : X} (hxy : R x y) (hyz : StrictPart R y z) : StrictPart R x z := have := hR.isTrans
  StrictPart.of_rel_trans hxy hyz

/-- Transitivity of strict preference under `IsPreferenceRel`. -/
lemma IsPreferenceRel.strictPart_trans {R : X → X → Prop} (hR : IsPreferenceRel R)
    {x y z : X} (hxy : StrictPart R x y) (hyz : StrictPart R y z) : StrictPart R x z :=
  hR.strictPart_of_strictPart_of_rel hxy (strictPart_iff.mp hyz).1

end PreferenceRelations

section ContourSets

variable {X E : Type*}

/-- The upper contour set $U_R(x) = \{y \in X \mid R(y, x)\}$ of a binary relation $R$ at $x$. -/
def upperContourSet (R : X → X → Prop) (x : X) : Set X := {y : X | R y x}

/-- Definitional equality expanding `Order.upperContourSet`. -/
lemma upperContourSet_def (R : X → X → Prop) (x : X) : upperContourSet R x = {y : X | R y x} := rfl

/-- Membership in `Order.upperContourSet R x` holds if and only if $R(y, x)$. -/
@[simp, grind =] lemma mem_upperContourSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ upperContourSet R x ↔ R y x := Iff.rfl

/-- The lower contour set $L_R(x) = \{y \in X \mid R(x, y)\}$ of a binary relation $R$ at $x$. -/
def lowerContourSet (R : X → X → Prop) (x : X) : Set X := {y : X | R x y}

/-- Definitional equality expanding `Order.lowerContourSet`. -/
lemma lowerContourSet_def (R : X → X → Prop) (x : X) : lowerContourSet R x = {y : X | R x y} := rfl

/-- Membership in `Order.lowerContourSet R x` holds if and only if $R(x, y)$. -/
@[simp, grind =] lemma mem_lowerContourSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ lowerContourSet R x ↔ R x y := Iff.rfl

/-- The strict upper contour set $U_R^\circ(x) = \{y \in X \mid y \succ_R x\}$ of $R$ at $x$. -/
def strictUpperContourSet (R : X → X → Prop) (x : X) : Set X := {y : X | StrictPart R y x}

/-- Definitional equality expanding `Order.strictUpperContourSet`. -/
lemma strictUpperContourSet_def (R : X → X → Prop) (x : X) :
    strictUpperContourSet R x = {y : X | StrictPart R y x} := rfl

/-- Membership in `Order.strictUpperContourSet R x` holds if and only if `StrictPart R y x`. -/
@[simp, grind =] lemma mem_strictUpperContourSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ strictUpperContourSet R x ↔ StrictPart R y x := Iff.rfl

/-- The strict lower contour set $L_R^\circ(x) = \{y \in X \mid x \succ_R y\}$ of $R$ at $x$. -/
def strictLowerContourSet (R : X → X → Prop) (x : X) : Set X := {y : X | StrictPart R x y}

/-- Definitional equality expanding `Order.strictLowerContourSet`. -/
lemma strictLowerContourSet_def (R : X → X → Prop) (x : X) :
    strictLowerContourSet R x = {y : X | StrictPart R x y} := rfl

/-- Membership in `Order.strictLowerContourSet R x` holds if and only if `StrictPart R x y`. -/
@[simp, grind =] lemma mem_strictLowerContourSet_iff {R : X → X → Prop} {x y : X} :
    y ∈ strictLowerContourSet R x ↔ StrictPart R x y := Iff.rfl

/-- The restricted upper contour set $U_{R, S}(x) = \{y \in E \mid y \in S \wedge R(y, x)\}$ on
$S \subseteq E$. -/
def upperContourSetOn (S : Set E) (R : E → E → Prop) (x : E) : Set E := {y : E | y ∈ S ∧ R y x}

/-- Definitional equality expanding `Order.upperContourSetOn`. -/
lemma upperContourSetOn_def (S : Set E) (R : E → E → Prop) (x : E) :
    upperContourSetOn S R x = {y : E | y ∈ S ∧ R y x} := rfl

/-- Membership in `Order.upperContourSetOn S R x` holds if and only if $y \in S \wedge R(y, x)$. -/
@[simp, grind =] lemma mem_upperContourSetOn_iff {S : Set E} {R : E → E → Prop} {x y : E} :
    y ∈ upperContourSetOn S R x ↔ y ∈ S ∧ R y x := Iff.rfl

/-- The restricted lower contour set $L_{R, S}(x) = \{y \in E \mid y \in S \wedge R(x, y)\}$ on
$S \subseteq E$. -/
def lowerContourSetOn (S : Set E) (R : E → E → Prop) (x : E) : Set E := {y : E | y ∈ S ∧ R x y}

/-- Definitional equality expanding `Order.lowerContourSetOn`. -/
lemma lowerContourSetOn_def (S : Set E) (R : E → E → Prop) (x : E) :
    lowerContourSetOn S R x = {y : E | y ∈ S ∧ R x y} := rfl

/-- Membership in `Order.lowerContourSetOn S R x` holds if and only if $y \in S \wedge R(x, y)$. -/
@[simp, grind =] lemma mem_lowerContourSetOn_iff {S : Set E} {R : E → E → Prop} {x y : E} :
    y ∈ lowerContourSetOn S R x ↔ y ∈ S ∧ R x y := Iff.rfl

/-- Upper contour set of `flip R` equals the lower contour set of $R$. -/
@[simp, grind =] lemma upperContourSet_flip (R : X → X → Prop) (x : X) :
    upperContourSet (flip R) x = lowerContourSet R x := rfl

/-- Lower contour set of `flip R` equals the upper contour set of $R$. -/
@[simp, grind =] lemma lowerContourSet_flip (R : X → X → Prop) (x : X) :
    lowerContourSet (flip R) x = upperContourSet R x := rfl

/-- Strict upper contour set of `flip R` equals the strict lower contour set of $R$. -/
@[simp, grind =] lemma strictUpperContourSet_flip (R : X → X → Prop) (x : X) :
    strictUpperContourSet (flip R) x = strictLowerContourSet R x := rfl

/-- Strict lower contour set of `flip R` equals the strict upper contour set of $R$. -/
@[simp, grind =] lemma strictLowerContourSet_flip (R : X → X → Prop) (x : X) :
    strictLowerContourSet (flip R) x = strictUpperContourSet R x := rfl

/-- Restricted upper contour set of `flip R` equals the restricted lower contour set of $R$. -/
@[simp, grind =] lemma upperContourSetOn_flip (S : Set E) (R : E → E → Prop) (x : E) :
    upperContourSetOn S (flip R) x = lowerContourSetOn S R x := rfl

/-- Restricted lower contour set of `flip R` equals the restricted upper contour set of $R$. -/
@[simp, grind =] lemma lowerContourSetOn_flip (S : Set E) (R : E → E → Prop) (x : E) :
    lowerContourSetOn S (flip R) x = upperContourSetOn S R x := rfl

/-- Restricted upper contour set on $S$ equals $S \cap U_R(x)$. -/
lemma upperContourSetOn_eq_inter (S : Set E) (R : E → E → Prop) (x : E) :
    upperContourSetOn S R x = S ∩ upperContourSet R x := rfl

/-- Restricted lower contour set on $S$ equals $S \cap L_R(x)$. -/
lemma lowerContourSetOn_eq_inter (S : Set E) (R : E → E → Prop) (x : E) :
    lowerContourSetOn S R x = S ∩ lowerContourSet R x := rfl

/-- Restricted upper contour set on `Set.univ` equals the global upper contour set. -/
@[simp, grind =] lemma upperContourSetOn_univ (R : E → E → Prop) (x : E) :
    upperContourSetOn univ R x = upperContourSet R x := by
  ext y; simp only [mem_upperContourSetOn_iff, mem_univ, true_and, mem_upperContourSet_iff]

/-- Restricted lower contour set on `Set.univ` equals the global lower contour set. -/
@[simp, grind =] lemma lowerContourSetOn_univ (R : E → E → Prop) (x : E) :
    lowerContourSetOn univ R x = lowerContourSet R x := by
  ext y; simp only [mem_lowerContourSetOn_iff, mem_univ, true_and, mem_lowerContourSet_iff]

/-- Restricted upper contour set on the empty set is empty. -/
@[simp, grind =] lemma upperContourSetOn_empty (R : E → E → Prop) (x : E) :
    upperContourSetOn ∅ R x = ∅ := by
  ext y; simp only [mem_upperContourSetOn_iff, mem_empty_iff_false, false_and]

/-- Restricted lower contour set on the empty set is empty. -/
@[simp, grind =] lemma lowerContourSetOn_empty (R : E → E → Prop) (x : E) :
    lowerContourSetOn ∅ R x = ∅ := by
  ext y; simp only [mem_lowerContourSetOn_iff, mem_empty_iff_false, false_and]

/-- Monotonicity of the upper contour set in the binary relation $R$. -/
@[gcongr] lemma upperContourSet_mono {R₁ R₂ : X → X → Prop} (h : R₁ ≤ R₂) (x : X) :
    upperContourSet R₁ x ⊆ upperContourSet R₂ x := fun y hy ↦ h y x hy

/-- Monotonicity of the lower contour set in the binary relation $R$. -/
@[gcongr] lemma lowerContourSet_mono {R₁ R₂ : X → X → Prop} (h : R₁ ≤ R₂) (x : X) :
    lowerContourSet R₁ x ⊆ lowerContourSet R₂ x := fun y hy ↦ h x y hy

/-- Joint monotonicity of the restricted upper contour set in $(S, R)$. -/
@[gcongr] lemma upperContourSetOn_mono {S₁ S₂ : Set E} {R₁ R₂ : E → E → Prop} (hS : S₁ ⊆ S₂)
    (hR : R₁ ≤ R₂) (x : E) : upperContourSetOn S₁ R₁ x ⊆ upperContourSetOn S₂ R₂ x :=
  fun y hy ↦ ⟨hS hy.1, hR y x hy.2⟩

/-- Joint monotonicity of the restricted lower contour set in $(S, R)$. -/
@[gcongr] lemma lowerContourSetOn_mono {S₁ S₂ : Set E} {R₁ R₂ : E → E → Prop} (hS : S₁ ⊆ S₂)
    (hR : R₁ ≤ R₂) (x : E) : lowerContourSetOn S₁ R₁ x ⊆ lowerContourSetOn S₂ R₂ x :=
  fun y hy ↦ ⟨hS hy.1, hR x y hy.2⟩

/-- Upper contour set of `R₁ ⊓ R₂` equals the intersection of upper contour sets. -/
@[simp, grind =] lemma upperContourSet_inf (R₁ R₂ : X → X → Prop) (x : X) :
    upperContourSet (R₁ ⊓ R₂) x = upperContourSet R₁ x ∩ upperContourSet R₂ x := rfl

/-- Upper contour set of `R₁ ⊔ R₂` equals the union of upper contour sets. -/
@[simp, grind =] lemma upperContourSet_sup (R₁ R₂ : X → X → Prop) (x : X) :
    upperContourSet (R₁ ⊔ R₂) x = upperContourSet R₁ x ∪ upperContourSet R₂ x := rfl

/-- Lower contour set of `R₁ ⊓ R₂` equals the intersection of lower contour sets. -/
@[simp, grind =] lemma lowerContourSet_inf (R₁ R₂ : X → X → Prop) (x : X) :
    lowerContourSet (R₁ ⊓ R₂) x = lowerContourSet R₁ x ∩ lowerContourSet R₂ x := rfl

/-- Lower contour set of `R₁ ⊔ R₂` equals the union of lower contour sets. -/
@[simp, grind =] lemma lowerContourSet_sup (R₁ R₂ : X → X → Prop) (x : X) :
    lowerContourSet (R₁ ⊔ R₂) x = lowerContourSet R₁ x ∪ lowerContourSet R₂ x := rfl

/-- For every binary relation $R$, $L_R^\circ(x) \subseteq L_R(x)$. -/
lemma strictLowerContourSet_subset_lowerContourSet (R : X → X → Prop) (x : X) :
    strictLowerContourSet R x ⊆ lowerContourSet R x :=
  fun _ hy ↦ (strictPart_iff.mp (mem_strictLowerContourSet_iff.mp hy)).1

/-- For every binary relation $R$, $U_R^\circ(x) \subseteq U_R(x)$. -/
lemma strictUpperContourSet_subset_upperContourSet (R : X → X → Prop) (x : X) :
    strictUpperContourSet R x ⊆ upperContourSet R x :=
  fun _ hy ↦ (strictPart_iff.mp (mem_strictUpperContourSet_iff.mp hy)).1

/-- For any total binary relation $R$, $L_R^\circ(x)$ is the complement of $U_R(x)$. -/
lemma strictLowerContourSet_eq_compl_upperContourSet (R : X → X → Prop) [Std.Total R] (x : X) :
    strictLowerContourSet R x = (upperContourSet R x)ᶜ := by
  ext y
  simp only [mem_strictLowerContourSet_iff, mem_compl_iff, mem_upperContourSet_iff,
    strictPart_iff_not_swap]

/-- For any total binary relation $R$, $U_R^\circ(x)$ is the complement of $L_R(x)$. -/
lemma strictUpperContourSet_eq_compl_lowerContourSet (R : X → X → Prop) [Std.Total R] (x : X) :
    strictUpperContourSet R x = (lowerContourSet R x)ᶜ := by
  ext y
  simp only [mem_strictUpperContourSet_iff, mem_compl_iff, mem_lowerContourSet_iff,
    strictPart_iff_not_swap]

/-- For a preference relation $R$, $L_R^\circ(x)$ is the complement of $U_R(x)$. -/
lemma IsPreferenceRel.strictLowerContourSet_eq_compl_upperContourSet {R : X → X → Prop}
    (hR : IsPreferenceRel R) (x : X) :
    strictLowerContourSet R x = (upperContourSet R x)ᶜ := have := hR.stdTotal
  Order.strictLowerContourSet_eq_compl_upperContourSet R x

/-- For a preference relation $R$, $U_R^\circ(x)$ is the complement of $L_R(x)$. -/
lemma IsPreferenceRel.strictUpperContourSet_eq_compl_lowerContourSet {R : X → X → Prop}
    (hR : IsPreferenceRel R) (x : X) :
    strictUpperContourSet R x = (lowerContourSet R x)ᶜ := have := hR.stdTotal
  Order.strictUpperContourSet_eq_compl_lowerContourSet R x

/-- For a transitive binary relation $R$, $R(x, y)$ implies $U_R(x) \subseteq U_R(y)$. -/
lemma upperContourSet_subset_of_rel {R : X → X → Prop} [IsTrans X R] {x y : X} (hxy : R x y) :
    upperContourSet R x ⊆ upperContourSet R y := fun z hzx ↦ IsTrans.trans z x y hzx hxy

/-- For a transitive binary relation $R$, $R(x, y)$ implies $L_R(y) \subseteq L_R(x)$. -/
lemma lowerContourSet_subset_of_rel {R : X → X → Prop} [IsTrans X R] {x y : X} (hxy : R x y) :
    lowerContourSet R y ⊆ lowerContourSet R x := fun z hyz ↦ IsTrans.trans x y z hxy hyz

/-- For a transitive binary relation $R$, indifferent elements have equal upper contour sets. -/
lemma upperContourSet_eq_of_antisymmRel {R : X → X → Prop} [IsTrans X R] {x y : X}
    (hxy : AntisymmRel R x y) : upperContourSet R x = upperContourSet R y :=
  Subset.antisymm (upperContourSet_subset_of_rel hxy.1) (upperContourSet_subset_of_rel hxy.2)

/-- For a transitive binary relation $R$, indifferent elements have equal lower contour sets. -/
lemma lowerContourSet_eq_of_antisymmRel {R : X → X → Prop} [IsTrans X R] {x y : X}
    (hxy : AntisymmRel R x y) : lowerContourSet R x = lowerContourSet R y :=
  Subset.antisymm (lowerContourSet_subset_of_rel hxy.2) (lowerContourSet_subset_of_rel hxy.1)

/-- A subset $A \subseteq X$ is an $R$-lower set if $R(x, y)$ and $x \in A$ imply $y \in A$. -/
def IsPrefLowerSet (R : X → X → Prop) (A : Set X) : Prop := ∀ x y : X, R x y → x ∈ A → y ∈ A

/-- Definitional equality expanding `Order.IsPrefLowerSet`. -/
lemma isPrefLowerSet_def (R : X → X → Prop) (A : Set X) :
    IsPrefLowerSet R A = ∀ x y : X, R x y → x ∈ A → y ∈ A := rfl

/-- Characterization of `Order.IsPrefLowerSet` as downward closure under $R$. -/
@[simp, grind =] lemma isPrefLowerSet_iff {R : X → X → Prop} {A : Set X} :
    IsPrefLowerSet R A ↔ ∀ x y : X, R x y → x ∈ A → y ∈ A := Iff.rfl

/-- The empty set is an $R$-lower set for every binary relation $R$. -/
@[simp high] lemma isPrefLowerSet_empty (R : X → X → Prop) : IsPrefLowerSet R ∅ := fun _ _ _ hx ↦ hx

/-- The whole space `Set.univ` is an $R$-lower set for every binary relation $R$. -/
@[simp high] lemma isPrefLowerSet_univ (R : X → X → Prop) : IsPrefLowerSet R univ :=
  fun _ _ _ _ ↦ trivial

/-- The intersection of two $R$-lower sets is an $R$-lower set. -/
lemma IsPrefLowerSet.inter {R : X → X → Prop} {A B : Set X}
    (hA : IsPrefLowerSet R A) (hB : IsPrefLowerSet R B) : IsPrefLowerSet R (A ∩ B) :=
  fun x y hxy hx ↦ ⟨hA x y hxy hx.1, hB x y hxy hx.2⟩

/-- The union of two $R$-lower sets is an $R$-lower set. -/
lemma IsPrefLowerSet.union {R : X → X → Prop} {A B : Set X}
    (hA : IsPrefLowerSet R A) (hB : IsPrefLowerSet R B) : IsPrefLowerSet R (A ∪ B) :=
  fun x y hxy hx ↦ hx.imp (hA x y hxy) (hB x y hxy)

/-- For a transitive binary relation $R$, every weak lower contour set $L_R(a)$ is an $R$-lower
set. -/
lemma isPrefLowerSet_lowerContourSet (R : X → X → Prop) [IsTrans X R] (a : X) :
    IsPrefLowerSet R (lowerContourSet R a) := fun x y hxy hax ↦ IsTrans.trans a x y hax hxy

/-- For a transitive binary relation $R$, every strict lower contour set $L_R^\circ(b)$ is an
$R$-lower set. -/
lemma isPrefLowerSet_strictLowerContourSet (R : X → X → Prop) [IsTrans X R] (b : X) :
    IsPrefLowerSet R (strictLowerContourSet R b) := fun _ _ hxy hbx ↦ StrictPart.trans_rel hbx hxy

/-- For a transitive binary relation $R$, $b \succ_R a$ implies $L_R(a) \subseteq L_R^\circ(b)$. -/
lemma lowerContourSet_subset_strictLowerContourSet {R : X → X → Prop} [IsTrans X R] {a b : X}
    (hab : StrictPart R b a) : lowerContourSet R a ⊆ strictLowerContourSet R b :=
  fun _ hax ↦ hab.trans_rel hax

/-- For a preference relation $R$, every weak lower contour set $L_R(a)$ is an $R$-lower set. -/
lemma IsPreferenceRel.isPrefLowerSet_lowerContourSet {R : X → X → Prop} (hR : IsPreferenceRel R)
    (a : X) : IsPrefLowerSet R (lowerContourSet R a) := have := hR.isTrans
  Order.isPrefLowerSet_lowerContourSet R a

/-- For a preference relation $R$, every strict lower contour set $L_R^\circ(b)$ is an $R$-lower
set. -/
lemma IsPreferenceRel.isPrefLowerSet_strictLowerContourSet {R : X → X → Prop}
    (hR : IsPreferenceRel R) (b : X) : IsPrefLowerSet R (strictLowerContourSet R b) :=
  have := hR.isTrans
  Order.isPrefLowerSet_strictLowerContourSet R b

/-- For a preference relation $R$, $b \succ_R a$ implies $L_R(a) \subseteq L_R^\circ(b)$. -/
lemma IsPreferenceRel.lowerContourSet_subset_strictLowerContourSet_of_strictPart
    {R : X → X → Prop} (hR : IsPreferenceRel R) {a b : X} (hab : StrictPart R b a) :
    lowerContourSet R a ⊆ strictLowerContourSet R b := have := hR.isTrans
  Order.lowerContourSet_subset_strictLowerContourSet hab

end ContourSets

section UtilityRepresentations

variable {X E : Type*}

/-- A real-valued utility function $u : X \to \mathbb{R}$ represents a binary relation $R$ on $X$
if $R(x, y) \iff u(y) \le u(x)$ for all $x, y \in X$. -/
def RepresentsPreference (R : X → X → Prop) (u : X → ℝ) : Prop := ∀ x y : X, R x y ↔ u y ≤ u x

/-- Definitional equality expanding `Order.RepresentsPreference`. -/
lemma representsPreference_def (R : X → X → Prop) (u : X → ℝ) :
    RepresentsPreference R u = ∀ x y : X, R x y ↔ u y ≤ u x := rfl

/-- Characterization of `Order.RepresentsPreference` as $R(x, y) \iff u(y) \le u(x)$ for all
$x, y \in X$. -/
@[simp, grind =] lemma representsPreference_iff {R : X → X → Prop} {u : X → ℝ} :
    RepresentsPreference R u ↔ ∀ x y : X, R x y ↔ u y ≤ u x := Iff.rfl

/-- Every binary relation represented by a real-valued utility function is a preference relation. -/
lemma RepresentsPreference.isPreferenceRel {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsPreference R u) : IsPreferenceRel R := by
  refine ⟨fun x y ↦ ?_, fun x y z hxy hyz ↦ ?_⟩
  · rw [hu x y, hu y x]; exact le_total (u y) (u x)
  · rw [hu] at hxy hyz ⊢; exact hyz.trans hxy

/-- Under a utility representation $u$, indifference holds at $(x, y)$ iff $u(x) = u(y)$. -/
lemma RepresentsPreference.antisymmRel_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsPreference R u) {x y : X} : AntisymmRel R x y ↔ u x = u y := by
  simp only [AntisymmRel, hu x y, hu y x]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Under a utility representation $u$, strict preference holds at $(x, y)$ iff $u(y) < u(x)$. -/
lemma RepresentsPreference.strictPart_iff {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsPreference R u) {x y : X} : StrictPart R x y ↔ u y < u x := by
  simp only [Order.strictPart_iff, hu x y, hu y x, not_le]
  exact ⟨fun ⟨_, h₂⟩ ↦ h₂, fun h ↦ ⟨h.le, h⟩⟩

/-- A function $u$ represents `flip R` if and only if $-u$ represents $R$. -/
@[grind =] lemma representsPreference_flip_iff {R : X → X → Prop} {u : X → ℝ} :
    RepresentsPreference (flip R) u ↔ RepresentsPreference R (-u) := by
  simp only [representsPreference_iff, flip, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨fun h x y ↦ h y x, fun h x y ↦ h y x⟩

/-- Post-composition with $g : \mathbb{R} \to \mathbb{R}$ strictly monotone on $\mathrm{range}(u)$
preserves utility representation in both directions. -/
lemma _root_.StrictMonoOn.representsPreference_comp_iff {R : X → X → Prop} {u : X → ℝ} {g : ℝ → ℝ}
    (hg : StrictMonoOn g (range u)) :
    RepresentsPreference R (g ∘ u) ↔ RepresentsPreference R u := by
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ ?_
  simp only [Function.comp_apply, hg.le_iff_le (mem_range_self y) (mem_range_self x)]

/-- Post-composition with a strictly monotone $g : \mathbb{R} \to \mathbb{R}$ preserves utility
representation in both directions. -/
lemma _root_.StrictMono.representsPreference_comp_iff {R : X → X → Prop} {u : X → ℝ} {g : ℝ → ℝ}
    (hg : StrictMono g) : RepresentsPreference R (g ∘ u) ↔ RepresentsPreference R u :=
  (hg.strictMonoOn (range u)).representsPreference_comp_iff

/-- Post-composing a representing utility $u$ with $g$ strictly monotone on $\mathrm{range}(u)$
yields a representing utility for $R$. -/
lemma RepresentsPreference.comp_strictMonoOn {R : X → X → Prop} {u : X → ℝ} {g : ℝ → ℝ}
    (hu : RepresentsPreference R u) (hg : StrictMonoOn g (range u)) :
    RepresentsPreference R (g ∘ u) := hg.representsPreference_comp_iff.mpr hu

/-- Post-composing a representing utility $u$ with a strictly monotone map $g : \mathbb{R} \to
\mathbb{R}$ yields a representing utility for $R$. -/
lemma RepresentsPreference.comp_strictMono {R : X → X → Prop} {u : X → ℝ} {g : ℝ → ℝ}
    (hu : RepresentsPreference R u) (hg : StrictMono g) :
    RepresentsPreference R (g ∘ u) := hg.representsPreference_comp_iff.mpr hu

/-- Subtracting a real constant from a representing utility preserves `RepresentsPreference`. -/
lemma RepresentsPreference.sub_const {R : X → X → Prop} {u : X → ℝ}
    (hu : RepresentsPreference R u) (c : ℝ) : RepresentsPreference R (fun x ↦ u x - c) := by
  intro x y; rw [hu x y, sub_le_sub_iff_right]

/-- Any two utility functions representing the same relation $R$ induce the same weak order on
$X$. -/
lemma RepresentsPreference.le_iff_le {R : X → X → Prop} {u v : X → ℝ}
    (hu : RepresentsPreference R u) (hv : RepresentsPreference R v) (x y : X) :
    u x ≤ u y ↔ v x ≤ v y := (hu y x).symm.trans (hv y x)

/-- Any two utility functions representing the same relation $R$ induce the same strict order on
$X$. -/
lemma RepresentsPreference.lt_iff_lt {R : X → X → Prop} {u v : X → ℝ}
    (hu : RepresentsPreference R u) (hv : RepresentsPreference R v) (x y : X) :
    u x < u y ↔ v x < v y := (hu.strictPart_iff (x := y) (y := x)).symm.trans hv.strictPart_iff

/-- Any two utility functions representing the same relation $R$ have the same level sets on $X$. -/
lemma RepresentsPreference.eq_iff_eq {R : X → X → Prop} {u v : X → ℝ}
    (hu : RepresentsPreference R u) (hv : RepresentsPreference R v) (x y : X) :
    u x = u y ↔ v x = v y := (hu.antisymmRel_iff (x := x) (y := y)).symm.trans hv.antisymmRel_iff

/-- Ordinal uniqueness of utility representations: if $u, v : X \to \mathbb{R}$ both represent $R$,
then there exists $g : \mathbb{R} \to \mathbb{R}$ strictly monotone on $\mathrm{range}(u)$ such
that $v = g \circ u$. -/
theorem RepresentsPreference.exists_strictMonoOn_range_comp_eq {R : X → X → Prop} {u v : X → ℝ}
    (hu : RepresentsPreference R u) (hv : RepresentsPreference R v) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (range u) ∧ v = g ∘ u := by
  classical
  let g : ℝ → ℝ := fun t ↦ if ht : t ∈ range u then v ht.choose else 0
  refine ⟨g, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hlt
    have hx : u x ∈ range u := ⟨x, rfl⟩
    have hy : u y ∈ range u := ⟨y, rfl⟩
    have hgx : g (u x) = v x := by
      simp only [g, hx, ↓reduceDIte]
      exact (hu.eq_iff_eq hv hx.choose x).mp hx.choose_spec
    have hgy : g (u y) = v y := by
      simp only [g, hy, ↓reduceDIte]
      exact (hu.eq_iff_eq hv hy.choose y).mp hy.choose_spec
    rw [hgx, hgy]
    exact (hu.lt_iff_lt hv x y).mp hlt
  · ext x
    have hx : u x ∈ range u := ⟨x, rfl⟩
    simp only [Function.comp_apply, g, hx, ↓reduceDIte]
    exact ((hu.eq_iff_eq hv hx.choose x).mp hx.choose_spec).symm

/-- A utility function $u : E \to \mathbb{R}$ represents a binary relation $R$ on a subset
$S \subseteq E$ if $R(x, y) \iff u(y) \le u(x)$ for all $x, y \in S$. -/
def RepresentsPreferenceOn (S : Set E) (R : E → E → Prop) (u : E → ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, R x y ↔ u y ≤ u x

/-- Definitional equality expanding `Order.RepresentsPreferenceOn`. -/
lemma representsPreferenceOn_def (S : Set E) (R : E → E → Prop) (u : E → ℝ) :
    RepresentsPreferenceOn S R u = ∀ x ∈ S, ∀ y ∈ S, R x y ↔ u y ≤ u x := rfl

/-- Characterization of `Order.RepresentsPreferenceOn` as $R(x, y) \iff u(y) \le u(x)$ for all
$x, y \in S$. -/
@[simp, grind =] lemma representsPreferenceOn_iff {S : Set E} {R : E → E → Prop} {u : E → ℝ} :
    RepresentsPreferenceOn S R u ↔ ∀ x ∈ S, ∀ y ∈ S, R x y ↔ u y ≤ u x := Iff.rfl

/-- On `Set.univ`, subset-restricted and global utility representations coincide. -/
@[simp high, grind =] lemma representsPreferenceOn_univ {R : E → E → Prop} {u : E → ℝ} :
    RepresentsPreferenceOn univ R u ↔ RepresentsPreference R u := by
  simp only [representsPreferenceOn_iff, representsPreference_iff, mem_univ, forall_const]

/-- Every function vacuously represents any relation on the empty set. -/
@[simp high] lemma representsPreferenceOn_empty (R : E → E → Prop) (u : E → ℝ) :
    RepresentsPreferenceOn ∅ R u := fun _ hx ↦ False.elim hx

/-- A function $u$ represents $R$ on $S \subseteq E$ if and only if $u|_S$ represents the pullback
relation on the subtype $S$. -/
lemma representsPreferenceOn_iff_invImage_subtypeVal {S : Set E} {R : E → E → Prop} {u : E → ℝ} :
    RepresentsPreferenceOn S R u ↔
      RepresentsPreference (InvImage R (Subtype.val : S → E)) (fun x : S ↦ u x.val) := by
  simp only [representsPreferenceOn_iff, representsPreference_iff, InvImage, Subtype.forall]

/-- Every relation represented on $S \subseteq E$ by a real-valued utility is a preference relation
on $S$. -/
lemma RepresentsPreferenceOn.isPreferenceRelOn {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) : IsPreferenceRelOn S R := by
  rw [isPreferenceRelOn_iff_invImage_subtypeVal]
  exact (representsPreferenceOn_iff_invImage_subtypeVal.mp hu).isPreferenceRel

/-- Under `RepresentsPreferenceOn S R u`, indifference on $S$ coincides with equality of utility
values. -/
lemma RepresentsPreferenceOn.antisymmRel_iff {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    AntisymmRel R x y ↔ u x = u y :=
  (representsPreferenceOn_iff_invImage_subtypeVal.mp hu).antisymmRel_iff
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)

/-- Under `RepresentsPreferenceOn S R u`, strict preference on $S$ coincides with $u(y) < u(x)$. -/
lemma RepresentsPreferenceOn.strictPart_iff {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    StrictPart R x y ↔ u y < u x :=
  (representsPreferenceOn_iff_invImage_subtypeVal.mp hu).strictPart_iff
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)

/-- A function $u$ represents `flip R` on $S$ if and only if $-u$ represents $R$ on $S$. -/
@[grind =] lemma representsPreferenceOn_flip_iff {S : Set E} {R : E → E → Prop} {u : E → ℝ} :
    RepresentsPreferenceOn S (flip R) u ↔ RepresentsPreferenceOn S R (-u) := by
  simp only [representsPreferenceOn_iff, flip, Pi.neg_apply, neg_le_neg_iff]
  exact ⟨fun h x hx y hy ↦ h y hy x hx, fun h x hx y hy ↦ h y hy x hx⟩

/-- Post-composition with $g : \mathbb{R} \to \mathbb{R}$ strictly monotone on $u '' S$ preserves
`RepresentsPreferenceOn` in both directions. -/
lemma _root_.StrictMonoOn.representsPreferenceOn_comp_iff {S : Set E} {R : E → E → Prop}
    {u : E → ℝ} {g : ℝ → ℝ} (hg : StrictMonoOn g (u '' S)) :
    RepresentsPreferenceOn S R (g ∘ u) ↔ RepresentsPreferenceOn S R u := by
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  simp only [Function.comp_apply, hg.le_iff_le (mem_image_of_mem u hy) (mem_image_of_mem u hx)]

/-- Post-composition with a strictly monotone $g : \mathbb{R} \to \mathbb{R}$ preserves
`RepresentsPreferenceOn` in both directions. -/
lemma _root_.StrictMono.representsPreferenceOn_comp_iff {S : Set E} {R : E → E → Prop}
    {u : E → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) :
    RepresentsPreferenceOn S R (g ∘ u) ↔ RepresentsPreferenceOn S R u :=
  (hg.strictMonoOn (u '' S)).representsPreferenceOn_comp_iff

/-- Post-composing a subset utility representation $u$ with $g$ strictly monotone on $u '' S$
yields a subset utility representation on $S$. -/
lemma RepresentsPreferenceOn.comp_strictMonoOn {S : Set E} {R : E → E → Prop}
    {u : E → ℝ} {g : ℝ → ℝ} (hu : RepresentsPreferenceOn S R u) (hg : StrictMonoOn g (u '' S)) :
    RepresentsPreferenceOn S R (g ∘ u) := hg.representsPreferenceOn_comp_iff.mpr hu

/-- Post-composing a subset utility representation $u$ with a strictly monotone map $g$ yields a
subset utility representation on $S$. -/
lemma RepresentsPreferenceOn.comp_strictMono {S : Set E} {R : E → E → Prop}
    {u : E → ℝ} {g : ℝ → ℝ} (hu : RepresentsPreferenceOn S R u) (hg : StrictMono g) :
    RepresentsPreferenceOn S R (g ∘ u) := hg.representsPreferenceOn_comp_iff.mpr hu

/-- Subtracting a real constant preserves `RepresentsPreferenceOn`. -/
lemma RepresentsPreferenceOn.sub_const {S : Set E} {R : E → E → Prop} {u : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (c : ℝ) :
    RepresentsPreferenceOn S R (fun x ↦ u x - c) := by
  intro x hx y hy; rw [hu x hx y hy, sub_le_sub_iff_right]

/-- Any two utilities representing $R$ on $S$ induce the same weak order on $S$. -/
lemma RepresentsPreferenceOn.le_iff_le {S : Set E} {R : E → E → Prop} {u v : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hv : RepresentsPreferenceOn S R v)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    u x ≤ u y ↔ v x ≤ v y := (hu y hy x hx).symm.trans (hv y hy x hx)

/-- Any two utilities representing $R$ on $S$ induce the same strict order on $S$. -/
lemma RepresentsPreferenceOn.lt_iff_lt {S : Set E} {R : E → E → Prop} {u v : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hv : RepresentsPreferenceOn S R v)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    u x < u y ↔ v x < v y := (hu.strictPart_iff hy hx).symm.trans (hv.strictPart_iff hy hx)

/-- Any two utilities representing $R$ on $S$ have the same level sets on $S$. -/
lemma RepresentsPreferenceOn.eq_iff_eq {S : Set E} {R : E → E → Prop} {u v : E → ℝ}
    (hu : RepresentsPreferenceOn S R u) (hv : RepresentsPreferenceOn S R v)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    u x = u y ↔ v x = v y := (hu.antisymmRel_iff hx hy).symm.trans (hv.antisymmRel_iff hx hy)

/-- Ordinal uniqueness on a subset: if $u, v : E \to \mathbb{R}$ both represent $R$ on $S$, then
there exists $g : \mathbb{R} \to \mathbb{R}$ strictly monotone on $u '' S$ such that
$v(x) = g(u(x))$ for every $x \in S$. -/
theorem RepresentsPreferenceOn.exists_strictMonoOn_image_comp_eq {S : Set E} {R : E → E → Prop}
    {u v : E → ℝ} (hu : RepresentsPreferenceOn S R u) (hv : RepresentsPreferenceOn S R v) :
    ∃ g : ℝ → ℝ, StrictMonoOn g (u '' S) ∧ ∀ x ∈ S, v x = g (u x) := by
  have hu' := representsPreferenceOn_iff_invImage_subtypeVal.mp hu
  have hv' := representsPreferenceOn_iff_invImage_subtypeVal.mp hv
  obtain ⟨g, hg_mono, hgv⟩ := hu'.exists_strictMonoOn_range_comp_eq hv'
  have hrange : range (fun x : S ↦ u x.val) = u '' S := by
    ext t
    exact ⟨fun ⟨⟨x, hx⟩, h⟩ ↦ ⟨x, hx, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨⟨x, hx⟩, h⟩⟩
  exact ⟨g, hrange ▸ hg_mono, fun x hx ↦ congr_fun hgv ⟨x, hx⟩⟩

end UtilityRepresentations

section ConcreteWitnesses

/-- Joint positive and non-tautology witness on $\mathbb{R}$ for `RepresentsPreference`,
`IsPreferenceRel`, `StrictPart`, `AntisymmRel`, and `IsPrefLowerSet`. -/
theorem exists_preferenceContour_witness_on_real :
    ∃ R : ℝ → ℝ → Prop, RepresentsPreference R id ∧ IsPreferenceRel R ∧
      StrictPart R 1 0 ∧ ¬ StrictPart R 0 1 ∧ ¬ AntisymmRel R 1 0 ∧
      IsPrefLowerSet R (Iic 0) ∧ ¬ IsPrefLowerSet R (Ici 0) ∧
      ¬ RepresentsPreference R Neg.neg := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y ≤ x
  have hrep : RepresentsPreference R id := fun _ _ ↦ Iff.rfl
  have hpref : IsPreferenceRel R := hrep.isPreferenceRel
  refine ⟨R, hrep, hpref, ?_, ?_, ?_, hpref.isPrefLowerSet_lowerContourSet 0, ?_, ?_⟩
  · rw [hrep.strictPart_iff]; exact zero_lt_one
  · rw [hrep.strictPart_iff]; exact not_lt.mpr zero_le_one
  · rw [hrep.antisymmRel_iff]; exact one_ne_zero
  · intro h
    have hneg : (-1 : ℝ) < 0 := neg_neg_of_pos zero_lt_one
    exact not_le_of_gt hneg (h 0 (-1) hneg.le (Set.mem_Ici.2 le_rfl))
  · intro h
    have hle : -(0 : ℝ) ≤ -(1 : ℝ) := (h 1 0).mp zero_le_one
    rw [neg_zero] at hle
    exact not_le_of_gt (neg_neg_of_pos zero_lt_one) hle

/-- Positive and non-tautology witness on $[0, \infty) \subset \mathbb{R}$ for
`RepresentsPreferenceOn` and `IsPreferenceRelOn`. -/
theorem exists_preferenceContourOn_witness_on_Ici :
    ∃ R : ℝ → ℝ → Prop, RepresentsPreferenceOn (Ici (0 : ℝ)) R id ∧
      IsPreferenceRelOn (Ici (0 : ℝ)) R ∧
      ¬ RepresentsPreferenceOn (Ici (0 : ℝ)) R Neg.neg := by
  let R : ℝ → ℝ → Prop := fun x y ↦ y ≤ x
  have hrep : RepresentsPreferenceOn (Ici (0 : ℝ)) R id := fun _ _ _ _ ↦ Iff.rfl
  refine ⟨R, hrep, hrep.isPreferenceRelOn, fun h ↦ ?_⟩
  have hle : -(0 : ℝ) ≤ -(1 : ℝ) := (h 1 (Set.mem_Ici.2 zero_le_one) 0 (Set.mem_Ici.2 le_rfl)).mp zero_le_one
  rw [neg_zero] at hle
  exact not_le_of_gt (neg_neg_of_pos zero_lt_one) hle

/-- Negative witness on $\mathbb{R}$ and $[0, \infty)$ showing that strict real inequality fails
both `IsPreferenceRel` and `IsPreferenceRelOn`. -/
theorem exists_not_isPreferenceRel_and_not_isPreferenceRelOn :
    ∃ R : ℝ → ℝ → Prop, ¬ IsPreferenceRel R ∧ ¬ IsPreferenceRelOn (Ici (0 : ℝ)) R :=
  ⟨fun x y ↦ y < x, fun h ↦ lt_irrefl (0 : ℝ) (h.refl 0),
    fun h ↦ lt_irrefl (0 : ℝ) (h.refl ((Set.mem_Ici.2 le_rfl) : (0 : ℝ) ∈ Ici 0))⟩

end ConcreteWitnesses

end Order
