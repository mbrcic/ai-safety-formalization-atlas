module

public import Mathlib.Order.Antisymmetrization

/-!
# Lexicographic Refinement of Binary Relations

This module develops strict parts of binary relations and binary or list-iterated lexicographic
relation refinements built over Mathlib's symmetric equivalence part `AntisymmRel`, proving that
refinement forms an idempotent monoid on binary relations and preserves reflexivity, transitivity,
totality, and joint antisymmetry, together with unbundled order-class instances and separation
witnesses on `ℕ × ℕ`.

## Main declarations

- `Order.StrictPart`: the asymmetric strict part $r(x, y) \wedge \neg r(y, x)$ of a binary relation
  $r$, equipped with `Std.Irrefl`, `Std.Asymm`, `IsTrans`, `IsStrictOrder`, and `IsStrictWeakOrder`
  instances.
- `Order.RefinedRel`: binary lexicographic refinement of a relation $r_1$ by a secondary relation
  $r_2$, forming an idempotent monoid on binary relations with identity `fun _ _ ↦ True`.
- `Order.RefinedRelList`: iterated lexicographic refinement of a finite list of binary relations,
  compatible with list concatenation and preserving reflexivity, transitivity, totality, and joint
  antisymmetry.

## References

* Jaime Cesar dos Santos Filho, *Regular orders for triangular fuzzy numbers and the Weak Law of
  Trichotomy*, arXiv:2504.21001 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Order

section StrictPart

variable {α : Type*}

/-- The strict part $\mathrm{strict}(r)(x, y) :\Longleftrightarrow r(x, y) \wedge \neg r(y, x)$ of
a binary relation $r$ on $\alpha$. -/
def StrictPart (r : α → α → Prop) (x y : α) : Prop :=
  r x y ∧ ¬ r y x

/-- Definitional equality expanding `Order.StrictPart`. -/
lemma strictPart_def (r : α → α → Prop) (x y : α) :
    StrictPart r x y = (r x y ∧ ¬ r y x) :=
  rfl

/-- Characterization of `Order.StrictPart`: `StrictPart r x y` holds if and only if
$r(x, y) \wedge \neg r(y, x)$. -/
@[simp, grind =]
lemma strictPart_iff {r : α → α → Prop} {x y : α} :
    StrictPart r x y ↔ r x y ∧ ¬ r y x :=
  Iff.rfl

/-- For any binary relation $r$, the strict part holds at $(x, y)$ if and only if $r(x, y)$ holds
and the symmetric equivalence part fails at $(x, y)$. -/
theorem strictPart_iff_and_not_antisymmRel {r : α → α → Prop} {x y : α} :
    StrictPart r x y ↔ r x y ∧ ¬ AntisymmRel r x y := by
  simp only [StrictPart, AntisymmRel, not_and]
  exact ⟨fun ⟨hxy, hnyx⟩ ↦ ⟨hxy, fun _ ↦ hnyx⟩, fun ⟨hxy, h⟩ ↦ ⟨hxy, h hxy⟩⟩

/-- For any binary relation $r$, $r(x, y)$ holds if and only if either the strict part or the
symmetric equivalence part of $r$ holds at $(x, y)$. -/
theorem rel_iff_strictPart_or_antisymmRel {r : α → α → Prop} {x y : α} :
    r x y ↔ StrictPart r x y ∨ AntisymmRel r x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  by_cases hyx : r y x
  · exact Or.inr ⟨h, hyx⟩
  · exact Or.inl ⟨h, hyx⟩

/-- Any pair $(x, y)$ related by $r(x, y)$ satisfies either the strict part or the symmetric
equivalence part of $r$. -/
theorem strictPart_or_antisymmRel_of_rel {r : α → α → Prop} {x y : α} (h : r x y) :
    StrictPart r x y ∨ AntisymmRel r x y :=
  rel_iff_strictPart_or_antisymmRel.mp h

/-- The strict part of any binary relation $r$ is irreflexive. -/
theorem strictPart_irrefl (r : α → α → Prop) (x : α) : ¬ StrictPart r x x :=
  fun h ↦ h.2 h.1

/-- The strict part of any binary relation $r$ carries a `Std.Irrefl` instance. -/
instance instIrreflStrictPart (r : α → α → Prop) : Std.Irrefl (StrictPart r) where
  irrefl := strictPart_irrefl r

/-- The strict part of any binary relation $r$ is asymmetric. -/
theorem strictPart_asymm {r : α → α → Prop} {x y : α} (h : StrictPart r x y) :
    ¬ StrictPart r y x :=
  fun hyx ↦ h.2 hyx.1

/-- The strict part of any binary relation $r$ carries a `Std.Asymm` instance. -/
instance instAsymmStrictPart (r : α → α → Prop) : Std.Asymm (StrictPart r) where
  asymm _ _ := strictPart_asymm

/-- If a binary relation $r$ is asymmetric, then its strict part equals $r$. -/
theorem strictPart_eq_self (r : α → α → Prop) [Std.Asymm r] : StrictPart r = r := by
  ext x y
  exact ⟨And.left, fun h ↦ ⟨h, Std.Asymm.asymm x y h⟩⟩

/-- Taking the strict part of a binary relation is idempotent. -/
@[simp, grind =]
theorem strictPart_idem (r : α → α → Prop) : StrictPart (StrictPart r) = StrictPart r :=
  strictPart_eq_self (StrictPart r)

/-- The symmetric equivalence part of the strict part of any binary relation is empty. -/
@[simp]
theorem not_antisymmRel_strictPart (r : α → α → Prop) (x y : α) :
    ¬ AntisymmRel (StrictPart r) x y :=
  fun ⟨hxy, hyx⟩ ↦ strictPart_asymm hxy hyx

/-- Taking the strict part commutes with `flip`. -/
@[simp, grind =]
theorem strictPart_flip (r : α → α → Prop) : StrictPart (flip r) = flip (StrictPart r) :=
  rfl

/-- On a preordered type, the strict part of `(· ≤ ·)` coincides with `(· < ·)`. -/
@[simp, grind =]
theorem strictPart_le [Preorder α] : StrictPart (· ≤ · : α → α → Prop) = (· < ·) := by
  ext x y
  exact lt_iff_le_not_ge.symm

/-- On a preordered type, the strict part of `(· ≥ ·)` coincides with `(· > ·)`. -/
@[grind =]
theorem strictPart_ge [Preorder α] : StrictPart (· ≥ · : α → α → Prop) = (· > ·) := by
  ext x y
  exact lt_iff_le_not_ge.symm

/-- Right compatibility of the strict part of $r$ with $r$ when $r$ is transitive. -/
theorem StrictPart.trans_rel {r : α → α → Prop} [IsTrans α r] {x y z : α}
    (hxy : StrictPart r x y) (hyz : r y z) : StrictPart r x z :=
  ⟨IsTrans.trans x y z hxy.1 hyz, fun hzx ↦ hxy.2 (IsTrans.trans y z x hyz hzx)⟩

/-- Left compatibility of $r$ with the strict part of $r$ when $r$ is transitive. -/
theorem StrictPart.of_rel_trans {r : α → α → Prop} [IsTrans α r] {x y z : α}
    (hxy : r x y) (hyz : StrictPart r y z) : StrictPart r x z :=
  ⟨IsTrans.trans x y z hxy hyz.1, fun hzx ↦ hyz.2 (IsTrans.trans z x y hzx hxy)⟩

/-- Transitivity of the strict part of $r$ when $r$ is transitive. -/
theorem StrictPart.trans {r : α → α → Prop} [IsTrans α r] {x y z : α}
    (hxy : StrictPart r x y) (hyz : StrictPart r y z) : StrictPart r x z :=
  hxy.trans_rel hyz.1

/-- If $r$ is transitive, then its strict part is transitive. -/
instance instIsTransStrictPart (r : α → α → Prop) [IsTrans α r] : IsTrans α (StrictPart r) where
  trans _ _ _ := StrictPart.trans

/-- If $r$ is transitive, then its strict part is a strict order. -/
instance instIsStrictOrderStrictPart (r : α → α → Prop) [IsTrans α r] :
    IsStrictOrder α (StrictPart r) where

/-- For a total binary relation $r$, the strict part holds at $(x, y)$ if and only if
$\neg r(y, x)$. -/
theorem strictPart_iff_not_swap {r : α → α → Prop} [Std.Total r] {x y : α} :
    StrictPart r x y ↔ ¬ r y x :=
  ⟨And.right, fun hnyx ↦ ⟨(Std.Total.total x y).resolve_right hnyx, hnyx⟩⟩

/-- For a total binary relation $r$, the strict part fails at $(x, y)$ if and only if $r(y, x)$
holds. -/
theorem not_strictPart_iff {r : α → α → Prop} [Std.Total r] {x y : α} :
    ¬ StrictPart r x y ↔ r y x := by
  rw [strictPart_iff_not_swap, not_not]

/-- If $r$ is transitive and total, then its strict part is a strict weak order. -/
instance instIsStrictWeakOrderStrictPart (r : α → α → Prop) [IsTrans α r] [Std.Total r] :
    IsStrictWeakOrder α (StrictPart r) where
  incomp_trans a b c hab hbc := by
    simp only [not_strictPart_iff] at hab hbc ⊢
    exact ⟨IsTrans.trans c b a hbc.1 hab.1, IsTrans.trans a b c hab.2 hbc.2⟩

end StrictPart

section RefinedRel

variable {α : Type*}

/-- Binary lexicographic refinement of $r_1$ by $r_2$: either the strict part of $r_1$ holds, or
the symmetric equivalence part of $r_1$ holds together with $r_2$. -/
def RefinedRel (r₁ r₂ : α → α → Prop) (x y : α) : Prop :=
  StrictPart r₁ x y ∨ (AntisymmRel r₁ x y ∧ r₂ x y)

/-- Definitional equality expanding `Order.RefinedRel`. -/
lemma refinedRel_def (r₁ r₂ : α → α → Prop) (x y : α) :
    RefinedRel r₁ r₂ x y = (StrictPart r₁ x y ∨ (AntisymmRel r₁ x y ∧ r₂ x y)) :=
  rfl

/-- Characterization of `Order.RefinedRel`: `RefinedRel r₁ r₂ x y` holds if and only if either
`StrictPart r₁ x y` holds, or `AntisymmRel r₁ x y` and `r₂ x y` both hold. -/
@[simp, grind =]
lemma refinedRel_iff {r₁ r₂ : α → α → Prop} {x y : α} :
    RefinedRel r₁ r₂ x y ↔ StrictPart r₁ x y ∨ (AntisymmRel r₁ x y ∧ r₂ x y) :=
  Iff.rfl

/-- The symmetric equivalence part of the binary lexicographic refinement of $r_1$ by $r_2$ is the
conjunction of the symmetric equivalence parts of $r_1$ and $r_2$. -/
@[simp, grind =]
theorem antisymmRel_refinedRel_iff {r₁ r₂ : α → α → Prop} {x y : α} :
    AntisymmRel (RefinedRel r₁ r₂) x y ↔ AntisymmRel r₁ x y ∧ AntisymmRel r₂ x y := by
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨Or.inr ⟨h1, h2.1⟩, Or.inr ⟨h1.symm, h2.2⟩⟩⟩
  rcases hxy with hs1 | ⟨he1, hr2⟩ <;> rcases hyx with hs2 | ⟨he2, hr2'⟩
  · exact False.elim (hs1.2 hs2.1)
  · exact False.elim (hs1.2 he2.1)
  · exact False.elim (hs2.2 he1.1)
  · exact ⟨he1, hr2, hr2'⟩

/-- The strict part of the binary lexicographic refinement of $r_1$ by $r_2$ holds if and only if
either the strict part of $r_1$ holds, or the symmetric equivalence part of $r_1$ and the strict
part of $r_2$ both hold. -/
@[grind =]
theorem strictPart_refinedRel_iff {r₁ r₂ : α → α → Prop} {x y : α} :
    StrictPart (RefinedRel r₁ r₂) x y ↔
      StrictPart r₁ x y ∨ (AntisymmRel r₁ x y ∧ StrictPart r₂ x y) := by
  refine ⟨fun ⟨hxy, hnyx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hxy with hs1 | ⟨he1, hr2⟩
    · exact Or.inl hs1
    · exact Or.inr ⟨he1, hr2, fun hr2' ↦ hnyx (Or.inr ⟨he1.symm, hr2'⟩)⟩
  · rcases h with hs1 | ⟨he1, hs2⟩
    · exact ⟨Or.inl hs1,
        fun h' ↦ h'.elim (fun hs1' ↦ hs1.2 hs1'.1) (fun ⟨he1', _⟩ ↦ hs1.2 he1'.1)⟩
    · exact ⟨Or.inr ⟨he1, hs2.1⟩,
        fun h' ↦ h'.elim (fun hs1' ↦ hs1'.2 he1.1) (fun ⟨_, hr2'⟩ ↦ hs2.2 hr2')⟩

/-- Binary lexicographic refinement is idempotent on binary relations. -/
@[simp, grind =]
theorem refinedRel_self (r : α → α → Prop) : RefinedRel r r = r := by
  ext x y
  exact ⟨fun h ↦ h.elim And.left fun ⟨h1, _⟩ ↦ h1.1,
    fun h ↦ (strictPart_or_antisymmRel_of_rel h).imp id fun he ↦ ⟨he, h⟩⟩

/-- Refining the universal relation `fun _ _ ↦ True` by $r$ yields $r$. -/
@[simp, grind =]
theorem refinedRel_true_left (r : α → α → Prop) : RefinedRel (fun _ _ ↦ True) r = r := by
  ext x y
  exact ⟨fun h ↦ h.elim (fun hs ↦ False.elim (hs.2 trivial)) And.right,
    fun hr ↦ Or.inr ⟨⟨trivial, trivial⟩, hr⟩⟩

/-- Refining $r$ by the universal relation `fun _ _ ↦ True` yields $r$. -/
@[simp, grind =]
theorem refinedRel_true_right (r : α → α → Prop) : RefinedRel r (fun _ _ ↦ True) = r := by
  ext x y
  simp only [refinedRel_iff, and_true, ← rel_iff_strictPart_or_antisymmRel]

/-- If $r_1$ is antisymmetric and $r_2$ is reflexive, then the lexicographic refinement of $r_1$ by
$r_2$ equals $r_1$. -/
theorem refinedRel_eq_left_of_antisymm (r₁ r₂ : α → α → Prop) [Std.Antisymm r₁] [Std.Refl r₂] :
    RefinedRel r₁ r₂ = r₁ := by
  ext x y
  refine ⟨fun h ↦ h.elim And.left fun ⟨h1, _⟩ ↦ h1.1, fun h ↦ ?_⟩
  rcases strictPart_or_antisymmRel_of_rel h with hs | he
  · exact Or.inl hs
  · have hxy : x = y := Std.Antisymm.antisymm x y he.1 he.2
    exact Or.inr ⟨he, hxy ▸ Std.Refl.refl x⟩

/-- Binary lexicographic refinement is associative on all binary relations. -/
theorem refinedRel_assoc (r₁ r₂ r₃ : α → α → Prop) :
    RefinedRel (RefinedRel r₁ r₂) r₃ = RefinedRel r₁ (RefinedRel r₂ r₃) := by
  ext x y
  simp only [refinedRel_iff, strictPart_refinedRel_iff, antisymmRel_refinedRel_iff,
    and_assoc, or_assoc, and_or_left]

/-- Binary lexicographic refinement commutes with `flip`. -/
@[simp, grind =]
theorem refinedRel_flip (r₁ r₂ : α → α → Prop) :
    RefinedRel (flip r₁) (flip r₂) = flip (RefinedRel r₁ r₂) := by
  ext x y
  simp only [flip, refinedRel_iff, strictPart_iff, AntisymmRel, and_comm (a := r₁ y x)]

/-- If $r_1$ and $r_2$ are reflexive, then their binary lexicographic refinement is reflexive. -/
theorem RefinedRel.refl {r₁ r₂ : α → α → Prop} (h₁ : ∀ x, r₁ x x) (h₂ : ∀ x, r₂ x x) (x : α) :
    RefinedRel r₁ r₂ x x :=
  Or.inr ⟨⟨h₁ x, h₁ x⟩, h₂ x⟩

/-- Binary lexicographic refinement preserves `Std.Refl`. -/
instance instReflRefinedRel (r₁ r₂ : α → α → Prop) [Std.Refl r₁] [Std.Refl r₂] :
    Std.Refl (RefinedRel r₁ r₂) where
  refl := RefinedRel.refl Std.Refl.refl Std.Refl.refl

/-- If $r_1$ and $r_2$ are transitive, then their binary lexicographic refinement is transitive. -/
theorem RefinedRel.trans {r₁ r₂ : α → α → Prop} (ht₁ : ∀ a b c, r₁ a b → r₁ b c → r₁ a c)
    (ht₂ : ∀ a b c, r₂ a b → r₂ b c → r₂ a c) {x y z : α} (hxy : RefinedRel r₁ r₂ x y)
    (hyz : RefinedRel r₁ r₂ y z) : RefinedRel r₁ r₂ x z := by
  rcases hxy with hs1 | ⟨he1, hr2⟩ <;> rcases hyz with hs1' | ⟨he1', hr2'⟩
  · exact Or.inl ⟨ht₁ x y z hs1.1 hs1'.1, fun hzx ↦ hs1.2 (ht₁ y z x hs1'.1 hzx)⟩
  · exact Or.inl ⟨ht₁ x y z hs1.1 he1'.1, fun hzx ↦ hs1.2 (ht₁ y z x he1'.1 hzx)⟩
  · exact Or.inl ⟨ht₁ x y z he1.1 hs1'.1, fun hzx ↦ hs1'.2 (ht₁ z x y hzx he1.1)⟩
  · exact Or.inr ⟨⟨ht₁ x y z he1.1 he1'.1, ht₁ z y x he1'.2 he1.2⟩, ht₂ x y z hr2 hr2'⟩

/-- Binary lexicographic refinement preserves `IsTrans`. -/
instance instIsTransRefinedRel (r₁ r₂ : α → α → Prop) [IsTrans α r₁] [IsTrans α r₂] :
    IsTrans α (RefinedRel r₁ r₂) where
  trans _ _ _ := RefinedRel.trans IsTrans.trans IsTrans.trans

/-- Binary lexicographic refinement preserves `IsPreorder`. -/
instance instIsPreorderRefinedRel (r₁ r₂ : α → α → Prop) [IsPreorder α r₁] [IsPreorder α r₂] :
    IsPreorder α (RefinedRel r₁ r₂) where

/-- If $r_1$ and $r_2$ are total, then their binary lexicographic refinement is total. -/
theorem RefinedRel.total {r₁ r₂ : α → α → Prop} (h₁ : ∀ a b, r₁ a b ∨ r₁ b a)
    (h₂ : ∀ a b, r₂ a b ∨ r₂ b a) (x y : α) :
    RefinedRel r₁ r₂ x y ∨ RefinedRel r₁ r₂ y x := by
  rcases h₁ x y with hxy | hyx
  · rcases strictPart_or_antisymmRel_of_rel hxy with hs | he
    · exact Or.inl (Or.inl hs)
    · exact (h₂ x y).elim (fun hr2 ↦ Or.inl (Or.inr ⟨he, hr2⟩))
        (fun hr2 ↦ Or.inr (Or.inr ⟨he.symm, hr2⟩))
  · rcases strictPart_or_antisymmRel_of_rel hyx with hs | he
    · exact Or.inr (Or.inl hs)
    · exact (h₂ x y).elim (fun hr2 ↦ Or.inl (Or.inr ⟨he.symm, hr2⟩))
        (fun hr2 ↦ Or.inr (Or.inr ⟨he, hr2⟩))

/-- Binary lexicographic refinement preserves `Std.Total`. -/
instance instTotalRefinedRel (r₁ r₂ : α → α → Prop) [Std.Total r₁] [Std.Total r₂] :
    Std.Total (RefinedRel r₁ r₂) where
  total := RefinedRel.total Std.Total.total Std.Total.total

/-- If joint symmetric equivalence under $r_1$ and $r_2$ implies equality, then the binary
lexicographic refinement of $r_1$ by $r_2$ is antisymmetric. -/
theorem RefinedRel.antisymm_of_antisymmRel {r₁ r₂ : α → α → Prop}
    (ha : ∀ a b, AntisymmRel r₁ a b → AntisymmRel r₂ a b → a = b)
    {x y : α} (hxy : RefinedRel r₁ r₂ x y) (hyx : RefinedRel r₁ r₂ y x) : x = y := by
  have he := antisymmRel_refinedRel_iff.mp ⟨hxy, hyx⟩
  exact ha x y he.1 he.2

/-- If $r_1$ is antisymmetric, then the binary lexicographic refinement of $r_1$ by $r_2$ is
antisymmetric. -/
theorem RefinedRel.antisymm_left {r₁ r₂ : α → α → Prop} (ha₁ : ∀ a b, r₁ a b → r₁ b a → a = b)
    {x y : α} (hxy : RefinedRel r₁ r₂ x y) (hyx : RefinedRel r₁ r₂ y x) : x = y :=
  RefinedRel.antisymm_of_antisymmRel (fun a b h₁ _ ↦ ha₁ a b h₁.1 h₁.2) hxy hyx

/-- If $r_2$ is antisymmetric, then the binary lexicographic refinement of $r_1$ by $r_2$ is
antisymmetric. -/
theorem RefinedRel.antisymm_right {r₁ r₂ : α → α → Prop} (ha₂ : ∀ a b, r₂ a b → r₂ b a → a = b)
    {x y : α} (hxy : RefinedRel r₁ r₂ x y) (hyx : RefinedRel r₁ r₂ y x) : x = y :=
  RefinedRel.antisymm_of_antisymmRel (fun a b _ h₂ ↦ ha₂ a b h₂.1 h₂.2) hxy hyx

end RefinedRel

section RefinedRelList

variable {α : Type*}

/-- Iterated lexicographic refinement of a finite list of binary relations on $\alpha$, with the
empty list refining to the universal relation. -/
def RefinedRelList : List (α → α → Prop) → α → α → Prop
  | [] => fun _ _ ↦ True
  | r :: rs => RefinedRel r (RefinedRelList rs)

/-- Characterization of iterated lexicographic refinement as a right fold of binary lexicographic
refinement starting from the universal relation. -/
lemma refinedRelList_def (rs : List (α → α → Prop)) :
    RefinedRelList rs = rs.foldr RefinedRel (fun _ _ ↦ True) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [RefinedRelList, List.foldr_cons, ← ih]

/-- Iterated lexicographic refinement of the empty list yields the universal relation. -/
@[simp, grind =]
lemma refinedRelList_nil :
    RefinedRelList ([] : List (α → α → Prop)) = fun _ _ ↦ True :=
  rfl

/-- Iterated lexicographic refinement of `r :: rs` refines `r` by `RefinedRelList rs`. -/
@[simp, grind =]
lemma refinedRelList_cons (r : α → α → Prop) (rs : List (α → α → Prop)) :
    RefinedRelList (r :: rs) = RefinedRel r (RefinedRelList rs) :=
  rfl

/-- Iterated lexicographic refinement of a singleton list $[r]$ equals $r$. -/
theorem refinedRelList_singleton (r : α → α → Prop) :
    RefinedRelList [r] = r := by
  simp only [refinedRelList_cons, refinedRelList_nil, refinedRel_true_right]

/-- Iterated lexicographic refinement of a two-element list $[r_1, r_2]$ equals the binary
lexicographic refinement of $r_1$ by $r_2$. -/
theorem refinedRelList_pair (r₁ r₂ : α → α → Prop) :
    RefinedRelList [r₁, r₂] = RefinedRel r₁ r₂ := by
  rw [refinedRelList_cons, refinedRelList_singleton]

/-- Iterated lexicographic refinement sends list concatenation to binary lexicographic refinement
of the two list refinements. -/
@[simp, grind =]
theorem refinedRelList_append (rs₁ rs₂ : List (α → α → Prop)) :
    RefinedRelList (rs₁ ++ rs₂) = RefinedRel (RefinedRelList rs₁) (RefinedRelList rs₂) := by
  induction rs₁ with
  | nil => simp only [List.nil_append, refinedRelList_nil, refinedRel_true_left]
  | cons r rs₁ ih => rw [List.cons_append, refinedRelList_cons, ih, ← refinedRel_assoc]; rfl

/-- Iterated lexicographic refinement commutes with mapping `flip` across a list of relations. -/
@[simp, grind =]
theorem refinedRelList_map_flip (rs : List (α → α → Prop)) :
    RefinedRelList (rs.map flip) = flip (RefinedRelList rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, refinedRelList_cons, ih, refinedRel_flip]; rfl

/-- The symmetric equivalence part of an iterated lexicographic refinement holds at $(x, y)$ if and
only if the symmetric equivalence part holds at $(x, y)$ for every relation in the list. -/
@[simp, grind =]
theorem antisymmRel_refinedRelList_iff {rs : List (α → α → Prop)} {x y : α} :
    AntisymmRel (RefinedRelList rs) x y ↔ ∀ r ∈ rs, AntisymmRel r x y := by
  induction rs with
  | nil =>
    exact ⟨fun _ _ hr ↦ False.elim (List.not_mem_nil hr), fun _ ↦ ⟨trivial, trivial⟩⟩
  | cons r rs ih =>
    rw [refinedRelList_cons, antisymmRel_refinedRel_iff, ih, List.forall_mem_cons]

/-- Index-wise characterization of the symmetric equivalence part of an iterated lexicographic
refinement across `Fin rs.length`. -/
theorem antisymmRel_refinedRelList_iff_forall_fin {rs : List (α → α → Prop)} {x y : α} :
    AntisymmRel (RefinedRelList rs) x y ↔ ∀ i : Fin rs.length, AntisymmRel rs[i] x y := by
  rw [antisymmRel_refinedRelList_iff, List.forall_mem_iff_forall_getElem]
  exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩

/-- Index-wise characterization of the strict part of an iterated lexicographic refinement via the
first index where the strict part holds after symmetric equivalence ties. -/
theorem strictPart_refinedRelList_iff {rs : List (α → α → Prop)} {x y : α} :
    StrictPart (RefinedRelList rs) x y ↔
      ∃ i : Fin rs.length,
        StrictPart rs[i] x y ∧ ∀ j : Fin rs.length, j < i → AntisymmRel rs[j] x y := by
  induction rs with
  | nil =>
    exact ⟨fun hs ↦ False.elim (hs.2 trivial), fun ⟨i, _⟩ ↦ Fin.elim0 i⟩
  | cons r rs ih =>
    rw [refinedRelList_cons, strictPart_refinedRel_iff, ih]
    refine ⟨?_, ?_⟩
    · rintro (hs | ⟨he, i, hsi, hji⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hs, fun j hj ↦ False.elim (Nat.not_lt_zero j.val hj)⟩
      · refine ⟨i.succ, hsi, fun j ↦ ?_⟩
        exact Fin.cases (fun _ ↦ he) (fun k hj ↦ hji k (Fin.succ_lt_succ_iff.mp hj)) j
    · rintro ⟨i, hsi, hji⟩
      refine Fin.cases (fun hs0 _ ↦ Or.inl hs0) (fun k hsk hk ↦ ?_) i hsi hji
      refine Or.inr ⟨hk ⟨0, Nat.zero_lt_succ _⟩ (Fin.succ_pos k), k, hsk, fun j hj ↦ ?_⟩
      exact hk j.succ (Fin.succ_lt_succ_iff.mpr hj)

/-- Index-wise characterization of an iterated lexicographic refinement as the disjunction of its
first-strict-index condition and joint symmetric equivalence across `Fin rs.length`. -/
theorem refinedRelList_iff_exists_strictPart_or_forall_antisymmRel
    (rs : List (α → α → Prop)) (x y : α) :
    RefinedRelList rs x y ↔
      (∃ i : Fin rs.length,
        StrictPart rs[i] x y ∧ ∀ j : Fin rs.length, j < i → AntisymmRel rs[j] x y) ∨
        (∀ i : Fin rs.length, AntisymmRel rs[i] x y) := by
  rw [rel_iff_strictPart_or_antisymmRel (r := RefinedRelList rs), strictPart_refinedRelList_iff,
    antisymmRel_refinedRelList_iff_forall_fin]

/-- If every relation in a list is reflexive, then its iterated lexicographic refinement is
reflexive. -/
theorem refinedRelList_refl {rs : List (α → α → Prop)} (h : ∀ r ∈ rs, ∀ x, r x x) (x : α) :
    RefinedRelList rs x x := by
  induction rs generalizing x with
  | nil => trivial
  | cons r rs ih =>
    exact RefinedRel.refl (h r List.mem_cons_self)
      (fun a ↦ ih (fun r' hr' ↦ h r' (List.mem_cons_of_mem r hr')) a) x

/-- If every relation in a list is transitive, then its iterated lexicographic refinement is
transitive. -/
theorem refinedRelList_trans {rs : List (α → α → Prop)}
    (ht : ∀ r ∈ rs, ∀ a b c, r a b → r b c → r a c) {x y z : α}
    (hxy : RefinedRelList rs x y) (hyz : RefinedRelList rs y z) : RefinedRelList rs x z := by
  induction rs generalizing x y z with
  | nil => trivial
  | cons r rs ih =>
    exact RefinedRel.trans (r₂ := RefinedRelList rs) (ht r List.mem_cons_self)
      (fun _ _ _ hab hbc ↦ ih (fun r' hr' ↦ ht r' (List.mem_cons_of_mem r hr')) hab hbc) hxy hyz

/-- If every relation in a list is total, then its iterated lexicographic refinement is total. -/
theorem refinedRelList_total {rs : List (α → α → Prop)} (htot : ∀ r ∈ rs, ∀ a b, r a b ∨ r b a)
    (x y : α) : RefinedRelList rs x y ∨ RefinedRelList rs y x := by
  induction rs generalizing x y with
  | nil => exact Or.inl trivial
  | cons r rs ih =>
    exact RefinedRel.total (htot r List.mem_cons_self)
      (ih fun r' hr' ↦ htot r' (List.mem_cons_of_mem r hr')) x y

/-- If joint symmetric equivalence across all relations in a list implies equality, then the
iterated lexicographic refinement of the list is antisymmetric. -/
theorem refinedRelList_antisymm_of_forall_antisymmRel {rs : List (α → α → Prop)}
    (ha : ∀ a b, (∀ r ∈ rs, AntisymmRel r a b) → a = b) {x y : α}
    (hxy : RefinedRelList rs x y) (hyx : RefinedRelList rs y x) : x = y :=
  ha x y (antisymmRel_refinedRelList_iff.mp ⟨hxy, hyx⟩)

/-- If at least one relation in a list is antisymmetric, then the iterated lexicographic refinement
of the list is antisymmetric. -/
theorem refinedRelList_antisymm {rs : List (α → α → Prop)} {r : α → α → Prop} (hr : r ∈ rs)
    (ha : ∀ a b, r a b → r b a → a = b) {x y : α}
    (hxy : RefinedRelList rs x y) (hyx : RefinedRelList rs y x) : x = y :=
  refinedRelList_antisymm_of_forall_antisymmRel
    (fun a b hall ↦ ha a b (hall r hr).1 (hall r hr).2) hxy hyx

end RefinedRelList

section CoordinatePreorderSeparation

private def natProdFstLe (p q : ℕ × ℕ) : Prop := p.1 ≤ q.1

private def natProdSndLe (p q : ℕ × ℕ) : Prop := p.2 ≤ q.2

private lemma isPreorder_natProdFstLe : IsPreorder (ℕ × ℕ) natProdFstLe where
  refl _ := le_rfl
  trans _ _ _ h₁ h₂ := h₁.trans h₂

private lemma total_natProdFstLe : Std.Total natProdFstLe where
  total p q := le_total p.1 q.1

private lemma not_antisymm_natProdFstLe : ¬ Std.Antisymm natProdFstLe := fun h ↦ by
  have heq : ((0, 0) : ℕ × ℕ) = (0, 1) := h.antisymm (0, 0) (0, 1) le_rfl le_rfl
  exact absurd heq (by decide)

private lemma isPreorder_natProdSndLe : IsPreorder (ℕ × ℕ) natProdSndLe where
  refl _ := le_rfl
  trans _ _ _ h₁ h₂ := h₁.trans h₂

private lemma total_natProdSndLe : Std.Total natProdSndLe where
  total p q := le_total p.2 q.2

private lemma not_antisymm_natProdSndLe : ¬ Std.Antisymm natProdSndLe := fun h ↦ by
  have heq : ((0, 0) : ℕ × ℕ) = (1, 0) := h.antisymm (0, 0) (1, 0) le_rfl le_rfl
  exact absurd heq (by decide)

/-- On $\mathbb{N} \times \mathbb{N}$, there exists a total preorder whose strict part and symmetric
equivalence part are both non-vacuous and non-tautological on distinct pairs. -/
theorem exists_strictPart_and_not_strictPart :
    ∃ r : ℕ × ℕ → ℕ × ℕ → Prop, IsPreorder (ℕ × ℕ) r ∧ Std.Total r ∧
      (∃ p q : ℕ × ℕ, p ≠ q ∧ StrictPart r p q ∧ ¬ AntisymmRel r p q) ∧
      (∃ p q : ℕ × ℕ, p ≠ q ∧ ¬ StrictPart r p q ∧ AntisymmRel r p q) := by
  refine ⟨natProdFstLe, isPreorder_natProdFstLe, total_natProdFstLe,
    ⟨(0, 1), (1, 0), by decide, ?_, ?_⟩, ⟨(0, 0), (0, 1), by decide, ?_, ?_⟩⟩
  all_goals { simp only [strictPart_iff, AntisymmRel, natProdFstLe]; omega }

/-- On $\mathbb{N} \times \mathbb{N}$, there exist two total preorders, neither of which is
antisymmetric on its own, whose binary lexicographic refinement is a linear order. -/
theorem exists_isLinearOrder_refinedRel_not_antisymm :
    ∃ r₁ r₂ : ℕ × ℕ → ℕ × ℕ → Prop,
      IsPreorder (ℕ × ℕ) r₁ ∧ Std.Total r₁ ∧ ¬ Std.Antisymm r₁ ∧
      IsPreorder (ℕ × ℕ) r₂ ∧ Std.Total r₂ ∧ ¬ Std.Antisymm r₂ ∧
      IsLinearOrder (ℕ × ℕ) (RefinedRel r₁ r₂) := by
  have hpre₁ : IsPreorder (ℕ × ℕ) natProdFstLe := isPreorder_natProdFstLe
  have htot₁ : Std.Total natProdFstLe := total_natProdFstLe
  have hpre₂ : IsPreorder (ℕ × ℕ) natProdSndLe := isPreorder_natProdSndLe
  have htot₂ : Std.Total natProdSndLe := total_natProdSndLe
  have hlin : IsLinearOrder (ℕ × ℕ) (RefinedRel natProdFstLe natProdSndLe) :=
    { antisymm := fun _ _ hpq hqp ↦ RefinedRel.antisymm_of_antisymmRel
        (fun _ _ h₁ h₂ ↦ Prod.ext (Nat.le_antisymm h₁.1 h₁.2) (Nat.le_antisymm h₂.1 h₂.2))
        hpq hqp }
  exact ⟨natProdFstLe, natProdSndLe, hpre₁, htot₁, not_antisymm_natProdFstLe,
    hpre₂, htot₂, not_antisymm_natProdSndLe, hlin⟩

/-- Positive and negative witness for binary lexicographic refinement of two non-antisymmetric total
preorders on distinct pairs in $\mathbb{N} \times \mathbb{N}$. -/
theorem exists_refinedRel_and_not_refinedRel :
    ∃ (r₁ r₂ : ℕ × ℕ → ℕ × ℕ → Prop) (p q : ℕ × ℕ),
      IsPreorder (ℕ × ℕ) r₁ ∧ Std.Total r₁ ∧ ¬ Std.Antisymm r₁ ∧
      IsPreorder (ℕ × ℕ) r₂ ∧ Std.Total r₂ ∧ ¬ Std.Antisymm r₂ ∧
      p ≠ q ∧ RefinedRel r₁ r₂ p q ∧ ¬ RefinedRel r₁ r₂ q p := by
  refine ⟨natProdFstLe, natProdSndLe, (0, 0), (0, 1), isPreorder_natProdFstLe, total_natProdFstLe,
    not_antisymm_natProdFstLe, isPreorder_natProdSndLe, total_natProdSndLe,
    not_antisymm_natProdSndLe, by decide, Or.inr ⟨⟨le_rfl, le_rfl⟩, Nat.zero_le 1⟩, ?_⟩
  simp only [refinedRel_iff, strictPart_iff, AntisymmRel, natProdFstLe, natProdSndLe]
  omega

/-- Positive and negative witness for iterated list lexicographic refinement on distinct pairs in
$\mathbb{N} \times \mathbb{N}$. -/
theorem exists_refinedRelList_and_not_refinedRelList :
    ∃ (rs : List (ℕ × ℕ → ℕ × ℕ → Prop)) (p q : ℕ × ℕ),
      p ≠ q ∧ RefinedRelList rs p q ∧ ¬ RefinedRelList rs q p := by
  refine ⟨[natProdFstLe, natProdSndLe], (0, 0), (0, 1), by decide, ?_, ?_⟩
  · rw [refinedRelList_pair]
    exact Or.inr ⟨⟨le_rfl, le_rfl⟩, Nat.zero_le 1⟩
  · rw [refinedRelList_pair]
    simp only [refinedRel_iff, strictPart_iff, AntisymmRel, natProdFstLe, natProdSndLe]
    omega

end CoordinatePreorderSeparation

end Order
