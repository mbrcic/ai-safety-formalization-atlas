import AISafetyAtlas.Causal.Abstraction
import Mathlib.Algebra.Free
import Mathlib.Tactic

/-!
# Geiger et al., Theorems 20 and 21, fail if an intervention is a function on models

Atticus Geiger et al., *Causal abstraction: a theoretical foundation for mechanistic
interpretability*, JMLR 26 (2025), 23-0058, pp. 9 to 11:

    Definition 15. Let Λ be a set and ⊕ be a binary operation on Λ. We define (Λ, ⊕) to be an
    intervention algebra if there exists a signature Σ = (V, Val) such that (Φ, ◦) ≃ (Λ, ⊕)
    — that is, these structures are isomorphic — where Φ is the set of all constant
    functionals mapping to constant functions (i.e., hard interventions) for signature Σ, and
    ◦ is function composition.

    Definition 16. [...] Note equality signifies the compositions are the very same functions
    from models to models.

    Theorem 20. The quotient (A*/≈, ⊙) of (A*, ·) under ≈ [...] is an intervention algebra.

    Theorem 21. Suppose Ψ₀ is a set of atomic soft interventions with signature Σ. Let Ψ be
    the closure of Ψ₀ under function composition. Then (Ψ, ◦) is an intervention algebra.

**The slip.** The proof of Theorem 20 takes the classes of `A` as variables and their members
as values, and counts two assignments as different. If a class has one member, its variable
has one value, and to set it changes no model: the assignment and the empty intervention are
the same function.

**The instances.** `A*` has the empty word or it does not, and `Ψ` contains the identity or it
does not. Both theorems fail in both cases.

* With the empty word: one letter gives a quotient with two elements. The interventions of a
  signature, as functions, never number two (`not_two`): if one of them changes something, its
  variable has a second value, and to set this value is a third one.
* Without it: two equivalent letters give two elements with `x * y = y`. No element is neutral,
  but every signature has the empty intervention (`not_last`).
* The same for Theorem 21, with one variable whose values are bits: the closure of "set it to
  true" with the identity, and the closure of both settings without the identity.

**The repair**: an intervention is an assignment of values, as in Definition 9 and as the proof
counts them, and the empty one is included. Then both theorems hold:
`words_isInterventionAlgebra` and `soft_isInterventionAlgebra`. The two readings differ only for
variables with one value (`PartialSetting.act_injective`), and every algebra in the printed sense
is one in the repaired sense (`printed_isInterventionAlgebra`).

**With the printed definition kept**, both theorems hold exactly if no single intervention is
alone on its variable: `words_isFunctionInterventionAlgebra_iff` and
`soft_isFunctionInterventionAlgebra_iff`, for words with the empty one and closures with the
identity.

Supplementary, not library: nothing imports this file. CI checks it with
`lake env lean docs/provenance/refutations/geiger-2025-intervention-algebras-literal.lean`.
-/

open AISafetyAtlas.Causal.Interventions PartialSetting

namespace GeigerInterventionAlgebrasLiteral

/-- Definition 15 as printed: `Φ` are the hard interventions as functions from models to models. -/
abbrev Printed (Λ : Type) [Mul Λ] : Prop := IsFunctionInterventionAlgebra Λ

/-- Every algebra in the printed sense is one in the repaired sense. -/
theorem printed_isInterventionAlgebra {Λ : Type} [Mul Λ] (h : Printed Λ) : IsInterventionAlgebra Λ := h.isInterventionAlgebra

/-- **The interventions of a signature, as functions, never number two.** -/
theorem not_two {Λ : Type} [Mul Λ] {a b : Λ} (hab : a ≠ b) (h : ∀ x, x = a ∨ x = b) : ¬ Printed Λ := by
  classical
  rintro ⟨V, Val, -, ⟨e⟩⟩
  -- at most one of them is not the identity
  have two (f g : hardInterventionals Val) (hf : f ≠ 1) (hg : g ≠ 1) : f = g := by
    have k (x : hardInterventionals Val) : x = e a ∨ x = e b := (h (e.symm x)).imp (fun h => by rw [← h, e.apply_symm_apply]) fun h => by rw [← h, e.apply_symm_apply]
    rcases k f with rfl | rfl <;> rcases k g with rfl | rfl <;> rcases k 1 with h1 | h1 <;> simp_all
  obtain ⟨f, hf⟩ : ∃ f : hardInterventionals Val, f ≠ 1 := by
    by_contra! hall
    exact hab (e.injective ((hall _).trans (hall _).symm))
  obtain ⟨_, i, hi, rfl⟩ := f
  -- it changes some mechanism, so its variable has two values
  obtain ⟨F, X, v, hne⟩ : ∃ F X v, i.act F X v ≠ F X v := by
    by_contra! hall
    exact hf (Subtype.ext (MulOpposite.unop_injective (funext fun F => funext fun X => funext fun v => hall F X v)))
  obtain ⟨c, hc⟩ : ∃ c, i.value X = some c := by
    rcases hx : i.value X with _ | c
    · exact absurd (by simp [act, hx]) hne
    · exact ⟨c, rfl⟩
  have hcF : c ≠ F X v := by simpa [act, hc] using hne
  let g : hardInterventionals Val := ⟨actHom Val (single X (F X v)), single X (F X v), single_mem_hard X _, rfl⟩
  have hg : g ≠ 1 := fun hg => by
    have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop (congrArg Subtype.val hg)) (Function.update F X fun _ => c)) X) v
    have : ((single X (F X v)).value X).getD (Function.update F X (fun _ => c) X v) = Function.update F X (fun _ => c) X v := this
    simp at this
    exact hcF this.symm
  have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop (congrArg Subtype.val (two _ g hf hg))) F) X) v
  have : (i.value X).getD (F X v) = ((single X (F X v)).value X).getD (F X v) := this
  rw [hc] at this
  simp at this
  exact hcF this

/-- **If the last element always wins, and there are two, there is no neutral one.** -/
theorem not_last {Λ : Type} [Mul Λ] {a b : Λ} (hab : a ≠ b) (h : ∀ x y : Λ, x * y = y) : ¬ Printed Λ := by
  rintro ⟨V, Val, -, ⟨e⟩⟩
  have k (x : Λ) : x = e.symm 1 := by
    rw [← h x (e.symm 1)]
    exact e.injective (by rw [map_mul, e.apply_symm_apply, mul_one])
  exact hab ((k a).trans (k b).symm)

/-! ## Theorem 20 -/

/-- Equation (1) of Definition 17, in any set of words. -/
inductive Eq1 {A W : Type} [Mul W] (of : A → W) (r : Setoid A) : W → W → Prop
  | swap {x y} : ¬ r x y → Eq1 of r (of x * of y) (of y * of x)
  | last {x y} : r x y → Eq1 of r (of y * of x) (of x)

/-- Theorem 20, for words with the empty one. -/
def Literal20 : Prop := ∀ (A : Type) (r : Setoid A), Printed (conGen (Eq1 (W := FreeMonoid A) FreeMonoid.of r)).Quotient

/-- Theorem 20, for words without the empty one. -/
def Literal20' : Prop := ∀ (A : Type) (r : Setoid A), Printed (conGen (Eq1 (W := FreeSemigroup A) FreeSemigroup.of r)).Quotient

theorem not_literal20 : ¬ Literal20 := by
  intro h
  let c := conGen (Eq1 (W := FreeMonoid Unit) FreeMonoid.of ⊤)
  let a : c.Quotient := ((FreeMonoid.of () : FreeMonoid Unit) : c.Quotient)
  have haa : a * a = a := (Con.eq c).2 (ConGen.Rel.of _ _ (.last trivial))
  have hempty : c ≤ Con.ker (FreeMonoid.lift fun _ : Unit => (0 : ℕ)) := Con.conGen_le.2 fun x y hxy => by
    cases hxy with
    | swap h => exact absurd trivial h
    | last _ => simp [Con.ker_rel]
  refine not_two (a := a) (b := 1) (fun h1 => ?_) (fun x => ?_) (h Unit ⊤)
  · have := hempty ((Con.eq c).1 (h1.trans (Con.coe_one (c := c)).symm))
    simp [Con.ker_rel] at this
  · induction x using Con.induction_on with
    | H w =>
      induction w using FreeMonoid.inductionOn' with
      | one => exact .inr rfl
      | of_mul u w ih =>
        refine .inl ?_
        change a * ((w : FreeMonoid Unit) : c.Quotient) = a
        rcases ih with ih | ih <;> rw [ih]
        · exact haa
        · exact mul_one a

theorem not_literal20' : ¬ Literal20' := by
  intro h
  let c := conGen (Eq1 (W := FreeSemigroup Bool) FreeSemigroup.of ⊤)
  -- the class of a word is that of its last letter
  let _ : Mul Bool := ⟨fun _ y => y⟩
  let _ : Semigroup Bool := { mul_assoc := fun _ _ _ => rfl }
  let l : FreeSemigroup Bool →ₙ* Bool := FreeSemigroup.lift id
  have hl : c ≤ Con.ker l := Con.conGen_le.2 fun x y hxy => by
    cases hxy with
    | swap h => exact absurd trivial h
    | last _ => rfl
  have hof (x y : Bool) : ((FreeSemigroup.of x : FreeSemigroup Bool) : c.Quotient) * ((FreeSemigroup.of y : FreeSemigroup Bool) : c.Quotient) = ((FreeSemigroup.of y : FreeSemigroup Bool) : c.Quotient) :=
    (Con.eq c).2 (ConGen.Rel.of _ _ (.last trivial))
  have hw (w : FreeSemigroup Bool) : ∃ b, (w : c.Quotient) = ((FreeSemigroup.of b : FreeSemigroup Bool) : c.Quotient) := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 x => exact ⟨x, rfl⟩
    | ih2 x y hx hy =>
      obtain ⟨b, hb⟩ := hx
      obtain ⟨b', hb'⟩ := hy
      exact ⟨b', by rw [Con.coe_mul, hb, hb', hof]⟩
  refine not_last (a := ((FreeSemigroup.of true : FreeSemigroup Bool) : c.Quotient)) (b := ((FreeSemigroup.of false : FreeSemigroup Bool) : c.Quotient)) (fun e => ?_) (fun x y => ?_) (h Bool ⊤)
  · exact Bool.noConfusion (show true = false from hl ((Con.eq c).1 e))
  · induction x using Con.induction_on with
    | H w =>
      induction y using Con.induction_on with
      | H w' =>
        obtain ⟨b, hb⟩ := hw w
        obtain ⟨b', hb'⟩ := hw w'
        rw [hb, hb', hof]

/-! ## Theorem 21 -/

/-- An atomic soft intervention replaces the mechanism of one variable by a given one. -/
def IsAtomicSoft {V : Type} {Val : V → Type} (f : Interventional Val) : Prop :=
  ∃ (X : V) (I : Setting Val → Val X), ∀ F v, f.unop F X v = I v ∧ ∀ Y, Y ≠ X → f.unop F Y v = F Y v

/-- Theorem 21, where the closure contains the identity. -/
def Literal21 : Prop := ∀ (V : Type) (Val : V → Type) (Ψ₀ : Set (Interventional Val)), (∀ f ∈ Ψ₀, IsAtomicSoft f) → Printed (Submonoid.closure Ψ₀)

/-- Theorem 21, where it contains only products of elements of `Ψ₀`. -/
def Literal21' : Prop := ∀ (V : Type) (Val : V → Type) (Ψ₀ : Set (Interventional Val)), (∀ f ∈ Ψ₀, IsAtomicSoft f) → Printed (Subsemigroup.closure Ψ₀)

/-- Set the only variable to `b`. -/
def setTo (b : Bool) : Interventional (fun _ : Unit => Bool) := MulOpposite.op fun _ _ _ => b

theorem setTo_atomic (b : Bool) : IsAtomicSoft (setTo b) := ⟨(), fun _ => b, fun _ _ => ⟨rfl, fun _ h => absurd rfl h⟩⟩

theorem setTo_ne {b : Bool} {f : Interventional (fun _ : Unit => Bool)} (h : f.unop (fun _ _ => !b) () (fun _ => true) = !b) : setTo b ≠ f := fun e => by
  have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop e) fun _ _ => !b) ()) fun _ => true
  exact (Bool.not_ne_self b).symm (Eq.trans (this : b = _) h)

theorem not_literal21 : ¬ Literal21 := by
  intro h
  have key : ∀ x ∈ Submonoid.closure {setTo true}, x = setTo true ∨ x = 1 := fun x hx => by
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact .inl hx
    | one => exact .inr rfl
    | mul x y _ _ hx hy =>
      rcases hy with rfl | rfl
      · exact .inl rfl
      · rwa [mul_one]
  exact not_two (a := (⟨setTo true, Submonoid.subset_closure rfl⟩ : Submonoid.closure {setTo true})) (b := 1) (fun e => setTo_ne rfl (congrArg Subtype.val e))
    (fun x => (key x x.2).imp (fun h => Subtype.ext h) fun h => Subtype.ext h) (h Unit _ {setTo true} fun f hf => hf ▸ setTo_atomic true)

theorem not_literal21' : ¬ Literal21' := by
  intro h
  have key : ∀ x ∈ Subsemigroup.closure (Set.range setTo), ∃ b, x = setTo b := fun x hx => by
    induction hx using Subsemigroup.closure_induction with
    | mem x hx => exact hx.imp fun _ => Eq.symm
    | mul x y _ _ _ hy =>
      obtain ⟨b, rfl⟩ := hy
      exact ⟨b, rfl⟩
  refine not_last (a := (⟨setTo true, Subsemigroup.subset_closure ⟨_, rfl⟩⟩ : Subsemigroup.closure (Set.range setTo)))
    (b := ⟨setTo false, Subsemigroup.subset_closure ⟨_, rfl⟩⟩) (fun e => setTo_ne rfl (congrArg Subtype.val e)) (fun x y => Subtype.ext ?_)
    (h Unit _ (Set.range setTo) fun f ⟨b, hb⟩ => hb ▸ setTo_atomic b)
  obtain ⟨b, hb⟩ := key y y.2
  change x.1 * y.1 = y.1
  rw [hb]; rfl

/-! ## The repair -/

/-- With assignments, and with the empty one, Theorem 20 holds. -/
theorem repaired20 (A : Type) (r : Setoid A) : IsInterventionAlgebra (equivalent r).Quotient := words_isInterventionAlgebra r

end GeigerInterventionAlgebrasLiteral
