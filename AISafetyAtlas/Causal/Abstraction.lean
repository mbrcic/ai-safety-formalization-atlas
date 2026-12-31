module

public import AISafetyAtlas.Causal.InterventionAlgebra
public import Mathlib.Data.PFun
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.Tactic

/-!
# When is a simple causal model a true description of a detailed one?

A neural network has many variables, an explanation of it has few. The explanation is right if every intervention on the network has the effect that the explanation says it has.
A map `τ` translates states of the detailed model into states of the simple one, and a map `ω` does the same for interventions. Both may be undefined at some points.

* `interventionalsOn` -- the changes of models that touch only the mechanisms of some variables.
* `IsFunctionInterventionAlgebra` -- an intervention algebra as the paper defines it, where interventions are functions on models. `isFunctionInterventionAlgebra_iff`: it is an `IsInterventionAlgebra` in which only the
  neutral element commutes with everything.
* `words_isFunctionInterventionAlgebra_iff`, `soft_isFunctionInterventionAlgebra_iff` -- **when Theorems 20 and 21 hold for that definition**: exactly if no single intervention is alone on its variable.
* `IsExactTransformation` -- **the simple model is an exact transformation of the detailed one**: to intervene, solve and translate gives the same states as to translate the intervention and solve.
* `IsExactTransformation.comp` -- exact transformations compose.
* `translate_isExactTransformation` -- **a change of coordinates is an exact transformation**: for any one-to-one map `τ` between the states of two sets of variables, and any intervention algebra on the
  new variables. `translate_hard` is the case of hard interventions on the new variables.
* `Alignment`, `IsConstructiveAbstraction` -- each variable of the simple model stands for its own group of detailed variables, and some detailed variables may be left out.
* `isConstructiveAbstraction_iff`, `isConstructiveAbstraction_of_unique` -- with finite groups only the effects of interventions have to be checked, and in models without loops only one direction.
* `exists_decomposition` -- **every alignment is made of three steps**: leave variables out, merge variables, merge values.
* `score` -- a number for how well a model approximates another one; `IsExactTransformation.score_eq` is its value for an exact transformation. `IsApproximateAbstraction` asks for a score above a cutoff.

## Scope

* A model may have loops, and then the sets of solutions are compared. The sets of variables may be infinite. An intervention fixes finitely many variables.
* The interventions of a constructive abstraction are assignments of values, so two of them can have the same effect on a variable with only one possible value.
* `score` compares sets of solutions; in a model without loops the set has one element.

## Provenance

A. Geiger et al., *Causal abstraction: a theoretical foundation for mechanistic interpretability*, JMLR 26 (2025), 23-0058: Definitions 11, 15, 25, 28, 31, 33 and 36 to 39, 41, Remarks 13, 14, 27, 29 and 32, Theorem 30,
Proposition 40.
-/

namespace AISafetyAtlas.Causal.Interventions

open MeasureTheory PartialSetting

universe w

variable {V V' V'' : Type w} {Val : V → Type w} {Val' : V' → Type w} {Val'' : V'' → Type w}

/-! ## Interventionals -/

/-- A change of a model, of any kind. The product `i * j` is first `i`, then `j`. -/
public abbrev Interventional (Val : V → Type w) := (Function.End (Mechanisms Val))ᵐᵒᵖ

/-- **The interventionals on the variables of `S`** (Definition 11): they leave all other mechanisms as they are, and the new mechanisms on `S` depend only on the old ones on `S`. -/
@[expose] public def interventionalsOn (Val : V → Type w) (S : Set V) : Submonoid (Interventional Val) where
  carrier := {f | (∀ F, ∀ X ∉ S, f.unop F X = F X) ∧ ∀ F G : Mechanisms Val, (∀ X ∈ S, F X = G X) → ∀ X ∈ S, f.unop F X = f.unop G X}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ h => h⟩
  mul_mem' hf hg := ⟨fun F X hX => (hg.1 _ X hX).trans (hf.1 F X hX), fun F G h => hg.2 _ _ (hf.2 F G h)⟩

public theorem mem_interventionalsOn {S : Set V} {f : Interventional Val} : f ∈ interventionalsOn Val S ↔
    (∀ F, ∀ X ∉ S, f.unop F X = F X) ∧ ∀ F G : Mechanisms Val, (∀ X ∈ S, F X = G X) → ∀ X ∈ S, f.unop F X = f.unop G X := Iff.rfl

/-- On all variables, every change of models counts (Remark 13). -/
public theorem interventionalsOn_univ : interventionalsOn Val Set.univ = ⊤ :=
  eq_top_iff.2 fun f _ => ⟨fun _ X hX => absurd (Set.mem_univ X) hX, fun F G h _ _ => by rw [show F = G from funext fun X => h X trivial]⟩

/-- An interventional on some variables is one on any larger set (Remark 14). -/
public theorem interventionalsOn_mono {S T : Set V} (h : S ⊆ T) : interventionalsOn Val S ≤ interventionalsOn Val T := fun f hf =>
  ⟨fun F X hX => hf.1 F X fun hS => hX (h hS), fun F G hFG X hX => by
    by_cases hS : X ∈ S
    · exact hf.2 F G (fun Y hY => hFG Y (h hY)) X hS
    · rw [hf.1 F X hS, hf.1 G X hS, hFG X hX]⟩

/-- An assignment of values, as a change of models. -/
@[expose] public def actHom (Val : V → Type w) : PartialSetting Val →* Interventional Val where
  toFun i := MulOpposite.op i.act
  map_one' := rfl
  map_mul' i j := MulOpposite.unop_injective (funext fun F => act_mul i j F)

/-- An assignment is an interventional on the variables that it fixes (Remark 14). -/
public theorem actHom_mem_interventionalsOn (i : PartialSetting Val) : actHom Val i ∈ interventionalsOn Val i.support := by
  refine ⟨fun F X hX => funext fun v => ?_, fun F G h X hX => funext fun v => ?_⟩
  · change (i.value X).getD (F X v) = F X v
    rw [show i.value X = none by simpa [support] using hX]; rfl
  · change (i.value X).getD (F X v) = (i.value X).getD (G X v)
    rw [h X hX]

/-- The hard interventions, as changes of models. -/
@[expose] public def hardInterventionals (Val : V → Type w) : Submonoid (Interventional Val) := (Hard Val).map (actHom Val)

public theorem IsInterventionAlgebra.congr {Λ Λ' : Type w} [Mul Λ] [Mul Λ'] (h : IsInterventionAlgebra Λ) (e : Λ' ≃* Λ) : IsInterventionAlgebra Λ' := by
  obtain ⟨V, Val, hV, ⟨f⟩⟩ := h
  exact ⟨V, Val, hV, ⟨e.trans f⟩⟩

public theorem hard_isInterventionAlgebra [∀ X, Nonempty (Val X)] : IsInterventionAlgebra (Hard Val) := ⟨V, Val, inferInstance, ⟨MulEquiv.refl _⟩⟩

/-- Hard interventions form an intervention algebra, also when two of them that have the same effect count as one. -/
public theorem hardInterventionals_isInterventionAlgebra [∀ X, Nonempty (Val X)] : IsInterventionAlgebra (hardInterventionals Val) := by
  have key : hardInterventionals Val = Submonoid.closure {f : (Function.End (Mechanisms Val))ᵐᵒᵖ |
      ∃ X, ∃ I ∈ Set.range (fun (a : Val X) (_ : Setting Val) => a), f = fillHom (fun X => Setting Val → Val X) (single X I)} := by
    have h (X : V) (a : Val X) : actHom Val (single X a) = fillHom (fun X => Setting Val → Val X) (single X fun _ => a) := by
      refine MulOpposite.unop_injective (funext fun F => funext fun Y => funext fun v => ?_)
      change ((single X a).value Y).getD (F Y v) = ((single (Val := fun X => Setting Val → Val X) X fun _ => a).value Y).getD (F Y) v
      by_cases hY : Y = X
      · subst hY; simp
      · simp [single_value_ne hY]
    rw [hardInterventionals, hard_eq_closure, MonoidHom.map_mclosure]
    congr 1
    ext f
    constructor
    · rintro ⟨_, ⟨X, a, rfl⟩, rfl⟩
      exact ⟨X, _, ⟨a, rfl⟩, h X a⟩
    · rintro ⟨X, _, ⟨a, rfl⟩, rfl⟩
      exact ⟨_, ⟨X, a, rfl⟩, h X a⟩
  rw [key]
  exact soft_isInterventionAlgebra _

/-! ### Interventions as functions on models -/

/-- **An intervention algebra as the paper defines it** (Definition 15): a set with an operation that is, up to names, the hard interventions of some signature, as functions on models. Two assignments that change every model in the same way count as one. -/
@[expose] public def IsFunctionInterventionAlgebra (Λ : Type w) [Mul Λ] : Prop :=
  ∃ (V : Type w) (Val : V → Type w), (∀ X, Nonempty (Val X)) ∧ Nonempty (Λ ≃* hardInterventionals Val)

/-- An algebra of functions on models is an algebra of assignments. -/
public theorem IsFunctionInterventionAlgebra.isInterventionAlgebra {Λ : Type w} [Mul Λ] (h : IsFunctionInterventionAlgebra Λ) : IsInterventionAlgebra Λ := by
  obtain ⟨V, Val, hV, ⟨e⟩⟩ := h
  exact hardInterventionals_isInterventionAlgebra.congr e

/-- If every variable has at least two values, the assignments are the functions. -/
private theorem hard_isFunction [∀ X, Nontrivial (Val X)] : IsFunctionInterventionAlgebra (Hard Val) :=
  ⟨V, Val, inferInstance, ⟨Submonoid.equivMapOfInjective _ (actHom Val) fun _ _ h => act_injective (MulOpposite.op_injective h)⟩⟩

/-- **The two notions differ by one condition**: an algebra of assignments is an algebra of functions on models if and only if nothing but the neutral element commutes with every element. An assignment to a variable with one value does. -/
public theorem isFunctionInterventionAlgebra_iff {Λ : Type w} [Mul Λ] :
    IsFunctionInterventionAlgebra Λ ↔ IsInterventionAlgebra Λ ∧ ∀ c : Λ, (∀ x, c * x = x * c) → ∀ x, c * x = x := by
  classical
  constructor
  · refine fun h => ⟨h.isInterventionAlgebra, ?_⟩
    obtain ⟨V, Val, hV, ⟨e⟩⟩ := h
    intro c hc x
    refine e.injective ?_
    suffices e c = 1 by rw [map_mul, this, one_mul]
    obtain ⟨i, -, hi⟩ := (e c).2
    refine Subtype.ext (hi.symm.trans (MulOpposite.unop_injective (funext fun F => funext fun X => funext fun v => ?_)))
    change (i.value X).getD (F X v) = F X v
    rcases hX : i.value X with _ | a
    · rfl
    · -- to set `X` to its old value has to commute with `i`
      let g : hardInterventionals Val := ⟨actHom Val (single X (F X v)), _, single_mem_hard X _, rfl⟩
      have hg : e c * g = g * e c := by simpa using congrArg e (hc (e.symm g))
      have hg := congrFun (congrFun (congrFun (congrArg (fun f => MulOpposite.unop f.1) hg) F) X) v
      change MulOpposite.unop ((e c).1 * actHom Val (single X (F X v))) F X v = MulOpposite.unop (actHom Val (single X (F X v)) * (e c).1) F X v at hg
      rw [← hi, ← map_mul, ← map_mul] at hg
      change ((i * single X (F X v)).value X).getD (F X v) = ((single X (F X v) * i).value X).getD (F X v) at hg
      simpa [hX] using hg.symm
  · rintro ⟨⟨V, Val, hV, ⟨e⟩⟩, h⟩
    have : ∀ X, Nontrivial (Val X) := fun X => by
      by_contra hn
      have hs := not_nontrivial_iff_subsingleton.1 hn
      obtain ⟨a⟩ := hV X
      let s : Hard Val := ⟨single X a, single_mem_hard X a⟩
      have hc (k : Hard Val) : s * k = k * s := by
        refine Subtype.ext (PartialSetting.ext (funext fun Y => ?_))
        change (k.1.value Y).or ((single X a).value Y) = ((single X a).value Y).or (k.1.value Y)
        by_cases hY : Y = X
        · subst hY
          rcases hk : k.1.value Y with _ | b
          · simp
          · simp [Subsingleton.elim b a]
        · simp [single_value_ne hY]
      have h1 := h (e.symm s) (fun x => e.injective (by simpa using hc (e x))) (e.symm 1)
      have h2 : s = 1 := by simpa using congrArg e h1
      have := congrArg (fun k : Hard Val => k.1.value X) h2
      simp [s] at this
    obtain ⟨V', Val', hV', ⟨e'⟩⟩ := hard_isFunction (Val := Val)
    exact ⟨V', Val', hV', ⟨e.trans e'⟩⟩

/-- **Theorem 20 for the paper's own definition holds exactly if no single intervention is alone on its variable.** -/
public theorem words_isFunctionInterventionAlgebra_iff {A : Type w} (r : Setoid A) :
    IsFunctionInterventionAlgebra (equivalent r).Quotient ↔ ∀ a, ∃ b, r a b ∧ b ≠ a := by
  rw [isFunctionInterventionAlgebra_iff, and_iff_right (words_isInterventionAlgebra r)]
  have heff (a : A) : effect r (.of a) = single (Quotient.mk r a) ⟨a, rfl⟩ := by simp [effect]
  constructor
  · intro h a
    by_contra! hn
    -- then `a` commutes with every word, but it is not empty
    have hs : Subsingleton (ClassValue r (Quotient.mk r a)) := ⟨fun x y =>
      Subtype.ext ((hn x.1 (r.symm (Quotient.exact x.2))).trans (hn y.1 (r.symm (Quotient.exact y.2))).symm)⟩
    have hc := h (FreeMonoid.of a : FreeMonoid A) (fun x => by
      induction x using Con.induction_on with
      | H x =>
        refine (Con.eq _).2 (equivalent_iff_effect.2 (PartialSetting.ext (funext fun q => ?_)))
        rw [map_mul, map_mul, heff, mul_value, mul_value]
        by_cases hq : q = Quotient.mk r a
        · subst hq
          rcases hk : (effect r x).value (Quotient.mk r a) with _ | b
          · simp
          · simp [Subsingleton.elim b ⟨a, rfl⟩]
        · simp [single_value_ne hq]) ((1 : FreeMonoid A) : (equivalent r).Quotient)
    have := congrArg (fun i => i.value (Quotient.mk r a)) (equivalent_iff_effect.1 ((Con.eq _).1 hc))
    simp [heff] at this
  · intro h c hc x
    induction c using Con.induction_on with
    | H c =>
      induction x using Con.induction_on with
      | H x =>
        suffices effect r c = 1 from (Con.eq _).2 (equivalent_iff_effect.2 (by rw [map_mul, this, one_mul]))
        refine PartialSetting.ext (funext fun q => ?_)
        rcases hq : (effect r c).value q with _ | ⟨a, rfl⟩
        · rfl
        · obtain ⟨b, hab, hb⟩ := h a
          have e := congrArg (fun i => i.value (Quotient.mk r a)) (equivalent_iff_effect.1 ((Con.eq _).1 (hc (FreeMonoid.of b : FreeMonoid A))))
          have key : ∀ (q : Quotient r) (hq' : Quotient.mk r b = q), (single (Val := ClassValue r) (Quotient.mk r b) ⟨b, rfl⟩).value q = some ⟨b, hq'⟩ := by
            rintro _ rfl; simp
          simp only [map_mul, heff, mul_value, hq, key _ (Quotient.sound (r.symm hab)), Option.some_or, Option.some_inj, Subtype.mk.injEq] at e
          exact absurd e hb

/-- **Theorem 21 for the paper's own definition holds exactly if no soft intervention is alone on its variable.** `S X` are the mechanisms that `X` may get. A variable with one possible mechanism does not count, since nothing changes it. -/
public theorem soft_isFunctionInterventionAlgebra_iff [∀ X, Nonempty (Val X)] (S : ∀ X, Set (Setting Val → Val X)) :
    IsFunctionInterventionAlgebra (Submonoid.closure {f : Interventional Val | ∃ X, ∃ I ∈ S X, f = fillHom (fun X => Setting Val → Val X) (single X I)}) ↔
      ∀ X, Nontrivial (Val X) → ∀ I ∈ S X, ∃ J ∈ S X, J ≠ I := by
  classical
  rw [isFunctionInterventionAlgebra_iff, and_iff_right (soft_isInterventionAlgebra S)]
  let H := fillHom (fun X => Setting Val → Val X)
  -- everything that they generate gives each variable a mechanism from `S`, or none
  have rep : ∀ f ∈ Submonoid.closure {f : Interventional Val | ∃ X, ∃ I ∈ S X, f = H (single X I)}, ∃ i, H i = f ∧ ∀ X I, i.value X = some I → I ∈ S X := fun f hf => by
    induction hf using Submonoid.closure_induction with
    | mem f hf =>
      obtain ⟨X, I, hI, rfl⟩ := hf
      refine ⟨_, rfl, fun Y J hJ => ?_⟩
      by_cases hY : Y = X
      · subst hY; simp at hJ; exact hJ ▸ hI
      · simp [single_value_ne hY] at hJ
    | one => exact ⟨1, map_one _, fun X I h => by simp at h⟩
    | mul f g _ _ hf hg =>
      obtain ⟨i, rfl, hi⟩ := hf
      obtain ⟨j, rfl, hj⟩ := hg
      refine ⟨i * j, map_mul _ _ _, fun X I h => ?_⟩
      rw [mul_value, Option.or_eq_some_iff] at h
      exact h.elim (hj X I) fun h => hi X I h.2
  constructor
  · intro h X hX I hI
    by_contra! hn
    have hc := h ⟨H (single X I), Submonoid.subset_closure ⟨X, I, hI, rfl⟩⟩ (fun ⟨f, hf⟩ => by
      obtain ⟨i, rfl, hi⟩ := rep f hf
      refine Subtype.ext ?_
      change H (single X I) * H i = H i * H (single X I)
      rw [← map_mul, ← map_mul]
      congr 1
      refine PartialSetting.ext (funext fun Y => ?_)
      rw [mul_value, mul_value]
      by_cases hY : Y = X
      · subst hY
        rcases hk : i.value Y with _ | J
        · simp
        · simp [hn J (hi _ _ hk)]
      · simp [single_value_ne hY]) 1
    have hc : H (single X I) = 1 := by simpa using congrArg Subtype.val hc
    let d : Setting Val := fun X => Classical.arbitrary _
    obtain ⟨b, hb⟩ := exists_ne (I d)
    have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop hc) (Function.update (fun Y _ => d Y) X fun _ => b)) X) d
    change ((single (Val := fun X => Setting Val → Val X) X I).value X).getD (Function.update (fun Y _ => d Y) X (fun _ => b) X) d = Function.update (fun Y _ => d Y) X (fun _ => b) X d at this
    simp at this
    exact hb this.symm
  · rintro h ⟨f, hf⟩ hc x
    obtain ⟨i, rfl, hi⟩ := rep f hf
    suffices H i = 1 from Subtype.ext (show H i * x.1 = x.1 by rw [this, one_mul])
    refine MulOpposite.unop_injective (funext fun F => funext fun X => funext fun v => ?_)
    change ((i.value X).getD (F X)) v = F X v
    rcases hX : i.value X with _ | I
    · rfl
    · by_cases hn : Nontrivial (Val X)
      · obtain ⟨J, hJ, hne⟩ := h X hn I (hi X I hX)
        have e := congrArg Subtype.val (hc ⟨H (single X J), Submonoid.subset_closure ⟨X, J, hJ, rfl⟩⟩)
        change H i * H (single X J) = H (single X J) * H i at e
        rw [← map_mul, ← map_mul] at e
        have e := congrFun (congrFun (congrArg MulOpposite.unop e) F) X
        change ((i * single X J).value X).getD (F X) = ((single X J * i).value X).getD (F X) at e
        simp [hX] at e
        exact absurd e hne
      · have := not_nontrivial_iff_subsingleton.1 hn
        exact Subsingleton.elim _ _

/-! ## Exact transformations -/

section exact

variable {Ψ Ψ' Ψ'' : Type w} [Mul Ψ] [Mul Ψ'] [Mul Ψ'']

/-- **`F'` is an exact transformation of `F` under `(τ, ω)`** (Definition 25). `Ψ` and `Ψ'` are intervention algebras that act on the two models by `a` and `a'`; a set of changes of models acts by itself.
Only products have to be kept: the neutral element of an intervention algebra need not leave every model as it is. -/
public structure IsExactTransformation (a : Ψ →ₙ* Interventional Val) (a' : Ψ' →ₙ* Interventional Val') (F : Mechanisms Val) (F' : Mechanisms Val')
    (τ : Setting Val →. Setting Val') (ω : Ψ →. Ψ') : Prop where
  algebra : IsInterventionAlgebra Ψ
  algebra' : IsInterventionAlgebra Ψ'
  surjective : ∀ w, ∃ v, w ∈ τ v
  surjective' : ∀ i', ∃ i, i' ∈ ω i
  mono : ∀ i j i' j', i' ∈ ω i → j' ∈ ω j → Below i j → Below i' j'
  /-- `τ` maps the solutions after `i` onto the solutions after `ω i`; a state that `τ` cannot translate becomes `Part.none`, which is no solution. -/
  commutes : ∀ i i', i' ∈ ω i → τ '' solutions ((a i).unop F) = Part.some '' solutions ((a' i').unop F')

/-- The equation of two sets, element by element. -/
public theorem image_eq_some_image_iff {A B : Type*} {τ : A →. B} {S : Set A} {T : Set B} :
    τ '' S = Part.some '' T ↔ (∀ v ∈ S, ∃ w ∈ T, w ∈ τ v) ∧ ∀ w ∈ T, ∃ v ∈ S, w ∈ τ v := by
  constructor
  · intro h
    constructor
    · intro v hv
      obtain ⟨w, hw, e⟩ := h.subset ⟨v, hv, rfl⟩
      exact ⟨w, hw, e ▸ Part.mem_some w⟩
    · intro w hw
      obtain ⟨v, hv, e⟩ := h.superset ⟨w, hw, rfl⟩
      exact ⟨v, hv, by rw [e]; exact Part.mem_some w⟩
  · rintro ⟨h, h'⟩
    ext p
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨w, hw, hvw⟩ := h v hv
      exact ⟨w, hw, (Part.eq_some_iff.2 hvw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hvw⟩ := h' w hw
      exact ⟨v, hv, Part.eq_some_iff.2 hvw⟩

/-- **Exact transformations compose** (Remark 27). -/
public theorem IsExactTransformation.comp {a : Ψ →ₙ* Interventional Val} {a' : Ψ' →ₙ* Interventional Val'} {a'' : Ψ'' →ₙ* Interventional Val''}
    {F : Mechanisms Val} {F' : Mechanisms Val'} {F'' : Mechanisms Val''} {τ : Setting Val →. Setting Val'} {ω : Ψ →. Ψ'}
    {τ' : Setting Val' →. Setting Val''} {ω' : Ψ' →. Ψ''} (h' : IsExactTransformation a' a'' F' F'' τ' ω') (h : IsExactTransformation a a' F F' τ ω) :
    IsExactTransformation a a'' F F'' (τ'.comp τ) (ω'.comp ω) where
  algebra := h.algebra
  algebra' := h'.algebra'
  surjective w'' := by
    obtain ⟨w, hw⟩ := h'.surjective w''
    obtain ⟨v, hv⟩ := h.surjective w
    exact ⟨v, Part.mem_bind_iff.2 ⟨w, hv, hw⟩⟩
  surjective' i'' := by
    obtain ⟨i', hi'⟩ := h'.surjective' i''
    obtain ⟨i, hi⟩ := h.surjective' i'
    exact ⟨i, Part.mem_bind_iff.2 ⟨i', hi, hi'⟩⟩
  mono i j i'' j'' hi hj hij := by
    obtain ⟨i', hi, hi'⟩ := Part.mem_bind_iff.1 hi
    obtain ⟨j', hj, hj'⟩ := Part.mem_bind_iff.1 hj
    exact h'.mono i' j' _ _ hi' hj' (h.mono i j _ _ hi hj hij)
  commutes i i'' hi := by
    obtain ⟨i', hi, hi'⟩ := Part.mem_bind_iff.1 hi
    obtain ⟨h₁, h₂⟩ := image_eq_some_image_iff.1 (h.commutes i i' hi)
    obtain ⟨h₁', h₂'⟩ := image_eq_some_image_iff.1 (h'.commutes i' i'' hi')
    refine image_eq_some_image_iff.2 ⟨fun v hv => ?_, fun w'' hw'' => ?_⟩
    · obtain ⟨w, hw, hvw⟩ := h₁ v hv
      obtain ⟨w'', hw'', hww⟩ := h₁' w hw
      exact ⟨w'', hw'', Part.mem_bind_iff.2 ⟨w, hvw, hww⟩⟩
    · obtain ⟨w, hw, hww⟩ := h₂' w'' hw''
      obtain ⟨v, hv, hvw⟩ := h₂ w hw
      exact ⟨v, hv, Part.mem_bind_iff.2 ⟨w, hvw, hww⟩⟩

/-! ### How good is an approximation? -/

/-- **How well `F'` approximates `F`** (Definition 41). `P` says which interventions to expect, `sim` compares two sets of states, and `S` is a statistic, such as the mean, of the result.
The result has a distribution only if it is a measurable function of the intervention. If it is not, the statistic gets the zero measure. -/
@[expose] public noncomputable def score (a : Ψ →ₙ* Interventional Val) (a' : Ψ' →ₙ* Interventional Val') (F : Mechanisms Val) (F' : Mechanisms Val')
    (τ : Setting Val →. Setting Val') (ω : Ψ →. Ψ') [MeasurableSpace ω.Dom] (P : Measure ω.Dom)
    (sim : Set (Part (Setting Val')) → Set (Part (Setting Val')) → ℝ) (S : Measure ℝ → ℝ) : ℝ :=
  S (P.map fun i : ω.Dom => sim (τ '' solutions ((a i).unop F)) (Part.some '' solutions ((a' (ω.fn i i.2)).unop F')))

/-- **`F'` is an `η`-approximate abstraction of `F`** (Definition 41): the score is above `η`. -/
@[expose] public def IsApproximateAbstraction (a : Ψ →ₙ* Interventional Val) (a' : Ψ' →ₙ* Interventional Val') (F : Mechanisms Val) (F' : Mechanisms Val')
    (τ : Setting Val →. Setting Val') (ω : Ψ →. Ψ') [MeasurableSpace ω.Dom] (P : Measure ω.Dom)
    (sim : Set (Part (Setting Val')) → Set (Part (Setting Val')) → ℝ) (S : Measure ℝ → ℝ) (η : ℝ) : Prop :=
  η < score a a' F F' τ ω P sim S

/-- **For an exact transformation the comparison always gives its value for equal states.** -/
public theorem IsExactTransformation.score_eq {a : Ψ →ₙ* Interventional Val} {a' : Ψ' →ₙ* Interventional Val'} {F : Mechanisms Val} {F' : Mechanisms Val'}
    {τ : Setting Val →. Setting Val'} {ω : Ψ →. Ψ'} (h : IsExactTransformation a a' F F' τ ω) [MeasurableSpace ω.Dom] (P : Measure ω.Dom) [IsProbabilityMeasure P]
    {sim : Set (Part (Setting Val')) → Set (Part (Setting Val')) → ℝ} {c : ℝ} (hc : ∀ T, sim T T = c) (S : Measure ℝ → ℝ) :
    score a a' F F' τ ω P sim S = S (Measure.dirac c) := by
  have (i : ω.Dom) : sim (τ '' solutions ((a i).unop F)) (Part.some '' solutions ((a' (ω.fn i i.2)).unop F')) = c := by
    exact (congrArg (fun T => sim T _) (h.commutes i (ω.fn i i.2) (Part.get_mem _))).trans (hc _)
  simp only [score, this, Measure.map_const, measure_univ, one_smul]

end exact

/-! ## Changes of coordinates -/

/-- The model in new coordinates `τ` (Definition 28). -/
@[expose] public def translate (τ : Setting Val ≃ Setting Val') (F : Mechanisms Val) : Mechanisms Val' := fun X w => τ (fun Y => F Y (τ.symm w)) X

public theorem translate_symm_translate (τ : Setting Val ≃ Setting Val') (F : Mechanisms Val) : translate τ.symm (translate τ F) = F := by
  funext X v
  change τ.symm (fun Y => τ (fun Z => F Z (τ.symm (τ v))) Y) X = _
  simp

public theorem mem_solutions_translate {τ : Setting Val ≃ Setting Val'} {F : Mechanisms Val} {w : Setting Val'} :
    w ∈ solutions (translate τ F) ↔ τ.symm w ∈ solutions F := by
  rw [mem_solutions, mem_solutions, ← funext_iff, ← funext_iff]
  exact ⟨fun h => τ.symm_apply_eq.2 h, fun h => τ.symm_apply_eq.1 h⟩

/-- A change of the new model, as a change of the old one: translate, change, translate back. -/
@[expose] public def pull (τ : Setting Val ≃ Setting Val') : Interventional Val' ≃* Interventional Val where
  toFun i := MulOpposite.op fun F => translate τ.symm (i.unop (translate τ F))
  invFun i := MulOpposite.op fun F => translate τ (i.unop (translate τ.symm F))
  left_inv i := MulOpposite.unop_injective <| funext fun F => by
    change translate τ (translate τ.symm (i.unop (translate τ (translate τ.symm F)))) = _
    have h (G : Mechanisms Val') : translate τ (translate τ.symm G) = G := translate_symm_translate τ.symm G
    rw [h, h]
  right_inv i := MulOpposite.unop_injective <| funext fun F => by
    change translate τ.symm (translate τ (i.unop (translate τ.symm (translate τ F)))) = _
    rw [translate_symm_translate, translate_symm_translate]
  map_mul' i j := MulOpposite.unop_injective <| funext fun F => by
    change translate τ.symm (j.unop (i.unop (translate τ F))) = translate τ.symm (j.unop (translate τ (translate τ.symm (i.unop (translate τ F)))))
    have h (G : Mechanisms Val') : translate τ (translate τ.symm G) = G := translate_symm_translate τ.symm G
    rw [h]

/-- For an assignment of values `pull` is print's formula (Remark 29): compute in the old coordinates, translate, set the values, translate back. -/
public theorem pull_act (τ : Setting Val ≃ Setting Val') (i : PartialSetting Val') (F : Mechanisms Val) :
    (pull τ (actHom Val' i)).unop F = fun X v => τ.symm (i.fill (τ fun Y => F Y v)) X := by
  funext X v
  change τ.symm (fun Y => (i.value Y).getD (τ (fun Z => F Z (τ.symm (τ v))) Y)) X = _
  rw [Equiv.symm_apply_apply]; rfl

/-- **Theorem 30: a model in new coordinates is an exact transformation**, for every intervention algebra `Ψ'` on the new model, with the same changes on the old one. -/
public theorem translate_isExactTransformation (τ : Setting Val ≃ Setting Val') (F : Mechanisms Val) {Ψ' : Submonoid (Interventional Val')}
    (h : IsInterventionAlgebra Ψ') :
    IsExactTransformation (Ψ'.map (pull τ : Interventional Val' →* Interventional Val)).subtype.toMulHom Ψ'.subtype.toMulHom F (translate τ F)
      (fun v => Part.some (τ v)) (fun i => Part.some (((pull τ).submonoidMap Ψ').symm i)) where
  algebra := IsInterventionAlgebra.congr h ((pull τ).submonoidMap Ψ').symm
  algebra' := h
  surjective w := ⟨τ.symm w, by simp⟩
  surjective' i' := ⟨(pull τ).submonoidMap Ψ' i', by simp⟩
  mono i j i' j' hi hj hij := by
    rw [Part.mem_some_iff] at hi hj
    subst hi hj
    exact (map_mul ((pull τ).submonoidMap Ψ').symm j i).symm.trans (congrArg _ hij)
  commutes i i' hi := by
    rw [Part.mem_some_iff] at hi
    obtain ⟨i, rfl⟩ := ((pull τ).submonoidMap Ψ').surjective i
    rw [MulEquiv.symm_apply_apply] at hi
    subst hi
    have key : (i'.1).unop (translate τ F) = translate τ ((pull τ i'.1).unop F) := (translate_symm_translate τ.symm _).symm
    refine image_eq_some_image_iff.2 ⟨fun v hv => ⟨τ v, ?_, Part.mem_some _⟩, fun w hw => ⟨τ.symm w, ?_, by simp⟩⟩
    · change τ v ∈ solutions ((i'.1).unop (translate τ F))
      rw [key, mem_solutions_translate, Equiv.symm_apply_apply]; exact hv
    · change w ∈ solutions ((i'.1).unop (translate τ F)) at hw
      rw [key, mem_solutions_translate] at hw; exact hw

/-- **Theorem 30 for hard interventions on the new variables.** -/
public theorem translate_hard [∀ X, Nonempty (Val' X)] (τ : Setting Val ≃ Setting Val') (F : Mechanisms Val) :
    IsExactTransformation ((hardInterventionals Val').map (pull τ : Interventional Val' →* Interventional Val)).subtype.toMulHom (hardInterventionals Val').subtype.toMulHom
      F (translate τ F) (fun v => Part.some (τ v)) (fun i => Part.some (((pull τ).submonoidMap (hardInterventionals Val')).symm i)) :=
  translate_isExactTransformation τ F hardInterventionals_isInterventionAlgebra

/-! ## Alignments and constructive abstraction -/

/-- All values of a family of partial values, if each is defined. -/
@[expose] public def allDefined {I : Type*} {B : I → Type*} (f : ∀ i, Part (B i)) : Part (∀ i, B i) := ⟨∀ i, (f i).Dom, fun h i => (f i).get (h i)⟩

public theorem mem_allDefined {I : Type*} {B : I → Type*} {f : ∀ i, Part (B i)} {b : ∀ i, B i} : b ∈ allDefined f ↔ ∀ i, b i ∈ f i := by
  constructor
  · rintro ⟨h, rfl⟩ i
    exact Part.get_mem (h i)
  · intro h
    exact ⟨fun i => Part.dom_iff_mem.2 ⟨_, h i⟩, funext fun i => Part.get_eq_of_mem (h i) _⟩

/-- **An alignment** (Definition 31): each high-level variable `X` has a group of low-level variables, those with `cell Y = some X`, and a partial map from their values onto the values of `X`. The variables
with `cell Y = none` are left out. -/
public structure Alignment (Val : V → Type w) (Val' : V' → Type w) where
  cell : V → Option V'
  cell_nonempty : ∀ X, ∃ Y, cell Y = some X
  map : ∀ X, (∀ Y : {Y // cell Y = some X}, Val Y) →. Val' X
  map_surjective : ∀ X a, ∃ s, a ∈ map X s

namespace Alignment

/-- The translation of states, group by group. -/
@[expose] public def toSetting (A : Alignment Val Val') : Setting Val →. Setting Val' := fun v => allDefined fun X => A.map X fun Y => v Y

public theorem mem_toSetting {A : Alignment Val Val'} {v : Setting Val} {w : Setting Val'} : w ∈ A.toSetting v ↔ ∀ X, w X ∈ A.map X fun Y => v Y :=
  mem_allDefined

/-- `i` fixes whole groups, nothing that is left out, and `i'` fixes the variables of these groups to the values that the maps give. -/
public structure Aligned (A : Alignment Val Val') (i : PartialSetting Val) (i' : PartialSetting Val') : Prop where
  out : ∀ Y, A.cell Y = none → i.value Y = none
  cells : ∀ X, (i'.value X = none ∧ ∀ Y, A.cell Y = some X → i.value Y = none) ∨
    ∃ s a, i'.value X = some a ∧ a ∈ A.map X s ∧ ∀ Y : {Y // A.cell Y = some X}, i.value Y = some (s Y)

public theorem Aligned.unique {A : Alignment Val Val'} {i : PartialSetting Val} {i' j' : PartialSetting Val'} (h : A.Aligned i i') (h' : A.Aligned i j') : i' = j' := by
  refine PartialSetting.ext (funext fun X => ?_)
  obtain ⟨Y, hY⟩ := A.cell_nonempty X
  rcases h.cells X with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩ <;> rcases h'.cells X with ⟨e', hn'⟩ | ⟨s', a', e', ha', hs'⟩
  · rw [e, e']
  · exact absurd ((hs' ⟨Y, hY⟩).symm.trans (hn Y hY)) (by simp)
  · exact absurd ((hs ⟨Y, hY⟩).symm.trans (hn' Y hY)) (by simp)
  · have : s = s' := funext fun Y => Option.some_injective _ ((hs Y).symm.trans (hs' Y))
    subst this
    rw [e, e', Part.mem_unique ha ha']

/-- The translation of interventions (Remark 32), defined exactly for those that fix whole groups, and nothing that is left out, to values that the maps can translate. -/
@[expose] public noncomputable def toHard (A : Alignment Val Val') : Hard Val →. Hard Val' := fun i => ⟨∃ i' : Hard Val', A.Aligned i.1 i'.1, fun h => h.choose⟩

public theorem mem_toHard {A : Alignment Val Val'} {i : Hard Val} {i' : Hard Val'} : i' ∈ A.toHard i ↔ A.Aligned i.1 i'.1 := by
  constructor
  · rintro ⟨h, rfl⟩
    exact h.choose_spec
  · intro h
    exact ⟨⟨i', h⟩, Subtype.ext ((Exists.choose_spec (⟨i', h⟩ : ∃ i' : Hard Val', A.Aligned i.1 i'.1)).unique h)⟩

end Alignment

/-- **`F'` is a constructive abstraction of `F` under the alignment `A`** (Definition 33). -/
@[expose] public def IsConstructiveAbstraction (A : Alignment Val Val') (F : Mechanisms Val) (F' : Mechanisms Val') : Prop :=
  IsExactTransformation ((actHom Val).comp (Hard Val).subtype).toMulHom ((actHom Val').comp (Hard Val').subtype).toMulHom F F' A.toSetting A.toHard

/-- **If the groups are finite, only the effects of interventions have to be checked.** -/
public theorem isConstructiveAbstraction_iff [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] {A : Alignment Val Val'} (hA : ∀ X, {Y | A.cell Y = some X}.Finite)
    {F : Mechanisms Val} {F' : Mechanisms Val'} :
    IsConstructiveAbstraction A F F' ↔ ∀ i ∈ Hard Val, ∀ i' ∈ Hard Val', A.Aligned i i' →
      (∀ v ∈ solutions (i.act F), ∃ w ∈ solutions (i'.act F'), w ∈ A.toSetting v) ∧ ∀ w ∈ solutions (i'.act F'), ∃ v ∈ solutions (i.act F), w ∈ A.toSetting v := by
  classical
  constructor
  · intro h i hi i' hi' hii
    exact image_eq_some_image_iff.1 (h.commutes ⟨i, hi⟩ ⟨i', hi'⟩ (Alignment.mem_toHard.2 hii))
  · intro h
    choose s hs using A.map_surjective
    refine ⟨hard_isInterventionAlgebra, hard_isInterventionAlgebra, fun w => ?_, fun i' => ?_, fun i j i' j' hi hj hij => ?_, fun i i' hi => ?_⟩
    · refine ⟨fun Y => if hY : ∃ X, A.cell Y = some X then s hY.choose (w hY.choose) ⟨Y, hY.choose_spec⟩ else Classical.arbitrary _, Alignment.mem_toSetting.2 fun X => ?_⟩
      convert hs X (w X) using 1
      congr 1
      funext ⟨Y, hY⟩
      have hY' : ∃ X, A.cell Y = some X := ⟨X, hY⟩
      have key : ∀ (Z : V') (hZ : A.cell Y = some Z), s Z (w Z) ⟨Y, hZ⟩ = s X (w X) ⟨Y, hY⟩ := by
        intro Z hZ
        obtain rfl : X = Z := Option.some_injective _ (hY.symm.trans hZ)
        rfl
      simp only [hY', dite_true]
      exact key _ _
    · let i : PartialSetting Val := ⟨fun Y => match hY : A.cell Y with
        | none => none
        | some X => (i'.1.value X).map fun a => s X a ⟨Y, hY⟩⟩
      have hval (Y : V) (X : V') (hY : A.cell Y = some X) : i.value Y = (i'.1.value X).map fun a => s X a ⟨Y, hY⟩ := by
        simp only [i]
        split
        · next h => exact absurd (hY.symm.trans h) (by simp)
        · next Z h =>
          obtain rfl : X = Z := Option.some_injective _ (hY.symm.trans h)
          rfl
      have hout (Y : V) (hY : A.cell Y = none) : i.value Y = none := by
        simp only [i]
        split
        · rfl
        · next Z h => exact absurd (hY.symm.trans h) (by simp)
      have hfin : i ∈ Hard Val := by
        refine ((mem_hard.1 i'.2).biUnion fun X _ => hA X).subset fun Y hY => ?_
        rcases hc : A.cell Y with _ | X
        · exact absurd (hout Y hc) hY
        · refine Set.mem_biUnion (x := X) (fun hX => hY ?_) hc
          rw [hval Y X hc, hX]; rfl
      refine ⟨⟨i, hfin⟩, Alignment.mem_toHard.2 ⟨hout, fun X => ?_⟩⟩
      rcases hX : i'.1.value X with _ | a
      · exact .inl ⟨rfl, fun Y hY => by rw [hval Y X hY, hX]; rfl⟩
      · exact .inr ⟨s X a, a, rfl, hs X a, fun Y => by rw [hval Y X Y.2, hX]; rfl⟩
    · have hi := Alignment.mem_toHard.1 hi
      have hj := Alignment.mem_toHard.1 hj
      refine Subtype.ext (le_iff.2 fun X a hX => ?_)
      have hij : ∀ X a, i.1.value X = some a → j.1.value X = some a := le_iff.1 (congrArg Subtype.val hij)
      obtain ⟨Y, hY⟩ := A.cell_nonempty X
      rcases hi.cells X with ⟨e, -⟩ | ⟨t, b, e, hb, ht⟩
      · exact absurd (hX.symm.trans e) (by simp)
      · rcases hj.cells X with ⟨-, hn⟩ | ⟨t', b', e', hb', ht'⟩
        · exact absurd ((hij Y _ (ht ⟨Y, hY⟩)).symm.trans (hn Y hY)) (by simp)
        · have : t = t' := funext fun Y => Option.some_injective _ ((hij _ _ (ht Y)).symm.trans (ht' Y))
          subst this
          rw [e', Part.mem_unique hb' hb, ← e, hX]
    · exact image_eq_some_image_iff.2 (h i.1 i.2 i'.1 i'.2 (Alignment.mem_toHard.1 hi))

/-- **Without loops one direction is enough**: if the detailed model always has a solution and the simple one never two, it is enough that solutions translate to solutions. -/
public theorem isConstructiveAbstraction_of_unique [∀ X, Nonempty (Val X)] [∀ X, Nonempty (Val' X)] {A : Alignment Val Val'}
    (hA : ∀ X, {Y | A.cell Y = some X}.Finite) {F : Mechanisms Val} {F' : Mechanisms Val'} (hF : ∀ i ∈ Hard Val, (solutions (i.act F)).Nonempty)
    (hF' : ∀ i' ∈ Hard Val', (solutions (i'.act F')).Subsingleton)
    (h : ∀ i ∈ Hard Val, ∀ i' ∈ Hard Val', A.Aligned i i' → ∀ v ∈ solutions (i.act F), ∃ w ∈ solutions (i'.act F'), w ∈ A.toSetting v) :
    IsConstructiveAbstraction A F F' :=
  (isConstructiveAbstraction_iff hA).2 fun i hi i' hi' hii => ⟨h i hi i' hi' hii, fun w hw => by
    obtain ⟨v, hv⟩ := hF i hi
    obtain ⟨w', hw', hvw⟩ := h i hi i' hi' hii v hv
    exact ⟨v, hv, hF' i' hi' hw' hw ▸ hvw⟩⟩

/-! ### The three steps -/

namespace Alignment

/-- Two alignments are equal if they have the same groups and translate every state in the same way. -/
public theorem ext_of_setting [∀ X, Nonempty (Val X)] {A B : Alignment Val Val'} (hc : ∀ Y, A.cell Y = B.cell Y)
    (hm : ∀ X (v : Setting Val) a, a ∈ A.map X (fun Y => v Y) ↔ a ∈ B.map X fun Y => v Y) : A = B := by
  classical
  obtain ⟨c, h₁, m, h₂⟩ := A
  obtain ⟨c', h₁', m', h₂'⟩ := B
  obtain rfl : c = c' := funext hc
  have : m = m' := by
    funext X s
    let v : Setting Val := fun Y => if h : c Y = some X then s ⟨Y, h⟩ else Classical.arbitrary _
    have hv : (fun Y : {Y // c Y = some X} => v Y) = s := funext fun Y => by simp [v, Y.2]
    exact Part.ext fun a => by simpa only [hv] using hm X v a
  subst this
  rfl

open Classical in
/-- Leave out the variables of `S` (Definition 36). -/
@[expose] public noncomputable def marginalize (Val : V → Type w) (S : Set V) : Alignment Val (fun Y : {Y // Y ∉ S} => Val Y) where
  cell Y := if h : Y ∈ S then none else some ⟨Y, h⟩
  cell_nonempty X := ⟨X, by simp [X.2]⟩
  map X s := Part.some (s ⟨X, by simp [X.2]⟩)
  map_surjective X a := by
    refine ⟨fun Y => (?_ : Y.1 = X.1) ▸ a, ?_⟩
    · obtain ⟨Y, hY⟩ := Y
      by_cases h : Y ∈ S
      · simp [h] at hY
      · simp only [h, dite_false, Option.some.injEq] at hY
        exact congrArg Subtype.val hY
    · simp

/-- Join each group of variables into one variable (Definition 37). Its value is the list of their values. -/
@[expose] public def mergeVariables (Val : V → Type w) (p : V → V') (hp : Function.Surjective p) : Alignment Val (fun X => ∀ Y : {Y // p Y = X}, Val Y) where
  cell Y := some (p Y)
  cell_nonempty X := (hp X).imp fun _ h => congrArg some h
  map _ s := Part.some fun Y => s ⟨Y, congrArg some Y.2⟩
  map_surjective _ a := ⟨fun Y => a ⟨Y, Option.some_injective _ Y.2⟩, Part.mem_some _⟩

/-- Give each variable new values (Definition 38). -/
@[expose] public def mergeValues {Val' : V → Type w} (δ : ∀ X, Val X →. Val' X) (hδ : ∀ X a, ∃ b, a ∈ δ X b) : Alignment Val Val' where
  cell Y := some Y
  cell_nonempty X := ⟨X, rfl⟩
  map X s := δ X (s ⟨X, rfl⟩)
  map_surjective X a := by
    obtain ⟨b, hb⟩ := hδ X a
    refine ⟨fun Y => (show X = Y.1 from (Option.some_injective _ Y.2).symm) ▸ b, ?_⟩
    simpa using hb

/-- First `A`, then `B` (Definition 39). -/
@[expose] public def comp (B : Alignment Val' Val'') (A : Alignment Val Val') : Alignment Val Val'' where
  cell Y := (A.cell Y).bind B.cell
  cell_nonempty X := by
    obtain ⟨Z, hZ⟩ := B.cell_nonempty X
    obtain ⟨Y, hY⟩ := A.cell_nonempty Z
    exact ⟨Y, by rw [hY, Option.bind_some, hZ]⟩
  map X s := (allDefined fun Z : {Z // B.cell Z = some X} => A.map Z fun Y => s ⟨Y, by rw [Y.2, Option.bind_some, Z.2]⟩).bind (B.map X)
  map_surjective X a := by
    classical
    obtain ⟨t, ht⟩ := B.map_surjective X a
    choose s hs using fun Z : {Z // B.cell Z = some X} => A.map_surjective Z (t Z)
    have ex (Y : {Y // (A.cell Y).bind B.cell = some X}) : ∃ Z : {Z // B.cell Z = some X}, A.cell Y = some Z.1 := by
      obtain ⟨Z, hZ, hZ'⟩ := Option.bind_eq_some_iff.1 Y.2
      exact ⟨⟨Z, hZ'⟩, hZ⟩
    refine ⟨fun Y => s (ex Y).choose ⟨Y, (ex Y).choose_spec⟩, Part.mem_bind_iff.2 ⟨t, mem_allDefined.2 fun Z => ?_, ht⟩⟩
    convert hs Z using 1
    congr 1
    funext ⟨Y, hY⟩
    have key : ∀ (Z' : {Z // B.cell Z = some X}) (h : A.cell Y = some Z'.1), s Z' ⟨Y, h⟩ = s Z ⟨Y, hY⟩ := by
      intro Z' h
      obtain rfl : Z = Z' := Subtype.ext (Option.some_injective _ (hY.symm.trans h))
      rfl
    exact key _ _

/-- **Proposition 40: every alignment is made of three steps**: leave out some variables, merge variables, merge values. -/
public theorem exists_decomposition [∀ X, Nonempty (Val X)] (A : Alignment Val Val') :
    ∃ (S : Set V) (p : {Y // Y ∉ S} → V') (hp : Function.Surjective p) (δ : ∀ X, (∀ Y : {Y // p Y = X}, Val Y.1) →. Val' X) (hδ : ∀ X a, ∃ b, a ∈ δ X b),
      A = (mergeValues δ hδ).comp ((mergeVariables (fun Y : {Y // Y ∉ S} => Val Y) p hp).comp (marginalize Val S)) := by
  classical
  let S : Set V := {Y | A.cell Y = none}
  have hS (Y : {Y // Y ∉ S}) : (A.cell Y).isSome := Option.isSome_iff_ne_none.2 Y.2
  let p : {Y // Y ∉ S} → V' := fun Y => (A.cell Y).get (hS Y)
  have hpc (Y : {Y // Y ∉ S}) : A.cell Y = some (p Y) := (Option.some_get (hS Y)).symm
  have hcp (Y : V) (X : V') (h : A.cell Y = some X) : ∃ hY : Y ∉ S, p ⟨Y, hY⟩ = X :=
    ⟨fun hY => absurd (h.symm.trans hY) (by simp), Option.some_injective _ ((hpc ⟨Y, _⟩).symm.trans h)⟩
  have hp : Function.Surjective p := fun X => by
    obtain ⟨Y, hY⟩ := A.cell_nonempty X
    exact ⟨_, (hcp Y X hY).choose_spec⟩
  let δ : ∀ X, (∀ Y : {Y // p Y = X}, Val Y.1) →. Val' X := fun X t => A.map X fun Y => t ⟨⟨Y, (hcp Y X Y.2).choose⟩, (hcp Y X Y.2).choose_spec⟩
  have hδ : ∀ X a, ∃ b, a ∈ δ X b := fun X a => by
    obtain ⟨s, hs⟩ := A.map_surjective X a
    exact ⟨fun Y => s ⟨Y.1, (hpc Y.1).trans (congrArg some Y.2)⟩, hs⟩
  refine ⟨S, p, hp, δ, hδ, ext_of_setting (fun Y => ?_) fun X v a => ?_⟩
  · by_cases h : Y ∈ S
    · simp only [comp, marginalize, h, dite_true]
      exact h
    · simp only [comp, marginalize, mergeVariables, mergeValues, h, dite_false, Option.bind_some]
      exact hpc ⟨Y, h⟩
  · constructor
    · intro ha
      exact Part.mem_bind_iff.2 ⟨fun _ Y => v Y.1.1, mem_allDefined.2 fun Z => Part.mem_bind_iff.2 ⟨fun Y => v Y.1.1, mem_allDefined.2 fun Y => Part.mem_some _,
        Part.mem_some _⟩, ha⟩
    · intro ha
      obtain ⟨t, ht, ha⟩ := Part.mem_bind_iff.1 ha
      have ht := mem_allDefined.1 ht ⟨X, rfl⟩
      obtain ⟨u, hu, ht⟩ := Part.mem_bind_iff.1 ht
      have hu (Y) : u Y = v Y.1.1 := Part.mem_some_iff.1 (mem_allDefined.1 hu Y)
      have ht : t ⟨X, rfl⟩ = fun Y : {Y // p Y = X} => u ⟨Y.1, congrArg some Y.2⟩ := by
        change t ⟨X, rfl⟩ ∈ Part.some _ at ht
        exact Part.mem_some_iff.1 ht
      change a ∈ δ X (t ⟨X, rfl⟩) at ha
      rw [ht] at ha
      simpa only [δ, hu] using ha

end Alignment

end AISafetyAtlas.Causal.Interventions
