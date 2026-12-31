module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.Congruence.Basic

import Mathlib.Tactic

/-!
# Interventions on a causal model, and how they combine

A deterministic causal model gives each variable a value as a function of the values of all variables. The variables may be infinitely many, and the model may have loops, so it
can have one solution, many or none. An intervention fixes some variables. Two interventions, one after the other, make a third one: on a variable that both fix, the second wins.

* `solutions`, `existsUnique_solution` -- the settings that satisfy all equations; there is exactly one if each variable depends only on earlier ones, in an order without endless descent.
* `PartialSetting`, `PartialSetting.act` -- an intervention that fixes any set of variables, and what it does to a model. `Hard` are those that fix finitely many.
* `IsInterventionAlgebra` -- a set with an operation that is the same, up to names, as the interventions on some set of variables.
* `collapse`, `equivalent_iff_collapse_perm`, `equivalent_iff_normalForm` -- **two sequences of single interventions have the same effect if and only if they have the same normal form**: keep the last
  one on each variable, and sort.
* `words_isInterventionAlgebra` -- **sequences of single interventions form an intervention algebra** if order matters only between interventions on the same variable, where the last one wins.
* `closure_isInterventionAlgebra`, `soft_isInterventionAlgebra` -- **so does any set of single interventions with everything they generate**, also soft ones, which replace the mechanism of a variable by
  another one.
* `le_iff` -- the order of an intervention algebra, `i ≤ j` if `i` after `j` changes nothing, is "`j` fixes all that `i` fixes, to the same values".

## Scope

* An intervention is an assignment of values. Two assignments can do the same to every model: to fix a variable that has only one possible value changes nothing. `act_injective` says that this is the only way.
  **The paper defines intervention algebras with functions on models, and then its Theorems 20 and 21 are false**: `docs/provenance/refutations/geiger-2025-intervention-algebras-literal.lean`. Its proof counts assignments.
  The paper's definition is `IsFunctionInterventionAlgebra` in `AISafetyAtlas.Causal.Abstraction`, with the exact conditions under which the two theorems hold for it.
* The operation keeps the order of time: `i * j` is first `i`, then `j`. The empty intervention is included.

## Provenance

A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, A. Arora, Z. Wu, N. Goodman, C. Potts and T. Icard, *Causal abstraction: a theoretical foundation for mechanistic interpretability*,
JMLR 26 (2025), 23-0058: Definitions 2 to 5, 8 to 11 and 15 to 18, Lemma 19, Theorems 20 and 21, Definition 24.
-/

namespace AISafetyAtlas.Causal.Interventions

universe u v w

variable {V : Type u} {Val : V → Type v}

/-! ## Models and their solutions -/

/-- A value for each variable. -/
public abbrev Setting (Val : V → Type v) := ∀ X, Val X

/-- A deterministic causal model: the value of each variable as a function of the values of all variables. -/
public abbrev Mechanisms (Val : V → Type v) := ∀ X, Setting Val → Val X

/-- The settings that satisfy every equation of the model. -/
@[expose] public def solutions (F : Mechanisms Val) : Set (Setting Val) := {v | ∀ X, v X = F X v}

public theorem mem_solutions {F : Mechanisms Val} {v : Setting Val} : v ∈ solutions F ↔ ∀ X, v X = F X v := Iff.rfl

/-- **A model has exactly one solution if each variable depends only on earlier ones.** `r Y X` says that `X` may depend on `Y`, and `r` has no endless descent. With infinitely many variables it is not enough
that there is no loop. -/
public theorem existsUnique_solution [∀ X, Nonempty (Val X)] {r : V → V → Prop} (hr : WellFounded r) {F : Mechanisms Val}
    (hF : ∀ X v w, (∀ Y, r Y X → v Y = w Y) → F X v = F X w) : ∃! v, v ∈ solutions F := by
  classical
  let d : Setting Val := fun X => Classical.arbitrary _
  let s : Setting Val := hr.fix fun X ih => F X fun Y => if h : r Y X then ih Y h else d Y
  have hs : s ∈ solutions F := fun X => by
    change hr.fix _ X = _
    rw [hr.fix_eq]
    exact hF X _ _ fun Y hY => by simp only [hY, dite_true]; rfl
  refine ⟨s, hs, fun v hv => funext fun X => ?_⟩
  induction X using hr.induction with
  | _ X ih => rw [hv X, hs X]; exact hF X _ _ ih

/-! ## Interventions -/

/-- An intervention: a value for some of the variables. -/
@[ext] public structure PartialSetting (Val : V → Type v) where
  /-- The value given to a variable, or `none` if the variable is left alone. -/
  value : ∀ X, Option (Val X)

namespace PartialSetting

/-- First `i`, then `j`: where both give a value, the value of `j` counts. -/
public instance : Monoid (PartialSetting Val) where
  one := ⟨fun _ => none⟩
  mul i j := ⟨fun X => (j.value X).or (i.value X)⟩
  one_mul i := by ext1; funext X; exact Option.or_none
  mul_one i := by ext1; funext X; exact Option.none_or
  mul_assoc i j k := by ext1; funext X; exact Option.or_assoc.symm

@[simp] public theorem one_value (X : V) : (1 : PartialSetting Val).value X = none := rfl

@[simp] public theorem mul_value (i j : PartialSetting Val) (X : V) : (i * j).value X = (j.value X).or (i.value X) := rfl

/-- The values of `i` where it gives one, and those of `v` elsewhere. -/
@[expose] public def fill (i : PartialSetting Val) (v : Setting Val) : Setting Val := fun X => (i.value X).getD (v X)

public theorem fill_mul (i j : PartialSetting Val) (v : Setting Val) : (i * j).fill v = j.fill (i.fill v) := by
  funext X; simp only [fill, mul_value]; cases j.value X <;> rfl

/-- The model after an intervention: the mechanism of a fixed variable becomes constant. -/
@[expose] public def act (i : PartialSetting Val) (F : Mechanisms Val) : Mechanisms Val := fun X v => (i.value X).getD (F X v)

public theorem act_one (F : Mechanisms Val) : (1 : PartialSetting Val).act F = F := rfl

public theorem act_mul (i j : PartialSetting Val) (F : Mechanisms Val) : (i * j).act F = j.act (i.act F) := by
  funext X v; simp only [act, mul_value]; cases j.value X <;> rfl

/-- Such a model has exactly one solution after every intervention. -/
public theorem existsUnique_solution_act [∀ X, Nonempty (Val X)] {r : V → V → Prop} (hr : WellFounded r) {F : Mechanisms Val}
    (hF : ∀ X v w, (∀ Y, r Y X → v Y = w Y) → F X v = F X w) (i : PartialSetting Val) : ∃! v, v ∈ solutions (i.act F) :=
  existsUnique_solution hr fun X v w h => by simp only [act, hF X v w h]

/-- The variables that `i` fixes. -/
@[expose] public def support (i : PartialSetting Val) : Set V := {X | i.value X ≠ none}

open Classical in
/-- The intervention that fixes one variable. -/
@[expose] public noncomputable def single (X : V) (a : Val X) : PartialSetting Val := ⟨Function.update (fun _ => none) X (some a)⟩

@[simp] public theorem single_value_same (X : V) (a : Val X) : (single X a).value X = some a := by simp [single]

public theorem single_value_ne {X Y : V} (h : Y ≠ X) (a : Val X) : (single X a).value Y = none := by simp [single, h]

/-- On the same variable the last intervention wins. -/
public theorem single_mul_same (X : V) (a b : Val X) : single X a * single X b = single X b := by
  ext1; funext Y
  by_cases h : Y = X
  · subst h; simp
  · simp [single_value_ne h]

/-- On different variables the order does not matter. -/
public theorem single_mul_comm {X Y : V} (h : X ≠ Y) (a : Val X) (b : Val Y) : single X a * single Y b = single Y b * single X a := by
  ext1; funext Z
  by_cases hX : Z = X
  · subst hX; simp [single_value_ne h]
  · simp [single_value_ne hX]

/-- An intervention acts on values: `i * j` acts as `i`, then `j`. -/
@[expose] public def fillHom (Val : V → Type v) : PartialSetting Val →* (Function.End (Setting Val))ᵐᵒᵖ where
  toFun i := MulOpposite.op i.fill
  map_one' := rfl
  map_mul' i j := MulOpposite.unop_injective (funext fun v => fill_mul i j v)

/-- Two interventions that fix only variables with at least two possible values and do the same to every setting are equal. -/
public theorem fill_injective [∀ X, Nonempty (Val X)] {i j : PartialSetting Val} (hi : ∀ X ∈ i.support, Nontrivial (Val X))
    (hj : ∀ X ∈ j.support, Nontrivial (Val X)) (h : i.fill = j.fill) : i = j := by
  classical
  have key (v : Setting Val) (X : V) : (i.value X).getD (v X) = (j.value X).getD (v X) := congrFun (congrFun h v) X
  let d : Setting Val := fun X => Classical.arbitrary _
  ext1; funext X
  rcases hx : i.value X with _ | a <;> rcases hy : j.value X with _ | b
  · rfl
  · have := hj X (by simp [support, hy])
    obtain ⟨c, hc⟩ := exists_ne b
    exact absurd (by simpa [hx, hy] using key (Function.update d X c) X) hc
  · have := hi X (by simp [support, hx])
    obtain ⟨c, hc⟩ := exists_ne a
    exact absurd (by simpa [hx, hy] using (key (Function.update d X c) X).symm) hc
  · simpa [hx, hy] using key d X

/-- **If every variable has at least two possible values, different interventions change some model in different ways.** -/
public theorem act_injective [∀ X, Nontrivial (Val X)] : Function.Injective (act (Val := Val)) := fun _ _ h =>
  fill_injective (fun _ _ => inferInstance) (fun _ _ => inferInstance) <| funext fun v => funext fun X =>
    congrFun (congrFun (congrFun h fun Y _ => v Y) X) v

end PartialSetting

open PartialSetting

/-- The interventions that fix finitely many variables. -/
@[expose] public def Hard (Val : V → Type v) : Submonoid (PartialSetting Val) where
  carrier := {i | i.support.Finite}
  one_mem' := by simp [support]
  mul_mem' {i j} hi hj := (hj.union hi).subset fun X hX => by
    simp only [support, mul_value, Set.mem_ofPred_eq, Set.mem_union, ne_eq, Option.or_eq_none_iff, not_and_or] at hX ⊢
    exact hX

public theorem mem_hard {i : PartialSetting Val} : i ∈ Hard Val ↔ i.support.Finite := Iff.rfl

public theorem single_mem_hard (X : V) (a : Val X) : single X a ∈ Hard Val :=
  (Set.finite_singleton X).subset fun Y hY => by
    by_contra h
    exact hY (single_value_ne h a)

/-- Every intervention on finitely many variables is a product of single ones. -/
public theorem hard_eq_closure : Hard Val = Submonoid.closure {i | ∃ X a, i = single X a} := by
  classical
  apply le_antisymm
  · intro i hi
    obtain ⟨s, hs⟩ : ∃ s : Finset V, i.support ⊆ s := ⟨(mem_hard.1 hi).toFinset, by simp⟩
    induction s using Finset.induction_on generalizing i with
    | empty =>
      have : i = 1 := by
        ext1; funext X; by_contra h; exact absurd (hs h) (by simp)
      exact this ▸ one_mem _
    | insert X s _ ih =>
      let i' : PartialSetting Val := ⟨Function.update i.value X none⟩
      have hsub : i'.support ⊆ s := fun Y hY => by
        by_cases h : Y = X
        · subst h; simp [i', support] at hY
        · have : Y ∈ i.support := by simpa [i', support, h] using hY
          simpa [h] using hs this
      have hi' := ih (s.finite_toSet.subset hsub) hsub
      rcases hx : i.value X with _ | a
      · have : i = i' := by ext1; simp [i', ← hx]
        exact this ▸ hi'
      · have : i = i' * single X a := by
          ext1; funext Y
          by_cases h : Y = X
          · subst h; simp [hx]
          · simp [i', single_value_ne h, h]
        exact this ▸ mul_mem hi' (Submonoid.subset_closure ⟨X, a, rfl⟩)
  · rw [Submonoid.closure_le]
    rintro _ ⟨X, a, rfl⟩
    exact single_mem_hard X a

/-! ## Intervention algebras -/

/-- **An intervention algebra**: a set with an operation that is, up to names, the interventions on finitely many of the variables of some model, one after the other. -/
@[expose] public def IsInterventionAlgebra (Λ : Type w) [Mul Λ] : Prop :=
  ∃ (V : Type w) (Val : V → Type w), (∀ X, Nonempty (Val X)) ∧ Nonempty (Λ ≃* Hard Val)

/-- `i ≤ j`: to do `i` after `j` changes nothing. -/
@[expose] public def Below {Λ : Type w} [Mul Λ] (i j : Λ) : Prop := j * i = j

/-- **For interventions the order is inclusion**: `j` fixes every variable that `i` fixes, to the same value. -/
public theorem le_iff {i j : PartialSetting Val} : Below i j ↔ ∀ X a, i.value X = some a → j.value X = some a := by
  constructor
  · intro h X a hX
    have := congrArg (fun k => k.value X) h
    simpa [hX] using this.symm
  · intro h
    refine PartialSetting.ext (funext fun X => ?_)
    rcases hX : i.value X with _ | a
    · simp [hX]
    · simp [hX, h X a hX]

/-! ### Sequences of single interventions -/

section words

variable {A : Type w} (r : Setoid A)

/-- The rules for sequences of single interventions: `r a b` says that `a` and `b` are on the same variable. On different variables the order does not matter, and on the same one the last wins. -/
public inductive Rule : FreeMonoid A → FreeMonoid A → Prop
  | swap {a b : A} : ¬ r a b → Rule (.of a * .of b) (.of b * .of a)
  | last {a b : A} : r a b → Rule (.of a * .of b) (.of b)

/-- The smallest congruence with these rules. -/
@[expose] public def equivalent : Con (FreeMonoid A) := conGen (Rule r)

/-- The possible values of a variable: the single interventions on it. -/
public abbrev ClassValue (q : Quotient r) : Type w := {a : A // Quotient.mk r a = q}

/-- The intervention that a sequence of single ones makes. -/
@[expose] public noncomputable def effect : FreeMonoid A →* PartialSetting (ClassValue r) :=
  FreeMonoid.lift fun a => single (Quotient.mk r a) ⟨a, rfl⟩

open Classical in
/-- Keep an element only if no later one is on the same variable. -/
@[expose] public noncomputable def collapse : List A → List A
  | [] => []
  | a :: l => if ∃ b ∈ l, r a b then collapse l else a :: collapse l

variable {r}

private theorem effect_cons (a : A) (l : List A) :
    effect r (FreeMonoid.ofList (a :: l)) = single (Quotient.mk r a) ⟨a, rfl⟩ * effect r (FreeMonoid.ofList l) := by
  rw [FreeMonoid.ofList_cons, map_mul]; congr 1

private theorem effect_eq_none {l : List A} {q : Quotient r} :
    (effect r (FreeMonoid.ofList l)).value q = none ↔ ∀ b ∈ l, Quotient.mk r b ≠ q := by
  induction l with
  | nil => simp [effect]
  | cons a l ih =>
    rw [effect_cons, mul_value, Option.or_eq_none_iff, ih, List.forall_mem_cons, and_comm]
    refine and_congr_left fun _ => ⟨fun h e => ?_, fun h => single_value_ne (Ne.symm h) _⟩
    subst e; simp at h

private theorem mem_of_mem_collapse {l : List A} {a : A} (h : a ∈ collapse r l) : a ∈ l := by
  induction l with
  | nil => exact h
  | cons b l ih =>
    rw [collapse] at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

/-- What stays after `collapse` is what the sequence does. -/
private theorem mem_collapse {l : List A} {a : A} :
    a ∈ collapse r l ↔ (effect r (FreeMonoid.ofList l)).value (Quotient.mk r a) = some ⟨a, rfl⟩ := by
  induction l with
  | nil => simp [collapse, effect]
  | cons b l ih =>
    rw [effect_cons, mul_value, collapse]
    by_cases hab : Quotient.mk r b = Quotient.mk r a
    · split_ifs with hb
      · rw [ih]
        obtain ⟨c, hc, hbc⟩ := hb
        have : (effect r (FreeMonoid.ofList l)).value (Quotient.mk r a) ≠ none := fun h =>
          effect_eq_none.1 h c hc ((Quotient.sound hbc).symm.trans hab)
        obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 this
        simp [hd]
      · have hn : (effect r (FreeMonoid.ofList l)).value (Quotient.mk r a) = none :=
          effect_eq_none.2 fun c hc e => hb ⟨c, hc, Quotient.exact (hab.trans e.symm)⟩
        have hnot : a ∉ collapse r l := by rw [ih, hn]; simp
        rw [hn, Option.none_or, List.mem_cons]
        constructor
        · rintro (rfl | h)
          · simp
          · exact absurd h hnot
        · intro h
          left
          have key : ∀ (q : Quotient r) (e : Quotient.mk r b = q) (x : ClassValue r q),
              (single (Quotient.mk r b) (⟨b, rfl⟩ : ClassValue r _)).value q = some x → x.1 = b := by
            rintro _ rfl x hx
            rw [single_value_same, Option.some_inj] at hx
            exact hx ▸ rfl
          exact key _ hab _ h
    · rw [single_value_ne (Ne.symm hab), Option.or_none, ← ih]
      split_ifs
      · rfl
      · rw [List.mem_cons, or_iff_right]
        rintro rfl
        exact hab rfl

private theorem collapse_pairwise (l : List A) : (collapse r l).Pairwise fun a b => ¬ r a b := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [collapse]
    split_ifs with h
    · exact ih
    · exact List.pairwise_cons.2 ⟨fun b hb hab => h ⟨b, mem_of_mem_collapse hb, hab⟩, ih⟩

private theorem equivalent_of_rule {x y : FreeMonoid A} (h : Rule r x y) : equivalent r x y := ConGen.Rel.of _ _ h

private theorem drop_first {a : A} {l : List A} (h : ∃ b ∈ l, r a b) :
    equivalent r (FreeMonoid.ofList (a :: l)) (FreeMonoid.ofList l) := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [FreeMonoid.ofList_cons, ← mul_assoc] at ih ⊢
    by_cases hac : r a c
    · exact (equivalent r).mul (equivalent_of_rule (.last hac)) ((equivalent r).refl _)
    · obtain ⟨b, hb, hab⟩ := h
      have hb' : b ∈ l := (List.mem_cons.1 hb).resolve_left fun e => hac (e ▸ hab)
      refine (equivalent r).trans ((equivalent r).mul (equivalent_of_rule (.swap hac)) ((equivalent r).refl _)) ?_
      rw [mul_assoc]
      exact (equivalent r).mul ((equivalent r).refl _) (ih ⟨b, hb', hab⟩)

private theorem equivalent_collapse (l : List A) : equivalent r (FreeMonoid.ofList l) (FreeMonoid.ofList (collapse r l)) := by
  induction l with
  | nil => exact (equivalent r).refl _
  | cons a l ih =>
    rw [collapse]
    split_ifs with h
    · exact (equivalent r).trans (drop_first h) ih
    · rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons]
      exact (equivalent r).mul ((equivalent r).refl _) ih

private theorem equivalent_of_perm {l l' : List A} (h : l.Perm l') (hl : l.Pairwise fun a b => ¬ r a b) :
    equivalent r (FreeMonoid.ofList l) (FreeMonoid.ofList l') := by
  induction h with
  | nil => exact (equivalent r).refl _
  | cons a _ ih =>
    rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons]
    exact (equivalent r).mul ((equivalent r).refl _) (ih (List.pairwise_cons.1 hl).2)
  | swap a b l =>
    simp only [FreeMonoid.ofList_cons, ← mul_assoc]
    exact (equivalent r).mul (equivalent_of_rule (.swap ((List.pairwise_cons.1 hl).1 a List.mem_cons_self))) ((equivalent r).refl _)
  | trans h₁ _ ih₁ ih₂ =>
    exact (equivalent r).trans (ih₁ hl) (ih₂ ((h₁.pairwise_iff fun h h' => h (r.symm h')).1 hl))

private theorem equivalent_le_ker : equivalent r ≤ Con.ker (effect r) := by
  refine Con.conGen_le.2 fun x y h => ?_
  rw [Con.ker_rel]
  cases h with
  | swap h =>
    simp only [effect, map_mul, FreeMonoid.lift_eval_of]
    exact single_mul_comm (fun e => h (Quotient.exact e)) _ _
  | @last a b h =>
    simp only [effect, map_mul, FreeMonoid.lift_eval_of]
    have key : ∀ (q : Quotient r) (e : Quotient.mk r b = q) (x : ClassValue r q),
        single q x * single (Quotient.mk r b) (⟨b, rfl⟩ : ClassValue r _) = single (Quotient.mk r b) ⟨b, rfl⟩ := by
      rintro _ rfl x; exact single_mul_same _ _ _
    exact key _ (Quotient.sound h).symm _

private theorem collapse_perm_of_effect {l l' : List A} (h : effect r (FreeMonoid.ofList l) = effect r (FreeMonoid.ofList l')) :
    (collapse r l).Perm (collapse r l') := by
  have nd (l : List A) : (collapse r l).Nodup := (collapse_pairwise l).imp fun h e => h (by subst e; exact r.refl _)
  exact (List.perm_ext_iff_of_nodup (nd l) (nd l')).2 fun a => by rw [mem_collapse, mem_collapse, h]

/-- **Two sequences are equivalent if and only if they do the same.** -/
public theorem equivalent_iff_effect {x y : FreeMonoid A} : equivalent r x y ↔ effect r x = effect r y := by
  refine ⟨fun h => (Con.ker_rel _).1 (equivalent_le_ker h), fun h => ?_⟩
  have := collapse_perm_of_effect (l := x.toList) (l' := y.toList) (by simpa using h)
  have hx := equivalent_collapse (r := r) x.toList
  have hy := equivalent_collapse (r := r) y.toList
  rw [FreeMonoid.ofList_toList] at hx hy
  exact (equivalent r).trans hx ((equivalent r).trans (equivalent_of_perm this (collapse_pairwise _)) ((equivalent r).symm hy))

/-- **Two sequences are equivalent if and only if `collapse` leaves the same elements**, in some order. -/
public theorem equivalent_iff_collapse_perm {l l' : List A} :
    equivalent r (FreeMonoid.ofList l) (FreeMonoid.ofList l') ↔ (collapse r l).Perm (collapse r l') := by
  refine ⟨fun h => collapse_perm_of_effect (equivalent_iff_effect.1 h), fun h => ?_⟩
  exact (equivalent r).trans (equivalent_collapse l) ((equivalent r).trans (equivalent_of_perm h (collapse_pairwise _))
    ((equivalent r).symm (equivalent_collapse l')))

open Classical in
/-- The normal form: `collapse`, then sort by the variable. -/
@[expose] public noncomputable def normalForm (r : Setoid A) [LinearOrder (Quotient r)] (l : List A) : List A :=
  (collapse r l).insertionSort fun a b => Quotient.mk r a ≤ Quotient.mk r b

/-- **Lemma 19: two sequences are equivalent if and only if they have the same normal form**, for any order of the variables. -/
public theorem equivalent_iff_normalForm [LinearOrder (Quotient r)] {l l' : List A} :
    equivalent r (FreeMonoid.ofList l) (FreeMonoid.ofList l') ↔ normalForm r l = normalForm r l' := by
  classical
  let le : A → A → Prop := fun a b => Quotient.mk r a ≤ Quotient.mk r b
  have : Std.Total le := ⟨fun a b => le_total _ _⟩
  have : IsTrans A le := ⟨fun a b c => le_trans⟩
  rw [equivalent_iff_collapse_perm]
  constructor
  · intro h
    have hp : (normalForm r l).Perm (normalForm r l') :=
      ((List.perm_insertionSort _ _).trans h).trans (List.perm_insertionSort _ _).symm
    refine hp.eq_of_pairwise (le := le) ?_ (List.pairwise_insertionSort le _) (List.pairwise_insertionSort le _)
    intro a b ha hb hab hba
    have ha' : a ∈ collapse r l := (List.perm_insertionSort _ _).mem_iff.1 ha
    have hb' : b ∈ collapse r l := h.mem_iff.2 ((List.perm_insertionSort _ _).mem_iff.1 hb)
    by_contra hne
    have : Std.Symm fun a b => ¬ r a b := ⟨fun _ _ h h' => h (r.symm h')⟩
    exact (collapse_pairwise l).forall ha' hb' hne (Quotient.exact (le_antisymm hab hba))
  · intro h
    exact (List.perm_insertionSort _ _).symm.trans ((List.Perm.of_eq h).trans (List.perm_insertionSort _ _))

private theorem mrange_effect : MonoidHom.mrange (effect r) = Hard (ClassValue r) := by
  rw [hard_eq_closure, effect, FreeMonoid.mrange_lift]
  congr 1
  ext i
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨_, _, rfl⟩
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨a, rfl⟩

/-- **Theorem 20: sequences of single interventions, up to the two rules, form an intervention algebra.** -/
public theorem words_isInterventionAlgebra (r : Setoid A) : IsInterventionAlgebra (equivalent r).Quotient := by
  refine ⟨Quotient r, ClassValue r, fun q => ?_, ⟨?_⟩⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q
    exact ⟨⟨a, rfl⟩⟩
  · have hker : equivalent r = Con.ker (effect r) := Con.ext fun x y => by rw [equivalent_iff_effect, Con.ker_rel]
    exact (Con.congr (c := equivalent r) (d := Con.ker (effect r)) (MulEquiv.refl _) (by rw [hker]; rfl)).trans ((Con.quotientKerEquivRange (effect r)).trans (MulEquiv.submonoidCongr mrange_effect))

end words

/-! ### Any set of single interventions -/

section closure

variable {V : Type w} {Val : V → Type w}

open Classical in
/-- An intervention with values from `S`, seen among all interventions. -/
private noncomputable def include' (S : ∀ X, Set (Val X)) :
    PartialSetting (fun X : {X // (S X).Nonempty} => {a // a ∈ S X.1}) →* PartialSetting Val where
  toFun i := ⟨fun X => if h : (S X).Nonempty then (i.value ⟨X, h⟩).map Subtype.val else none⟩
  map_one' := by ext1; funext X; simp
  map_mul' i j := by
    ext1; funext X
    simp only [mul_value]
    split_ifs with h
    · cases j.value ⟨X, h⟩ <;> simp
    · rfl

private theorem include_single (S : ∀ X, Set (Val X)) (X : {X // (S X).Nonempty}) (a : {a // a ∈ S X.1}) :
    include' S (single X a) = single X.1 a.1 := by
  ext1; funext Y
  by_cases h : Y = X.1
  · subst h; simp [include', X.2]
  · have h' (hY : (S Y).Nonempty) : (⟨Y, hY⟩ : {X // (S X).Nonempty}) ≠ X := fun e => h (congrArg Subtype.val e)
    simp only [include', MonoidHom.coe_mk, OneHom.coe_mk, single_value_ne h]
    split_ifs with hY
    · rw [single_value_ne (h' hY)]; rfl
    · rfl

private theorem include_injective (S : ∀ X, Set (Val X)) : Function.Injective (include' S) := fun i j h => by
  ext1; funext X
  have := congrArg (fun k => k.value X.1) h
  simp only [include', MonoidHom.coe_mk, OneHom.coe_mk, X.2, dite_true] at this
  exact Option.map_injective Subtype.val_injective this

private theorem map_include (S : ∀ X, Set (Val X)) :
    (Hard fun X : {X // (S X).Nonempty} => {a // a ∈ S X.1}).map (include' S) = Submonoid.closure {i | ∃ X, ∃ a ∈ S X, i = single X a} := by
  rw [hard_eq_closure, MonoidHom.map_mclosure]
  congr 1
  ext i
  constructor
  · rintro ⟨_, ⟨X, a, rfl⟩, rfl⟩
    exact ⟨X.1, a.1, a.2, include_single S X a⟩
  · rintro ⟨X, a, ha, rfl⟩
    exact ⟨_, ⟨⟨X, a, ha⟩, ⟨a, ha⟩, rfl⟩, include_single S _ _⟩

/-- **Any single interventions, with everything they generate, form an intervention algebra.** `S X` are the values to which `X` may be set. -/
public theorem closure_isInterventionAlgebra (S : ∀ X, Set (Val X)) :
    IsInterventionAlgebra (Submonoid.closure {i : PartialSetting Val | ∃ X, ∃ a ∈ S X, i = single X a}) :=
  ⟨_, _, fun X => X.2.to_subtype, ⟨((Submonoid.equivMapOfInjective _ _ (include_injective S)).trans (MulEquiv.submonoidCongr (map_include S))).symm⟩⟩

/-- **The same for what they do to settings**, as functions, one after the other. -/
public theorem fill_closure_isInterventionAlgebra [∀ X, Nonempty (Val X)] (S : ∀ X, Set (Val X)) :
    IsInterventionAlgebra (Submonoid.closure {f : (Function.End (Setting Val))ᵐᵒᵖ | ∃ X, ∃ a ∈ S X, f = fillHom Val (single X a)}) := by
  let S' : ∀ X, Set (Val X) := fun X => {a | a ∈ S X ∧ Nontrivial (Val X)}
  let C := Submonoid.closure {i : PartialSetting Val | ∃ X, ∃ a ∈ S' X, i = single X a}
  have hsupp : ∀ i ∈ C, ∀ X ∈ i.support, Nontrivial (Val X) := fun i hi => by
    induction hi using Submonoid.closure_induction with
    | mem i hi =>
      obtain ⟨Y, a, ha, rfl⟩ := hi
      intro X hX
      by_cases h : X = Y
      · subst h; exact ha.2
      · exact absurd (single_value_ne h a) hX
    | one => intro X hX; exact absurd rfl hX
    | mul i j _ _ hi hj =>
      intro X hX
      simp only [support, mul_value, Set.mem_ofPred_eq, ne_eq, Option.or_eq_none_iff, not_and_or] at hX
      exact hX.elim (hj X) (hi X)
  have hinj : Function.Injective ((fillHom Val).comp C.subtype) := fun i j h =>
    Subtype.ext (fill_injective (hsupp i i.2) (hsupp j j.2) (MulOpposite.op_injective h))
  have hrange : MonoidHom.mrange ((fillHom Val).comp C.subtype) =
      Submonoid.closure {f | ∃ X, ∃ a ∈ S X, f = fillHom Val (single X a)} := by
    rw [MonoidHom.mrange_comp, Submonoid.mrange_subtype, MonoidHom.map_mclosure]
    apply le_antisymm
    · refine Submonoid.closure_mono ?_
      rintro _ ⟨_, ⟨X, a, ha, rfl⟩, rfl⟩
      exact ⟨X, a, ha.1, rfl⟩
    · rw [Submonoid.closure_le]
      rintro _ ⟨X, a, ha, rfl⟩
      by_cases hn : Nontrivial (Val X)
      · exact Submonoid.subset_closure ⟨_, ⟨X, a, ⟨ha, hn⟩, rfl⟩, rfl⟩
      · have : fillHom Val (single X a) = 1 := by
          have := not_nontrivial_iff_subsingleton.1 hn
          refine MulOpposite.unop_injective (funext fun v => funext fun Y => ?_)
          by_cases h : Y = X
          · subst h; exact Subsingleton.elim _ _
          · change ((single X a).value Y).getD (v Y) = v Y
            rw [single_value_ne h]; rfl
        rw [this]; exact one_mem _
  obtain ⟨W, ValW, hW, ⟨e⟩⟩ := closure_isInterventionAlgebra S'
  let g := (fillHom Val).comp C.subtype
  have hg : Function.Bijective g.mrangeRestrict :=
    ⟨fun i j h => hinj (congrArg Subtype.val h), g.mrangeRestrict_surjective⟩
  exact ⟨W, ValW, hW, ⟨((MulEquiv.ofBijective g.mrangeRestrict hg).trans (MulEquiv.submonoidCongr hrange)).symm.trans e⟩⟩

/-- **Theorem 21: any set of soft interventions on single variables, with everything they generate, forms an intervention algebra.** A soft intervention replaces the mechanism of `X` by a mechanism from `S X`.
Models are the settings of the variables whose values are mechanisms, so this is `fill_closure_isInterventionAlgebra` for them. -/
public theorem soft_isInterventionAlgebra [∀ X, Nonempty (Val X)] (S : ∀ X, Set (Setting Val → Val X)) :
    IsInterventionAlgebra (Submonoid.closure {f : (Function.End (Mechanisms Val))ᵐᵒᵖ |
      ∃ X, ∃ I ∈ S X, f = fillHom (fun X => Setting Val → Val X) (single X I)}) :=
  fill_closure_isInterventionAlgebra S

end closure

end AISafetyAtlas.Causal.Interventions
