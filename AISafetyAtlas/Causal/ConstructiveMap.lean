module

public import AISafetyAtlas.Causal.Abstraction
public import Mathlib.Logic.Function.DependsOn

import Mathlib.Tactic

/-!
# When do high-level variables rest on separate parts?

A map `τ` translates the states of a detailed model into states of a simple one. A detailed intervention implements a simple one if the states that it allows translate to exactly the states that the simple one
allows. The map is constructive if no detailed variable matters for two simple variables.

* `isConstructiveMap_iff_preserves` -- **the map is constructive if and only if interventions one after the other are translated one by one**. This holds if every simple intervention can be implemented, and only
  those detailed interventions count that touch no more than they need to: `targeted τ B` lets them fix variables that matter for a variable that they set, and variables from `B`, which matter for nothing.
* `isConstructiveMap_of_preserves` -- if the same holds for all detailed interventions that implement something, the map is constructive.
* `IsTauAbstraction`, `IsStrongAbstraction` -- the simple model is right about the detailed one, for some interventions or for all that implement something.
* `IsTauAbstraction.isConstructiveMap_iff_preserves` -- the first result for two such models.
* `isConstructiveMap_iff_alignment` -- with finitely many detailed variables, a constructive map is the same as an alignment in groups, with one map for each group.
* `existsUnique_solution_of_acyclic` -- a model with finitely many variables in which no variable is a cause of itself, directly or through others, has exactly one solution.

## Scope

* There may be infinitely many variables. Each simple variable must depend on the detailed variables that matter for it, and on nothing else; `dependsOn_relevant` proves this if it depends on finitely many.
* A simple variable may have only one possible value. `Implements` is a relation; it is a function if each simple variable has at least two values (`Implements.unique`).
* The two domains of the paper are `targeted τ (ignored τ)` and `targeted τ ∅`. Everything between them is included.
* The product `i * j` is first `i`, then `j`. Models may have loops, and then sets of solutions are compared.

## Provenance

S. Fan and J. Zhang, *Characterizing constructive causal abstraction via intervention composition*, arXiv:2612.29649 (2026): Definitions 2.1 to 2.6, equation 5, Theorems 2 and 3, Corollary 4. After the Lean proofs
in https://github.com/Psychedelegate/causal-abstraction-composition-lean (Apache-2.0, commit `3ed688d`), stated for the interventions of this library and with one proof for both domains. `existsUnique_solution_of_acyclic` is Definition 8 of Geiger and others (JMLR 26, 2025) for finitely many variables, and
`isConstructiveMap_iff_alignment` compares the constructive maps of Definition 2.5 with the partitions of D. Sutter and others (arXiv:2507.08802, 2025), Definition 2.
-/

namespace AISafetyAtlas.Causal.Interventions

universe u u' v v'

variable {V : Type u} {V' : Type u'} {Val : V → Type v} {Val' : V' → Type v'}

/-! ## The states that an intervention allows -/

namespace PartialSetting

/-- The states in which every variable that `i` fixes has its value. -/
@[expose] public def cylinder (i : PartialSetting Val) : Set (Setting Val) := {v | ∀ X a, i.value X = some a → v X = a}

/-- The intervention that fixes every variable. -/
@[expose] public def full (v : Setting Val) : PartialSetting Val := ⟨fun X => some (v X)⟩

open Classical in
/-- The part of `i` on the variables in `S`. -/
@[expose] public noncomputable def restrict (i : PartialSetting Val) (S : Set V) : PartialSetting Val := ⟨fun X => if X ∈ S then i.value X else none⟩

public theorem fill_mem_cylinder (i : PartialSetting Val) (v : Setting Val) : i.fill v ∈ i.cylinder := fun X a h => by simp [fill, h]

public theorem fill_eq_self {i : PartialSetting Val} {v : Setting Val} (h : v ∈ i.cylinder) : i.fill v = v := by
  funext X
  rcases hX : i.value X with _ | a
  · simp [fill, hX]
  · simp [fill, hX, h X a hX]

@[simp] public theorem cylinder_one : (1 : PartialSetting Val).cylinder = Set.univ := by ext v; simp [cylinder]

@[simp] public theorem cylinder_full (v : Setting Val) : (full v).cylinder = {v} := by
  ext w
  exact ⟨fun h => funext fun X => h X _ rfl, by rintro rfl X a h; exact Option.some_injective _ h⟩

/-- First `i`, then `j` allows the states that `j` makes of those that `i` allows. -/
public theorem cylinder_mul (i j : PartialSetting Val) : (i * j).cylinder = j.fill '' i.cylinder := by
  ext v
  constructor
  · intro h
    exact ⟨i.fill v, fill_mem_cylinder i v, by rw [← fill_mul, fill_eq_self h]⟩
  · rintro ⟨w, hw, rfl⟩
    rw [← fill_eq_self hw, ← fill_mul]
    exact fill_mem_cylinder _ _

public theorem full_mul (v : Setting Val) (i : PartialSetting Val) : full v * i = full (i.fill v) := by
  ext1; funext X
  rcases hX : i.value X with _ | a <;> simp [full, fill, hX]

public theorem support_mul (i j : PartialSetting Val) : (i * j).support = j.support ∪ i.support := by
  ext X; simp only [support, mul_value, Set.mem_ofPred_eq, Set.mem_union, ne_eq, Option.or_eq_none_iff, not_and_or]

public theorem cylinder_subset_restrict(i : PartialSetting Val) (S : Set V) : i.cylinder ⊆ (i.restrict S).cylinder := fun v hv X a h => by
  by_cases hX : X ∈ S
  · exact hv X a (by simpa [restrict, hX] using h)
  · simp [restrict, hX] at h

/-- Interventions that allow the same states do the same. -/
public theorem fill_eq_of_cylinder_eq {i j : PartialSetting Val} (h : i.cylinder = j.cylinder) : i.fill = j.fill := by
  have key (i j : PartialSetting Val) (h : i.cylinder = j.cylinder) (v : Setting Val) (X : V) (a : Val X) (hX : i.value X = some a) : j.fill v X = a :=
    (h ▸ fill_mem_cylinder j v : j.fill v ∈ i.cylinder) X a hX
  funext v X
  rcases hX : i.value X with _ | a
  · rcases hY : j.value X with _ | b
    · simp [fill, hX, hY]
    · rw [key j i h.symm v X b hY]; simp [fill, hY]
  · rw [key i j h v X a hX]; simp [fill, hX]

end PartialSetting

open PartialSetting

/-! ## Which variables matter -/

/-- The variables that matter for `f`: a change of this one alone can change `f`. -/
@[expose] public def relevant {β : Type*} (f : Setting Val → β) : Set V := {Y | ∃ v w : Setting Val, (∀ Z, Z ≠ Y → v Z = w Z) ∧ f v ≠ f w}

/-- **A function that depends on finitely many variables depends only on those that matter.** -/
public theorem dependsOn_relevant {β : Type*} {f : Setting Val → β} {s : Set V} (hs : s.Finite) (hf : DependsOn f s) : DependsOn f (relevant f) := by
  classical
  intro v w h
  have key (t : Finset V) : f (t.piecewise v w) = f w := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t _ ih =>
      rw [← ih, Finset.piecewise_insert]
      by_cases ha : a ∈ relevant f
      · congr 1
        funext Y
        by_cases hY : Y = a
        · subst hY; by_cases hYt : Y ∈ t <;> simp [hYt, h Y ha]
        · simp [hY]
      · by_contra hne
        exact ha ⟨_, _, fun Z hZ => by simp [hZ], hne⟩
  rw [← key hs.toFinset]
  exact hf fun Y hY => by simp [hY]

/-- **A model with finitely many variables and no loop has exactly one solution.** `Y` is a cause of `X` if a change of `Y` alone can change the mechanism of `X`, and no variable is a cause of itself, directly
or through others. -/
public theorem existsUnique_solution_of_acyclic [Finite V] [∀ X, Nonempty (Val X)] {F : Mechanisms Val}
    (h : ∀ X, ¬ Relation.TransGen (fun Y X => Y ∈ relevant (F X)) X X) : ∃! v, v ∈ solutions F := by
  let r : V → V → Prop := fun Y X => Y ∈ relevant (F X)
  have : Std.Irrefl (Relation.TransGen r) := ⟨h⟩
  exact existsUnique_solution (r := r) (Subrelation.wf (r := Relation.TransGen r) (fun h => Relation.TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl _))
    fun X v w hvw => dependsOn_relevant Set.finite_univ (fun _ _ h => congrArg (F X) (funext fun Y => h Y trivial)) fun Y hY => hvw Y hY

/-- The detailed variables that matter for the simple variable `X`. -/
@[expose] public def relevantTo (τ : Setting Val → Setting Val') (X : V') : Set V := relevant fun v => τ v X

/-- The detailed variables that matter for no simple variable. -/
@[expose] public def ignored (τ : Setting Val → Setting Val') : Set V := {Y | ∀ X, Y ∉ relevantTo τ X}

/-- **A constructive map** (Definition 2.5): no detailed variable matters for two simple variables. -/
@[expose] public def IsConstructiveMap (τ : Setting Val → Setting Val') : Prop := Pairwise fun X X' => Disjoint (relevantTo τ X) (relevantTo τ X')

/-- With finitely many detailed variables, each simple variable depends only on those that matter for it. -/
public theorem dependsOn_relevantTo [Finite V] (τ : Setting Val → Setting Val') (X : V') : DependsOn (fun v => τ v X) (relevantTo τ X) :=
  dependsOn_relevant Set.finite_univ fun _ _ h => congrArg (fun v => τ v X) (funext fun Y => h Y trivial)

section alignment

universe w

/-- **A map is constructive if and only if it works group by group**: each simple variable has its own group of detailed ones, and a map from their values to its value. The detailed variables are finitely many, every
simple state is reached, and each simple variable has at least two values. -/
public theorem isConstructiveMap_iff_alignment {V V' : Type w} {Val : V → Type w} {Val' : V' → Type w} [Finite V] [∀ X, Nonempty (Val X)] [∀ X, Nontrivial (Val' X)]
    {τ : Setting Val → Setting Val'} (hs : Function.Surjective τ) :
    IsConstructiveMap τ ↔ ∃ B : Alignment Val Val', (∀ X s, (B.map X s).Dom) ∧ ∀ v, τ v ∈ B.toSetting v := by
  classical
  constructor
  · intro hc
    let cell : V → Option V' := fun Y => if h : ∃ X, Y ∈ relevantTo τ X then some h.choose else none
    have hcell (Y : V) (X : V') (h : Y ∈ relevantTo τ X) : cell Y = some X := by
      have hex : ∃ X, Y ∈ relevantTo τ X := ⟨X, h⟩
      simp only [cell, hex, dite_true, Option.some_inj]
      by_contra hne
      exact Set.disjoint_left.1 (hc hne) hex.choose_spec h
    let ext (X : V') (s : ∀ Y : {Y // cell Y = some X}, Val Y) : Setting Val := fun Y => if h : cell Y = some X then s ⟨Y, h⟩ else Classical.arbitrary _
    have key (X : V') (v : Setting Val) : τ (ext X fun Y => v Y) X = τ v X := dependsOn_relevantTo τ X fun Y hY => by
      simp [ext, hcell Y X hY]
    refine ⟨⟨cell, fun X => ?_, fun X s => Part.some (τ (ext X s) X), fun X a => ?_⟩, fun _ _ => trivial, fun v => Alignment.mem_toSetting.2 fun X => ?_⟩
    · obtain ⟨a, b, hab⟩ := exists_pair_ne (Val' X)
      obtain ⟨v, hv⟩ := hs (Function.update (fun _ => Classical.arbitrary _) X a)
      obtain ⟨w, hw⟩ := hs (Function.update (fun _ => Classical.arbitrary _) X b)
      by_contra hn
      push Not at hn
      refine hab ?_
      have : τ v X = τ w X := dependsOn_relevantTo τ X fun Y hY => absurd (hcell Y X hY) (hn Y)
      simpa [hv, hw] using this
    · obtain ⟨v, hv⟩ := hs (Function.update (fun _ => Classical.arbitrary _) X a)
      refine ⟨fun Y => v Y, Part.mem_some_iff.2 ?_⟩
      rw [key X v, hv, Function.update_self]
    · exact Part.mem_some_iff.2 (key X v).symm
  · rintro ⟨B, -, hB⟩ X X' hne
    have h (Z : V') (Y : V) (hY : Y ∈ relevantTo τ Z) : B.cell Y = some Z := by
      by_contra hn
      obtain ⟨v, w, hvw, hd⟩ := hY
      refine hd (Part.mem_unique (Alignment.mem_toSetting.1 (hB v) Z) ?_)
      have e : (fun U : {U // B.cell U = some Z} => v U.1) = fun U : {U // B.cell U = some Z} => w U.1 := funext fun U => hvw _ fun e => hn (e ▸ U.2)
      rw [e]; exact Alignment.mem_toSetting.1 (hB w) Z
    exact Set.disjoint_left.2 fun Y h1 h2 => hne (Option.some_injective _ ((h X Y h1).symm.trans (h X' Y h2)))

end alignment

/-! ## Which intervention implements which -/

/-- `i` implements `j` (Definition 2.2): the states that `i` allows translate to exactly those that `j` allows. -/
@[expose] public def Implements (τ : Setting Val → Setting Val') (i : PartialSetting Val) (j : PartialSetting Val') : Prop := τ '' i.cylinder = j.cylinder

/-- If each simple variable has at least two possible values, an intervention implements at most one other. -/
public theorem Implements.unique [∀ X, Nontrivial (Val' X)] {τ : Setting Val → Setting Val'} {i : PartialSetting Val} {j j' : PartialSetting Val'}
    (h : Implements τ i j) (h' : Implements τ i j') : j = j' :=
  fill_injective (fun _ _ => inferInstance) (fun _ _ => inferInstance) (fill_eq_of_cylinder_eq (h.symm.trans h'))

/-- The interventions that implement something. -/
@[expose] public def canonical (τ : Setting Val → Setting Val') : Set (PartialSetting Val) := {i | ∃ j, Implements τ i j}

/-- **The interventions that touch no more than they need to**, up to variables from `B`: each variable that they fix is in `B`, or matters for a simple variable that they set. For `B = ignored τ` and `B = ∅` these are
the two domains of the paper (equation 4). -/
@[expose] public def targeted (τ : Setting Val → Setting Val') (B : Set V) : Set (PartialSetting Val) :=
  {i | ∃ j, Implements τ i j ∧ i.support ⊆ B ∪ ⋃ X ∈ j.support, relevantTo τ X}

/-- **Composition is preserved on `D`** (Definition 2.6): one intervention of `D` after another is in `D`, and implements what they implement, one after the other. -/
@[expose] public def Preserves (τ : Setting Val → Setting Val') (D : Set (PartialSetting Val)) : Prop :=
  ∀ i ∈ D, ∀ k ∈ D, i * k ∈ D ∧ ∀ i' k', Implements τ i i' → Implements τ k k' → Implements τ (i * k) (i' * k')

variable {τ : Setting Val → Setting Val'}

public theorem implements_full (v : Setting Val) : Implements τ (full v) (full (τ v)) := by simp [Implements]

private theorem support_restrict_subset (i : PartialSetting Val) (S : Set V) : (i.restrict S).support ⊆ S := fun X hX => by
  by_contra h; exact hX (by simp [restrict, h])

/-- **Nothing is lost if an intervention leaves alone what does not matter for its aim** (Lemma C.1). -/
public theorem Implements.restrict {i : PartialSetting Val} {j : PartialSetting Val'} (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (h : Implements τ i j)
    {S : Set V} (hS : ⋃ X ∈ j.support, relevantTo τ X ⊆ S) : Implements τ (i.restrict S) j := by
  apply subset_antisymm
  · rintro _ ⟨v, hv, rfl⟩ X a hX
    have h' : τ (i.fill v) ∈ j.cylinder := h ▸ ⟨_, fill_mem_cylinder i v, rfl⟩
    rw [← h' X a hX]
    refine hτ X fun Y hY => ?_
    have hYS : Y ∈ S := hS (Set.mem_biUnion (x := X) (by simp [support, hX]) hY)
    rcases hi : i.value Y with _ | b
    · simp [fill, hi]
    · simp [fill, hi, hv Y b (by simp [PartialSetting.restrict, hYS, hi])]
  · exact h.superset.trans (Set.image_mono (cylinder_subset_restrict i S))

/-- **Whatever can be implemented, an intervention that touches no more than it needs to can implement** (equation 5). -/
public theorem Implements.exists_targeted {i : PartialSetting Val} {j : PartialSetting Val'} (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (h : Implements τ i j)
    (B : Set V) : ∃ i' ∈ targeted τ B, Implements τ i' j :=
  ⟨_, ⟨j, h.restrict hτ subset_rfl, (support_restrict_subset _ _).trans Set.subset_union_right⟩, h.restrict hτ subset_rfl⟩

/-- What `i` implements, it also does to each single state. -/
private def Pointwise (τ : Setting Val → Setting Val') (i : PartialSetting Val) (j : PartialSetting Val') : Prop := ∀ v, τ (i.fill v) = j.fill (τ v)

private theorem pointwise_of_preserves {D : Set (PartialSetting Val)} (hD : ∀ v, ∃ q ∈ D, v ∈ q.cylinder ∧ Implements τ q (full (τ v))) (h : Preserves τ D)
    {i : PartialSetting Val} {j : PartialSetting Val'} (hi : i ∈ D) (hij : Implements τ i j) : Pointwise τ i j := fun v => by
  obtain ⟨q, hq, hv, hqv⟩ := hD v
  have key := (h q hq i hi).2 _ _ hqv hij
  rw [full_mul, Implements, cylinder_full, cylinder_mul] at key
  exact key.subset ⟨_, ⟨v, hv, rfl⟩, rfl⟩

/-- An intervention fixes nothing that matters for a simple variable that it leaves alone (Lemma B.1). -/
private theorem Pointwise.disjoint {i : PartialSetting Val} {j : PartialSetting Val'} (h : Pointwise τ i j) {X : V'} (hX : j.value X = none) :
    Disjoint i.support (relevantTo τ X) := Set.disjoint_left.2 fun Y hY ⟨v, w, hvw, hne⟩ => hne <| by
  have e : i.fill v = i.fill w := by
    funext Z
    by_cases hZ : Z = Y
    · subst hZ
      obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hY
      simp [fill, ha]
    · simp [fill, hvw Z hZ]
  have := congrFun ((h v).symm.trans ((congrArg τ e).trans (h w))) X
  simpa [fill, hX] using this

private theorem constructive_of_pointwise {D : Set (PartialSetting Val)} (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (hcov : ∀ j, ∃ i ∈ D, Implements τ i j)
    (hp : ∀ i ∈ D, ∀ j, Implements τ i j → Pointwise τ i j)
    (hD : ∀ X v, Implements τ ((full v).restrict (relevantTo τ X)) (single X (τ v X)) → (full v).restrict (relevantTo τ X) ∈ D) : IsConstructiveMap τ := by
  classical
  intro X X' hne
  refine Set.disjoint_left.2 fun Y hY hY' => ?_
  obtain ⟨v, -, -, -⟩ := id hY
  have himp : Implements τ ((full v).restrict (relevantTo τ X)) (single X (τ v X)) := by
    apply subset_antisymm
    · rintro _ ⟨w, hw, rfl⟩ Z a hZ
      by_cases h : Z = X
      · subst h
        rw [single_value_same, Option.some_inj] at hZ
        rw [← hZ]
        exact hτ Z fun U hU => hw U _ (by simp [PartialSetting.restrict, hU, full])
      · simp [single_value_ne h] at hZ
    · intro y hy
      let j : PartialSetting Val' := ⟨fun Z => if Z = X then none else some (y Z)⟩
      obtain ⟨i, hi, hij⟩ := hcov j
      have hdis := (hp i hi j hij).disjoint (X := X) (by simp [j])
      refine ⟨i.fill v, fun U a hU => ?_, ?_⟩
      · by_cases h : U ∈ relevantTo τ X
        · have hU' : i.value U = none := by
            by_contra hn; exact Set.disjoint_left.1 hdis hn h
          simp only [PartialSetting.restrict, h, if_true, full, Option.some_inj] at hU
          simp [fill, hU', hU]
        · simp [PartialSetting.restrict, h] at hU
      · rw [hp i hi j hij v]
        funext Z
        by_cases h : Z = X
        · subst h; simp [fill, j, hy Z _ (single_value_same Z (τ v Z))]
        · simp [fill, j, h]
  have hdis := (hp _ (hD X v himp) _ himp).disjoint (X := X') (single_value_ne hne.symm _)
  exact Set.disjoint_left.1 hdis (by simp [support, PartialSetting.restrict, hY, full]) hY'

/-- **Theorem 2: if composition is preserved by all interventions that implement something, and each simple intervention can be implemented, the map is constructive.** -/
public theorem isConstructiveMap_of_preserves (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (hcov : ∀ j, ∃ i, Implements τ i j) (h : Preserves τ (canonical τ)) :
    IsConstructiveMap τ :=
  constructive_of_pointwise (D := canonical τ) hτ (fun j => (hcov j).imp fun _ hi => ⟨⟨j, hi⟩, hi⟩)
    (fun _ hi _ => pointwise_of_preserves (D := canonical τ) (fun v => ⟨full v, ⟨_, implements_full v⟩, by simp, implements_full v⟩) h hi) fun _ _ h => ⟨_, h⟩

/-- **Theorem 3: the map is constructive if and only if composition is preserved by the interventions that touch no more than they need to**, if each simple intervention can be implemented. `B` is any set of
variables that matter for nothing. -/
public theorem isConstructiveMap_iff_preserves (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (hcov : ∀ j, ∃ i, Implements τ i j) {B : Set V} (hB : B ⊆ ignored τ) :
    IsConstructiveMap τ ↔ Preserves τ (targeted τ B) := by
  constructor
  · intro hc
    have hp : ∀ i ∈ targeted τ B, ∀ j, Implements τ i j → Pointwise τ i j := by
      rintro i ⟨j₀, h₀, hsupp⟩ j hij v
      rw [← fill_eq_of_cylinder_eq (h₀.symm.trans hij)]
      funext X
      rcases hX : j₀.value X with _ | a
      · have key : τ (i.fill v) X = τ v X := hτ X fun Y hY => by
          have hn : i.value Y = none := by
            by_contra hn
            rcases hsupp hn with h | h
            · exact hB h X hY
            · obtain ⟨X', hX', hY'⟩ := Set.mem_iUnion₂.1 h
              have hne : X' ≠ X := by rintro rfl; exact hX' hX
              exact Set.disjoint_left.1 (hc hne) hY' hY
          simp [fill, hn]
        simp [key, fill, hX]
      · have h' : τ (i.fill v) ∈ j₀.cylinder := h₀ ▸ ⟨_, fill_mem_cylinder i v, rfl⟩
        simp [h' X a hX, fill, hX]
    have hmul : ∀ i, ∀ k ∈ targeted τ B, ∀ i' k', Implements τ i i' → Implements τ k k' → Implements τ (i * k) (i' * k') := by
      intro i k hk i' k' hi hk'
      have e : (fun v => τ (k.fill v)) = fun v => k'.fill (τ v) := funext (hp k hk k' hk')
      rw [Implements, cylinder_mul, cylinder_mul, Set.image_image, e, ← Set.image_image k'.fill τ, hi]
    rintro i ⟨i₀, hi, hsi⟩ k ⟨k₀, hk, hsk⟩
    refine ⟨⟨i₀ * k₀, hmul i k ⟨k₀, hk, hsk⟩ i₀ k₀ hi hk, ?_⟩, hmul i k ⟨k₀, hk, hsk⟩⟩
    rw [support_mul, support_mul]
    refine Set.union_subset (hsk.trans ?_) (hsi.trans ?_) <;> refine Set.union_subset_union_right _ (Set.biUnion_mono ?_ fun _ _ => subset_rfl)
    · exact Set.subset_union_left
    · exact Set.subset_union_right
  · intro h
    refine constructive_of_pointwise (D := targeted τ B) hτ (fun j => ?_) (fun _ hi _ => pointwise_of_preserves (fun v => ?_) h hi) fun X v h => ⟨_, h, ?_⟩
    · obtain ⟨i, hi⟩ := hcov j
      exact hi.exists_targeted hτ B
    · have hi : Implements τ ((full v).restrict (⋃ X ∈ (full (τ v)).support, relevantTo τ X)) (full (τ v)) := (implements_full v).restrict hτ subset_rfl
      exact ⟨_, ⟨_, hi, (support_restrict_subset _ _).trans Set.subset_union_right⟩, cylinder_subset_restrict _ _ (by simp), hi⟩
    · refine (support_restrict_subset _ _).trans fun Y hY => .inr (Set.mem_biUnion (x := X) ?_ hY)
      simp [support]

/-- **Theorem 3 for finitely many detailed variables**, on both domains of the paper. -/
public theorem isConstructiveMap_iff_preserves_of_finite [Finite V] (hcov : ∀ j, ∃ i, Implements τ i j) :
    (IsConstructiveMap τ ↔ Preserves τ (targeted τ (ignored τ))) ∧ (IsConstructiveMap τ ↔ Preserves τ (targeted τ ∅)) :=
  ⟨isConstructiveMap_iff_preserves (dependsOn_relevantTo τ) hcov subset_rfl, isConstructiveMap_iff_preserves (dependsOn_relevantTo τ) hcov (Set.empty_subset _)⟩

/-! ## Two models -/

variable {E : Type*} {E' : Type*}

/-- **`F'` is a `τ`-abstraction of `F`** (Definition 2.3) for the detailed interventions `D` and the simple ones `D'`. A model has a context, such as its noise, and gives one deterministic model for each context. -/
public structure IsTauAbstraction (τ : Setting Val → Setting Val') (D : Set (PartialSetting Val)) (D' : Set (PartialSetting Val')) (F : E → Mechanisms Val)
    (F' : E' → Mechanisms Val') : Prop where
  surjective : Function.Surjective τ
  implements : ∀ i ∈ D, ∃ j ∈ D', Implements τ i j
  covers : ∀ j ∈ D', ∃ i ∈ D, Implements τ i j
  /-- One translation of contexts is right for all interventions: to intervene, solve and translate gives the solutions of the simple model after the intervention that is implemented. -/
  commutes : ∃ σ : E → E', Function.Surjective σ ∧ ∀ i ∈ D, ∀ j, Implements τ i j → ∀ e, τ '' solutions (i.act (F e)) = solutions (j.act (F' (σ e)))

/-- **A strong abstraction** (Definition 2.4): right for all interventions that implement something, and these implement every simple intervention. -/
@[expose] public def IsStrongAbstraction (τ : Setting Val → Setting Val') (F : E → Mechanisms Val) (F' : E' → Mechanisms Val') : Prop :=
  IsTauAbstraction τ (canonical τ) Set.univ F F'

/-- **Corollary 4: for an abstraction that is right for the interventions that touch no more than they need to, the map is constructive if and only if composition is preserved.** -/
public theorem IsTauAbstraction.isConstructiveMap_iff_preserves {F : E → Mechanisms Val} {F' : E' → Mechanisms Val'} {B : Set V} (h : IsTauAbstraction τ (targeted τ B) Set.univ F F')
    (hτ : ∀ X, DependsOn (fun v => τ v X) (relevantTo τ X)) (hB : B ⊆ ignored τ) : IsConstructiveMap τ ↔ Preserves τ (targeted τ B) :=
  Interventions.isConstructiveMap_iff_preserves hτ (fun j => (h.covers j trivial).imp fun _ hi => hi.2) hB

end AISafetyAtlas.Causal.Interventions
