module

public import AISafetyAtlas.Causal.ConstructiveMap
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Measure.OpenPos

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# A model without any causal links has every graph as its abstraction

The detailed model has two variables for each node, and none of its variables depends on another one. Still, for every graph without loops there is a simple model with exactly this graph that is right about the
detailed one, for all interventions that implement something. So a causal graph found by a perfect abstraction need not be the graph of anything in the detailed model: the links can come from the map.

* `isStrongAbstraction_dagMap` -- **one fixed model without links has a strong abstraction with every graph**.
* `graph_dagModel` -- the simple model depends on exactly the parents in the graph.
* `not_isConstructiveMap_dagMap` -- **if the graph has a link, the map is not constructive**: a detailed variable matters for both ends of the link.
* `exists_model_every_graph` -- the three together.
* `analyticAt_dagMap`, `analyticAt_dagModel`, `surjective_fderiv_dagMap`, `isOpenPosMeasure_dagMap` -- nothing here is irregular: map and mechanisms are analytic, the derivative of the map has full rank
  everywhere, and if every open set of noises has positive probability, so has every open set of simple states.

## Scope

* There may be infinitely many nodes, if every chain of parents ends and each node has finitely many parents. `Dag.ofAcyclic` is the case of a finite graph without loops. The regularity is for finitely many nodes.
* The abstraction is right for each value of the noise, so it is right for every distribution of the noise; the paper takes independent standard normal ones.

## Provenance

S. Fan and J. Zhang, *Characterizing constructive causal abstraction via intervention composition*, arXiv:2612.29649 (2026): Theorem 1 and Appendix A. After the Lean proof in
https://github.com/Psychedelegate/causal-abstraction-composition-lean (Apache-2.0, commit `3ed688d`), which numbers the nodes so that parents come first and leaves out the regularity.
-/

namespace AISafetyAtlas.Causal.Interventions

open PartialSetting Relation MeasureTheory

universe u

/-! ## Graphs -/

/-- The graph of a model: the variables on which the mechanism of `X` depends, for some context. -/
@[expose] public def graph {V : Type*} {Val : V → Type*} {E : Type*} (F : E → Mechanisms Val) (X : V) : Set V := {Y | ∃ e, Y ∈ relevant (F e X)}

/-- A directed graph without loops: finitely many parents for each node, and every chain of parents ends. -/
public structure Dag (N : Type u) where
  parents : N → Finset N
  wf : WellFounded fun Y X => Y ∈ parents X

/-- A finite graph without directed loops. -/
@[expose] public def Dag.ofAcyclic {N : Type u} [Finite N] (parents : N → Finset N) (h : ∀ X, ¬ TransGen (fun Y X => Y ∈ parents X) X X) : Dag N where
  parents := parents
  wf := by
    have : Std.Irrefl (TransGen fun Y X => Y ∈ parents X) := ⟨h⟩
    exact Subrelation.wf (fun h => TransGen.single h) (Finite.wellFounded_of_trans_of_irrefl (TransGen fun Y X => Y ∈ parents X))

variable {N : Type u}

theorem Dag.notMem_parents (G : Dag N) (X : N) : X ∉ G.parents X := fun h => G.wf.irrefl.irrefl X h

/-! ## The models and the map -/

/-- A mixture of `a` and `b` with weight `w` on `b`, on the scale of exponentials (equation 13). -/
@[expose] public noncomputable def mix (w a b : ℝ) : ℝ := Real.log ((1 - w) * Real.exp a + w * Real.exp b)

section mix

variable {w w' a a' b : ℝ}

theorem mix_arg_pos (h₀ : 0 < w) (h₁ : w < 1) (a b : ℝ) : 0 < (1 - w) * Real.exp a + w * Real.exp b := by
  have := sub_pos.2 h₁
  positivity

@[simp] public theorem mix_self (w a : ℝ) : mix w a a = a := by rw [mix, ← add_mul]; simp

theorem lt_mix_left (h₀ : 0 < w) (h₁ : w < 1) (a b : ℝ) : a + Real.log (1 - w) < mix w a b := by
  have h := sub_pos.2 h₁
  rw [mix, Real.lt_log_iff_exp_lt (mix_arg_pos h₀ h₁ a b), Real.exp_add, Real.exp_log h, mul_comm]
  exact lt_add_of_pos_right _ (by positivity)

theorem lt_mix_right (h₀ : 0 < w) (h₁ : w < 1) (a b : ℝ) : b + Real.log w < mix w a b := by
  have h := sub_pos.2 h₁
  rw [mix, Real.lt_log_iff_exp_lt (mix_arg_pos h₀ h₁ a b), Real.exp_add, Real.exp_log h₀, mul_comm]
  exact lt_add_of_pos_left _ (by positivity)

theorem mix_lt_mix_left (h₀ : 0 < w) (h₁ : w < 1) (h : a < a') : mix w a b < mix w a' b := by
  have := sub_pos.2 h₁
  exact Real.log_lt_log (mix_arg_pos h₀ h₁ a b) (by gcongr)

theorem mix_lt_mix_weight (h₀ : 0 < w) (h : w < w') (h₁ : w' < 1) (hab : a < b) : mix w a b < mix w' a b :=
  Real.log_lt_log (mix_arg_pos h₀ (h.trans h₁) a b) (by nlinarith [Real.exp_lt_exp.2 hab])

end mix

/-- **The detailed model**: two variables for each node, each equal to its own noise. -/
@[expose] public def edgeless (N : Type u) (e : N × Bool → ℝ) : Mechanisms fun _ : N × Bool => ℝ := fun X _ => e X

/-- **The simple model with graph `G`**: each node mixes its two noises, with a weight that grows with the sum of its parents. -/
@[expose] public noncomputable def dagModel (G : Dag N) (u : N → ℝ × ℝ) : Mechanisms fun _ : N => ℝ :=
  fun X y => mix (Real.sigmoid (∑ Y ∈ G.parents X, y Y)) (u X).1 (u X).2

/-- The two values of each node. -/
@[expose] public def pairs (z : N × Bool → ℝ) : N → ℝ × ℝ := fun X => (z (X, false), z (X, true))

/-- The simple model has exactly one solution, for all noises and after every intervention. -/
public theorem existsUnique_dagModel (G : Dag N) (u : N → ℝ × ℝ) (i : PartialSetting fun _ : N => ℝ) : ∃! y, y ∈ solutions (i.act (dagModel G u)) :=
  existsUnique_solution_act G.wf (fun X v w h => by simp only [dagModel]; rw [Finset.sum_congr rfl fun Y hY => h Y hY]) i

/-- **The map**: the solution of the simple model, with the two detailed values of each node in place of its noises. -/
@[expose] public noncomputable def dagMap (G : Dag N) (z : Setting fun _ : N × Bool => ℝ) : Setting fun _ : N => ℝ :=
  (existsUnique_dagModel G (pairs z) 1).choose

public theorem dagMap_apply (G : Dag N) (z : Setting fun _ : N × Bool => ℝ) (X : N) :
    dagMap G z X = mix (Real.sigmoid (∑ Y ∈ G.parents X, dagMap G z Y)) (z (X, false)) (z (X, true)) :=
  (existsUnique_dagModel G (pairs z) 1).choose_spec.1 X

public theorem eq_dagMap {G : Dag N} {z : Setting fun _ : N × Bool => ℝ} {y : Setting fun _ : N => ℝ}
    (h : ∀ X, y X = mix (Real.sigmoid (∑ Y ∈ G.parents X, y Y)) (z (X, false)) (z (X, true))) : y = dagMap G z :=
  (existsUnique_dagModel G (pairs z) 1).choose_spec.2 y h

/-- If both variables of each node have the same value, so has the node. -/
public theorem dagMap_diagonal (G : Dag N) (y : Setting fun _ : N => ℝ) : dagMap G (fun p => y p.1) = y := (eq_dagMap fun _ => (mix_self _ _).symm).symm

public theorem dagMap_surjective (G : Dag N) : Function.Surjective (dagMap G) := fun y => ⟨_, dagMap_diagonal G y⟩

/-- To set a node, set both of its variables to the value (equation 16). -/
public theorem implements_dagMap (G : Dag N) (j : PartialSetting fun _ : N => ℝ) : Implements (dagMap G) ⟨fun p => j.value p.1⟩ j := by
  apply subset_antisymm
  · rintro _ ⟨z, hz, rfl⟩ X a hX
    rw [dagMap_apply, hz (X, false) a hX, hz (X, true) a hX, mix_self]
  · intro y hy
    exact ⟨fun p => y p.1, fun p a hp => hy p.1 a hp, dagMap_diagonal G y⟩

/-- An intervention that implements something fixes no variable of a node that it does not set: the other values of the node could not be reached. -/
theorem value_eq_none {G : Dag N} {i : PartialSetting fun _ : N × Bool => ℝ} {j : PartialSetting fun _ : N => ℝ} (h : Implements (dagMap G) i j) {X : N}
    (hX : j.value X = none) (b : Bool) : i.value (X, b) = none := by
  classical
  by_contra hn
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hn
  let y₀ := j.fill fun _ => 0
  let w := Real.sigmoid (∑ Y ∈ G.parents X, y₀ Y)
  have h₀ : 0 < w := Real.sigmoid_pos _
  have h₁ : w < 1 := Real.sigmoid_lt_one _
  have reach (t : ℝ) : ∃ z ∈ i.cylinder, mix w (z (X, false)) (z (X, true)) = t := by
    have hy : Function.update y₀ X t ∈ j.cylinder := fun Y a hY => by
      have hne : Y ≠ X := by rintro rfl; simp [hX] at hY
      rw [Function.update_of_ne hne]
      exact fill_mem_cylinder j _ Y a hY
    obtain ⟨z, hz, e⟩ := h.superset hy
    refine ⟨z, hz, ?_⟩
    have key := dagMap_apply G z X
    rw [e, Function.update_self, Finset.sum_congr rfl fun Y hY => Function.update_of_ne (ne_of_mem_of_not_mem hY (G.notMem_parents X)) t y₀] at key
    exact key.symm
  cases b with
  | false =>
    obtain ⟨z, hz, e⟩ := reach (c + Real.log (1 - w))
    have := lt_mix_left h₀ h₁ (z (X, false)) (z (X, true))
    rw [e, hz _ _ hc] at this
    exact lt_irrefl _ this
  | true =>
    obtain ⟨z, hz, e⟩ := reach (c + Real.log w)
    have := lt_mix_right h₀ h₁ (z (X, false)) (z (X, true))
    rw [e, hz _ _ hc] at this
    exact lt_irrefl _ this

/-- **Theorem 1, the abstraction: the same model without links has a strong abstraction with every graph.** -/
public theorem isStrongAbstraction_dagMap (G : Dag N) : IsStrongAbstraction (dagMap G) (edgeless N) (dagModel G) where
  surjective := dagMap_surjective G
  implements _ hi := hi.imp fun _ h => ⟨trivial, h⟩
  covers j _ := ⟨_, ⟨j, implements_dagMap G j⟩, implements_dagMap G j⟩
  commutes := by
    refine ⟨pairs, fun u => ⟨fun p => if p.2 then (u p.1).2 else (u p.1).1, by funext X; simp [pairs]⟩, fun i _ j hij e => ?_⟩
    have hs : solutions (i.act (edgeless N e)) = {i.fill e} := by
      ext v; exact ⟨fun h => funext h, by rintro rfl; exact fun _ => rfl⟩
    have hmem : dagMap G (i.fill e) ∈ solutions (j.act (dagModel G (pairs e))) := fun X => by
      rcases hX : j.value X with _ | a
      · simp only [act, hX, Option.getD_none, dagModel, pairs]
        rw [dagMap_apply]
        simp [fill, value_eq_none hij hX]
      · simp only [act, hX, Option.getD_some]
        exact (hij ▸ ⟨_, fill_mem_cylinder i e, rfl⟩ : dagMap G (i.fill e) ∈ j.cylinder) X a hX
    rw [hs, Set.image_singleton]
    exact Set.Subset.antisymm (Set.singleton_subset_iff.2 hmem) fun y hy => (existsUnique_dagModel G (pairs e) j).unique hy hmem

/-- The detailed model has no links. -/
public theorem graph_edgeless (X : N × Bool) : graph (edgeless N) X = ∅ := by
  ext Y; simp [graph, relevant, edgeless]

/-- **Theorem 1, the graph: the simple model depends on the parents and on nothing else.** -/
public theorem graph_dagModel (G : Dag N) (X : N) : graph (dagModel G) X = G.parents X := by
  classical
  ext Y
  constructor
  · rintro ⟨u, v, w, h, hne⟩
    by_contra hY
    refine hne ?_
    simp only [dagModel]
    rw [Finset.sum_congr rfl fun Z hZ => h Z fun e => hY (e ▸ hZ)]
  · intro hY
    refine ⟨fun _ => (0, 1), 0, Pi.single Y 1, fun Z hZ => by simp [hZ], ne_of_lt ?_⟩
    refine mix_lt_mix_weight (Real.sigmoid_pos _) (Real.sigmoid_strictMono ?_) (Real.sigmoid_lt_one _) zero_lt_one
    rw [Finset.sum_pi_single', if_pos (Finset.mem_coe.1 hY)]
    simp

/-- **Theorem 1, the map: if the graph has a link from `Y` to `X`, a detailed variable of `Y` matters for both**, so the map is not constructive. -/
public theorem not_isConstructiveMap_dagMap (G : Dag N) {X Y : N} (h : Y ∈ G.parents X) : ¬ IsConstructiveMap (dagMap G) := by
  classical
  have hne : Y ≠ X := by rintro rfl; exact G.notMem_parents _ h
  let z : Setting fun _ : N × Bool => ℝ := Function.update 0 (X, true) 1
  let z' : Setting fun _ : N × Bool => ℝ := Function.update z (Y, false) 1
  have hz (Z : N) (hZ : Z ≠ X) : dagMap G z Z = 0 := by rw [dagMap_apply]; simp [z, hZ]
  have hz' (Z : N) (hZ : Z ≠ X) (hZY : Z ≠ Y) : dagMap G z' Z = 0 := by rw [dagMap_apply]; simp [z', z, hZ, hZY]
  have hY : dagMap G z Y < dagMap G z' Y := by
    have h := mix_lt_mix_left (b := 0) (Real.sigmoid_pos (∑ Z ∈ G.parents Y, dagMap G z' Z)) (Real.sigmoid_lt_one _) zero_lt_one
    rw [mix_self] at h
    rw [hz Y hne, dagMap_apply G z' Y]
    simpa [z', z, hne] using h
  have hsum : ∑ Z ∈ G.parents X, dagMap G z Z < ∑ Z ∈ G.parents X, dagMap G z' Z := by
    refine Finset.sum_lt_sum (fun Z hZ => ?_) ⟨Y, h, hY⟩
    by_cases hZY : Z = Y
    · exact hZY ▸ hY.le
    · have hZX : Z ≠ X := by rintro rfl; exact G.notMem_parents _ hZ
      rw [hz Z hZX, hz' Z hZX hZY]
  have hX : dagMap G z X < dagMap G z' X := by
    rw [dagMap_apply G z X, dagMap_apply G z' X]
    simpa [z', z, hne.symm] using mix_lt_mix_weight (Real.sigmoid_pos _) (Real.sigmoid_strictMono hsum) (Real.sigmoid_lt_one _) zero_lt_one
  have agree : ∀ p, p ≠ (Y, false) → z p = z' p := fun p hp => (Function.update_of_ne hp _ _).symm
  exact fun hc => Set.disjoint_left.1 (hc hne) (⟨z, z', agree, hY.ne⟩ : (Y, false) ∈ relevantTo (dagMap G) Y) ⟨z, z', agree, hX.ne⟩

/-- **Theorem 1: there is one model without links that has a strong abstraction with every graph, and if the graph has a link, the map of the abstraction is not constructive.** -/
public theorem exists_model_every_graph (N : Type u) : ∃ F : (N × Bool → ℝ) → Mechanisms fun _ : N × Bool => ℝ, (∀ X, graph F X = ∅) ∧
    ∀ G : Dag N, ∃ (τ : Setting (fun _ : N × Bool => ℝ) → Setting fun _ : N => ℝ) (F' : (N → ℝ × ℝ) → Mechanisms fun _ : N => ℝ),
      (∀ X, graph F' X = G.parents X) ∧ IsStrongAbstraction τ F F' ∧ ((∃ X, (G.parents X).Nonempty) → ¬ IsConstructiveMap τ) :=
  ⟨edgeless N, graph_edgeless, fun G => ⟨dagMap G, dagModel G, graph_dagModel G, isStrongAbstraction_dagMap G, fun ⟨_, _, h⟩ => not_isConstructiveMap_dagMap G h⟩⟩

/-! ## Regularity -/

section regularity

variable [Fintype N]

theorem analyticAt_mix {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {f g h : A → ℝ} {x : A} (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hh : AnalyticAt ℝ h x) : AnalyticAt ℝ (fun x => mix (Real.sigmoid (f x)) (g x) (h x)) x := by
  have ha : AnalyticAt ℝ (fun x => (1 - Real.sigmoid (f x)) * Real.exp (g x) + Real.sigmoid (f x) * Real.exp (h x)) x := by fun_prop
  change AnalyticAt ℝ (fun x => Real.log ((1 - Real.sigmoid (f x)) * Real.exp (g x) + Real.sigmoid (f x) * Real.exp (h x))) x
  exact AnalyticAt.fun_comp (analyticAt_log (mix_arg_pos (Real.sigmoid_pos (f x)) (Real.sigmoid_lt_one _) (g x) (h x))) ha

/-- The mechanisms are analytic in the noises and the other variables together. -/
public theorem analyticAt_dagModel (G : Dag N) (X : N) (p : (N → ℝ × ℝ) × (N → ℝ)) : AnalyticAt ℝ (fun p : (N → ℝ × ℝ) × (N → ℝ) => dagModel G p.1 X p.2) p := by
  have hu : AnalyticAt ℝ (fun p : (N → ℝ × ℝ) × (N → ℝ) => p.1 X) p := ((ContinuousLinearMap.proj X).comp (ContinuousLinearMap.fst ℝ (N → ℝ × ℝ) (N → ℝ))).analyticAt p
  refine analyticAt_mix (Finset.analyticAt_fun_sum _ fun Y _ => ?_) (analyticAt_fst.comp hu) (analyticAt_snd.comp hu)
  exact ((ContinuousLinearMap.proj Y).comp (ContinuousLinearMap.snd ℝ (N → ℝ × ℝ) (N → ℝ))).analyticAt p

/-- **The map is analytic.** -/
public theorem analyticAt_dagMap (G : Dag N) (z : N × Bool → ℝ) : AnalyticAt ℝ (dagMap G) z := by
  refine analyticAt_pi_iff.2 fun X => ?_
  induction X using G.wf.induction with
  | _ X ih =>
    have e : (fun z => dagMap G z X) = fun z => mix (Real.sigmoid (∑ Y ∈ G.parents X, dagMap G z Y)) (z (X, false)) (z (X, true)) := funext fun z => dagMap_apply G z X
    rw [e]
    exact analyticAt_mix (Finset.analyticAt_fun_sum _ fun Y hY => ih Y hY) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N × Bool => ℝ) (X, false)).analyticAt z)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : N × Bool => ℝ) (X, true)).analyticAt z)

/-- **The derivative of the map has full rank everywhere.** Near its value the map has a smooth right inverse: keep the second variable of each node and solve for the first. -/
public theorem surjective_fderiv_dagMap (G : Dag N) (z : N × Bool → ℝ) : Function.Surjective (fderiv ℝ (dagMap G) z) := by
  let w (y : N → ℝ) (X : N) : ℝ := Real.sigmoid (∑ Y ∈ G.parents X, y Y)
  let r (y : N → ℝ) (X : N) : ℝ := (Real.exp (y X) - w y X * Real.exp (z (X, true))) / (1 - w y X)
  let s (y : N → ℝ) (p : N × Bool) : ℝ := if p.2 then z p else Real.log (r y p.1)
  have h₁ (y : N → ℝ) (X : N) : 0 < 1 - w y X := sub_pos.2 (Real.sigmoid_lt_one _)
  have hr₀ (X : N) : r (dagMap G z) X = Real.exp (z (X, false)) := by
    have h := congrArg Real.exp (dagMap_apply G z X)
    rw [mix, Real.exp_log (mix_arg_pos (Real.sigmoid_pos _) (Real.sigmoid_lt_one _) _ _)] at h
    simp only [r]
    rw [div_eq_iff (h₁ _ X).ne', h]
    ring
  have hw (X : N) : DifferentiableAt ℝ (fun y => w y X) (dagMap G z) :=
    DifferentiableAt.sigmoid (DifferentiableAt.fun_sum fun Y _ => differentiableAt_apply Y _)
  have hr (X : N) : DifferentiableAt ℝ (fun y => r y X) (dagMap G z) := by
    change DifferentiableAt ℝ (fun y => (Real.exp (y X) - w y X * Real.exp (z (X, true))) / (1 - w y X)) (dagMap G z)
    fun_prop (disch := exact (h₁ _ X).ne')
  have hs : DifferentiableAt ℝ s (dagMap G z) := by
    refine differentiableAt_pi.2 fun p => ?_
    rcases p with ⟨X, _ | _⟩
    · simpa [s] using (hr X).log (by rw [hr₀]; exact (Real.exp_pos _).ne')
    · simp [s]
  have hsz : s (dagMap G z) = z := by
    funext p
    rcases p with ⟨X, _ | _⟩
    · simp [s, hr₀]
    · simp [s]
  have hinv : (fun y => dagMap G (s y)) =ᶠ[nhds (dagMap G z)] id := by
    have hpos : ∀ᶠ y in nhds (dagMap G z), ∀ X, 0 < r y X :=
      Filter.eventually_all.2 fun X => (hr X).continuousAt.eventually (lt_mem_nhds (by change 0 < r _ X; rw [hr₀]; exact Real.exp_pos _))
    filter_upwards [hpos] with y hy
    refine (eq_dagMap fun X => ?_).symm
    change y X = Real.log ((1 - w y X) * Real.exp (Real.log (r y X)) + w y X * Real.exp (z (X, true)))
    rw [Real.exp_log (hy X), mul_div_cancel₀ _ (h₁ y X).ne', sub_add_cancel, Real.log_exp]
  have hd : HasFDerivAt (dagMap G) (fderiv ℝ (dagMap G) z) (s (dagMap G z)) := by rw [hsz]; exact (analyticAt_dagMap G z).differentiableAt.hasFDerivAt
  have hid := (hd.comp (dagMap G z) hs.hasFDerivAt).unique ((hasFDerivAt_id (𝕜 := ℝ) (dagMap G z)).congr_of_eventuallyEq hinv)
  exact fun v => ⟨fderiv ℝ s (dagMap G z) v, congrArg (fun L => L v) hid⟩

/-- **If every open set of noises has positive probability, so has every open set of states of the simple model.** Its state for the noises `e` is `dagMap G e`. -/
public theorem isOpenPosMeasure_dagMap (G : Dag N) (μ : Measure (N × Bool → ℝ)) [μ.IsOpenPosMeasure] : (μ.map (dagMap G)).IsOpenPosMeasure :=
  (continuous_iff_continuousAt.2 fun z => (analyticAt_dagMap G z).continuousAt).isOpenPosMeasure_map (dagMap_surjective G)

end regularity

end AISafetyAtlas.Causal.Interventions
