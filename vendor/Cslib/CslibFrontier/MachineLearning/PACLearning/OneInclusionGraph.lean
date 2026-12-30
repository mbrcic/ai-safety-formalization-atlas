/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module

public import CslibFrontier.MachineLearning.PACLearning.RealizableSample
public import CslibFrontier.MachineLearning.PACLearning.VCDimension
import CslibFrontier.MachineLearning.PACLearning.HausslerPacking
import Mathlib.Combinatorics.Hall.Finite

/-! # The one-inclusion graph predictor

Excerpt of the upstream file of the same name; see `vendor/Cslib/PROVENANCE.md`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace Cslib.MachineLearning.PACLearning

variable {α ι : Type*}

/-! ### 1. The one-inclusion graph and the `d * |S|` edge-density bound -/

/-- Canonical undirected edges `(i, f)` of the one-inclusion graph of `S : Finset (ι → Bool)`:
coordinate `i : ι` paired with the lower endpoint `f ∈ S` (`f i = false`) whose `i`-flip
`Function.update f i true` also belongs to `S` [HausslerLittlestoneWarmuth1994]. -/
def oneInclusionEdges [DecidableEq ι] [Fintype ι] (S : Finset (ι → Bool)) :
    Finset (ι × (ι → Bool)) :=
  (Finset.univ ×ˢ S).filter fun e => e.2 e.1 = false ∧ Function.update e.2 e.1 true ∈ S

@[simp]
theorem mem_oneInclusionEdges [DecidableEq ι] [Fintype ι] {S : Finset (ι → Bool)}
    {e : ι × (ι → Bool)} :
    e ∈ oneInclusionEdges S ↔
      e.2 ∈ S ∧ e.2 e.1 = false ∧ Function.update e.2 e.1 true ∈ S := by
  simp only [oneInclusionEdges, mem_filter, mem_product, mem_univ, true_and]

theorem oneInclusionEdges_mono [DecidableEq ι] [Fintype ι] {S₁ S₂ : Finset (ι → Bool)}
    (h : S₁ ⊆ S₂) : oneInclusionEdges S₁ ⊆ oneInclusionEdges S₂ := fun _ he =>
  let ⟨h1, h2, h3⟩ := mem_oneInclusionEdges.mp he
  mem_oneInclusionEdges.mpr ⟨h h1, h2, h h3⟩

/-- **Haussler–Littlestone–Warmuth subgraph edge-density bound**
[HausslerLittlestoneWarmuth1994, Lemma 2.4 (locator unverified)]: if `S : Finset (ι → Bool)`
shatters no finite set of more than `d` coordinates, then `(oneInclusionEdges S).card ≤ d * S.card`.
Apply the weighted hypercube edge bound to the indicator of `S`.
-/
theorem card_oneInclusionEdges_le_mul_card [DecidableEq ι] [Fintype ι] {d : ℕ}
    {S : Finset (ι → Bool)}
    (hS : ∀ W : Finset ι, SetShatters (S : Set (ι → Bool)) ↑W → W.card ≤ d) :
    (oneInclusionEdges S).card ≤ d * S.card := by
  classical
  let μ (f : ι → Bool) : ℝ := if f ∈ S then 1 else 0
  have hsupport : {f | 0 < μ f} = (S : Set (ι → Bool)) := Set.ext fun f => by
    by_cases hf : f ∈ S <;> simp [μ, hf]
  have hedges : hypercubeEdgeMinSum μ = ((oneInclusionEdges S).card : ℝ) := by
    let edgeWeight (e : ι × (ι → Bool)) : ℝ := if e ∈ oneInclusionEdges S then 1 else 0
    rw [hypercubeEdgeMinSum_eq_sum]
    refine (sum_congr rfl (g := fun i => ∑ f : ι → Bool, edgeWeight (i, f)) fun i _ =>
      sum_congr rfl fun f _ => by
        by_cases hf : f ∈ S <;> by_cases hbit : f i = false <;>
          by_cases hnext : Function.update f i true ∈ S <;>
          simp [μ, edgeWeight, mem_oneInclusionEdges, hf, hbit, hnext]).trans ?_
    rw [← Fintype.sum_prod_type edgeWeight]
    simp only [edgeWeight, sum_boole, filter_mem_eq_inter, univ_inter]
  have hb := sum_min_update_le_mul_sum (μ := μ)
    (fun _ => by
      dsimp only [μ]
      split_ifs <;> positivity)
    (fun W hW => hS W (hsupport ▸ hW))
  rw [hedges, show (∑ f : ι → Bool, μ f) = (S.card : ℝ) by simp [μ]] at hb
  exact_mod_cast hb

/-! ### 2. Bounded-outdegree orientation via Hall's marriage theorem -/

/-- The tail endpoint of edge `e = (i, f)` under orientation `orient`: when `orient e = true` the
edge points from `f` (`e.2 e.1 = false`) to `Function.update f i true`, so the tail is `f`; when
`orient e = false` the tail is `Function.update f i true`. -/
def tailEndpoint [DecidableEq ι] (orient : (ι × (ι → Bool)) → Bool)
    (e : ι × (ι → Bool)) : ι → Bool :=
  Function.update e.2 e.1 (!orient e)

/-- Outdegree of `g` in `oneInclusionEdges S` under edge orientation `orient`. -/
def oneInclusionOutdegree [DecidableEq ι] [Fintype ι] (S : Finset (ι → Bool))
    (orient : (ι × (ι → Bool)) → Bool) (g : ι → Bool) : ℕ :=
  ((oneInclusionEdges S).filter fun e => tailEndpoint orient e = g).card

/-- **Haussler–Littlestone–Warmuth Bounded-Outdegree Orientation Lemma**
[HausslerLittlestoneWarmuth1994, §2.3 (locator unverified)]: if `S : Finset (ι → Bool)` shatters no
finite set of more than `d` coordinates, then `oneInclusionEdges S` admits an orientation `orient`
in which every vertex has outdegree at most `d`. -/
theorem exists_orientation_outdegree_le [DecidableEq ι] [Fintype ι] {d : ℕ}
    {S : Finset (ι → Bool)}
    (hS : ∀ W : Finset ι, SetShatters (S : Set (ι → Bool)) ↑W → W.card ≤ d) :
    ∃ orient : (ι × (ι → Bool)) → Bool, ∀ g : ι → Bool, oneInclusionOutdegree S orient g ≤ d := by
  classical
  let E := (oneInclusionEdges S : Set (ι × (ι → Bool)))
  let slots : E → Finset ((ι → Bool) × Fin d) := fun e =>
    ({e.val.2, Function.update e.val.2 e.val.1 true} : Finset (ι → Bool)) ×ˢ Finset.univ
  have hHall : ∀ A : Finset E, A.card ≤ (A.biUnion slots).card := fun A => by
    let U : Finset (ι → Bool) :=
      A.biUnion fun e => ({e.val.2, Function.update e.val.2 e.val.1 true} : Finset (ι → Bool))
    have hUS : U ⊆ S := Finset.biUnion_subset.mpr fun e _ =>
      let ⟨he0, _, he1⟩ := mem_oneInclusionEdges.mp e.property
      insert_subset he0 (singleton_subset_iff.mpr he1)
    have hsub_edges : A.image Subtype.val ⊆ oneInclusionEdges U := fun _ he' => by
      rcases mem_image.mp he' with ⟨e, heA, rfl⟩
      exact mem_oneInclusionEdges.mpr ⟨mem_biUnion.mpr ⟨e, heA, mem_insert_self _ _⟩,
        (mem_oneInclusionEdges.mp e.property).2.1,
        mem_biUnion.mpr ⟨e, heA, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    calc A.card = (A.image Subtype.val).card :=
            (card_image_of_injective A Subtype.coe_injective).symm
      _ ≤ (oneInclusionEdges U).card := card_le_card hsub_edges
      _ ≤ d * U.card := card_oneInclusionEdges_le_mul_card fun W hW =>
            hS W (hW.superset (coe_subset.mpr hUS))
      _ = (A.biUnion slots).card := by
            rw [show A.biUnion slots = U ×ˢ (Finset.univ : Finset (Fin d)) from
              Finset.ext fun ⟨_, _⟩ => by simp [slots, U],
              card_product, card_univ, Fintype.card_fin, mul_comm]
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' slots).mp hHall
  let orient : (ι × (ι → Bool)) → Bool := fun e =>
    if he : e ∈ oneInclusionEdges S then decide ((φ ⟨e, he⟩).1 = e.2) else false
  have htail_eq (e : ι × (ι → Bool)) (he : e ∈ oneInclusionEdges S) :
      tailEndpoint orient e = (φ ⟨e, he⟩).1 := by
    have hfalse : e.2 e.1 = false := (mem_oneInclusionEdges.mp he).2.1
    simp only [tailEndpoint, orient, he, ↓reduceDIte]
    rcases mem_insert.mp (mem_product.mp (hφ_mem ⟨e, he⟩)).1 with h0 | h1
    · simp only [h0, decide_true, Bool.not_true]
      rw [← hfalse, Function.update_eq_self]
    · have h1' : (φ ⟨e, he⟩).1 = Function.update e.2 e.1 true := mem_singleton.mp h1
      have hne : (φ ⟨e, he⟩).1 ≠ e.2 := fun heq => Bool.false_ne_true <| by
        simpa only [hfalse, Function.update_self] using congrFun (heq.symm.trans h1') e.1
      rw [decide_eq_false hne, Bool.not_false, h1']
  refine ⟨orient, fun g => ?_⟩
  let outEdges := (oneInclusionEdges S).filter fun e => tailEndpoint orient e = g
  have hinj : Function.Injective
      (fun x : outEdges => (φ ⟨x.val, (mem_filter.mp x.property).1⟩).2) := fun x₁ x₂ h2 => by
    rcases mem_filter.mp x₁.property with ⟨he₁, ht₁⟩
    rcases mem_filter.mp x₂.property with ⟨he₂, ht₂⟩
    exact Subtype.ext <| congrArg (·.val) <| hφ_inj <|
      Prod.ext ((htail_eq _ he₁).symm.trans (ht₁.trans (ht₂.symm.trans (htail_eq _ he₂)))) h2
  simpa only [Fintype.card_coe, oneInclusionOutdegree, outEdges] using
    (Fintype.card_le_of_injective _ hinj).trans_eq (Fintype.card_fin d)

/-! ### 3. Parameter-free one-inclusion learner and transductive leave-one-out bound -/

/-- Finite set of labelings `↑U → Bool` realized by `C` on `U : Finset α`. -/
private noncomputable def resFinset (C : ConceptClass α Bool) (U : Finset α) :
    Finset (↑U → Bool) :=
  open Classical in
  letI : DecidableEq α := Classical.decEq α
  Finset.univ.filter fun f : ↑U → Bool => ∃ c ∈ C, ∀ u : ↑U, f u = c u.val

private theorem mem_resFinset {C : ConceptClass α Bool} {U : Finset α} {f : ↑U → Bool} :
    f ∈ resFinset C U ↔ ∃ c ∈ C, ∀ u : ↑U, f u = c u.val := by
  simp [resFinset]

private theorem card_le_of_setShatters_resFinset {C : ConceptClass α Bool} {U : Finset α}
    {d : ℕ} (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    (W : Finset ↑U) (hW : SetShatters (resFinset C U : Set (↑U → Bool)) ↑W) :
    W.card ≤ d := by
  have hsub : (resFinset C U : Set (↑U → Bool)) ⊆ (fun c : α → Bool => c ∘ Subtype.val) '' C := by
    intro f hf
    obtain ⟨c, hc, hcf⟩ := mem_resFinset.mp hf
    exact ⟨c, hc, funext fun u => (hcf u).symm⟩
  exact SetShatters.card_le_of_comp hC (hW.superset hsub)

/-- Canonical orientation of `oneInclusionEdges (resFinset C U)` achieving outdegree at most
`vcDim (resFinset C U : Set (↑U → Bool))` (and hence at most `d` whenever `C` shatters no finite
set of size exceeding `d`). -/
private noncomputable def canonicalOrient (C : ConceptClass α Bool) (U : Finset α) :
    (↑U × (↑U → Bool)) → Bool :=
  open Classical in
  letI : DecidableEq α := Classical.decEq α
  let hfin : HasFiniteVCDim (resFinset C U : Set (↑U → Bool)) := hasFiniteVCDim_of_finite _
  (exists_orientation_outdegree_le (S := resFinset C U)
    (d := vcDim (resFinset C U : Set (↑U → Bool)))
    fun _ hW => hW.card_le_vcDim hfin).choose

private theorem oneInclusionOutdegree_canonicalOrient_le {C : ConceptClass α Bool}
    {U : Finset α} {d : ℕ} (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    (g : ↑U → Bool) :
    letI : DecidableEq α := Classical.decEq α
    oneInclusionOutdegree (resFinset C U) (canonicalOrient C U) g ≤ d := by
  classical
  have hfin : HasFiniteVCDim (resFinset C U : Set (↑U → Bool)) := hasFiniteVCDim_of_finite _
  have hspec := (exists_orientation_outdegree_le (S := resFinset C U)
    (d := vcDim (resFinset C U : Set (↑U → Bool)))
    fun _ hW => hW.card_le_vcDim hfin).choose_spec g
  have hvc_le : vcDim (resFinset C U : Set (↑U → Bool)) ≤ d := by
    have hevc : evcDim (resFinset C U : Set (↑U → Bool)) ≤ d :=
      evcDim_le_iff.mpr fun W hW => Nat.cast_le.mpr (card_le_of_setShatters_resFinset hC W hW)
    exact Nat.cast_le.mp ((natCast_vcDim hfin).trans_le hevc)
  exact hspec.trans hvc_le

/-- The parameter-free **Haussler–Littlestone–Warmuth one-inclusion graph learner**
[HausslerLittlestoneWarmuth1994, §2 (locator unverified)]: if test point `x` already appears in `S`,
reuse its observed label; otherwise form the unordered point set `U` of `S` and `x`, restrict to
concepts of `C` consistent with `S`, and resolve `0`/`1` ambiguity at `x` using
`canonicalOrient C U`. -/
noncomputable def oneInclusionLearner (C : ConceptClass α Bool) {m : ℕ}
    (S : LabeledSample α Bool m) (x : α) : Bool :=
  open Classical in
  letI : DecidableEq α := Classical.decEq α
  if hmem : ∃ j : Fin m, (S j).1 = x then
    (S hmem.choose).2
  else
    let U : Finset α := insert x (Finset.univ.image fun j : Fin m => (S j).1)
    let R := resFinset C U
    let ix : ↑U := ⟨x, mem_insert_self x _⟩
    let VS := R.filter fun f =>
      ∀ j : Fin m, f ⟨(S j).1, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))⟩ = (S j).2
    let V0 := VS.filter fun f => f ix = false
    let V1 := VS.filter fun f => f ix = true
    if h0 : V0.Nonempty then
      if V1.Nonempty then
        canonicalOrient C U (ix, h0.choose)
      else
        false
    else
      true

/-- Non-dependent predicate recording that `x ∈ U` is the coordinate of an outgoing edge from
`c|_U` in `oneInclusionEdges (resFinset C U)` under `canonicalOrient C U`. -/
private def isOutgoingAt (C : ConceptClass α Bool) (U : Finset α) (c : α → Bool) (x : α) : Prop :=
  letI : DecidableEq α := Classical.decEq α
  ∃ hx : x ∈ U,
    let g : ↑U → Bool := fun u => c u.val
    let e : ↑U × (↑U → Bool) := (⟨x, hx⟩, Function.update g ⟨x, hx⟩ false)
    e ∈ oneInclusionEdges (resFinset C U) ∧ tailEndpoint (canonicalOrient C U) e = g

private theorem mistake_imp_fresh_and_isOutgoingAt {C : ConceptClass α Bool} {m : ℕ}
    {S : LabeledSample α Bool m} {x : α} {c : α → Bool} (hc : c ∈ C)
    (hS : ∀ j : Fin m, (S j).2 = c (S j).1)
    (herr : oneInclusionLearner C S x ≠ c x) :
    letI : DecidableEq α := Classical.decEq α
    (∀ j : Fin m, (S j).1 ≠ x) ∧
      isOutgoingAt C (insert x (Finset.univ.image fun j : Fin m => (S j).1)) c x := by
  classical
  unfold oneInclusionLearner at herr
  by_cases hmem : ∃ j : Fin m, (S j).1 = x
  · simp only [hmem, ↓reduceDIte] at herr
    exact absurd ((hS hmem.choose).trans (congrArg c hmem.choose_spec)) herr
  simp only [hmem, ↓reduceDIte] at herr
  refine ⟨fun j hj => hmem ⟨j, hj⟩, mem_insert_self x _, ?_⟩
  let U : Finset α := insert x (Finset.univ.image fun j : Fin m => (S j).1)
  let R := resFinset C U
  let ix : ↑U := ⟨x, mem_insert_self x _⟩
  let g : ↑U → Bool := fun u => c u.val
  let VS := R.filter fun f =>
    ∀ j : Fin m, f ⟨(S j).1, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))⟩ = (S j).2
  let V0 := VS.filter fun f => f ix = false
  let V1 := VS.filter fun f => f ix = true
  change (if h0 : V0.Nonempty then if V1.Nonempty then canonicalOrient C U (ix, h0.choose)
    else false else true) ≠ c x at herr
  have hgVS : g ∈ VS :=
    mem_filter.mpr ⟨mem_resFinset.mpr ⟨c, hc, fun _ => rfl⟩, fun j => (hS j).symm⟩
  have hVS_eq : ∀ f ∈ VS, f = Function.update g ix (f ix) := fun f hf => funext fun u => by
    by_cases hu : u = ix
    · subst hu
      simp
    · rcases mem_image.mp ((mem_insert.mp u.property).resolve_left fun h => hu (Subtype.ext h))
        with ⟨j, _, hSj⟩
      have hfS := (mem_filter.mp hf).2 j
      rw [show (⟨(S j).1, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))⟩ : ↑U) = u from
        Subtype.ext hSj] at hfS
      rw [Function.update_of_ne hu, hfS, hS j, hSj]
  by_cases h0 : V0.Nonempty
  · simp only [h0, ↓reduceDIte] at herr
    by_cases h1 : V1.Nonempty
    · simp only [h1, ↓reduceIte] at herr
      rcases mem_filter.mp h0.choose_spec with ⟨hf0VS, hf0_false⟩
      have hf0_eq : h0.choose = Function.update g ix false :=
        hf0_false ▸ hVS_eq h0.choose hf0VS
      obtain ⟨f₁, hf₁V1⟩ := h1
      rcases mem_filter.mp hf₁V1 with ⟨hf₁VS, hf₁_true⟩
      have hf1_eq : Function.update (Function.update g ix false) ix true = f₁ := by
        rw [Function.update_idem, ← hf₁_true, ← hVS_eq f₁ hf₁VS]
      rw [hf0_eq] at herr
      refine ⟨mem_oneInclusionEdges.mpr
        ⟨hf0_eq ▸ (mem_filter.mp hf0VS).1, by simp, hf1_eq.symm ▸ (mem_filter.mp hf₁VS).1⟩, ?_⟩
      change Function.update (Function.update g ix false) ix
        (!canonicalOrient C U (ix, Function.update g ix false)) = g
      rw [Function.update_idem,
        show (!canonicalOrient C U (ix, Function.update g ix false)) = c x by
          revert herr
          cases canonicalOrient C U (ix, Function.update g ix false) <;> cases c x <;> decide]
      exact Function.update_eq_self ix g
    · simp only [h1, ↓reduceIte] at herr
      exact (h1 ⟨g, mem_filter.mpr ⟨hgVS, by grind⟩⟩).elim
  · simp only [h0, ↓reduceDIte] at herr
    exact (h0 ⟨g, mem_filter.mpr ⟨hgVS, by grind⟩⟩).elim

/-- On any realizable sample `S`, `oneInclusionLearner C S` reproduces the observed label on every
training example `(S j).1`. -/
theorem oneInclusionLearner_apply_sample_of_realizable {C : ConceptClass α Bool} {m : ℕ}
    {S : LabeledSample α Bool m} (hS : Realizable C S) (j : Fin m) :
    oneInclusionLearner C S (S j).1 = (S j).2 := by
  obtain ⟨c, hc, hcS⟩ := hS
  by_contra herr
  exact (mistake_imp_fresh_and_isOutgoingAt hc hcS (by rwa [← hcS j])).1 j rfl

/-- If `S` is realizable by `C` and every concept in `C` consistent with `S` assigns label `b` to
`x`, then `oneInclusionLearner C S x = b`. -/
theorem oneInclusionLearner_eq_of_forall_consistent {C : ConceptClass α Bool} {m : ℕ}
    {S : LabeledSample α Bool m} (hS : Realizable C S) {x : α} {b : Bool}
    (huniq : ∀ c ∈ C, (∀ j : Fin m, (S j).2 = c (S j).1) → c x = b) :
    oneInclusionLearner C S x = b := by
  classical
  obtain ⟨c, hc, hcS⟩ := hS
  by_contra hne
  obtain ⟨hfresh, hx, he, _⟩ := mistake_imp_fresh_and_isOutgoingAt hc hcS (by rwa [huniq c hc hcS])
  rcases mem_oneInclusionEdges.mp he with ⟨hf0, _, hf1⟩
  dsimp only at hf0 hf1
  rw [Function.update_idem] at hf1
  have hb_eq (v : Bool)
      (hmem : Function.update (fun u : ↑(insert x (Finset.univ.image fun k : Fin m => (S k).1)) =>
          c u.val) ⟨x, hx⟩ v ∈
        resFinset C (insert x (Finset.univ.image fun k : Fin m => (S k).1))) :
      b = v := by
    obtain ⟨c', hc', hc'f⟩ := mem_resFinset.mp hmem
    refine (huniq c' hc' fun j => ?_).symm.trans
      (by simpa only [Function.update_self] using (hc'f ⟨x, hx⟩).symm)
    have hval := hc'f ⟨(S j).1, mem_insert_of_mem (mem_image_of_mem _ (mem_univ j))⟩
    rw [Function.update_of_ne fun h => hfresh j (congrArg Subtype.val h)] at hval
    exact (hcS j).trans hval
  exact Bool.false_ne_true ((hb_eq false hf0).symm.trans (hb_eq true hf1))

/-- **Haussler–Littlestone–Warmuth Transductive Leave-One-Out Bound**
[HausslerLittlestoneWarmuth1994, Theorem 2.3 (locator unverified)]: if `C` shatters no finite set of
more than `d` points, then on every realizable `(m + 1)`-sample `Z` (`Realizable C Z`),
`oneInclusionLearner C` errs on at most `d` of the `m + 1` leave-one-out folds
`(t.removeNth Z, (Z t).1)`. -/
theorem card_leaveOneOut_mistakes_le {C : ConceptClass α Bool} {d m : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    {Z : LabeledSample α Bool (m + 1)} (hZ : Realizable C Z) :
    (Finset.univ.filter fun t : Fin (m + 1) =>
      oneInclusionLearner C (t.removeNth Z) (Z t).1 ≠ (Z t).2).card ≤ d := by
  classical
  obtain ⟨c, hc, hcZ⟩ := hZ
  let UZ : Finset α := Finset.univ.image fun t : Fin (m + 1) => (Z t).1
  have hU_eq (t : Fin (m + 1)) :
      insert (Z t).1 (Finset.univ.image fun j : Fin m => (t.removeNth Z j).1) = UZ :=
    Finset.ext fun a => by
      simp only [UZ, mem_insert, mem_image, mem_univ, true_and]
      refine ⟨fun h => h.elim (fun h => ⟨t, h.symm⟩) fun ⟨j, hj⟩ => ⟨t.succAbove j, hj⟩,
        fun ⟨s, hs⟩ => ?_⟩
      by_cases hst : s = t
      · exact Or.inl (hs ▸ congrArg (fun k => (Z k).1) hst)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hst
        exact Or.inr ⟨j, hs⟩
  let M : Finset (Fin (m + 1)) := Finset.univ.filter fun t : Fin (m + 1) =>
    oneInclusionLearner C (t.removeNth Z) (Z t).1 ≠ (Z t).2
  let gZ : ↑UZ → Bool := fun u => c u.val
  let OutEdges := (oneInclusionEdges (resFinset C UZ)).filter fun e =>
    tailEndpoint (canonicalOrient C UZ) e = gZ
  have hstep (t : Fin (m + 1)) (ht : t ∈ M) :
      (∀ j : Fin m, (Z (t.succAbove j)).1 ≠ (Z t).1) ∧ isOutgoingAt C UZ c (Z t).1 := by
    have h := mistake_imp_fresh_and_isOutgoingAt (S := t.removeNth Z) hc
      (fun j => hcZ (t.succAbove j)) (by simpa [hcZ t] using (mem_filter.mp ht).2)
    rwa [hU_eq t] at h
  let toEdge : M → OutEdges := fun t =>
    let hx : (Z t.val).1 ∈ UZ := mem_image_of_mem _ (mem_univ t.val)
    ⟨(⟨(Z t.val).1, hx⟩, Function.update gZ ⟨(Z t.val).1, hx⟩ false), by
      rcases (hstep t.val t.property).2 with ⟨_, he_mem, htail⟩
      exact mem_filter.mpr ⟨he_mem, htail⟩⟩
  have hinj : Function.Injective toEdge := fun t₁ t₂ heq => by_contra fun hne => by
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h => hne (Subtype.ext h.symm))
    exact (hstep t₁.val t₁.property).1 j
      (hj ▸ (congrArg (fun x : OutEdges => x.val.1.val) heq).symm)
  exact (by simpa using Fintype.card_le_of_injective toEdge hinj : M.card ≤ OutEdges.card).trans
    (oneInclusionOutdegree_canonicalOrient_le hC gZ)

/-! ### 4. Expected generalization error `d / (m + 1)` and realizable PAC sample complexity -/

section Measure

variable [MeasurableSpace α]

/-- Exchangeability of `D ^ (m + 1)`: for any jointly measurable learner `A : Learner α Bool m`
and any coordinate `t : Fin (m + 1)`, the expected true error of `A` on `m` i.i.d. examples equals
the probability that `A` errs on held-out example `t` of `m + 1` i.i.d. examples. -/
theorem lintegral_error_eq_leaveOneOut {m : ℕ} {A : Learner α Bool m}
    (hA : Measurable fun p : LabeledSample α Bool m × α => A p.1 p.2)
    (D : Measure (α × Bool)) [IsProbabilityMeasure D] (t : Fin (m + 1)) :
    ∫⁻ S, error D (A S) ∂Measure.pi (fun _ : Fin m => D) =
      Measure.pi (fun _ : Fin (m + 1) => D)
        {Z | A (t.removeNth Z) (Z t).1 ≠ (Z t).2} := by
  let F : Set ((α × Bool) × LabeledSample α Bool m) := {q | A q.2 q.1.1 ≠ q.1.2}
  have hF : MeasurableSet F := by
    have hpred : Measurable fun q : (α × Bool) × LabeledSample α Bool m => A q.2 q.1.1 :=
      hA.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact (measurableSet_eq_fun hpred (measurable_snd.comp measurable_fst)).compl
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => D) t
  have hset : {Z : LabeledSample α Bool (m + 1) | A (t.removeNth Z) (Z t).1 ≠ (Z t).2} =
      MeasurableEquiv.piFinSuccAbove (fun _ => α × Bool) t ⁻¹' F := by
    ext Z
    rfl
  rw [hset, he.measure_preimage hF.nullMeasurableSet, Measure.prod_apply_symm hF]
  rfl

/-- Conditional multiplicative expected-error bound for `oneInclusionLearner C` assuming joint
measurability: `(m + 1) * ∫⁻ S, error D (oneInclusionLearner C S) ∂D^m ≤ d`. -/
private theorem mul_lintegral_error_oneInclusionLearner_le {C : ConceptClass α Bool} {d m : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    (hmeas : Measurable fun p : LabeledSample α Bool m × α => oneInclusionLearner C p.1 p.2)
    {D : Measure (α × Bool)} [IsProbabilityMeasure D] (hD : IsRealizableBy D C) :
    (m + 1 : ℝ≥0∞) *
        ∫⁻ S, error D (oneInclusionLearner C S) ∂Measure.pi (fun _ : Fin m => D) ≤ d := by
  set μ := Measure.pi (fun _ : Fin (m + 1) => D)
  let E (t : Fin (m + 1)) : Set (LabeledSample α Bool (m + 1)) :=
    {Z | oneInclusionLearner C (t.removeNth Z) (Z t).1 ≠ (Z t).2}
  have hmeas_t (t : Fin (m + 1)) : MeasurableSet (E t) := by
    have hrem : Measurable fun Z : LabeledSample α Bool (m + 1) => t.removeNth Z :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply (t.succAbove j)
    have hpred : Measurable fun Z : LabeledSample α Bool (m + 1) =>
        oneInclusionLearner C (t.removeNth Z) (Z t).1 :=
      hmeas.comp (hrem.prodMk (measurable_fst.comp (measurable_pi_apply t)))
    exact (measurableSet_eq_fun hpred (measurable_snd.comp (measurable_pi_apply t))).compl
  calc (m + 1 : ℝ≥0∞) *
          ∫⁻ S, error D (oneInclusionLearner C S) ∂Measure.pi (fun _ : Fin m => D)
      = ∑ t : Fin (m + 1), μ (E t) := by
          rw [show (m + 1 : ℝ≥0∞) = ((Finset.univ : Finset (Fin (m + 1))).card : ℕ) by simp,
            ← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl fun t _ => lintegral_error_eq_leaveOneOut hmeas D t
    _ = ∫⁻ Z, ∑ t : Fin (m + 1), (E t).indicator 1 Z ∂μ :=
          (Finset.sum_congr rfl fun t _ => (lintegral_indicator_one (hmeas_t t)).symm).trans
            (lintegral_finsetSum _ fun t _ => measurable_one.indicator (hmeas_t t)).symm
    _ ≤ ∫⁻ _, (d : ℝ≥0∞) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hD.ae_realizable (m + 1)] with Z hZ
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole, E]
          exact_mod_cast card_leaveOneOut_mistakes_le hC hZ
    _ = d := by rw [lintegral_const, measure_univ, mul_one]

/-- Countable-domain (`[Countable α] [MeasurableSingletonClass α]`) expected-error bound for the
one-inclusion graph prediction strategy of [HausslerLittlestoneWarmuth1994] (general joint
measurability on arbitrary measurable spaces has not been established for this choice-based
orientation): if `C` shatters no finite set of more than `d` points and `D` is realizable by `C`,
then on `m` i.i.d. examples from `D`, `𝔼[error D (oneInclusionLearner C S)] ≤ d / (m + 1)`. -/
theorem lintegral_error_oneInclusionLearner_le [Countable α] [MeasurableSingletonClass α]
    {C : ConceptClass α Bool} {d m : ℕ}
    (hC : ∀ W : Finset α, SetShatters C ↑W → W.card ≤ d)
    {D : Measure (α × Bool)} [IsProbabilityMeasure D] (hD : IsRealizableBy D C) :
    ∫⁻ S, error D (oneInclusionLearner C S) ∂Measure.pi (fun _ : Fin m => D) ≤
      (d : ℝ≥0∞) / (m + 1) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp)), mul_comm]
  exact mul_lintegral_error_oneInclusionLearner_le hC (measurable_of_countable _) hD

end Measure

end Cslib.MachineLearning.PACLearning
