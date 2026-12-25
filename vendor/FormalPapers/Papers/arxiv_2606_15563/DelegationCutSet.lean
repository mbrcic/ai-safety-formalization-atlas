module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos R. B. Azevedo, "Minimal Oversight:
   Uncertainty-Aware Governance for Delegated AI Systems", arXiv:2606.15563 (v1),
   https://arxiv.org/abs/2606.15563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Compat.ArrowWalk
public import PaperLib.InformationTheory.ChannelCapacity.ChannelTransforms
public import PaperLib.InformationTheory.Entropy.Conditional
public import Papers.arxiv_2606_15563.DelegationCapacity
public import Papers.arxiv_2606_15563.DelegationGraphs
public import TauCeti.MeasureTheory.MeasurableSpace.Option

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Network Cut-Set Bound on General Delegation DAGs and Diamond Witness

Formalizes the information-theoretic network cut-set converse for general finite directed acyclic
graphs in `arXiv:2606.15563v1` (Section 1, *Remark (DAGs)*, lines 880–892) under standard Lean
axioms: `IsVertexCut`, `dagNonDescendants`, `dagParentOutputs`, `dagNonDescOutputs`,
`dag_cutSet_mutualInfo_le_sum_channelMutualInfo`, `dag_cutSet_mutualInfo_bound`,
`dag_cutSet_rate_bound`, `diamondNetworkPMF`, and `diamond_cutSet_witness`.

## Source correspondence

In `paper_complete.tex` (`arXiv:2606.15563v1`, lines 880–892,
*Remark (DAGs)*): all declarations formalize the general DAG bottleneck cut-set bound
$R \le \min_{\mathcal{C} \in \mathrm{cuts}(D)} \sum_{v \in \mathcal{C}} C_v(B_v)$ and exhibit a
jointly non-vacuous diamond network witness on `diamondDigraph` across cut $\{1, 2\}$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2606_15563

scoped instance instMeasurableSingletonClassOption {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] : MeasurableSingletonClass (Option X) where
  measurableSet_singleton
    | none => Option.measurableSet_none
    | some x => by
      have h := Option.measurableEmbedding_some.measurableSet_image.mpr (measurableSet_singleton x)
      rwa [Set.image_singleton] at h

/-! ### Vertex cuts and DAG non-descendant routing maps -/

section CutsAndRouting

/-- A finite set `C` is an `s`-`t` vertex cut of `D` if every directed walk from `s` to `t`
visits at least one vertex in `C`. -/
def IsVertexCut {V : Type*} (D : Digraph V) (s t : V) (C : Finset V) : Prop :=
  ∀ p : TauCeti.ArrowWalk D.AdjHom s t, ∃ v ∈ p.vertices, v ∈ C

/-- Definitional unfolding of `IsVertexCut`. -/
lemma isVertexCut_def {V : Type*} (D : Digraph V) (s t : V) (C : Finset V) :
    IsVertexCut D s t C =
      ∀ p : TauCeti.ArrowWalk D.AdjHom s t, ∃ v ∈ p.vertices, v ∈ C := by rfl

/-- The source singleton `{s}` is an `s`-`t` vertex cut. -/
theorem isVertexCut_singleton_left {V : Type*} (D : Digraph V) (s t : V) :
    IsVertexCut D s t {s} := fun p ↦
  ⟨s, @Quiver.Path.start_mem_vertices V ⟨D.AdjHom⟩ s t p, Finset.mem_singleton_self s⟩

/-- The target singleton `{t}` is an `s`-`t` vertex cut. -/
theorem isVertexCut_singleton_right {V : Type*} (D : Digraph V) (s t : V) :
    IsVertexCut D s t {t} := fun p ↦
  ⟨t, @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ s t p, Finset.mem_singleton_self t⟩

/-- On a finite vertex type, `Finset.univ` is an `s`-`t` vertex cut. -/
theorem isVertexCut_univ {V : Type*} [Fintype V] (D : Digraph V) (s t : V) :
    IsVertexCut D s t Finset.univ := fun p ↦
  ⟨t, @Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ s t p, Finset.mem_univ t⟩

private lemma isVertexCut_of_extBoundary_aux {V : Type*} (D : Digraph V) {s : V} {C : Finset V}
    {X : Set V} (hs : s ∈ X) (hsub : D.extBoundary X ⊆ (C : Set V)) :
    ∀ {y : V}, y ∉ X → ∀ p : TauCeti.ArrowWalk D.AdjHom s y, ∃ v ∈ p.vertices, v ∈ C := by
  classical
  intro y hy p
  induction p with
  | nil => exact (hy hs).elim
  | @cons z y q e ih =>
    by_cases hz : z ∈ X
    · refine ⟨y, ?_, hsub (Digraph.mem_extBoundary_iff.mpr
        ⟨Digraph.mem_outImage_iff.mpr ⟨z, hz, e.down⟩, hy⟩)⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inr (List.mem_singleton.mpr rfl)
    · obtain ⟨v, hv_mem, hvC⟩ := ih hz
      refine ⟨v, ?_, hvC⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact Or.inl hv_mem

/-- If `s ∈ X`, `t ∉ X`, and `D.extBoundary X ⊆ C`, then `C` is an `s`-`t` vertex cut. -/
theorem isVertexCut_of_extBoundary_subset {V : Type*} (D : Digraph V) {s t : V} {C : Finset V}
    {X : Set V} (hs : s ∈ X) (ht : t ∉ X) (hsub : D.extBoundary X ⊆ (C : Set V)) :
    IsVertexCut D s t C := fun p ↦
  isVertexCut_of_extBoundary_aux D hs hsub ht p

/-- Non-descendants of `v` in `D`: vertices `w` unreachable from `v` via directed paths. -/
def dagNonDescendants {V : Type*} (D : Digraph V) (v : V) : Set V :=
  {w : V | ¬ Relation.ReflTransGen D.Adj v w}

/-- Definitional unfolding of `dagNonDescendants`. -/
lemma dagNonDescendants_def {V : Type*} (D : Digraph V) (v : V) :
    dagNonDescendants D v = {w : V | ¬ Relation.ReflTransGen D.Adj v w} := by rfl

/-- Any vertex strictly preceding `v` in a topological numbering lies in `dagNonDescendants`. -/
theorem dagNonDescendants_of_lt_topological {V : Type*} {D : Digraph V} {m : ℕ} {τ : V → Fin m}
    (hτ : ∀ ⦃u v : V⦄, D.Adj u v → τ u < τ v) {v w : V} (hw : τ w < τ v) :
    w ∈ dagNonDescendants D v := by
  intro hvw
  have hle : τ v ≤ τ w := by
    clear hw
    induction hvw with
    | refl => exact le_rfl
    | tail _ hadj ih => exact ih.trans (hτ hadj).le
  exact absurd hw (not_lt.mpr hle)

/-- Parent outputs observed at node `v`, keeping `some (Z u ω)` when `D.Adj u v`. -/
def dagParentOutputs {V Ω : Type*} {β : V → Type*} (D : Digraph V) (Z : ∀ u, Ω → β u)
    (v : V) (ω : Ω) : ∀ u : V, Option (β u) := by
  classical exact fun u ↦ if D.Adj u v then some (Z u ω) else none

/-- Definitional unfolding of `dagParentOutputs`. -/
lemma dagParentOutputs_def {V Ω : Type*} {β : V → Type*} (D : Digraph V) (Z : ∀ u, Ω → β u)
    (v : V) (ω : Ω) :
    dagParentOutputs D Z v ω =
      (by classical exact fun u ↦ if D.Adj u v then some (Z u ω) else none) := by rfl

/-- Non-descendant outputs at node `v`, keeping `some (Z u ω)` on `dagNonDescendants D v`. -/
def dagNonDescOutputs {V Ω : Type*} {β : V → Type*} (D : Digraph V) (Z : ∀ u, Ω → β u)
    (v : V) (ω : Ω) : ∀ u : V, Option (β u) := by
  classical exact fun u ↦ if u ∈ dagNonDescendants D v then some (Z u ω) else none

/-- Definitional unfolding of `dagNonDescOutputs`. -/
lemma dagNonDescOutputs_def {V Ω : Type*} {β : V → Type*} (D : Digraph V) (Z : ∀ u, Ω → β u)
    (v : V) (ω : Ω) :
    dagNonDescOutputs D Z v ω =
      (by classical exact fun u ↦ if u ∈ dagNonDescendants D v then some (Z u ω) else none) := by
  rfl

end CutsAndRouting

/-! ### General DAG cut-set mutual-information bound -/

section CutSetMutualInfo

private lemma nonempty_of_isProbabilityMeasure_aux {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] : Nonempty Ω := by
  by_contra h
  have : IsEmpty Ω := not_nonempty_iff.mp h
  have hu : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
  rw [Set.univ_eq_empty_iff.mpr inferInstance, measure_empty] at hu
  exact zero_ne_one hu

/-- **DAG cut-set bound (channel-mutual-information form)**: for an acyclic digraph `D` with
source `s`, sink `t`, vertex cut `C`, deterministic parent routing away from `s`, and conditional
channel Markov independence given node inputs,
$I(X; Z_t) / \log 2 \le \sum_{v \in \mathcal{C}} I(p_v, W_v)$. -/
theorem dag_cutSet_mutualInfo_le_sum_channelMutualInfo {V Ω χ : Type*}
    [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    [Fintype χ] [MeasurableSpace χ] [MeasurableSingletonClass χ]
    {α β : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] [∀ v, Fintype (β v)] [∀ v, MeasurableSpace (β v)]
    [∀ v, MeasurableSingletonClass (β v)]
    {D : Digraph V} (hD : D.IsAcyclic) (s t : V) {C : Finset V} (hcut : IsVertexCut D s t C)
    {X : Ω → χ} {U : ∀ v, Ω → α v} {Z : ∀ v, Ω → β v}
    {W : ∀ v, InformationTheory.DiscreteChannel (α v) (β v)}
    (p : ∀ v, PMF (α v)) {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hU : ∀ v, Measurable (U v)) (hZ : ∀ v, Measurable (Z v))
    (hlaw : ∀ v, P.map (fun ω ↦ (U v ω, Z v ω)) =
      (InformationTheory.channelJointPMF (p v) (W v)).toMeasure)
    (hcmi : ∀ v, InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs D Z v ω)) (Z v) (U v) P = 0)
    (hdet : ∀ v ≠ s, ∃ g : (∀ u : V, Option (β u)) → α v, U v = g ∘ dagParentOutputs D Z v) :
    (InformationTheory.mutualInfoRV X (Z t) P).toReal / Real.log 2 ≤
      ∑ v ∈ C, InformationTheory.channelMutualInfo (p v) (W v) := by
  classical
  have ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure_aux P
  set m : ℕ := Fintype.card V
  obtain ⟨τ, hτ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  let S_reach : Set V := if s ∈ C then ∅ else
    {u : V | ∃ q : TauCeti.ArrowWalk D.AdjHom s u, ∀ w ∈ q.vertices, w ∉ C}
  let R : Set V := S_reachᶜ
  have htR : t ∈ R := by
    dsimp [R, S_reach]
    split_ifs with hsC
    · simp
    · rintro ⟨q, hq⟩; obtain ⟨w, hw_mem, hwC⟩ := hcut q; exact hq w hw_mem hwC
  have hs_not_R : s ∉ C → s ∉ R := fun hsC hR ↦ by
    apply hR; dsimp [S_reach]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsC]
    refine ⟨TauCeti.ArrowWalk.nil s, fun w hw ↦ ?_⟩
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hw; exact hw ▸ hsC
  have hadj_R : ∀ {u w : V}, w ∈ R → w ∉ C → D.Adj u w → u ∈ R := by
    intro u w hwR hwC huw hu_not_R
    dsimp [R, S_reach] at hwR hu_not_R
    by_cases hsC : s ∈ C
    · simp [hsC] at hu_not_R
    · simp only [hsC, ↓reduceIte, Set.mem_ofPred_eq] at hu_not_R
      obtain ⟨q, hq⟩ := hu_not_R
      apply hwR; simp only [hsC, ↓reduceIte, Set.mem_ofPred_eq]
      refine ⟨q.cons ⟨huw⟩, fun x hx ↦ ?_⟩
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hx
      exact hx.elim (hq x) fun hxw ↦ hxw ▸ hwC
  let Z_pref : ℕ → Ω → (∀ u : V, Option (β u)) :=
    fun k ω u ↦ if u ∈ R ∧ (τ u).val < k then some (Z u ω) else none
  have hZ_pref : ∀ k, Measurable (Z_pref k) := fun k ↦ measurable_pi_iff.mpr fun u ↦ by
    by_cases hu : u ∈ R ∧ (τ u).val < k
    · simp only [Z_pref, hu]; exact Option.measurable_some.comp (hZ u)
    · simp only [Z_pref, hu]; exact measurable_const
  have hZ_pref0 : Z_pref 0 = fun _ _ ↦ none := by funext ω u; simp [Z_pref]
  have hmi0 : (InformationTheory.mutualInfoRV X (Z_pref 0) P).toReal = 0 := by
    rw [hZ_pref0, InformationTheory.mutualInfoRV_comm hX.aemeasurable aemeasurable_const,
      InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
        aemeasurable_const hX.aemeasurable,
      InformationTheory.shannonEntropyRVReal_const,
      InformationTheory.condEntropyRVReal_const_left _ hX.aemeasurable, sub_self]
  let proj_t : (∀ u : V, Option (β u)) → β t := fun f ↦ (f t).getD (Z t ω₀)
  have hZt_eq : Z t = proj_t ∘ Z_pref m := by funext ω; simp [Z_pref, proj_t, htR, m]
  have hmit_le : (InformationTheory.mutualInfoRV X (Z t) P).toReal ≤
      (InformationTheory.mutualInfoRV X (Z_pref m) P).toReal := by
    rw [hZt_eq]
    exact ENNReal.toReal_mono (InformationTheory.mutualInfoRV_ne_top_of_fintype _ _ P)
      (InformationTheory.mutualInfoRV_comp_le (f := id) hX.aemeasurable
        (hZ_pref m).aemeasurable measurable_id Measurable.of_discrete)
  let term : ℕ → ℝ := fun k ↦ if hk : k < m then
    if τ.symm ⟨k, hk⟩ ∈ C then
      Real.log 2 * InformationTheory.channelMutualInfo (p (τ.symm ⟨k, hk⟩))
        (W (τ.symm ⟨k, hk⟩))
    else 0 else 0
  have hstep : ∀ k ∈ Finset.range m,
      (InformationTheory.mutualInfoRV X (Z_pref (k + 1)) P).toReal -
        (InformationTheory.mutualInfoRV X (Z_pref k) P).toReal ≤ term k := by
    intro k hk_mem
    have hk : k < m := Finset.mem_range.mp hk_mem
    dsimp [term]; rw [dif_pos hk]
    set v : V := τ.symm ⟨k, hk⟩
    have hτv : (τ v).val = k := congrArg Fin.val (τ.apply_symm_apply ⟨k, hk⟩)
    have hlt_succ : ∀ u : V, ((τ u).val < k + 1 ↔ (τ u).val < k ∨ u = v) := fun u ↦ by
      constructor
      · intro hlt
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | heq
        · exact Or.inl hlt'
        · exact Or.inr (τ.injective (Fin.ext (heq.trans hτv.symm)))
      · rintro (hlt | rfl)
        · exact Nat.lt_succ_of_lt hlt
        · rw [hτv]; exact Nat.lt_succ_self k
    by_cases hvR : v ∈ R
    · let f₁ : (∀ u : V, Option (β u)) → β v × (∀ u : V, Option (β u)) :=
        fun g ↦ ((g v).getD (Z v ω₀), fun u ↦ if u = v then none else g u)
      let f₂ : β v × (∀ u : V, Option (β u)) → (∀ u : V, Option (β u)) :=
        fun ⟨b, g⟩ u ↦ if h : u = v then some (h.symm ▸ b) else g u
      have hf₁ : f₁ ∘ Z_pref (k + 1) = fun ω ↦ (Z v ω, Z_pref k ω) := by
        funext ω
        refine Prod.ext (by simp [f₁, Z_pref, hvR, hτv]) (funext fun u ↦ ?_)
        dsimp [f₁, Z_pref]
        by_cases huv : u = v
        · subst huv; simp [hτv]
        · have hiff : (u ∈ R ∧ (τ u).val < k + 1) ↔ (u ∈ R ∧ (τ u).val < k) :=
            and_congr_right fun _ ↦ by simpa [huv] using hlt_succ u
          simp only [huv, ↓reduceIte, hiff]
      have hf₂ : f₂ ∘ (fun ω ↦ (Z v ω, Z_pref k ω)) = Z_pref (k + 1) := by
        funext ω u; dsimp [f₂, Z_pref]
        by_cases huv : u = v
        · subst huv; simp [hvR, hτv]
        · have hiff : (u ∈ R ∧ (τ u).val < k) ↔ (u ∈ R ∧ (τ u).val < k + 1) :=
            and_congr_right fun _ ↦ by simpa [huv] using (hlt_succ u).symm
          simp only [huv, ↓reduceDIte, hiff]
      have hmi_eq : (InformationTheory.mutualInfoRV X (Z_pref (k + 1)) P).toReal =
          (InformationTheory.mutualInfoRV X (fun ω ↦ (Z v ω, Z_pref k ω)) P).toReal := by
        refine le_antisymm ?_ ?_
        · rw [← hf₂]
          exact ENNReal.toReal_mono (InformationTheory.mutualInfoRV_ne_top_of_fintype _ _ P)
            (InformationTheory.mutualInfoRV_comp_le (f := id) hX.aemeasurable
              ((hZ v).prodMk (hZ_pref k)).aemeasurable measurable_id Measurable.of_discrete)
        · rw [← hf₁]
          exact ENNReal.toReal_mono (InformationTheory.mutualInfoRV_ne_top_of_fintype _ _ P)
            (InformationTheory.mutualInfoRV_comp_le (f := id) hX.aemeasurable
              (hZ_pref (k + 1)).aemeasurable measurable_id Measurable.of_discrete)
      have hdiff_eq :
          (InformationTheory.mutualInfoRV X (Z_pref (k + 1)) P).toReal -
            (InformationTheory.mutualInfoRV X (Z_pref k) P).toReal =
          InformationTheory.condEntropyRVReal (Z v) (Z_pref k) P -
            InformationTheory.condEntropyRVReal (Z v) (fun ω ↦ (X ω, Z_pref k ω)) P := by
        have h1 := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
          (P := P) hX.aemeasurable ((hZ v).prodMk (hZ_pref k)).aemeasurable
        have h2 := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
          (P := P) hX.aemeasurable (hZ_pref k).aemeasurable
        have hcmi1 := InformationTheory.condMutualInfoRVReal_eq_cond_sub
          hX.aemeasurable (hZ v).aemeasurable (hZ_pref k).aemeasurable (P := P)
        have hcmi2 := InformationTheory.condMutualInfoRVReal_eq_cond_sub
          (hZ v).aemeasurable hX.aemeasurable (hZ_pref k).aemeasurable (P := P)
        have hcomm := InformationTheory.condMutualInfoRVReal_comm
          hX.aemeasurable (hZ v).aemeasurable (hZ_pref k).aemeasurable (P := P)
        linarith
      have hnd_meas : Measurable (dagNonDescOutputs D Z v) :=
        measurable_pi_iff.mpr fun u ↦ by
          by_cases hu : u ∈ dagNonDescendants D v
          · simp only [dagNonDescOutputs, hu, ↓reduceIte]; exact Option.measurable_some.comp (hZ u)
          · simp only [dagNonDescOutputs, hu, ↓reduceIte]; exact measurable_const
      let proj_pref :
          (χ × (∀ u : V, Option (β u))) × α v → χ × (∀ u : V, Option (β u)) :=
        fun ⟨⟨x, nd⟩, _⟩ ↦ (x, fun u ↦ if u ∈ R ∧ (τ u).val < k then nd u else none)
      have hpref_factor : (fun ω ↦ (X ω, Z_pref k ω)) =
          proj_pref ∘ fun ω ↦ ((X ω, dagNonDescOutputs D Z v ω), U v ω) := by
        funext ω; refine Prod.ext rfl (funext fun u ↦ ?_)
        dsimp [proj_pref, Z_pref, dagNonDescOutputs]
        split_ifs with h1 h2 <;> try rfl
        exact absurd (dagNonDescendants_of_lt_topological hτ (Fin.lt_def.mpr (hτv ▸ h1.2))) h2
      have hcond_chan : InformationTheory.condEntropyRVReal (Z v) (U v) P ≤
          InformationTheory.condEntropyRVReal (Z v) (fun ω ↦ (X ω, Z_pref k ω)) P := by
        have hc0 := hcmi v
        rw [InformationTheory.condMutualInfoRVReal_comm
            (hX.prodMk hnd_meas).aemeasurable (hZ v).aemeasurable (hU v).aemeasurable,
          InformationTheory.condMutualInfoRVReal_eq_cond_sub
            (hZ v).aemeasurable (hX.prodMk hnd_meas).aemeasurable (hU v).aemeasurable] at hc0
        have hdpi := InformationTheory.condEntropyRVReal_le_comp_right (P := P) (hZ v).aemeasurable
          ((hX.prodMk hnd_meas).prodMk (hU v)).aemeasurable
          (h := proj_pref) Measurable.of_discrete
        rw [← hpref_factor] at hdpi; linarith
      split_ifs with hvC
      · have hsh := InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal (P := P)
          (hZ v).aemeasurable (hZ_pref k).aemeasurable
        have hmi_bridge :
            InformationTheory.shannonEntropyRVReal (Z v) P -
              InformationTheory.condEntropyRVReal (Z v) (U v) P =
            Real.log 2 * InformationTheory.channelMutualInfo (p v) (W v) := by
          rw [← InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
              (hZ v).aemeasurable (hU v).aemeasurable,
            InformationTheory.mutualInfoRV_comm (hZ v).aemeasurable (hU v).aemeasurable,
            InformationTheory.mutualInfoRV_def, hlaw v]
          have hbr := InformationTheory.toReal_mutualInfo_channelJointPMF (p v) (W v)
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          exact ((div_eq_iff hlog2).mp hbr).trans (mul_comm _ _)
        linarith
      · obtain ⟨g, hg⟩ := hdet v fun hvs ↦ hs_not_R (hvs ▸ hvC) (hvs ▸ hvR)
        let proj_par : (∀ u : V, Option (β u)) → (∀ u : V, Option (β u)) :=
          fun f u ↦ if D.Adj u v then f u else none
        have hpar_factor : dagParentOutputs D Z v = proj_par ∘ Z_pref k := by
          funext ω u; dsimp [proj_par, dagParentOutputs, Z_pref]
          split_ifs with hadj h1 <;> try rfl
          exact absurd ⟨hadj_R hvR hvC hadj, hτv ▸ Fin.lt_def.mp (hτ hadj)⟩ h1
        have hU_factor : U v = (g ∘ proj_par) ∘ Z_pref k := by rw [hg, hpar_factor]; rfl
        have hcond_le := InformationTheory.condEntropyRVReal_le_comp_right (P := P)
          (hZ v).aemeasurable (hZ_pref k).aemeasurable (h := g ∘ proj_par) Measurable.of_discrete
        rw [← hU_factor] at hcond_le; linarith
    · have hpref_eq : Z_pref (k + 1) = Z_pref k := by
        funext ω u; dsimp [Z_pref]
        have hiff : (u ∈ R ∧ (τ u).val < k + 1) ↔ (u ∈ R ∧ (τ u).val < k) :=
          and_congr_right fun huR ↦ by
            simpa [show u ≠ v from fun h ↦ hvR (h ▸ huR)] using hlt_succ u
        simp only [hiff]
      rw [hpref_eq, sub_self]
      split_ifs
      · exact mul_nonneg (Real.log_pos (by norm_num)).le
          (InformationTheory.channelMutualInfo_nonneg _ _)
      · exact le_rfl
  have hsum_le := (Finset.sum_le_sum hstep).trans_eq' (Finset.sum_range_sub
    (fun k ↦ (InformationTheory.mutualInfoRV X (Z_pref k) P).toReal) m)
  rw [hmi0, sub_zero] at hsum_le
  have hrhs_eq : ∑ k ∈ Finset.range m, term k =
      ∑ v ∈ C, Real.log 2 * InformationTheory.channelMutualInfo (p v) (W v) := by
    rw [← Fin.sum_univ_eq_sum_range term m]
    have hterm_fin : ∀ i : Fin m, term i.val = if τ.symm i ∈ C then
        Real.log 2 * InformationTheory.channelMutualInfo (p (τ.symm i)) (W (τ.symm i))
        else 0 := fun i ↦ by dsimp [term]; rw [dif_pos i.isLt]
    simp_rw [hterm_fin]
    rw [τ.symm.sum_comp (fun v ↦ if v ∈ C then
        Real.log 2 * InformationTheory.channelMutualInfo (p v) (W v) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmain : (InformationTheory.mutualInfoRV X (Z t) P).toReal ≤
      Real.log 2 * ∑ v ∈ C, InformationTheory.channelMutualInfo (p v) (W v) := by
    rw [Finset.mul_sum]; exact hmit_le.trans (hsum_le.trans_eq hrhs_eq)
  exact (div_le_iff₀ hlog2).mpr (by linarith)

/-- **General DAG cut-set mutual-information bound (Remark (DAGs), lines 880–892)**: for any
finite acyclic digraph `D`, source `s`, sink `t`, vertex cut `C`, deterministic parent routing away
from `s`, and conditional channel Markov independence given node inputs,
$I(X; Z_t) / \log 2 \le \sum_{v \in \mathcal{C}} C(W_v)$. -/
theorem dag_cutSet_mutualInfo_bound {V Ω χ : Type*}
    [Fintype V] [DecidableEq V] [MeasurableSpace Ω]
    [Fintype χ] [MeasurableSpace χ] [MeasurableSingletonClass χ]
    {α β : V → Type*} [∀ v, Fintype (α v)] [∀ v, MeasurableSpace (α v)]
    [∀ v, MeasurableSingletonClass (α v)] [∀ v, Fintype (β v)] [∀ v, MeasurableSpace (β v)]
    [∀ v, MeasurableSingletonClass (β v)]
    {D : Digraph V} (hD : D.IsAcyclic) (s t : V) {C : Finset V} (hcut : IsVertexCut D s t C)
    {X : Ω → χ} {U : ∀ v, Ω → α v} {Z : ∀ v, Ω → β v}
    {W : ∀ v, InformationTheory.DiscreteChannel (α v) (β v)}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : Measurable X) (hU : ∀ v, Measurable (U v)) (hZ : ∀ v, Measurable (Z v))
    (hlaw : ∀ v, ∃ p : PMF (α v),
      P.map (fun ω ↦ (U v ω, Z v ω)) = (InformationTheory.channelJointPMF p (W v)).toMeasure)
    (hcmi : ∀ v, InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs D Z v ω)) (Z v) (U v) P = 0)
    (hdet : ∀ v ≠ s, ∃ g : (∀ u : V, Option (β u)) → α v, U v = g ∘ dagParentOutputs D Z v) :
    (InformationTheory.mutualInfoRV X (Z t) P).toReal / Real.log 2 ≤
      ∑ v ∈ C, InformationTheory.infoCapacity (W v) := by
  let p : ∀ v, PMF (α v) := fun v ↦ (hlaw v).choose
  exact (dag_cutSet_mutualInfo_le_sum_channelMutualInfo hD s t hcut p hX hU hZ
    (fun v ↦ (hlaw v).choose_spec) hcmi hdet).trans
    (Finset.sum_le_sum fun v _ ↦ InformationTheory.channelMutualInfo_le_infoCapacity (p v) (W v))

end CutSetMutualInfo

/-! ### Operational cut-set rate converse on governed delegation DAGs -/

section OperationalRateConverse

/-- **Governed DAG cut-set converse (Remark (DAGs), lines 880–892)**: for any finite acyclic
delegation DAG `D` with governed node channels at review budgets `q n v ≤ B v` and vanishing
decoding error at sink `t`, any achievable rate `R` satisfies
$R \le \sum_{v \in \mathcal{C}} C_v(B_v)$ for every `s`-`t` vertex cut $\mathcal{C}$, and hence
$R \le \min_{\mathcal{C} \in \mathrm{cuts}(D)} \sum_{v \in \mathcal{C}} C_v(B_v)$. -/
theorem dag_cutSet_rate_bound {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (s t : V)
    {ε₀ ε₁ B : V → ℝ} (hε1 : ∀ v, 0 ≤ ε₁ v) (hε10 : ∀ v, ε₁ v ≤ ε₀ v)
    (hε0 : ∀ v, ε₀ v ≤ 1 / 2)
    (q : ℕ → V → ℝ) (hq0 : ∀ n v, 0 ≤ q n v) (hqB : ∀ n v, q n v ≤ B v)
    (hB1 : ∀ v, B v ≤ 1)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    {M : ℕ → ℕ} (X : ∀ n, Ω n → Fin (M n))
    (U : ∀ n, V → Ω n → Fin n → Bool)
    (Z : ∀ n, V → Ω n → Fin n → Bool × Bool)
    (hX : ∀ n, Measurable (X n)) (hU : ∀ n v, Measurable (U n v))
    (hZ : ∀ n v, Measurable (Z n v))
    (hunif : ∀ n (x : Fin (M n)), (P n).map (X n) {x} = (M n : ℝ≥0∞)⁻¹)
    (hlaw : ∀ n v, ∃ p : PMF (Fin n → Bool),
      (P n).map (fun ω ↦ (U n v ω, Z n v ω)) =
        (InformationTheory.channelJointPMF p (InformationTheory.dmcExtend n
          (governedNodeChannel (ε₀ v) (ε₁ v) (q n v)
            ((hε1 v).trans (hε10 v)) ((hε0 v).trans (by norm_num))
            (hε1 v) ((hε10 v).trans ((hε0 v).trans (by norm_num)))
            (hq0 n v) ((hqB n v).trans (hB1 v))))).toMeasure)
    (hcmi : ∀ n v, InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X n ω, dagNonDescOutputs D (Z n) v ω)) (Z n v) (U n v) (P n) = 0)
    (hdet : ∀ n, ∀ v ≠ s,
      ∃ g : (V → Option (Fin n → Bool × Bool)) → Fin n → Bool,
        U n v = g ∘ dagParentOutputs D (Z n) v)
    {R : ℝ} (hR : ∀ᶠ n in atTop, 1 ≤ M n ∧ R ≤ Real.logb 2 (M n) / (n : ℝ))
    (gHat : ∀ n, (Fin n → Bool × Bool) → Fin (M n))
    (herr : Tendsto (fun n ↦ (P n).real {ω | gHat n (Z n t ω) ≠ X n ω}) atTop (𝓝 0)) :
    (∀ C : Finset V, IsVertexCut D s t C →
      R ≤ ∑ v ∈ C, delegationCapacity (ε₀ v) (ε₁ v) (B v)) ∧
    (∀ [DecidablePred (IsVertexCut D s t)],
      R ≤ (Finset.univ.filter fun C : Finset V ↦ IsVertexCut D s t C).inf'
        ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isVertexCut_univ D s t⟩⟩
        (fun C ↦ ∑ v ∈ C, delegationCapacity (ε₀ v) (ε₁ v) (B v))) := by
  have hcut_bound : ∀ C : Finset V, IsVertexCut D s t C →
      R ≤ ∑ v ∈ C, delegationCapacity (ε₀ v) (ε₁ v) (B v) := by
    classical
    intro C hcut
    set capSum : ℝ := ∑ v ∈ C, delegationCapacity (ε₀ v) (ε₁ v) (B v)
    have hcap_nn : 0 ≤ capSum := by
      refine Finset.sum_nonneg fun v _ ↦ ?_
      rw [delegationCapacity_def, ← infoCapacity_governedNodeChannel (ε₀ v) (ε₁ v) (B v)
        ((hε1 v).trans (hε10 v)) ((hε0 v).trans (by norm_num))
        (hε1 v) ((hε10 v).trans ((hε0 v).trans (by norm_num)))
        ((hq0 0 v).trans (hqB 0 v)) (hB1 v)]
      exact InformationTheory.infoCapacity_nonneg _
    have hev : ∀ᶠ n in atTop,
        (1 - (P n).real {ω | gHat n (Z n t ω) ≠ X n ω}) * R ≤ capSum + 1 / (n : ℝ) := by
      filter_upwards [hR, eventually_ge_atTop 1] with n ⟨hMn, hRn⟩ hn1
      set pe : ℝ := (P n).real {ω | gHat n (Z n t ω) ≠ X n ω}
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hpe_nn : 0 ≤ pe := measureReal_nonneg
      have h1pe_nn : 0 ≤ 1 - pe := sub_nonneg.mpr measureReal_le_one
      rcases eq_or_lt_of_le hMn with hM1 | hM2
      · have hR_le0 : R ≤ 0 := by simpa [← hM1, Real.logb_one, zero_div] using hRn
        exact (mul_nonpos_of_nonneg_of_nonpos h1pe_nn hR_le0).trans
          (add_nonneg hcap_nn (by positivity))
      · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hcard : 2 ≤ Fintype.card (Fin (M n)) := by rw [Fintype.card_fin]; exact hM2
        have hfano := InformationTheory.condEntropyRVReal_sub_log_two_le_mul_error (P := P n)
          hcard (hX n).aemeasurable (hZ n t).aemeasurable (gHat := gHat n) Measurable.of_discrete
        have hPX : IsProbabilityMeasure ((P n).map (X n)) :=
          Measure.isProbabilityMeasure_map (hX n).aemeasurable
        rw [Fintype.card_fin] at hfano
        have hM_ge2 : (2 : ℝ) ≤ M n := by exact_mod_cast hM2
        have hmul_log : pe * Real.log ((M n : ℝ) - 1) ≤ pe * Real.log (M n) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hpe_nn
        have hent_X : InformationTheory.shannonEntropyRVReal (X n) (P n) = Real.log (M n) := by
          rw [InformationTheory.shannonEntropyRVReal_def,
            (InformationTheory.shannonEntropyReal_eq_log_card_iff ((P n).map (X n))).mpr
              (fun x ↦ by simpa [Fintype.card_fin] using hunif n x), Fintype.card_fin]
        have hcond_eq := InformationTheory.toReal_mutualInfoRV_eq_sub_condEntropyRVReal
          (P := P n) (hX n).aemeasurable (hZ n t).aemeasurable
        rw [hent_X] at hcond_eq
        have hmi_logb : (1 - pe) * Real.logb 2 (M n) ≤
            (InformationTheory.mutualInfoRV (X n) (Z n t) (P n)).toReal / Real.log 2 + 1 := by
          have h1 : (1 - pe) * Real.log (M n) ≤
              (InformationTheory.mutualInfoRV (X n) (Z n t) (P n)).toReal + Real.log 2 := by
            linarith
          rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hlog2, add_mul,
            div_mul_cancel₀ _ hlog2.ne', one_mul]
          exact h1
        let Wn := fun v : V ↦ governedNodeChannel (ε₀ v) (ε₁ v) (q n v)
          ((hε1 v).trans (hε10 v)) ((hε0 v).trans (by norm_num))
          (hε1 v) ((hε10 v).trans ((hε0 v).trans (by norm_num)))
          (hq0 n v) ((hqB n v).trans (hB1 v))
        let pn : ∀ v : V, PMF (Fin n → Bool) := fun v ↦ (hlaw n v).choose
        have hmi_cut := dag_cutSet_mutualInfo_le_sum_channelMutualInfo hD s t hcut pn
          (hX n) (hU n) (hZ n) (fun v ↦ (hlaw n v).choose_spec) (hcmi n) (hdet n)
        have hsum_cap : (∑ v ∈ C, InformationTheory.channelMutualInfo (pn v)
            (InformationTheory.dmcExtend n (Wn v))) ≤ (n : ℝ) * capSum := by
          calc ∑ v ∈ C, InformationTheory.channelMutualInfo (pn v)
                (InformationTheory.dmcExtend n (Wn v))
              ≤ ∑ v ∈ C, (n : ℝ) * InformationTheory.infoCapacity (Wn v) :=
                Finset.sum_le_sum fun v _ ↦
                  InformationTheory.channelMutualInfo_dmcExtend_le_mul_infoCapacity n (Wn v) (pn v)
            _ = (n : ℝ) * ∑ v ∈ C, delegationRate (ε₀ v) (ε₁ v) (q n v) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun v _ ↦ by rw [infoCapacity_governedNodeChannel]
            _ ≤ (n : ℝ) * capSum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦
                delegationRate_le_delegationCapacity (hε1 v) (hε10 v) (hε0 v) (hqB n v))
                hn_pos.le
        have hlogb_bound := hmi_logb.trans (add_le_add_left (hmi_cut.trans hsum_cap) 1)
        calc (1 - pe) * R
            ≤ (1 - pe) * (Real.logb 2 (M n) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hRn h1pe_nn
          _ = ((1 - pe) * Real.logb 2 (M n)) / (n : ℝ) := (mul_div_assoc _ _ _).symm
          _ ≤ ((n : ℝ) * capSum + 1) / (n : ℝ) := div_le_div_of_nonneg_right hlogb_bound hn_pos.le
          _ = capSum + 1 / (n : ℝ) := by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']
    have hlhs : Tendsto (fun n ↦ (1 - (P n).real {ω | gHat n (Z n t ω) ≠ X n ω}) * R)
        atTop (𝓝 R) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub herr).mul_const R
    have hrhs : Tendsto (fun n : ℕ ↦ capSum + 1 / (n : ℝ)) atTop (𝓝 capSum) := by
      simpa [one_div] using
        (tendsto_const_nhds (x := capSum)).add tendsto_one_div_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto hlhs hrhs hev
  refine ⟨hcut_bound, ?_⟩
  intro _
  exact (Finset.le_inf'_iff _ _).mpr fun C hC ↦ hcut_bound C (Finset.mem_filter.mp hC).2

end OperationalRateConverse

/-! ### Diamond delegation network joint non-vacuity witness -/

section DiamondWitness

private lemma pmf_map_const' {α β : Type*} (p : PMF α) (b : β) :
    p.map (fun _ ↦ b) = PMF.pure b := PMF.map_const p b

private lemma pmf_bind_pure' {α β : Type*} (p : PMF α) (f : α → β) :
    (p.bind fun a ↦ PMF.pure (f a)) = p.map f := PMF.bind_pure_comp f p

private lemma channelMarkovBind {Ω A B C A' : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype A'] [MeasurableSpace A'] [MeasurableSingletonClass A']
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Q : PMF (A × C)) (K : InformationTheory.DiscreteChannel C B)
    {e : Ω → (A × C) × B} (he : Measurable e)
    (hmap : P.map e = (Q.bind fun ac ↦ (K ac.2).map fun b ↦ (ac, b)).toMeasure)
    {f : A → A'} (hf : Measurable f) :
    P.map (fun ω ↦ ((e ω).1.2, (e ω).2)) =
      (InformationTheory.channelJointPMF (Q.map Prod.snd) K).toMeasure ∧
    InformationTheory.condMutualInfoRVReal
      (fun ω ↦ f (e ω).1.1) (fun ω ↦ (e ω).2) (fun ω ↦ (e ω).1.2) P = 0 := by
  let Q' : PMF (A' × C) := Q.map (Prod.map f id)
  let M' : PMF ((A' × C) × B) := Q'.bind fun ac ↦ (K ac.2).map fun b ↦ (ac, b)
  let e' : Ω → (A' × C) × B := fun ω ↦ ((f (e ω).1.1, (e ω).1.2), (e ω).2)
  have he' : Measurable e' := ((hf.prodMap measurable_id).prodMap measurable_id).comp he
  have hmap' : P.map e' = M'.toMeasure := by
    change P.map (Prod.map (Prod.map f id) id ∘ e) = _
    rw [← Measure.map_map ((hf.prodMap measurable_id).prodMap measurable_id) he, hmap,
      PMF.toMeasure_map _ _ ((hf.prodMap measurable_id).prodMap measurable_id)]
    congr 1; dsimp [M', Q']; rw [PMF.map_bind, PMF.bind_map]
    refine congrArg _ (funext fun ac ↦ ?_); rw [PMF.map_comp]; rfl
  have hQ'_snd : Q'.map Prod.snd = Q.map Prod.snd := by dsimp [Q']; rw [PMF.map_comp]; rfl
  have hM'_fst : M'.map Prod.fst = Q' := by
    dsimp [M']; rw [PMF.map_bind]
    have hp : (fun ac : A' × C ↦ ((K ac.2).map fun b ↦ (ac, b)).map Prod.fst) = PMF.pure :=
      funext fun ac ↦ by rw [PMF.map_comp]; exact PMF.map_const _ ac
    rw [hp, PMF.bind_pure]
  have hM'_law : M'.map (fun z : (A' × C) × B ↦ (z.1.2, z.2)) =
      InformationTheory.channelJointPMF (Q.map Prod.snd) K := by
    have h0 : M'.map (fun z : (A' × C) × B ↦ (z.1.2, z.2)) =
        InformationTheory.channelJointPMF (Q'.map Prod.snd) K := by
      dsimp [M']
      rw [PMF.map_bind, InformationTheory.channelJointPMF_def]
      conv_rhs => rw [PMF.bind_map]
      refine congrArg _ (funext fun ac ↦ ?_); rw [PMF.map_comp]; rfl
    rw [h0, hQ'_snd]
  have hM'_sing : ∀ a' c b, M' ((a', c), b) = Q' (a', c) * K c b := fun a' c b ↦ by
    change (Q'.bind fun ac ↦ (K ac.2).map fun b ↦ (ac, b)) ((a', c), b) = _
    rw [PMF.bind_apply, tsum_eq_single (a', c)]
    · dsimp only
      rw [PMF.map_apply (p := K c), tsum_eq_single b]
      · simp
      · intro b' hb'; simp [hb'.symm]
    · intro ac' hac'
      have h0 : ((K ac'.2).map fun b' ↦ (ac', b')) ((a', c), b) = 0 := by
        rw [PMF.map_apply (p := K ac'.2), ENNReal.tsum_eq_zero]; intro b'
        have hne : (ac', b') ≠ ((a', c), b) := fun h ↦ hac' (Prod.mk.inj h).1
        simp [hne.symm]
      rw [h0, mul_zero]
  have hme : Measurable (fun ω ↦ ((e ω).1.2, (e ω).2)) :=
    (measurable_snd.comp (measurable_fst.comp he)).prodMk (measurable_snd.comp he)
  have hlaw : P.map (fun ω ↦ ((e ω).1.2, (e ω).2)) =
      (InformationTheory.channelJointPMF (Q.map Prod.snd) K).toMeasure := by
    change P.map ((fun z : (A' × C) × B ↦ (z.1.2, z.2)) ∘ e') = _
    rw [← Measure.map_map Measurable.of_discrete he', hmap',
      PMF.toMeasure_map _ _ Measurable.of_discrete, hM'_law]
  refine ⟨hlaw, ?_⟩
  have hU' : Measurable (fun ω ↦ (e' ω).1.1) := measurable_fst.comp (measurable_fst.comp he')
  have hV' : Measurable (fun ω ↦ (e' ω).2) := measurable_snd.comp he'
  have hW' : Measurable (fun ω ↦ (e' ω).1.2) := measurable_snd.comp (measurable_fst.comp he')
  change InformationTheory.condMutualInfoRVReal
    (fun ω ↦ (e' ω).1.1) (fun ω ↦ (e' ω).2) (fun ω ↦ (e' ω).1.2) P = 0
  rw [InformationTheory.condMutualInfoRVReal_eq_zero_iff
    hU'.aemeasurable hV'.aemeasurable hW'.aemeasurable]
  intro a' b c
  have hs1 : P.real ((fun ω ↦ (e' ω).1.1) ⁻¹' {a'} ∩
      ((fun ω ↦ (e' ω).2) ⁻¹' {b} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c})) =
      (Q' (a', c)).toReal * (K c b).toReal := by
    have hset : ((fun ω ↦ (e' ω).1.1) ⁻¹' {a'} ∩
        ((fun ω ↦ (e' ω).2) ⁻¹' {b} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c})) = e' ⁻¹' {((a', c), b)} := by
      ext ω; simp [Prod.ext_iff]; tauto
    rw [hset, Measure.real, ← Measure.map_apply he' (measurableSet_singleton _), hmap',
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hM'_sing, ENNReal.toReal_mul]
  have hs2 : P.real ((fun ω ↦ (e' ω).1.2) ⁻¹' {c}) = (Q.map Prod.snd c).toReal := by
    have hM'_snd : M'.map (fun z : (A' × C) × B ↦ z.1.2) = Q.map Prod.snd := by
      rw [← hQ'_snd, ← hM'_fst, PMF.map_comp]; rfl
    change P.real (((fun z : (A' × C) × B ↦ z.1.2) ∘ e') ⁻¹' {c}) = _
    rw [Measure.real, ← Measure.map_apply (Measurable.of_discrete.comp he')
        (measurableSet_singleton c), ← Measure.map_map Measurable.of_discrete he', hmap',
      PMF.toMeasure_map _ _ Measurable.of_discrete, hM'_snd,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c)]
  have hs3 : P.real ((fun ω ↦ (e' ω).1.1) ⁻¹' {a'} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c}) =
      (Q' (a', c)).toReal := by
    have hset : ((fun ω ↦ (e' ω).1.1) ⁻¹' {a'} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c}) =
        (Prod.fst ∘ e') ⁻¹' {(a', c)} := by ext ω; simp [Prod.ext_iff]
    rw [hset, Measure.real, ← Measure.map_apply (measurable_fst.comp he')
        (measurableSet_singleton (a', c)), ← Measure.map_map measurable_fst he', hmap',
      PMF.toMeasure_map _ _ measurable_fst, hM'_fst,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (a', c))]
  have hs4 : P.real ((fun ω ↦ (e' ω).2) ⁻¹' {b} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c}) =
      (Q.map Prod.snd c).toReal * (K c b).toReal := by
    have hset : ((fun ω ↦ (e' ω).2) ⁻¹' {b} ∩ (fun ω ↦ (e' ω).1.2) ⁻¹' {c}) =
        (fun ω ↦ ((e ω).1.2, (e ω).2)) ⁻¹' {(c, b)} := by ext ω; simp [e', and_comm]
    rw [hset, Measure.real, ← Measure.map_apply hme (measurableSet_singleton (c, b)), hlaw,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (c, b)),
      InformationTheory.channelJointPMF_apply, ENNReal.toReal_mul]
  rw [hs1, hs2, hs3, hs4]; ring

/-- Concrete joint probability mass function on the 4-node `diamondDigraph` with uniform binary
source `X ~ Unif(Bool)` and governed node channels `governedNodeChannel (1/4) (1/8) (1/2)` at
every node `0..3`. -/
def diamondNetworkPMF :
    PMF (Bool × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool)) :=
  let W0 := governedNodeChannel (1 / 4) (1 / 8) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (PMF.uniformFintype Bool).bind fun x ↦
    (W0 x).bind fun z₀ ↦
      (W0 z₀.1).bind fun z₁ ↦
        (W0 z₀.1).bind fun z₂ ↦
          (W0 (z₁.1 && z₂.1)).map fun z₃ ↦ (x, z₀, z₁, z₂, z₃)

/-- Definitional unfolding of `diamondNetworkPMF`. -/
lemma diamondNetworkPMF_def :
    diamondNetworkPMF =
      let W0 := governedNodeChannel (1 / 4) (1 / 8) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (PMF.uniformFintype Bool).bind fun x ↦
        (W0 x).bind fun z₀ ↦
          (W0 z₀.1).bind fun z₁ ↦
            (W0 z₀.1).bind fun z₂ ↦
              (W0 (z₁.1 && z₂.1)).map fun z₃ ↦ (x, z₀, z₁, z₂, z₃) := by rfl

-- At Lean 4.33 the search for missing cases in the two `match`es of the statement does not end.
set_option match.maxCounterExamples 0 in
/-- **Diamond network cut-set witness (Remark (DAGs), lines 880–892)**: `diamondNetworkPMF` on
`diamondDigraph` (`s = 0`, `t = 3`, `C = {1, 2}`) with `governedNodeChannel (1/4) (1/8) (1/2)`
simultaneously satisfies every hypothesis of `dag_cutSet_mutualInfo_bound`, yields the cut-set
bound at $\{1, 2\}$, and satisfies $0 < \sum_{v \in \{1, 2\}} C_v(1/2) < 2$. -/
theorem diamond_cutSet_witness :
    let W0 := governedNodeChannel (1 / 4) (1 / 8) (1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let P := diamondNetworkPMF.toMeasure
    let X : Bool × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → Bool :=
      fun ω ↦ ω.1
    let Z : Fin 4 →
        Bool × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → Bool × Bool
      | 0, ω => ω.2.1
      | 1, ω => ω.2.2.1
      | 2, ω => ω.2.2.2.1
      | 3, ω => ω.2.2.2.2
    let U : Fin 4 →
        Bool × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) → Bool
      | 0, ω => ω.1
      | 1, ω => ω.2.1.1
      | 2, ω => ω.2.1.1
      | 3, ω => ω.2.2.1.1 && ω.2.2.2.1.1
    diamondDigraph.IsAcyclic ∧
      IsVertexCut diamondDigraph 0 3 ({1, 2} : Finset (Fin 4)) ∧
      IsProbabilityMeasure P ∧
      Measurable X ∧ (∀ v, Measurable (U v)) ∧ (∀ v, Measurable (Z v)) ∧
      (∀ v : Fin 4, ∃ p : PMF Bool,
        P.map (fun ω ↦ (U v ω, Z v ω)) = (InformationTheory.channelJointPMF p W0).toMeasure) ∧
      (∀ v : Fin 4, InformationTheory.condMutualInfoRVReal
        (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z v ω)) (Z v) (U v) P = 0) ∧
      (∀ v ≠ (0 : Fin 4), ∃ g : (Fin 4 → Option (Bool × Bool)) → Bool,
        U v = g ∘ dagParentOutputs diamondDigraph Z v) ∧
      ((InformationTheory.mutualInfoRV X (Z 3) P).toReal / Real.log 2 ≤
        ∑ _v ∈ ({1, 2} : Finset (Fin 4)), InformationTheory.infoCapacity W0) ∧
      0 < ∑ _v ∈ ({1, 2} : Finset (Fin 4)), delegationCapacity (1 / 4) (1 / 8) (1 / 2) ∧
      ∑ _v ∈ ({1, 2} : Finset (Fin 4)), delegationCapacity (1 / 4) (1 / 8) (1 / 2) < 2 := by
  intro W0 P X Z U
  have hcut : IsVertexCut diamondDigraph 0 3 ({1, 2} : Finset (Fin 4)) := by
    refine isVertexCut_of_extBoundary_subset diamondDigraph (X := ({0} : Set (Fin 4))) rfl
      (by decide) fun y hy ↦ ?_
    rw [Digraph.mem_extBoundary_iff, Digraph.mem_outImage_iff] at hy
    rcases hy with ⟨⟨x, hx, hxy⟩, hy0⟩
    rw [Set.mem_singleton_iff] at hx; subst hx; rw [diamondDigraph_adj] at hxy
    rcases hxy with ⟨_, rfl | rfl⟩ | ⟨h0, _⟩ <;> simp_all
  have hP : IsProbabilityMeasure P := inferInstance
  have hX_meas : Measurable X := Measurable.of_discrete
  have hU_meas : ∀ v, Measurable (U v) := fun _ ↦ Measurable.of_discrete
  have hZ_meas : ∀ v, Measurable (Z v) := fun _ ↦ Measurable.of_discrete
  have hreach : ∀ a b : Fin 4, Relation.ReflTransGen diamondDigraph.Adj a b →
      a = b ∨ b = 3 ∨ (a = 0 ∧ (b = 1 ∨ b = 2)) := by
    intro a b hab
    induction hab with
    | refl => exact Or.inl rfl
    | @tail b c _ hadj ih =>
      rcases ih with rfl | rfl | ⟨rfl, rfl | rfl⟩
      · fin_cases a <;> fin_cases c <;> simp [diamondDigraph_adj] at hadj ⊢
      · fin_cases c <;> simp [diamondDigraph_adj] at hadj
      · fin_cases c <;> simp [diamondDigraph_adj] at hadj ⊢
      · fin_cases c <;> simp [diamondDigraph_adj] at hadj ⊢
  have h0_bind :
      P.map (fun ω ↦ ((ω.1, ω.1), ω.2.1)) =
        (((PMF.uniformFintype Bool).map fun x ↦ (x, x)).bind fun ac ↦
          (W0 ac.2).map fun z₀ ↦ (ac, z₀)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; congr 1
    simp_rw [diamondNetworkPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def,
      pmf_map_const', PMF.bind_const, PMF.bind_map, Function.comp_def, pmf_bind_pure']
    dsimp [W0]
  have h0_pair := channelMarkovBind (P := P)
    ((PMF.uniformFintype Bool).map fun x ↦ (x, x)) W0 Measurable.of_discrete h0_bind
    (f := fun x : Bool ↦ (x, fun _ : Fin 4 ↦ (none : Option (Bool × Bool))))
    Measurable.of_discrete
  have h0_cmi : InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 0 ω)) (Z 0) (U 0) P = 0 := by
    have hnd0 : ∀ u : Fin 4, u ∉ dagNonDescendants diamondDigraph 0 := fun u hu ↦ by
      apply hu; fin_cases u
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.single (by decide)
      · exact Relation.ReflTransGen.head (by decide : diamondDigraph.Adj 0 1)
          (Relation.ReflTransGen.single (by decide))
    have hfn0 : (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 0 ω)) =
        fun ω ↦ (ω.1, fun _ : Fin 4 ↦ none) :=
      funext fun ω ↦ Prod.ext rfl (funext fun u ↦ by simp [dagNonDescOutputs, hnd0 u])
    rw [hfn0]; exact h0_pair.2
  let Q₁ := (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
    (W0 z₀.1).map fun z₂ ↦ ((x, z₀, z₂), z₀.1)
  have h1_bind :
      P.map (fun ω ↦ (((ω.1, ω.2.1, ω.2.2.2.1), ω.2.1.1), ω.2.2.1)) =
        (Q₁.bind fun ac ↦ (W0 ac.2).map fun z₁ ↦ (ac, z₁)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; congr 1
    have hlhs :
        diamondNetworkPMF.map (fun ω ↦ (((ω.1, ω.2.1, ω.2.2.2.1), ω.2.1.1), ω.2.2.1)) =
          (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
            (W0 z₀.1).bind fun z₁ ↦ (W0 z₀.1).bind fun z₂ ↦
              PMF.pure (((x, z₀, z₂), z₀.1), z₁) := by
      rw [diamondNetworkPMF_def]
      simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const']
      dsimp [W0]
    have hrhs :
        (Q₁.bind fun ac ↦ (W0 ac.2).map fun z₁ ↦ (ac, z₁)) =
          (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
            (W0 z₀.1).bind fun z₂ ↦ (W0 z₀.1).bind fun z₁ ↦
              PMF.pure (((x, z₀, z₂), z₀.1), z₁) := by
      dsimp [Q₁]
      simp_rw [PMF.bind_bind, PMF.bind_map, Function.comp_def, ← pmf_bind_pure']
    rw [hlhs, hrhs]
    refine congrArg _ (funext fun x ↦ congrArg _ (funext fun z₀ ↦ PMF.bind_comm _ _ _))
  let f₁ : Bool × (Bool × Bool) × (Bool × Bool) → Bool × (Fin 4 → Option (Bool × Bool)) :=
    fun ⟨x, z₀, z₂⟩ ↦ (x, fun u ↦ match u with | 0 => some z₀ | 2 => some z₂ | _ => none)
  have h1_pair := channelMarkovBind (P := P) Q₁ W0 Measurable.of_discrete h1_bind
    (f := f₁) Measurable.of_discrete
  have h1_cmi : InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 1 ω)) (Z 1) (U 1) P = 0 := by
    have hnd1 : ∀ u : Fin 4, u ∈ dagNonDescendants diamondDigraph 1 ↔ u = 0 ∨ u = 2 := fun u ↦ by
      fin_cases u
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ ?_⟩
        rcases hreach 1 0 h with h | h | ⟨h, _⟩ <;> simp_all
      · simp [dagNonDescendants, Relation.ReflTransGen.refl]
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ h ↦ ?_⟩
        rcases hreach 1 2 h with h | h | ⟨h, _⟩ <;> simp_all
      · simp [dagNonDescendants, Relation.ReflTransGen.single (by decide : diamondDigraph.Adj 1 3)]
    have hfn1 : (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 1 ω)) =
        fun ω ↦ f₁ (ω.1, ω.2.1, ω.2.2.2.1) := funext fun ω ↦
      Prod.ext rfl (funext fun u ↦ by fin_cases u <;> simp [f₁, dagNonDescOutputs, hnd1, Z])
    rw [hfn1]; exact h1_pair.2
  let Q₂ := (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
    (W0 z₀.1).map fun z₁ ↦ ((x, z₀, z₁), z₀.1)
  have h2_bind :
      P.map (fun ω ↦ (((ω.1, ω.2.1, ω.2.2.1), ω.2.1.1), ω.2.2.2.1)) =
        (Q₂.bind fun ac ↦ (W0 ac.2).map fun z₂ ↦ (ac, z₂)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; congr 1
    have hlhs :
        diamondNetworkPMF.map (fun ω ↦ (((ω.1, ω.2.1, ω.2.2.1), ω.2.1.1), ω.2.2.2.1)) =
          (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
            (W0 z₀.1).bind fun z₁ ↦ (W0 z₀.1).map fun z₂ ↦ (((x, z₀, z₁), z₀.1), z₂) := by
      rw [diamondNetworkPMF_def]
      simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_const', pmf_bind_pure']
      dsimp [W0]
    have hrhs :
        (Q₂.bind fun ac ↦ (W0 ac.2).map fun z₂ ↦ (ac, z₂)) =
          (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
            (W0 z₀.1).bind fun z₁ ↦ (W0 z₀.1).map fun z₂ ↦ (((x, z₀, z₁), z₀.1), z₂) := by
      dsimp [Q₂]
      simp_rw [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact hlhs.trans hrhs.symm
  let f₂ : Bool × (Bool × Bool) × (Bool × Bool) → Bool × (Fin 4 → Option (Bool × Bool)) :=
    fun ⟨x, z₀, z₁⟩ ↦ (x, fun u ↦ match u with | 0 => some z₀ | 1 => some z₁ | _ => none)
  have h2_pair := channelMarkovBind (P := P) Q₂ W0 Measurable.of_discrete h2_bind
    (f := f₂) Measurable.of_discrete
  have h2_cmi : InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 2 ω)) (Z 2) (U 2) P = 0 := by
    have hnd2 : ∀ u : Fin 4, u ∈ dagNonDescendants diamondDigraph 2 ↔ u = 0 ∨ u = 1 := fun u ↦ by
      fin_cases u
      · refine ⟨fun _ ↦ Or.inl rfl, fun _ h ↦ ?_⟩
        rcases hreach 2 0 h with h | h | ⟨h, _⟩ <;> simp_all
      · refine ⟨fun _ ↦ Or.inr rfl, fun _ h ↦ ?_⟩
        rcases hreach 2 1 h with h | h | ⟨h, _⟩ <;> simp_all
      · simp [dagNonDescendants, Relation.ReflTransGen.refl]
      · simp [dagNonDescendants, Relation.ReflTransGen.single (by decide : diamondDigraph.Adj 2 3)]
    have hfn2 : (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 2 ω)) =
        fun ω ↦ f₂ (ω.1, ω.2.1, ω.2.2.1) := funext fun ω ↦
      Prod.ext rfl (funext fun u ↦ by fin_cases u <;> simp [f₂, dagNonDescOutputs, hnd2, Z])
    rw [hfn2]; exact h2_pair.2
  let Q₃ := (PMF.uniformFintype Bool).bind fun x ↦ (W0 x).bind fun z₀ ↦
    (W0 z₀.1).bind fun z₁ ↦ (W0 z₀.1).map fun z₂ ↦ ((x, z₀, z₁, z₂), z₁.1 && z₂.1)
  have h3_bind :
      P.map (fun ω ↦ (((ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1), ω.2.2.1.1 && ω.2.2.2.1.1),
          ω.2.2.2.2)) =
        (Q₃.bind fun ac ↦ (W0 ac.2).map fun z₃ ↦ (ac, z₃)).toMeasure := by
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete]; congr 1
    simp_rw [diamondNetworkPMF_def, Q₃, PMF.map_bind, PMF.map_comp, Function.comp_def,
      PMF.bind_bind, PMF.bind_map, Function.comp_def]
    dsimp [W0]
  let f₃ : Bool × (Bool × Bool) × (Bool × Bool) × (Bool × Bool) →
      Bool × (Fin 4 → Option (Bool × Bool)) :=
    fun ⟨x, z₀, z₁, z₂⟩ ↦ (x, fun u ↦ match u with
      | 0 => some z₀ | 1 => some z₁ | 2 => some z₂ | 3 => none)
  have h3_pair := channelMarkovBind (P := P) Q₃ W0 Measurable.of_discrete h3_bind
    (f := f₃) Measurable.of_discrete
  have h3_cmi : InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 3 ω)) (Z 3) (U 3) P = 0 := by
    have hnd3 : ∀ u : Fin 4, u ∈ dagNonDescendants diamondDigraph 3 ↔ u ≠ 3 := fun u ↦ by
      fin_cases u
      · refine ⟨fun _ ↦ by decide, fun _ h ↦ ?_⟩
        rcases hreach 3 0 h with h | h | ⟨h, _⟩ <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ h ↦ ?_⟩
        rcases hreach 3 1 h with h | h | ⟨h, _⟩ <;> simp_all
      · refine ⟨fun _ ↦ by decide, fun _ h ↦ ?_⟩
        rcases hreach 3 2 h with h | h | ⟨h, _⟩ <;> simp_all
      · simp [dagNonDescendants, Relation.ReflTransGen.refl]
    have hfn3 : (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z 3 ω)) =
        fun ω ↦ f₃ (ω.1, ω.2.1, ω.2.2.1, ω.2.2.2.1) := funext fun ω ↦
      Prod.ext rfl (funext fun u ↦ by fin_cases u <;> simp [f₃, dagNonDescOutputs, hnd3, Z])
    rw [hfn3]; exact h3_pair.2
  have hlaw_all : ∀ v : Fin 4, ∃ p : PMF Bool,
      P.map (fun ω ↦ (U v ω, Z v ω)) = (InformationTheory.channelJointPMF p W0).toMeasure := by
    intro v; fin_cases v
    · exact ⟨_, h0_pair.1⟩
    · exact ⟨_, h1_pair.1⟩
    · exact ⟨_, h2_pair.1⟩
    · exact ⟨_, h3_pair.1⟩
  have hcmi_all : ∀ v : Fin 4, InformationTheory.condMutualInfoRVReal
      (fun ω ↦ (X ω, dagNonDescOutputs diamondDigraph Z v ω)) (Z v) (U v) P = 0 := by
    intro v; fin_cases v <;> assumption
  have hdet_all : ∀ v ≠ (0 : Fin 4), ∃ g : (Fin 4 → Option (Bool × Bool)) → Bool,
      U v = g ∘ dagParentOutputs diamondDigraph Z v := by
    intro v hv; fin_cases v
    · exact absurd rfl hv
    · refine ⟨fun f ↦ ((f 0).getD (false, false)).1, ?_⟩
      funext ω; simp [U, Z, dagParentOutputs, diamondDigraph_adj]
    · refine ⟨fun f ↦ ((f 0).getD (false, false)).1, ?_⟩
      funext ω; simp [U, Z, dagParentOutputs, diamondDigraph_adj]
    · refine ⟨fun f ↦ ((f 1).getD (false, false)).1 && ((f 2).getD (false, false)).1, ?_⟩
      funext ω; simp [U, Z, dagParentOutputs, diamondDigraph_adj]
  have hmi_bound := dag_cutSet_mutualInfo_bound diamondDigraph_isAcyclic 0 3 hcut
    hX_meas hU_meas hZ_meas hlaw_all hcmi_all hdet_all
  have hcap_sum : ∑ v ∈ ({1, 2} : Finset (Fin 4)), delegationCapacity (1 / 4) (1 / 8) (1 / 2) =
      2 * delegationCapacity (1 / 4) (1 / 8) (1 / 2) := by
    rw [Finset.sum_pair (by decide), two_mul]
  have hq0 := Real.qaryEntropyBase_pos (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num)
  have hq0' := Real.qaryEntropyBase_lt_one (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num) (by norm_num : (1 / 4 : ℝ) ≠ 1 - 1 / (2 : ℕ))
  have hq1 := Real.qaryEntropyBase_pos (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num)
  have hq1' := Real.qaryEntropyBase_lt_one (by decide : 2 ≤ 2) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    (by norm_num) (by norm_num : (1 / 8 : ℝ) ≠ 1 - 1 / (2 : ℕ))
  have hcap_pos : 0 < delegationCapacity (1 / 4) (1 / 8) (1 / 2) := by
    rw [delegationCapacity_def, delegationRate_def]; nlinarith
  have hcap_lt1 : delegationCapacity (1 / 4) (1 / 8) (1 / 2) < 1 := by
    rw [delegationCapacity_def, delegationRate_def]; nlinarith
  refine ⟨diamondDigraph_isAcyclic, hcut, hP, hX_meas, hU_meas, hZ_meas,
    hlaw_all, hcmi_all, hdet_all, hmi_bound, ?_, ?_⟩
  · rw [hcap_sum]; linarith
  · rw [hcap_sum]; linarith

end DiamondWitness

end Papers.arxiv_2606_15563

end
