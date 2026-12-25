module

public import Mathlib.Data.Setoid.Partition
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Ring

/-!
# Aumann's Agreement Theorem on Finite Probability Spaces

This module formalizes Aumann's agreement theorem (Aumann 1976, *Annals of Statistics* 4(6),
1236–1239) for two agents with finite information partitions over a finite state space $\Omega$
sharing a common prior probability mass function $\mu$:

1. **Information cells and common-knowledge events**:
   - `ProbabilityTheory.infoCell`: the equivalence class $[ω]_r = \{ω' \in \Omega : r(ω, ω')\}$ of
     a state $ω$ under an information equivalence relation `r : Setoid Ω`.
   - `ProbabilityTheory.IsSelfEvident`: an event $K$ is self-evident for agent $r$ if
     $[ω]_r \subseteq K$ for every $ω \in K$.
   - `ProbabilityTheory.IsCommonKnowledgeEvent`: an event $K$ is common knowledge between two
     agents $r_1, r_2$ if $K$ is self-evident for both $r_1$ and $r_2$.
2. **Finite event probabilities and conditional posteriors**:
   - `ProbabilityTheory.finsetProb`: the probability mass $\mu(E) = \sum_{ω \in E} \mu(ω)$ of a
     finite event $E$ under a probability mass function $\mu$.
   - `ProbabilityTheory.condInfoProb`: the posterior probability
     $\mu(E \mid [ω]_r) = \mu([ω]_r \cap E) / \mu([ω]_r)$ assigned to $E$ at state $ω$.
3. **Agreement theorem, specializations, and sharpness**:
   - `ProbabilityTheory.finsetProb_inter_eq_of_isSelfEvident`: if $K$ is self-evident for $r$ and
     the posterior $\mu(E \mid [ω]_r)$ equals $q$ on every positive-probability cell in $K$, then
     $\mu(K \cap E) = q\,\mu(K)$.
   - `ProbabilityTheory.aumann_agreement`: if $K$ is common knowledge between $r_1$ and $r_2$ with
     $\mu(K) > 0$, and the posteriors of $E$ are common knowledge on $K$ with values $q_1$ and
     $q_2$, then $q_1 = q_2$ ("agents cannot agree to disagree").
   - `ProbabilityTheory.aumann_agreement_of_same_partition` and
     `ProbabilityTheory.aumann_agreement_of_common_cell`: immediate agreement when two agents share
     the same partition or the same information cell at a state.
   - `ProbabilityTheory.condInfoProb_top` and
     `ProbabilityTheory.exists_counterexample_without_common_knowledge`: reduction to the prior
     under the trivial partition $\top$ and a three-state counterexample showing necessity of
     common knowledge.

## Main declarations

- `ProbabilityTheory.infoCell`, `ProbabilityTheory.infoCell_def`,
  `ProbabilityTheory.mem_infoCell_iff`, `ProbabilityTheory.self_mem_infoCell`,
  `ProbabilityTheory.infoCell_nonempty`, `ProbabilityTheory.infoCell_eq_of_rel`,
  `ProbabilityTheory.infoCell_eq_iff`, `ProbabilityTheory.infoCell_disjoint_of_not_rel`,
  `ProbabilityTheory.infoCell_top`, `ProbabilityTheory.infoCell_bot`
- `ProbabilityTheory.IsSelfEvident`, `ProbabilityTheory.isSelfEvident_def`,
  `ProbabilityTheory.isSelfEvident_iff`, `ProbabilityTheory.isSelfEvident_empty`,
  `ProbabilityTheory.isSelfEvident_univ`, `ProbabilityTheory.isSelfEvident_infoCell`
- `ProbabilityTheory.IsCommonKnowledgeEvent`, `ProbabilityTheory.isCommonKnowledgeEvent_def`,
  `ProbabilityTheory.isCommonKnowledgeEvent_iff`, `ProbabilityTheory.isCommonKnowledgeEvent_empty`,
  `ProbabilityTheory.isCommonKnowledgeEvent_univ`, `ProbabilityTheory.IsCommonKnowledgeEvent.symm`
- `ProbabilityTheory.finsetProb`, `ProbabilityTheory.finsetProb_def`,
  `ProbabilityTheory.finsetProb_empty`, `ProbabilityTheory.finsetProb_singleton`,
  `ProbabilityTheory.finsetProb_nonneg`, `ProbabilityTheory.finsetProb_univ`,
  `ProbabilityTheory.finsetProb_mono`, `ProbabilityTheory.finsetProb_le_one`,
  `ProbabilityTheory.finsetProb_eq_zero_of_subset`, `ProbabilityTheory.finsetProb_biUnion`
- `ProbabilityTheory.condInfoProb`, `ProbabilityTheory.condInfoProb_def`,
  `ProbabilityTheory.condInfoProb_nonneg`, `ProbabilityTheory.condInfoProb_le_one`,
  `ProbabilityTheory.condInfoProb_eq_of_rel`
- `ProbabilityTheory.finsetProb_inter_eq_of_isSelfEvident`,
  `ProbabilityTheory.aumann_agreement`,
  `ProbabilityTheory.aumann_agreement_of_same_partition`,
  `ProbabilityTheory.aumann_agreement_of_common_cell`,
  `ProbabilityTheory.condInfoProb_top`,
  `ProbabilityTheory.exists_counterexample_without_common_knowledge`

## References

* Paulo S. Piva, Gabriel Ruffolo, *Revisiting the Sleeping Beauty problem*, arXiv:2403.16666
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Information Cells -/

section InfoCell

variable {Ω : Type*} [Fintype Ω]

/-- The information cell of a state `ω` under an information equivalence relation `r : Setoid Ω`,
consisting of all states in `Ω` indistinguishable from `ω` under `r`. -/
@[expose] noncomputable def infoCell (r : Setoid Ω) (ω : Ω) : Finset Ω := by
  classical
  exact Finset.univ.filter (fun ω' ↦ r ω ω')

/-- Unfolding formula for `ProbabilityTheory.infoCell`. -/
theorem infoCell_def (r : Setoid Ω) (ω : Ω) :
    ∃ (_ : DecidablePred (fun ω' ↦ r ω ω')),
      infoCell r ω = Finset.univ.filter (fun ω' ↦ r ω ω') := by
  classical
  refine ⟨inferInstance, ?_⟩
  simp [infoCell]

/-- Membership characterization for `ProbabilityTheory.infoCell`. -/
@[simp]
theorem mem_infoCell_iff (r : Setoid Ω) (ω ω' : Ω) : ω' ∈ infoCell r ω ↔ r ω ω' := by
  classical
  simp [infoCell]

/-- Every state belongs to its own information cell. -/
theorem self_mem_infoCell (r : Setoid Ω) (ω : Ω) : ω ∈ infoCell r ω := by
  simp [Setoid.refl]

/-- Every information cell is nonempty. -/
theorem infoCell_nonempty (r : Setoid Ω) (ω : Ω) : (infoCell r ω).Nonempty :=
  ⟨ω, self_mem_infoCell r ω⟩

/-- Equivalent states under `r` have identical information cells. -/
theorem infoCell_eq_of_rel {r : Setoid Ω} {ω₁ ω₂ : Ω} (h : r ω₁ ω₂) :
    infoCell r ω₁ = infoCell r ω₂ := by
  ext ω'
  simp only [mem_infoCell_iff]
  exact ⟨fun h₁ ↦ Setoid.trans (Setoid.symm h) h₁, fun h₂ ↦ Setoid.trans h h₂⟩

/-- Two information cells coincide if and only if their representative states are equivalent. -/
theorem infoCell_eq_iff (r : Setoid Ω) (ω₁ ω₂ : Ω) :
    infoCell r ω₁ = infoCell r ω₂ ↔ r ω₁ ω₂ := by
  refine ⟨fun h ↦ ?_, infoCell_eq_of_rel⟩
  have hmem : ω₂ ∈ infoCell r ω₁ := h ▸ self_mem_infoCell r ω₂
  exact (mem_infoCell_iff r ω₁ ω₂).mp hmem

/-- Information cells of inequivalent states are disjoint. -/
theorem infoCell_disjoint_of_not_rel {r : Setoid Ω} {ω₁ ω₂ : Ω} (h : ¬ r ω₁ ω₂) :
    Disjoint (infoCell r ω₁) (infoCell r ω₂) := by
  rw [Finset.disjoint_left]
  intro ω' h₁ h₂
  rw [mem_infoCell_iff] at h₁ h₂
  exact h (Setoid.trans h₁ (Setoid.symm h₂))

/-- Under the indiscrete partition `⊤` (complete ignorance), every information cell is `univ`. -/
@[simp]
theorem infoCell_top (ω : Ω) : infoCell (⊤ : Setoid Ω) ω = Finset.univ := by
  ext ω'
  simp

/-- Under the discrete partition `⊥` (full information), each information cell is a singleton. -/
@[simp]
theorem infoCell_bot (ω : Ω) : infoCell (⊥ : Setoid Ω) ω = {ω} := by
  ext ω'
  simp [eq_comm]

end InfoCell

/-! ### Self-Evident and Common-Knowledge Events -/

section CommonKnowledge

variable {Ω : Type*} [Fintype Ω]

/-- An event `K : Finset Ω` is self-evident under an information partition `r : Setoid Ω` if
whenever `ω ∈ K`, the entire information cell `infoCell r ω` is contained in `K`. -/
@[expose] def IsSelfEvident (r : Setoid Ω) (K : Finset Ω) : Prop :=
  ∀ ω ∈ K, infoCell r ω ⊆ K

/-- Unfolding identity for `ProbabilityTheory.IsSelfEvident`. -/
theorem isSelfEvident_def (r : Setoid Ω) (K : Finset Ω) :
    IsSelfEvident r K = ∀ ω ∈ K, infoCell r ω ⊆ K :=
  rfl

/-- Characterization of `ProbabilityTheory.IsSelfEvident`. -/
theorem isSelfEvident_iff (r : Setoid Ω) (K : Finset Ω) :
    IsSelfEvident r K ↔ ∀ ω ∈ K, infoCell r ω ⊆ K :=
  Iff.rfl

/-- The empty event is self-evident for every information partition. -/
@[simp]
theorem isSelfEvident_empty (r : Setoid Ω) : IsSelfEvident r ∅ := by
  intro ω hω
  simp at hω

/-- The whole state space `Finset.univ` is self-evident for every information partition. -/
@[simp]
theorem isSelfEvident_univ (r : Setoid Ω) : IsSelfEvident r Finset.univ := by
  intro ω _
  exact Finset.subset_univ _

/-- Every information cell `infoCell r ω` is self-evident under `r`. -/
theorem isSelfEvident_infoCell (r : Setoid Ω) (ω : Ω) : IsSelfEvident r (infoCell r ω) := by
  intro ω' hω'
  rw [mem_infoCell_iff] at hω'
  rw [infoCell_eq_of_rel (Setoid.symm hω')]

/-- An event `K : Finset Ω` is common knowledge between two agents with information partitions
`r₁` and `r₂` if `K` is self-evident under both `r₁` and `r₂`. -/
@[expose] def IsCommonKnowledgeEvent (r₁ r₂ : Setoid Ω) (K : Finset Ω) : Prop :=
  IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K

/-- Unfolding identity for `ProbabilityTheory.IsCommonKnowledgeEvent`. -/
theorem isCommonKnowledgeEvent_def (r₁ r₂ : Setoid Ω) (K : Finset Ω) :
    IsCommonKnowledgeEvent r₁ r₂ K = (IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsCommonKnowledgeEvent`. -/
theorem isCommonKnowledgeEvent_iff (r₁ r₂ : Setoid Ω) (K : Finset Ω) :
    IsCommonKnowledgeEvent r₁ r₂ K ↔ IsSelfEvident r₁ K ∧ IsSelfEvident r₂ K :=
  Iff.rfl

/-- The empty event is common knowledge for any pair of information partitions. -/
@[simp]
theorem isCommonKnowledgeEvent_empty (r₁ r₂ : Setoid Ω) :
    IsCommonKnowledgeEvent r₁ r₂ ∅ :=
  ⟨isSelfEvident_empty r₁, isSelfEvident_empty r₂⟩

/-- The full state space `Finset.univ` is common knowledge for any pair of partitions. -/
@[simp]
theorem isCommonKnowledgeEvent_univ (r₁ r₂ : Setoid Ω) :
    IsCommonKnowledgeEvent r₁ r₂ Finset.univ :=
  ⟨isSelfEvident_univ r₁, isSelfEvident_univ r₂⟩

/-- Symmetry of `ProbabilityTheory.IsCommonKnowledgeEvent` in the two agents. -/
theorem IsCommonKnowledgeEvent.symm {r₁ r₂ : Setoid Ω} {K : Finset Ω}
    (h : IsCommonKnowledgeEvent r₁ r₂ K) : IsCommonKnowledgeEvent r₂ r₁ K :=
  ⟨h.2, h.1⟩

end CommonKnowledge

/-! ### Finite Event Probability and Conditional Information Probability -/

section Probability

variable {Ω : Type*}

/-- The real-valued probability of a finite event `E : Finset Ω` under a probability mass
function `μ : PMF Ω`. -/
@[expose] noncomputable def finsetProb (μ : PMF Ω) (E : Finset Ω) : ℝ :=
  ∑ ω ∈ E, (μ ω).toReal

/-- Unfolding formula for `ProbabilityTheory.finsetProb`. -/
theorem finsetProb_def (μ : PMF Ω) (E : Finset Ω) :
    finsetProb μ E = ∑ ω ∈ E, (μ ω).toReal :=
  rfl

/-- The probability of the empty event is `0`. -/
@[simp]
theorem finsetProb_empty (μ : PMF Ω) : finsetProb μ ∅ = 0 := by
  simp [finsetProb]

/-- The probability of a singleton event `{ω}` equals `(μ ω).toReal`. -/
@[simp]
theorem finsetProb_singleton (μ : PMF Ω) (ω : Ω) : finsetProb μ {ω} = (μ ω).toReal := by
  simp [finsetProb]

/-- Event probabilities are non-negative. -/
theorem finsetProb_nonneg (μ : PMF Ω) (E : Finset Ω) : 0 ≤ finsetProb μ E :=
  Finset.sum_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

/-- The probability of the entire finite state space `Finset.univ` is `1`. -/
@[simp]
theorem finsetProb_univ [Fintype Ω] (μ : PMF Ω) : finsetProb μ Finset.univ = 1 := by
  have hsum : ∑ ω : Ω, μ ω = 1 := by
    simpa [tsum_fintype] using μ.tsum_coe
  have hne : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω ≠ ⊤ := fun ω _ ↦ μ.apply_ne_top ω
  rw [finsetProb, ← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-- Monotonicity of `ProbabilityTheory.finsetProb` with respect to event inclusion. -/
theorem finsetProb_mono (μ : PMF Ω) {E₁ E₂ : Finset Ω} (h : E₁ ⊆ E₂) :
    finsetProb μ E₁ ≤ finsetProb μ E₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ ENNReal.toReal_nonneg)

/-- Every finite event has probability at most `1`. -/
theorem finsetProb_le_one (μ : PMF Ω) (E : Finset Ω) :
    finsetProb μ E ≤ 1 := by
  have hne : ∀ ω ∈ E, μ ω ≠ ⊤ := fun ω _ ↦ μ.apply_ne_top ω
  have hsum : ∑ ω ∈ E, μ ω ≤ 1 := by
    calc
      ∑ ω ∈ E, μ ω ≤ ∑' ω, μ ω := ENNReal.sum_le_tsum E
      _ = 1 := μ.tsum_coe
  rw [finsetProb, ← ENNReal.toReal_sum hne, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top hsum

/-- Any sub-event of a zero-probability event has probability `0`. -/
theorem finsetProb_eq_zero_of_subset (μ : PMF Ω) {E₁ E₂ : Finset Ω}
    (hsub : E₁ ⊆ E₂) (hzero : finsetProb μ E₂ = 0) : finsetProb μ E₁ = 0 :=
  le_antisymm (hzero ▸ finsetProb_mono μ hsub) (finsetProb_nonneg μ E₁)

/-- Finite additivity of `ProbabilityTheory.finsetProb` over pairwise disjoint families. -/
theorem finsetProb_biUnion {ι : Type*} [DecidableEq Ω] (μ : PMF Ω)
    {s : Finset ι} {t : ι → Finset Ω} (hd : (s : Set ι).PairwiseDisjoint t) :
    finsetProb μ (s.biUnion t) = ∑ i ∈ s, finsetProb μ (t i) := by
  simp only [finsetProb]
  exact Finset.sum_biUnion hd

/-- The conditional probability of an event `E` given the information cell `infoCell r ω` of
agent `r` at state `ω`, defined by `finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω)`
(taking value `0` on null cells via real division by zero). -/
@[expose] noncomputable def condInfoProb [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) : ℝ :=
  finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω)

/-- Unfolding formula for `ProbabilityTheory.condInfoProb`. -/
theorem condInfoProb_def [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ r E ω = finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω) :=
  rfl

/-- Conditional information probabilities are non-negative. -/
theorem condInfoProb_nonneg [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    0 ≤ condInfoProb μ r E ω :=
  div_nonneg (finsetProb_nonneg μ _) (finsetProb_nonneg μ _)

/-- Conditional information probabilities are bounded above by `1`. -/
theorem condInfoProb_le_one [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) (r : Setoid Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ r E ω ≤ 1 := by
  rw [condInfoProb_def]
  exact div_le_one_of_le₀ (finsetProb_mono μ Finset.inter_subset_left) (finsetProb_nonneg μ _)

/-- Equivalent states under `r` yield identical conditional probabilities. -/
theorem condInfoProb_eq_of_rel [Fintype Ω] [DecidableEq Ω]
    (μ : PMF Ω) {r : Setoid Ω} (E : Finset Ω) {ω₁ ω₂ : Ω} (h : r ω₁ ω₂) :
    condInfoProb μ r E ω₁ = condInfoProb μ r E ω₂ := by
  simp only [condInfoProb_def, infoCell_eq_of_rel h]

end Probability

/-! ### Aumann's Agreement Theorem and Specializations -/

section Agreement

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

private lemma image_infoCell_pairwiseDisjoint (r : Setoid Ω) (K : Finset Ω) :
    ((K.image (infoCell r) : Finset (Finset Ω)) : Set (Finset Ω)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
  rcases hC₁ with ⟨ω₁, _, rfl⟩
  rcases hC₂ with ⟨ω₂, _, rfl⟩
  apply infoCell_disjoint_of_not_rel
  intro hrel
  exact hne (infoCell_eq_of_rel hrel)

private lemma image_infoCell_biUnion_eq {r : Setoid Ω} {K : Finset Ω} (hK : IsSelfEvident r K) :
    (K.image (infoCell r)).biUnion id = K := by
  ext ω
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨C, ⟨ω₀, hω₀, rfl⟩, hω⟩
    exact hK ω₀ hω₀ hω
  · intro hω
    exact ⟨infoCell r ω, ⟨ω, hω, rfl⟩, self_mem_infoCell r ω⟩

private lemma image_infoCell_biUnion_inter_eq {r : Setoid Ω} {K : Finset Ω}
    (hK : IsSelfEvident r K) (E : Finset Ω) :
    (K.image (infoCell r)).biUnion (fun C ↦ C ∩ E) = K ∩ E := by
  ext ω
  have h1 : ω ∈ (K.image (infoCell r)).biUnion (fun C ↦ C ∩ E) ↔
      ω ∈ (K.image (infoCell r)).biUnion id ∧ ω ∈ E := by
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter, id_eq,
      exists_exists_and_eq_and]
    exact ⟨fun ⟨a, ha, h1, h2⟩ ↦ ⟨⟨a, ha, h1⟩, h2⟩, fun ⟨⟨a, ha, h1⟩, h2⟩ ↦ ⟨a, ha, h1, h2⟩⟩
  rw [h1, image_infoCell_biUnion_eq hK, Finset.mem_inter]

/-- **Law of total probability on a self-evident event**: if `K` is self-evident under `r` and
the conditional probability `condInfoProb μ r E ω` equals `q` at every state `ω ∈ K` whose
information cell has nonzero probability, then `finsetProb μ (K ∩ E) = q * finsetProb μ K`. -/
theorem finsetProb_inter_eq_of_isSelfEvident
    (μ : PMF Ω) {r : Setoid Ω} {K : Finset Ω} (E : Finset Ω) (q : ℝ)
    (hK : IsSelfEvident r K)
    (hq : ∀ ω ∈ K, finsetProb μ (infoCell r ω) ≠ 0 → condInfoProb μ r E ω = q) :
    finsetProb μ (K ∩ E) = q * finsetProb μ K := by
  let cells : Finset (Finset Ω) := K.image (infoCell r)
  have hdisj : (cells : Set (Finset Ω)).PairwiseDisjoint id :=
    image_infoCell_pairwiseDisjoint r K
  have hdisjInter : (cells : Set (Finset Ω)).PairwiseDisjoint (fun C ↦ C ∩ E) :=
    fun C₁ h₁ C₂ h₂ hne ↦ (hdisj h₁ h₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hKsum : finsetProb μ K = ∑ C ∈ cells, finsetProb μ C := by
    conv_lhs => rw [← image_infoCell_biUnion_eq hK]
    exact finsetProb_biUnion μ hdisj
  have hKEsum : finsetProb μ (K ∩ E) = ∑ C ∈ cells, finsetProb μ (C ∩ E) := by
    conv_lhs => rw [← image_infoCell_biUnion_inter_eq hK E]
    exact finsetProb_biUnion μ hdisjInter
  have hterm : ∀ C ∈ cells, finsetProb μ (C ∩ E) = q * finsetProb μ C := by
    intro C hC
    rw [Finset.mem_image] at hC
    rcases hC with ⟨ω, hω, rfl⟩
    by_cases hzero : finsetProb μ (infoCell r ω) = 0
    · have hsub : finsetProb μ (infoCell r ω ∩ E) = 0 :=
        finsetProb_eq_zero_of_subset μ Finset.inter_subset_left hzero
      rw [hzero, hsub, mul_zero]
    · have hcond : finsetProb μ (infoCell r ω ∩ E) / finsetProb μ (infoCell r ω) = q :=
        hq ω hω hzero
      exact (div_eq_iff hzero).mp hcond
  rw [hKEsum, hKsum, Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- **Aumann's Agreement Theorem** (Aumann 1976): if two agents with information partitions
`r₁` and `r₂` share a common prior `μ`, if `K` is a common-knowledge event of positive
probability (`0 < finsetProb μ K`), and if on `K` the agents' posterior probabilities for an
event `E` (whenever defined on positive-probability cells) are constantly `q₁` and `q₂`, then
`q₁ = q₂`. Two Bayesian agents with a common prior cannot agree to disagree. -/
theorem aumann_agreement
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} {K : Finset Ω} (E : Finset Ω) {q₁ q₂ : ℝ}
    (hCK : IsCommonKnowledgeEvent r₁ r₂ K)
    (hK : 0 < finsetProb μ K)
    (hq₁ : ∀ ω ∈ K, finsetProb μ (infoCell r₁ ω) ≠ 0 → condInfoProb μ r₁ E ω = q₁)
    (hq₂ : ∀ ω ∈ K, finsetProb μ (infoCell r₂ ω) ≠ 0 → condInfoProb μ r₂ E ω = q₂) :
    q₁ = q₂ := by
  have h1 : finsetProb μ (K ∩ E) = q₁ * finsetProb μ K :=
    finsetProb_inter_eq_of_isSelfEvident μ E q₁ hCK.1 hq₁
  have h2 : finsetProb μ (K ∩ E) = q₂ * finsetProb μ K :=
    finsetProb_inter_eq_of_isSelfEvident μ E q₂ hCK.2 hq₂
  exact mul_right_cancel₀ (ne_of_gt hK) (h1.symm.trans h2)

/-- Agents with identical information partitions agree at every state. -/
theorem aumann_agreement_of_same_partition
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} (E : Finset Ω) (hr : r₁ = r₂) (ω : Ω) :
    condInfoProb μ r₁ E ω = condInfoProb μ r₂ E ω := by
  subst hr
  rfl

/-- Agents whose information cells coincide at a state `ω₀` assign the same conditional
probability to every event `E` at `ω₀`. -/
theorem aumann_agreement_of_common_cell
    (μ : PMF Ω) {r₁ r₂ : Setoid Ω} (E : Finset Ω) {ω₀ : Ω}
    (hcell : infoCell r₁ ω₀ = infoCell r₂ ω₀) :
    condInfoProb μ r₁ E ω₀ = condInfoProb μ r₂ E ω₀ := by
  simp only [condInfoProb_def, hcell]

/-- Under the indiscrete partition `⊤` (complete ignorance), the conditional probability at every
state reduces to the unconditional prior probability `finsetProb μ E`. -/
@[simp]
theorem condInfoProb_top (μ : PMF Ω) (E : Finset Ω) (ω : Ω) :
    condInfoProb μ (⊤ : Setoid Ω) E ω = finsetProb μ E := by
  simp [condInfoProb_def]

/-- **Sharpness counterexample without common knowledge**: on a three-state uniform probability
space `Fin 3`, if agent 1 observes the partition `{{0, 1}, {2}}` and agent 2 observes
`{{0}, {1, 2}}`, then at state `0` agent 1 assigns posterior `1 / 2` to `E = {0}` while
agent 2 assigns posterior `1`, so disagreement (`1 / 2 ≠ 1`) occurs when the posteriors are
not common knowledge. -/
theorem exists_counterexample_without_common_knowledge :
    ∃ (μ : PMF (Fin 3)) (r₁ r₂ : Setoid (Fin 3)) (E : Finset (Fin 3)) (ω₀ : Fin 3),
      condInfoProb μ r₁ E ω₀ = 1 / 2 ∧
      condInfoProb μ r₂ E ω₀ = 1 ∧
      condInfoProb μ r₁ E ω₀ ≠ condInfoProb μ r₂ E ω₀ := by
  have hsum3 : ∑ _ : Fin 3, (3 : ℝ≥0∞)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  let μ : PMF (Fin 3) := PMF.ofFintype (fun _ : Fin 3 ↦ (3 : ℝ≥0∞)⁻¹) hsum3
  let r₁ : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 2))
  let r₂ : Setoid (Fin 3) := Setoid.ker (fun i : Fin 3 ↦ decide (i = 0))
  have hμ : ∀ i : Fin 3, (μ i).toReal = 1 / 3 := by
    intro i
    simp [μ, PMF.ofFintype_apply]
  have hc₁ : condInfoProb μ r₁ {0} 0 = 1 / 2 := by
    have hcell₁ : infoCell r₁ 0 = ({0, 1} : Finset (Fin 3)) := by
      ext x
      fin_cases x <;> simp [r₁, Setoid.ker, Function.onFun]
    have hinter₁ : infoCell r₁ 0 ∩ ({0} : Finset (Fin 3)) = {0} := by
      rw [hcell₁]
      ext x
      fin_cases x <;> simp
    have hp₁ : finsetProb μ (infoCell r₁ 0) = 2 / 3 := by
      rw [hcell₁, finsetProb_def, Finset.sum_pair (by decide), hμ 0, hμ 1]
      ring
    have hpE₁ : finsetProb μ (infoCell r₁ 0 ∩ {0}) = 1 / 3 := by
      rw [hinter₁, finsetProb_singleton, hμ 0]
    rw [condInfoProb_def, hpE₁, hp₁]
    norm_num
  have hc₂ : condInfoProb μ r₂ {0} 0 = 1 := by
    have hcell₂ : infoCell r₂ 0 = ({0} : Finset (Fin 3)) := by
      ext x
      fin_cases x <;> simp [r₂, Setoid.ker, Function.onFun]
    have hinter₂ : infoCell r₂ 0 ∩ ({0} : Finset (Fin 3)) = {0} := by
      rw [hcell₂]
      simp
    have hp₂ : finsetProb μ (infoCell r₂ 0) = 1 / 3 := by
      rw [hcell₂, finsetProb_singleton, hμ 0]
    have hpE₂ : finsetProb μ (infoCell r₂ 0 ∩ {0}) = 1 / 3 := by
      rw [hinter₂, finsetProb_singleton, hμ 0]
    rw [condInfoProb_def, hpE₂, hp₂]
    norm_num
  refine ⟨μ, r₁, r₂, {0}, 0, hc₁, hc₂, ?_⟩
  rw [hc₁, hc₂]
  norm_num

end Agreement

end ProbabilityTheory
