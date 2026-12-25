module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Usman Anwar, Tim Bakker, Dana Kianfar,
   Cristina Pinneri, Christos Louizos, "Analyzing and Improving Chain-of-Thought Monitorability
   Through Information Theory", arXiv:2602.18297 (v2), https://arxiv.org/abs/2602.18297v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2602_18297.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Papers.arxiv_2602_18297.GapBounds
import PaperLib.Compat.KernelPMF
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Approximate CoT Monitors, Misspecification Bounds, and Action-vs-CoT Gaps

Formalizes Section 2.3 and Appendices H–I of `arXiv:2602.18297v2` (see
`TwoChannelActivation.lean` for the two-channel extension):
- `prop:accuracy-01`: `abs_accuracy_sub_approx_le`, `abs_accuracy_sub_approx_le_ennreal`.
- `prop:misspecification-error`:
  `misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal`,
  `misspecError_le_infoGap_add_elicitationError`.
- `cor:policy-as-monitor`: `infoGapENNReal_self`, `infoGap_self`,
  `misspecErrorENNReal_policy_as_monitor_le`, `misspecError_policy_as_monitor_le`.
- `prop:bayes-gap-cot-and-action-monitor` (Prop I.4, `appendix.tex:2026–2043`):
  `bayesOptimalOutputAccuracy_eq`, `bayesGap_action_cot_nonneg`,
  `bayesGap_action_cot_le_sqrt_two_cmi`, `cmi_label_output_given_prompt_cot_le_min`.
- Marginal misspecification (Prop I.5, `appendix.tex:2150–2234`): `monitorCMI`, `deltaInfo`,
  `promptMisspecErrorENNReal_le_misspecErrorENNReal`, `deltaInfo_eq_sub_klDiv`,
  `deltaInfo_nonneg`.

## Formalization notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2602_18297

section ErrorDefinitions

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Extended-nonnegative misspecification error $\epsilon_{\mathrm{spec}}(q, v) =
\mathbb{E}_{\pi(X, Z)}[\mathrm{KL}(m_g^\pi(\cdot \mid X, Z) \Vert m_v^q(\cdot \mid X, Z))]$. -/
def misspecErrorENNReal [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ≥0∞ :=
  ∑ x : 𝒳, ∑ z : 𝒵, π.xzPMF (x, z) *
    klDiv (bayesOptimalCoTMonitor π g z x).toMeasure (approxCoTMonitor q v z x).toMeasure

/-- Formula unfolding `misspecErrorENNReal`. -/
theorem misspecErrorENNReal_def [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : misspecErrorENNReal π g q v = ∑ x : 𝒳, ∑ z : 𝒵, π.xzPMF (x, z) *
      klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
        (approxCoTMonitor q v z x).toMeasure := by rfl

/-- Real-valued misspecification error $\epsilon_{\mathrm{spec}}(q, v)$. -/
def misspecError [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal *
    (klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
      (approxCoTMonitor q v z x).toMeasure).toReal

/-- Formula unfolding `misspecError`. -/
theorem misspecError_def [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : misspecError π g q v = ∑ x : 𝒳, ∑ z : 𝒵,
      (π.xzPMF (x, z)).toReal * (klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
        (approxCoTMonitor q v z x).toMeasure).toReal := by rfl

/-- Extended-nonnegative information gap
$\mathbb{E}_{\pi(X, Z)}[\mathrm{KL}(\pi(\cdot \mid X, Z) \Vert q(\cdot \mid X, Z))]$. -/
def infoGapENNReal [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (q : 𝒳 → 𝒵 → PMF 𝒪) : ℝ≥0∞ :=
  ∑ x : 𝒳, ∑ z : 𝒵, π.xzPMF (x, z) * klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure

/-- Formula unfolding `infoGapENNReal`. -/
theorem infoGapENNReal_def [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (q : 𝒳 → 𝒵 → PMF 𝒪) : infoGapENNReal π q =
      ∑ x : 𝒳, ∑ z : 𝒵, π.xzPMF (x, z) *
        klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure := by rfl

/-- Real-valued information gap
$\mathbb{E}_{\pi(X, Z)}[\mathrm{KL}(\pi(\cdot \mid X, Z) \Vert q(\cdot \mid X, Z))]$. -/
def infoGap [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (q : 𝒳 → 𝒵 → PMF 𝒪) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵,
    (π.xzPMF (x, z)).toReal * (klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure).toReal

/-- Formula unfolding `infoGap`. -/
theorem infoGap_def [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (q : 𝒳 → 𝒵 → PMF 𝒪) : infoGap π q = ∑ x : 𝒳, ∑ z : 𝒵,
      (π.xzPMF (x, z)).toReal *
        (klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure).toReal := by rfl

/-- Extended-nonnegative elicitation error
$\mathbb{E}_{\pi(X, Z, O)}[\mathrm{KL}(g(\cdot \mid X, O) \Vert v(\cdot \mid X, O))]$. -/
def elicitationErrorENNReal [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ≥0∞ :=
  ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, π.xzoPMF (x, z, o) * klDiv (g o x).toMeasure (v o x).toMeasure

/-- Formula unfolding `elicitationErrorENNReal`. -/
theorem elicitationErrorENNReal_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴) : elicitationErrorENNReal π g v =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
        π.xzoPMF (x, z, o) * klDiv (g o x).toMeasure (v o x).toMeasure := by rfl

/-- Real-valued elicitation error
$\mathbb{E}_{\pi(X, Z, O)}[\mathrm{KL}(g(\cdot \mid X, O) \Vert v(\cdot \mid X, O))]$. -/
def elicitationError [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
    (π.xzoPMF (x, z, o)).toReal * (klDiv (g o x).toMeasure (v o x).toMeasure).toReal

/-- Formula unfolding `elicitationError`. -/
theorem elicitationError_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴) : elicitationError π g v =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
        (π.xzoPMF (x, z, o)).toReal * (klDiv (g o x).toMeasure (v o x).toMeasure).toReal := by rfl

/-- Extended-nonnegative prompt-level misspecification error
$\mathbb{E}_{\pi(X)}[\mathrm{KL}(m_g^\pi(\cdot \mid X) \Vert m_v^q(\cdot \mid X))]$. -/
def promptMisspecErrorENNReal [Fintype 𝒳] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ≥0∞ :=
  ∑ x : 𝒳, π.promptDist x * klDiv (bayesOptimalPromptMonitor π g x).toMeasure
    (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure

/-- Formula unfolding `promptMisspecErrorENNReal`. -/
theorem promptMisspecErrorENNReal_def [Fintype 𝒳] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : promptMisspecErrorENNReal π g q v = ∑ x : 𝒳, π.promptDist x *
      klDiv (bayesOptimalPromptMonitor π g x).toMeasure
        (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure := by rfl

/-- Real-valued prompt-level misspecification error
$\mathbb{E}_{\pi(X)}[\mathrm{KL}(m_g^\pi(\cdot \mid X) \Vert m_v^q(\cdot \mid X))]$. -/
def promptMisspecError [Fintype 𝒳] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, (π.promptDist x).toReal * (klDiv (bayesOptimalPromptMonitor π g x).toMeasure
    (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure).toReal

/-- Formula unfolding `promptMisspecError`. -/
theorem promptMisspecError_def [Fintype 𝒳] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : promptMisspecError π g q v = ∑ x : 𝒳, (π.promptDist x).toReal *
      (klDiv (bayesOptimalPromptMonitor π g x).toMeasure
        (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure).toReal := by rfl

private lemma toReal_sum_mul_of_ne_top {ι : Type*} [Fintype ι] (w f : ι → ℝ≥0∞)
    (hw : ∀ i, w i ≠ ∞) (hf : ∀ i, w i ≠ 0 → f i ≠ ∞) : (∑ i : ι, w i * f i) ≠ ∞ ∧
      (∑ i : ι, w i * f i).toReal = ∑ i : ι, (w i).toReal * (f i).toReal := by
  have ht : ∀ i, w i * f i ≠ ∞ ∧ (w i * f i).toReal = (w i).toReal * (f i).toReal := fun i ↦
    if h : w i = 0 then by simp [h] else ⟨ENNReal.mul_ne_top (hw i) (hf i h), ENNReal.toReal_mul⟩
  refine ⟨(ENNReal.sum_lt_top.2 fun i _ ↦ (ht i).1.lt_top).ne, ?_⟩
  rw [ENNReal.toReal_sum fun i _ ↦ (ht i).1]
  exact Finset.sum_congr rfl fun i _ ↦ (ht i).2

private lemma klDiv_cot_ne_top_of_misspec_ne_top [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (htop : misspecErrorENNReal π g q v ≠ ∞)
    (x : 𝒳) (z : 𝒵) (hxz : π.xzPMF (x, z) ≠ 0) :
    klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
      (approxCoTMonitor q v z x).toMeasure ≠ ∞ := by
  rw [misspecErrorENNReal_def] at htop
  have hx := ENNReal.sum_lt_top.1 htop.lt_top x (Finset.mem_univ x)
  have hz := ENNReal.sum_lt_top.1 hx z (Finset.mem_univ z)
  rcases ENNReal.mul_lt_top_iff.1 hz with ⟨_, hb⟩ | h0 | h0
  exacts [hb.ne, (hxz h0).elim, by simp [h0]]

/-- `misspecErrorENNReal` is finite and coerces to `misspecError` when supported KL terms are
finite. -/
theorem toReal_misspecErrorENNReal_eq [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (hfin : ∀ x z, π.xzPMF (x, z) ≠ 0 →
      klDiv (bayesOptimalCoTMonitor π g z x).toMeasure (approxCoTMonitor q v z x).toMeasure ≠ ∞) :
    misspecErrorENNReal π g q v ≠ ∞ ∧
      (misspecErrorENNReal π g q v).toReal = misspecError π g q v := by
  simpa only [misspecErrorENNReal_def, misspecError_def, Fintype.sum_prod_type] using
    toReal_sum_mul_of_ne_top (fun p : 𝒳 × 𝒵 ↦ π.xzPMF p) (fun p : 𝒳 × 𝒵 ↦
      klDiv (bayesOptimalCoTMonitor π g p.2 p.1).toMeasure
        (approxCoTMonitor q v p.2 p.1).toMeasure)
      (fun p ↦ PMF.apply_ne_top _ p) (fun p hp ↦ hfin p.1 p.2 hp)

/-- `infoGapENNReal` is finite and coerces to `infoGap` when supported KL terms are finite. -/
theorem toReal_infoGapENNReal_eq [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (q : 𝒳 → 𝒵 → PMF 𝒪) (hfin : ∀ x z,
      π.xzPMF (x, z) ≠ 0 → klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure ≠ ∞) :
    infoGapENNReal π q ≠ ∞ ∧ (infoGapENNReal π q).toReal = infoGap π q := by
  simpa only [infoGapENNReal_def, infoGap_def, Fintype.sum_prod_type] using
    toReal_sum_mul_of_ne_top (fun p : 𝒳 × 𝒵 ↦ π.xzPMF p)
      (fun p : 𝒳 × 𝒵 ↦ klDiv (π.outputKernel p.1 p.2).toMeasure (q p.1 p.2).toMeasure)
      (fun p ↦ PMF.apply_ne_top _ p) (fun p hp ↦ hfin p.1 p.2 hp)

/-- `elicitationErrorENNReal` is finite and coerces to `elicitationError` when supported KL terms
are finite. -/
theorem toReal_elicitationErrorENNReal_eq [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴)
    (hfin : ∀ x z o, π.xzoPMF (x, z, o) ≠ 0 → klDiv (g o x).toMeasure (v o x).toMeasure ≠ ∞) :
    elicitationErrorENNReal π g v ≠ ∞ ∧
      (elicitationErrorENNReal π g v).toReal = elicitationError π g v := by
  simpa only [elicitationErrorENNReal_def, elicitationError_def, Fintype.sum_prod_type] using
    toReal_sum_mul_of_ne_top (fun p : 𝒳 × 𝒵 × 𝒪 ↦ π.xzoPMF p)
      (fun p : 𝒳 × 𝒵 × 𝒪 ↦ klDiv (g p.2.2 p.1).toMeasure (v p.2.2 p.1).toMeasure)
      (fun p ↦ PMF.apply_ne_top _ p) (fun p hp ↦ hfin p.1 p.2.1 p.2.2 hp)

/-- `promptMisspecErrorENNReal` is finite and coerces to `promptMisspecError` when supported KL
terms are finite. -/
theorem toReal_promptMisspecErrorENNReal_eq [Fintype 𝒳] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (hfin : ∀ x, π.promptDist x ≠ 0 → klDiv
      (bayesOptimalPromptMonitor π g x).toMeasure
      (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure ≠ ∞) :
    promptMisspecErrorENNReal π g q v ≠ ∞ ∧
      (promptMisspecErrorENNReal π g q v).toReal = promptMisspecError π g q v :=
  toReal_sum_mul_of_ne_top (fun x ↦ π.promptDist x) (fun x ↦
    klDiv (bayesOptimalPromptMonitor π g x).toMeasure
      (marginalCoTMonitor π (approxCoTMonitor q v) x).toMeasure)
    (fun x ↦ PMF.apply_ne_top _ x) hfin

/-- On a finite space with measurable singletons, pointwise support inclusion implies finite
Kullback–Leibler divergence between probability mass functions. -/
theorem klDiv_pmf_ne_top_of_support {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {p q : PMF γ} (hsupp : ∀ c : γ, p c ≠ 0 → q c ≠ 0) :
    klDiv p.toMeasure q.toMeasure ≠ ∞ := by
  refine klDiv_ne_top_iff.2 ⟨Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_, .of_finite⟩
  rw [PMF.toMeasure_apply_eq_zero_iff _ hs, Set.disjoint_left] at h0 ⊢
  intro c hc hcs; apply h0 _ hcs; rw [PMF.mem_support_iff] at hc ⊢; exact hsupp c hc

/-- If `q` dominates `π.outputKernel` and `v` dominates `g` on the support of `π`, then
`approxCoTMonitor q v` dominates `bayesOptimalCoTMonitor π g` on the support of `π.xzPMF`. -/
theorem approxCoTMonitor_support_of_component_support (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴)
    (hq : ∀ x z o, π.xzPMF (x, z) ≠ 0 → π.outputKernel x z o ≠ 0 → q x z o ≠ 0)
    (hv : ∀ x z o y, π.xzoPMF (x, z, o) ≠ 0 → g o x y ≠ 0 → v o x y ≠ 0) :
    ∀ x z y, π.xzPMF (x, z) ≠ 0 →
      bayesOptimalCoTMonitor π g z x y ≠ 0 → approxCoTMonitor q v z x y ≠ 0 := by
  intro x z y hxz hbayes
  rw [bayesOptimalCoTMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall] at hbayes
  obtain ⟨o, ho⟩ := hbayes
  have hpo := (mul_ne_zero_iff.1 ho).1
  have hxzo : π.xzoPMF (x, z, o) ≠ 0 := by
    rw [AutoregressivePolicy.xzoPMF_apply, ← AutoregressivePolicy.xzPMF_apply]
    exact mul_ne_zero hxz hpo
  rw [approxCoTMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨o, mul_ne_zero (hq x z o hxz hpo) (hv x z o y hxzo (mul_ne_zero_iff.1 ho).2)⟩

/-- Support domination of `q` over `π.outputKernel` and `v` over `g` ensures finiteness of all
component and CoT-monitor KL terms on the support of `π`. -/
theorem klDiv_ne_top_of_component_support [Finite 𝒪] [MeasurableSpace 𝒪]
    [MeasurableSingletonClass 𝒪] [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴)
    (hq : ∀ x z o, π.xzPMF (x, z) ≠ 0 → π.outputKernel x z o ≠ 0 → q x z o ≠ 0)
    (hv : ∀ x z o y, π.xzoPMF (x, z, o) ≠ 0 → g o x y ≠ 0 → v o x y ≠ 0) :
    (∀ x z, π.xzPMF (x, z) ≠ 0 → klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure ≠ ∞) ∧
    (∀ x z o, π.xzoPMF (x, z, o) ≠ 0 → klDiv (g o x).toMeasure (v o x).toMeasure ≠ ∞) ∧
    (∀ x z, π.xzPMF (x, z) ≠ 0 →
      klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
        (approxCoTMonitor q v z x).toMeasure ≠ ∞) :=
  ⟨fun x z hxz ↦ klDiv_pmf_ne_top_of_support fun o ho ↦ hq x z o hxz ho,
    fun x z o hxzo ↦ klDiv_pmf_ne_top_of_support fun y hy ↦ hv x z o y hxzo hy,
    fun x z hxz ↦ klDiv_pmf_ne_top_of_support fun y hy ↦
      approxCoTMonitor_support_of_component_support π g q v hq hv x z y hxz hy⟩

end ErrorDefinitions

section AccuracyBound

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

private lemma apply_pmfArgmax_sub_apply_argmax_le_sum_abs [Fintype 𝒴] [Nonempty 𝒴]
    (p r : PMF 𝒴) : (p (pmfArgmax p)).toReal - (p (pmfArgmax r)).toReal ≤
      ∑ y : 𝒴, |(p y).toReal - (r y).toReal| := by
  classical
  by_cases hy : pmfArgmax p = pmfArgmax r
  · rw [hy, sub_self]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  · have hm := le_apply_pmfArgmax r (pmfArgmax p)
    have h1 : (p (pmfArgmax p)).toReal - (p (pmfArgmax r)).toReal ≤
        |(p (pmfArgmax p)).toReal - (r (pmfArgmax p)).toReal| +
          |(p (pmfArgmax r)).toReal - (r (pmfArgmax r)).toReal| := by
      rw [abs_sub_comm (p (pmfArgmax r)).toReal]
      linarith [le_abs_self ((p (pmfArgmax p)).toReal - (r (pmfArgmax p)).toReal),
        le_abs_self ((r (pmfArgmax r)).toReal - (p (pmfArgmax r)).toReal)]
    exact h1.trans ((Finset.sum_pair (f := fun y ↦ |(p y).toReal - (r y).toReal|) hy) ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ abs_nonneg _)

private lemma sum_mul_sqrt_sq_le_sum_mul {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hf : ∀ i, 0 ≤ f i) (h1 : ∑ i, w i = 1) :
    (∑ i, w i * Real.sqrt (f i)) ^ 2 ≤ ∑ i, w i * f i := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * Real.sqrt (f i))
  simp_rw [← mul_assoc, Real.mul_self_sqrt (hw _), mul_pow, Real.sq_sqrt (hw _),
    Real.sq_sqrt (hf _), h1, one_mul] at hcs
  exact hcs

/-- **Accuracy bound for approximate monitor** (real-valued form): when all
supported KL terms in `misspecError` are finite,
$|\mathrm{Acc}(m_g^\pi) - \mathrm{Acc}(m_v^q)| \le \sqrt{2\,\epsilon_{\mathrm{spec}}(q, v)}$. -/
theorem abs_accuracy_sub_approx_le [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (hfin : ∀ x z, π.xzPMF (x, z) ≠ 0 →
      klDiv (bayesOptimalCoTMonitor π g z x).toMeasure (approxCoTMonitor q v z x).toMeasure ≠ ∞) :
    |cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) -
        cotMonitorAccuracy π g (approxCoTMonitor q v)| ≤
      Real.sqrt (2 * misspecError π g q v) := by
  rw [abs_of_nonneg (sub_nonneg.2 (cotMonitorAccuracy_le_bayesOptimal π g _))]
  have hstep1 : cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) -
        cotMonitorAccuracy π g (approxCoTMonitor q v) ≤ ∑ p : 𝒳 × 𝒵, (π.xzPMF p).toReal *
      Real.sqrt (2 * (klDiv (bayesOptimalCoTMonitor π g p.2 p.1).toMeasure
        (approxCoTMonitor q v p.2 p.1).toMeasure).toReal) := by
    rw [cotMonitorAccuracy_def, cotMonitorAccuracy_def, Fintype.sum_prod_type]
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hxz : π.xzPMF (x, z) = 0; · simp [hxz]
    · exact mul_le_mul_of_nonneg_left ((apply_pmfArgmax_sub_apply_argmax_le_sum_abs _ _).trans
        (sum_abs_sub_le_sqrt_two_klDiv _ _ (hfin x z hxz))) ENNReal.toReal_nonneg
  have hstep2 := sum_mul_sqrt_sq_le_sum_mul (fun p : 𝒳 × 𝒵 ↦ (π.xzPMF p).toReal)
    (fun p : 𝒳 × 𝒵 ↦ 2 * (klDiv (bayesOptimalCoTMonitor π g p.2 p.1).toMeasure
      (approxCoTMonitor q v p.2 p.1).toMeasure).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ mul_nonneg zero_le_two ENNReal.toReal_nonneg) π.xzPMF.sum_toReal_eq_one
  have hmiss : (∑ p : 𝒳 × 𝒵, (π.xzPMF p).toReal * (2 * (klDiv
      (bayesOptimalCoTMonitor π g p.2 p.1).toMeasure
      (approxCoTMonitor q v p.2 p.1).toMeasure).toReal)) = 2 * misspecError π g q v := by
    rw [misspecError_def, Finset.mul_sum, Fintype.sum_prod_type]
    simp only [Finset.mul_sum, mul_left_comm]
  exact hstep1.trans (Real.le_sqrt_of_sq_le (hmiss ▸ hstep2))

/-- **Accuracy bound for approximate monitor** (unconditional `ℝ≥0∞` form):
guarded against infinite KL terms without requiring support inclusion. -/
theorem abs_accuracy_sub_approx_le_ennreal [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) :
    ENNReal.ofReal ((cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) -
        cotMonitorAccuracy π g (approxCoTMonitor q v)) ^ 2) ≤
      2 * misspecErrorENNReal π g q v := by
  by_cases htop : misspecErrorENNReal π g q v = ∞
  · rw [htop, ENNReal.mul_top (by norm_num)]; exact le_top
  · have hfin := klDiv_cot_ne_top_of_misspec_ne_top π g q v htop
    have hmiss_nn : 0 ≤ 2 * misspecError π g q v := mul_nonneg zero_le_two <| by
      rw [misspecError_def]; exact Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) htop),
      ENNReal.toReal_mul, (toReal_misspecErrorENNReal_eq π g q v hfin).2]
    simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _)
      (abs_accuracy_sub_approx_le π g q v hfin) 2).trans_eq (Real.sq_sqrt hmiss_nn)

end AccuracyBound

section MisspecificationDecomposition

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

private lemma klDiv_pmf_bind_le {α β : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (p q : PMF α) (κ η : α → PMF β) :
    klDiv (p.bind κ).toMeasure (q.bind η).toMeasure ≤
      klDiv p.toMeasure q.toMeasure + ∑ a : α, p a * klDiv (κ a).toMeasure (η a).toMeasure := by
  rw [PMF.toMeasure_bind, PMF.toMeasure_bind]
  refine klDiv_comp_le_klDiv_add_lintegral.trans_eq ?_
  rw [lintegral_fintype]; refine congrArg (klDiv _ _ + ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), mul_comm]

/-- Pointwise data-processing and chain-rule inequality for `bayesOptimalCoTMonitor` against
`approxCoTMonitor`. -/
theorem klDiv_bayesOptimalCoTMonitor_le [Fintype 𝒪] [MeasurableSpace 𝒪]
    [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (z : 𝒵) :
    klDiv (bayesOptimalCoTMonitor π g z x).toMeasure (approxCoTMonitor q v z x).toMeasure ≤
      klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure +
        ∑ o : 𝒪, π.outputKernel x z o * klDiv (g o x).toMeasure (v o x).toMeasure := by
  rw [bayesOptimalCoTMonitor_def, approxCoTMonitor_def]
  exact klDiv_pmf_bind_le (π.outputKernel x z) (q x z) (fun o ↦ g o x) (fun o ↦ v o x)

/-- **Decomposition of misspecification error** (unconditional `ℝ≥0∞` form):
$\epsilon_{\mathrm{spec}}(q, v) \le \text{InfoGap} + \text{ElicitationError}$. -/
theorem misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) :
    misspecErrorENNReal π g q v ≤ infoGapENNReal π q + elicitationErrorENNReal π g v := by
  rw [misspecErrorENNReal_def, infoGapENNReal_def, elicitationErrorENNReal_def]
  refine (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
    mul_le_mul_right (klDiv_bayesOptimalCoTMonitor_le π g q v x z) _).trans_eq ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, AutoregressivePolicy.xzPMF_apply,
    AutoregressivePolicy.xzoPMF_apply, mul_assoc]

/-- **Decomposition of misspecification error** (real-valued form):
under finiteness of the component KL terms on the support of `π`,
$\epsilon_{\mathrm{spec}}(q, v) \le \text{InfoGap} + \text{ElicitationError}$. -/
theorem misspecError_le_infoGap_add_elicitationError
    [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) (hinfo : ∀ x z, π.xzPMF (x, z) ≠ 0 →
      klDiv (π.outputKernel x z).toMeasure (q x z).toMeasure ≠ ∞)
    (helic : ∀ x z o, π.xzoPMF (x, z, o) ≠ 0 → klDiv (g o x).toMeasure (v o x).toMeasure ≠ ∞) :
    misspecError π g q v ≤ infoGap π q + elicitationError π g v := by
  have h1 := toReal_infoGapENNReal_eq π q hinfo
  have h2 := toReal_elicitationErrorENNReal_eq π g v helic
  have hsum_ne := ENNReal.add_ne_top.2 ⟨h1.1, h2.1⟩
  have hle := misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal π g q v
  have hfin := klDiv_cot_ne_top_of_misspec_ne_top π g q v (ne_top_of_le_ne_top hsum_ne hle)
  rw [← (toReal_misspecErrorENNReal_eq π g q v hfin).2, ← h1.2, ← h2.2,
    ← ENNReal.toReal_add h1.1 h2.1]
  exact ENNReal.toReal_mono hsum_ne hle

/-- Using the policy itself as the output predictor nullifies the `ℝ≥0∞` information gap. -/
@[simp] theorem infoGapENNReal_self [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) : infoGapENNReal π π.outputKernel = 0 := by
  simp [infoGapENNReal_def]

/-- Using the policy itself as the output predictor nullifies the real-valued information gap. -/
@[simp] theorem infoGap_self [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) : infoGap π π.outputKernel = 0 := by simp [infoGap_def]

/-- **Policy-as-monitor** (`ℝ≥0∞` form):
$\epsilon_{\mathrm{spec}}(\pi, v) \le \text{ElicitationError}(\pi, g, v)$. -/
theorem misspecErrorENNReal_policy_as_monitor_le [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴) :
    misspecErrorENNReal π g π.outputKernel v ≤ elicitationErrorENNReal π g v := by
  simpa using misspecErrorENNReal_le_infoGapENNReal_add_elicitationErrorENNReal π g
    π.outputKernel v

/-- **Policy-as-monitor** (real-valued form): under elicitation
finiteness on the support of `π`,
$\epsilon_{\mathrm{spec}}(\pi, v) \le \text{ElicitationError}(\pi, g, v)$. -/
theorem misspecError_policy_as_monitor_le [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g v : OutputMonitor 𝒪 𝒳 𝒴)
    (helic : ∀ x z o, π.xzoPMF (x, z, o) ≠ 0 → klDiv (g o x).toMeasure (v o x).toMeasure ≠ ∞) :
    misspecError π g π.outputKernel v ≤ elicitationError π g v := by
  simpa only [infoGap_self, zero_add] using
    misspecError_le_infoGap_add_elicitationError π g π.outputKernel v
      (fun _ _ _ ↦ by simp [klDiv_self]) helic

end MisspecificationDecomposition

section ActionVsCoTGap

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

private lemma condMutualInfoRVReal_comp_eq_map {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {f : Ω → Ω'} (hf : Measurable f) {U : Ω' → α} (hU : Measurable U)
    {V : Ω' → β} (hV : Measurable V) {W : Ω' → γ} (hW : Measurable W) :
    condMutualInfoRVReal (fun ω ↦ U (f ω)) (fun ω ↦ V (f ω)) (fun ω ↦ W (f ω)) P =
      condMutualInfoRVReal U V W (P.map f) := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
  simp_rw [condEntropyRVReal_def, Measure.map_map (hU.prodMk hW) hf,
    Measure.map_map (hV.prodMk hW) hf, Measure.map_map ((hU.prodMk hV).prodMk hW) hf]
  rfl

/-- Characterization of Bayes-optimal output monitor accuracy as
$\mathbb{E}_{\pi(X, Z, O)}[\sup_{y \in \mathcal{Y}} g(y \mid X, O)]$. -/
theorem bayesOptimalOutputAccuracy_eq [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [Nonempty 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    outputMonitorAccuracy π g g =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪, (π.xzoPMF (x, z, o)).toReal * ⨆ y : 𝒴, (g o x y).toReal := by
  rw [outputMonitorAccuracy_def]; simp only [apply_pmfArgmax_eq_ciSup]

private lemma action_sum_eq_outputAccuracy [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [Nonempty 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (∑ xz : 𝒳 × 𝒵, ∑ o : 𝒪, (π.xzPMF xz).toReal * (π.outputKernel xz.1 xz.2 o).toReal *
        ⨆ y : 𝒴, (g o xz.1 y).toReal) = outputMonitorAccuracy π g g := by
  rw [bayesOptimalOutputAccuracy_eq, Fintype.sum_prod_type]
  simp [AutoregressivePolicy.xzoPMF_apply]

private lemma cot_bind_sum_eq_cotAccuracy [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (∑ xz : 𝒳 × 𝒵, (π.xzPMF xz).toReal *
        ⨆ y : 𝒴, ((π.outputKernel xz.1 xz.2).bind (fun o ↦ g o xz.1) y).toReal) =
      cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) := by
  rw [cotMonitorAccuracy_def, Fintype.sum_prod_type]
  simp only [apply_pmfArgmax_eq_ciSup, bayesOptimalCoTMonitor_def]

/-- **Lower bound for Bayes-optimal action vs. CoT monitor**:
$0 \le \mathrm{Acc}^\star_{\mathrm{Act}} - \mathrm{Acc}^\star_{\mathrm{CoT}}$. -/
theorem bayesGap_action_cot_nonneg [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [Nonempty 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    0 ≤ outputMonitorAccuracy π g g - cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) := by
  simpa only [action_sum_eq_outputAccuracy, cot_bind_sum_eq_cotAccuracy] using
    bayesAccuracyGap_nonneg π.xzPMF (fun xz ↦ π.outputKernel xz.1 xz.2) (fun xz o ↦ g o xz.1)

private lemma map_jointPMF_triple_xzo_y (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : (π.jointPMF g).map (fun ω ↦ ((rvX ω, rvZ ω), rvO ω, rvY ω)) =
      tripleJointPMF π.xzPMF (fun xz ↦ π.outputKernel xz.1 xz.2) (fun xz o ↦ g o xz.1) := by
  classical
  ext ⟨⟨x, z⟩, o, y⟩
  rw [PMF.map_apply, tripleJointPMF_apply, AutoregressivePolicy.xzPMF_apply,
    tsum_eq_single (x, z, o, y)]
  · simp [rvX_def, rvZ_def, rvO_def, rvY_def, AutoregressivePolicy.jointPMF_apply]
  · intro ⟨x', z', o', y'⟩ hω
    simp only [ite_eq_right_iff, Prod.mk.injEq, rvX_def, rvZ_def, rvO_def, rvY_def]
    rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact (hω rfl).elim

/-- **Upper bound for Bayes-optimal action vs. CoT monitor**:
$\mathrm{Acc}^\star_{\mathrm{Act}} -
\mathrm{Acc}^\star_{\mathrm{CoT}} \le \sqrt{2\,I(Y; O \mid X, Z)}$. -/
theorem bayesGap_action_cot_le_sqrt_two_cmi [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [Nonempty 𝒴] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    outputMonitorAccuracy π g g - cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) ≤
      Real.sqrt (2 * condMutualInfoRVReal rvY rvO (fun ω ↦ (rvX ω, rvZ ω))
        (π.jointPMF g).toMeasure) := by
  have h := bayesAccuracyGap_le_sqrt_two_cmi π.xzPMF (fun xz ↦ π.outputKernel xz.1 xz.2)
    (fun xz o ↦ g o xz.1)
  have hcmi : condMutualInfoRVReal (fun ω : (𝒳 × 𝒵) × 𝒪 × 𝒴 ↦ ω.2.2) (fun ω ↦ ω.2.1)
      (fun ω ↦ ω.1) (tripleJointPMF π.xzPMF (fun xz ↦ π.outputKernel xz.1 xz.2)
        (fun xz o ↦ g o xz.1)).toMeasure =
      condMutualInfoRVReal rvY rvO (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure := by
    let f : 𝒳 × 𝒵 × 𝒪 × 𝒴 → (𝒳 × 𝒵) × 𝒪 × 𝒴 := fun ω ↦ ((rvX ω, rvZ ω), rvO ω, rvY ω)
    rw [← map_jointPMF_triple_xzo_y π g, ← PMF.toMeasure_map _ _ (measurable_of_countable f),
      ← condMutualInfoRVReal_comp_eq_map (measurable_of_countable f) (measurable_of_countable _)
        (measurable_of_countable _) (measurable_of_countable _)]
  simpa only [action_sum_eq_outputAccuracy, cot_bind_sum_eq_cotAccuracy, hcmi] using h

/-- Nonnegativity and conditional-entropy upper bound on $I(Y; O \mid X, Z)$:
$0 \le I(Y; O \mid X, Z) \le \min\{H(Y \mid X, Z),\, H(O \mid X, Z)\}$. -/
theorem cmi_label_output_given_prompt_cot_le_min [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    0 ≤ condMutualInfoRVReal rvY rvO (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure ∧
      condMutualInfoRVReal rvY rvO (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure ≤
        min (condEntropyRVReal rvY (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure)
          (condEntropyRVReal rvO (fun ω ↦ (rvX ω, rvZ ω)) (π.jointPMF g).toMeasure) := by
  let P := (π.jointPMF g).toMeasure
  have hY : AEMeasurable rvY P := (measurable_of_countable _).aemeasurable
  have hO : AEMeasurable rvO P := (measurable_of_countable _).aemeasurable
  have hXZ : AEMeasurable (fun ω ↦ (rvX ω, rvZ ω)) P := (measurable_of_countable _).aemeasurable
  refine ⟨condMutualInfoRVReal_nonneg hY hO hXZ, le_min ?_ ?_⟩
  · rw [condMutualInfoRVReal_eq_cond_sub hY hO hXZ]
    linarith [condEntropyRVReal_nonneg rvY (fun ω ↦ (rvO ω, (rvX ω, rvZ ω))) P]
  · rw [condMutualInfoRVReal_comm hY hO hXZ, condMutualInfoRVReal_eq_cond_sub hO hY hXZ]
    linarith [condEntropyRVReal_nonneg rvO (fun ω ↦ (rvY ω, (rvX ω, rvZ ω))) P]

end ActionVsCoTGap

section MarginalMisspecification

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Cross-conditional mutual information captured by a CoT monitor `m`:
$I_m(Y; Z \mid X) = \mathbb{E}_{\pi(X, Z) m_g^\pi(Y \mid X, Z)}
\left[\log \frac{m(Y \mid X, Z)}{m(Y \mid X)}\right]$. -/
def monitorCMI [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal *
    Real.log ((m z x y).toReal / (marginalCoTMonitor π m x y).toReal)

/-- Formula unfolding `monitorCMI`. -/
theorem monitorCMI_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    monitorCMI π g m = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴,
      (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal *
        Real.log ((m z x y).toReal / (marginalCoTMonitor π m x y).toReal) := by rfl

/-- Marginal misspecification error specific to the CoT:
$\Delta_{\mathrm{info}}(q, v) := I(Y; Z \mid X) - I_{m_v^q}(Y; Z \mid X)$. -/
def deltaInfo [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure -
    monitorCMI π g (approxCoTMonitor q v)

/-- Formula unfolding `deltaInfo`. -/
theorem deltaInfo_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) : deltaInfo π g q v =
      condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure -
        monitorCMI π g (approxCoTMonitor q v) := by rfl

/-- Unconditional `ℝ≥0∞` data-processing inequality: marginalizing over the CoT reduces
misspecification KL divergence, `promptMisspecErrorENNReal ≤ misspecErrorENNReal`. -/
theorem promptMisspecErrorENNReal_le_misspecErrorENNReal
    [Fintype 𝒳] [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) :
    promptMisspecErrorENNReal π g q v ≤ misspecErrorENNReal π g q v := by
  rw [promptMisspecErrorENNReal_def, misspecErrorENNReal_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [bayesOptimalPromptMonitor_def, marginalCoTMonitor_def, PMF.toMeasure_bind,
    PMF.toMeasure_bind]
  calc π.promptDist x * klDiv (Kernel.ofPMF (fun z ↦ bayesOptimalCoTMonitor π g z x) ∘ₘ
          (π.cotKernel x).toMeasure) (Kernel.ofPMF (fun z ↦ approxCoTMonitor q v z x) ∘ₘ
          (π.cotKernel x).toMeasure)
      ≤ π.promptDist x * ∫⁻ z : 𝒵, klDiv (Kernel.ofPMF (fun z ↦ bayesOptimalCoTMonitor π g z x) z)
          (Kernel.ofPMF (fun z ↦ approxCoTMonitor q v z x) z) ∂(π.cotKernel x).toMeasure :=
        mul_le_mul_right klDiv_comp_same_le_lintegral _
    _ = ∑ z : 𝒵, π.xzPMF (x, z) * klDiv (bayesOptimalCoTMonitor π g z x).toMeasure
          (approxCoTMonitor q v z x).toMeasure := by
        rw [lintegral_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Kernel.ofPMF_apply, Kernel.ofPMF_apply,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
          AutoregressivePolicy.xzPMF_apply]; ac_rfl

private lemma map_jointPMF_triple_xz_y (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : (π.jointPMF g).map (fun ω ↦ (rvX ω, rvZ ω, rvY ω)) =
      tripleJointPMF π.promptDist π.cotKernel (fun x z ↦ bayesOptimalCoTMonitor π g z x) := by
  classical
  ext ⟨x, z, y⟩
  let e : (𝒳 × 𝒵 × 𝒴) × 𝒪 ≃ 𝒳 × 𝒵 × 𝒪 × 𝒴 :=
    ⟨fun ⟨⟨x', z', y'⟩, o⟩ ↦ (x', z', o, y'), fun ⟨x', z', o, y'⟩ ↦ (⟨x', z', y'⟩, o),
     fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _⟩ ↦ rfl⟩
  rw [PMF.map_apply, tripleJointPMF_apply, ← e.tsum_eq, ENNReal.tsum_prod', tsum_eq_single (x, z, y)]
  · simp [e, rvX_def, rvZ_def, rvY_def, AutoregressivePolicy.jointPMF_apply,
      ENNReal.tsum_mul_left, bayesOptimalCoTMonitor_def, PMF.bind_apply, mul_assoc]
  · intro ⟨x', z', y'⟩ ht; rw [ENNReal.tsum_eq_zero]; intro o
    have hne : (x, z, y) ≠ (rvX (e ((x', z', y'), o)), rvZ (e ((x', z', y'), o)),
        rvY (e ((x', z', y'), o))) := by
      intro h; apply ht; simp only [e, rvX_def, rvZ_def, rvY_def, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    simp [hne]

private lemma cmi_label_cot_given_prompt_eq_sum [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSingletonClass 𝒵] [MeasurableSpace 𝒪] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure =
      ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, (π.xzPMF (x, z)).toReal *
        (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
          ((bayesOptimalCoTMonitor π g z x y).toReal /
            (bayesOptimalPromptMonitor π g x y).toReal) := by
  let f : 𝒳 × 𝒵 × 𝒪 × 𝒴 → 𝒳 × 𝒵 × 𝒴 := fun ω ↦ (rvX ω, rvZ ω, rvY ω)
  have hf : Measurable f := by
    simp only [f, funext rvX_def, funext rvZ_def, funext rvY_def]; fun_prop
  have hcmi : condMutualInfoRVReal rvY rvZ rvX (π.jointPMF g).toMeasure =
      condMutualInfoRVReal (fun ω : 𝒳 × 𝒵 × 𝒴 ↦ ω.2.2) (fun ω ↦ ω.2.1) (fun ω ↦ ω.1)
        (tripleJointPMF π.promptDist π.cotKernel
          (fun x z ↦ bayesOptimalCoTMonitor π g z x)).toMeasure := by
    rw [← map_jointPMF_triple_xz_y π g, ← PMF.toMeasure_map _ _ hf,
      ← condMutualInfoRVReal_comp_eq_map hf (measurable_of_countable _)
        (measurable_of_countable _) (measurable_of_countable _)]
  rw [hcmi, condMutualInfoRVReal_triple_eq_sum_klDiv]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hxz : π.xzPMF (x, z) = 0
  · rw [← ENNReal.toReal_mul, ← AutoregressivePolicy.xzPMF_apply, hxz]; simp
  · have hz : π.cotKernel x z ≠ 0 := by
      rw [AutoregressivePolicy.xzPMF_apply] at hxz; exact (mul_ne_zero_iff.1 hxz).2
    have hfin := klDiv_le_bind_ne_top (π.cotKernel x)
      (fun z' ↦ bayesOptimalCoTMonitor π g z' x) hz
    rw [toReal_klDiv_pmf_eq_sum _ _ hfin, Finset.mul_sum]
    simp only [AutoregressivePolicy.xzPMF_apply, ENNReal.toReal_mul,
      bayesOptimalPromptMonitor_def, mul_assoc]

private lemma marginalCoTMonitor_support_of_cot_support (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴)
    (hsupp : ∀ x z y, π.xzPMF (x, z) ≠ 0 →
      bayesOptimalCoTMonitor π g z x y ≠ 0 → approxCoTMonitor q v z x y ≠ 0)
    {x : 𝒳} (hx : π.promptDist x ≠ 0) {y : 𝒴} (hy : bayesOptimalPromptMonitor π g x y ≠ 0) :
    marginalCoTMonitor π (approxCoTMonitor q v) x y ≠ 0 := by
  rw [bayesOptimalPromptMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall] at hy
  obtain ⟨z, hz⟩ := hy
  have hxz : π.xzPMF (x, z) ≠ 0 := by
    rw [AutoregressivePolicy.xzPMF_apply]; exact mul_ne_zero hx (mul_ne_zero_iff.1 hz).1
  rw [marginalCoTMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall]
  exact ⟨z, mul_ne_zero (mul_ne_zero_iff.1 hz).1 (hsupp x z y hxz (mul_ne_zero_iff.1 hz).2)⟩

private lemma deltaInfo_term_eq (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) (hsupp : ∀ x z y, π.xzPMF (x, z) ≠ 0 →
      bayesOptimalCoTMonitor π g z x y ≠ 0 → approxCoTMonitor q v z x y ≠ 0)
    (x : 𝒳) (z : 𝒵) (y : 𝒴) :
    (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((bayesOptimalCoTMonitor π g z x y).toReal / (bayesOptimalPromptMonitor π g x y).toReal) -
      (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((approxCoTMonitor q v z x y).toReal /
          (marginalCoTMonitor π (approxCoTMonitor q v) x y).toReal) =
      (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((bayesOptimalCoTMonitor π g z x y).toReal / (approxCoTMonitor q v z x y).toReal) -
      (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((bayesOptimalPromptMonitor π g x y).toReal /
          (marginalCoTMonitor π (approxCoTMonitor q v) x y).toReal) := by
  by_cases hxz : π.xzPMF (x, z) = 0; · simp [hxz]
  by_cases hby : bayesOptimalCoTMonitor π g z x y = 0; · simp [hby]
  have hz_ne : π.cotKernel x z ≠ 0 := by
    rw [AutoregressivePolicy.xzPMF_apply] at hxz; exact (mul_ne_zero_iff.1 hxz).2
  have hmy := hsupp x z y hxz hby
  have nz {p : PMF 𝒴} (h : p y ≠ 0) : (p y).toReal ≠ 0 :=
    (ENNReal.toReal_pos h (PMF.apply_ne_top _ _)).ne'
  have hpx : bayesOptimalPromptMonitor π g x y ≠ 0 := by
    rw [bayesOptimalPromptMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall]
    exact ⟨z, mul_ne_zero hz_ne hby⟩
  have hmx : marginalCoTMonitor π (approxCoTMonitor q v) x y ≠ 0 := by
    rw [marginalCoTMonitor_def, PMF.bind_apply, ne_eq, ENNReal.tsum_eq_zero, not_forall]
    exact ⟨z, mul_ne_zero hz_ne hmy⟩
  rw [← mul_sub, ← mul_sub]; congr 1
  rw [Real.log_div (nz hby) (nz hpx), Real.log_div (nz hmy) (nz hmx),
    Real.log_div (nz hby) (nz hmy), Real.log_div (nz hpx) (nz hmx)]
  ring

/-- **Marginal misspecification error identity**: under
support inclusion on `π.xzPMF`, $\Delta_{\mathrm{info}}(q, v) = \epsilon_{\mathrm{spec}}(q, v) -
\mathbb{E}_{\pi(X)}[\mathrm{KL}(m_g^\pi(\cdot \mid X) \Vert m_v^q(\cdot \mid X))]$. -/
theorem deltaInfo_eq_sub_klDiv [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (hsupp : ∀ x z y, π.xzPMF (x, z) ≠ 0 →
      bayesOptimalCoTMonitor π g z x y ≠ 0 → approxCoTMonitor q v z x y ≠ 0) :
    deltaInfo π g q v = misspecError π g q v - promptMisspecError π g q v := by
  have h1 : misspecError π g q v = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, (π.xzPMF (x, z)).toReal *
      (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((bayesOptimalCoTMonitor π g z x y).toReal / (approxCoTMonitor q v z x y).toReal) := by
    rw [misspecError_def]; refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hxz : π.xzPMF (x, z) = 0; · simp [hxz]
    · rw [toReal_klDiv_pmf_eq_sum _ _ (klDiv_pmf_ne_top_of_support fun y hy ↦ hsupp x z y hxz hy),
        Finset.mul_sum]; simp_rw [mul_assoc]
  have h2 : promptMisspecError π g q v = ∑ x : 𝒳, ∑ z : 𝒵, ∑ y : 𝒴, (π.xzPMF (x, z)).toReal *
      (bayesOptimalCoTMonitor π g z x y).toReal * Real.log
        ((bayesOptimalPromptMonitor π g x y).toReal /
          (marginalCoTMonitor π (approxCoTMonitor q v) x y).toReal) := by
    rw [promptMisspecError_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : π.promptDist x = 0; · simp [hx]
    · have hfin_x := klDiv_pmf_ne_top_of_support fun y hy ↦
        marginalCoTMonitor_support_of_cot_support π g q v hsupp hx hy
      rw [toReal_klDiv_pmf_eq_sum _ _ hfin_x, Finset.mul_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [← Finset.sum_mul, ← mul_assoc]; congr 1
      simp_rw [AutoregressivePolicy.xzPMF_apply, ENNReal.toReal_mul, mul_assoc,
        ← Finset.mul_sum, ← bayesOptimalPromptMonitor_apply_toReal]
  rw [deltaInfo_def, cmi_label_cot_given_prompt_eq_sum, monitorCMI_def, h1, h2]
  simp_rw [← Finset.sum_sub_distrib, deltaInfo_term_eq π g q v hsupp]

/-- **Nonnegativity of marginal misspecification error**:
under support inclusion on `π.xzPMF`, $0 \le \Delta_{\mathrm{info}}(q, v)$. -/
theorem deltaInfo_nonneg [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (hsupp : ∀ x z y, π.xzPMF (x, z) ≠ 0 →
      bayesOptimalCoTMonitor π g z x y ≠ 0 → approxCoTMonitor q v z x y ≠ 0) :
    0 ≤ deltaInfo π g q v := by
  have h1 := toReal_misspecErrorENNReal_eq π g q v fun x z hxz ↦
    klDiv_pmf_ne_top_of_support fun y hy ↦ hsupp x z y hxz hy
  have h2 := toReal_promptMisspecErrorENNReal_eq π g q v fun x hx ↦
    klDiv_pmf_ne_top_of_support fun y hy ↦
      marginalCoTMonitor_support_of_cot_support π g q v hsupp hx hy
  rw [deltaInfo_eq_sub_klDiv π g q v hsupp, sub_nonneg, ← h1.2, ← h2.2]
  exact ENNReal.toReal_mono h1.1 (promptMisspecErrorENNReal_le_misspecErrorENNReal π g q v)

end MarginalMisspecification

end Papers.arxiv_2602_18297

end
