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

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Chain-of-Thought Monitorability: Core Generative Setup and Monitors

Formalizes the autoregressive Chain-of-Thought (CoT) generative model
$X \to Z$, $(X, Z) \to O$, $(X, O) \to Y$, monitor families, Bayes-optimal and
approximate monitors, point predictions, monitor accuracies, and uplift.

## Main declarations
- `OutputMonitor`, `CoTMonitor`, `PromptMonitor`, `PracticalOutputMonitor`.
- `AutoregressivePolicy`, `xzPMF`, `xzoPMF`, `jointPMF`.
- `bayesOptimalCoTMonitor`, `bayesOptimalPromptMonitor`, `approxCoTMonitor`,
  `marginalCoTMonitor`.
- `pmfArgmax`, `cotMonitorAccuracy`, `promptMonitorAccuracy`,
  `outputMonitorAccuracy`, `uplift`.

## Source correspondence
From `content/paper.tex` (`arXiv:2602.18297v2`, Section 2.1):
- Lines 325–329: `AutoregressivePolicy`, `jointPMF` ($X \to Z$, $(X,Z) \to O$, $(X,O) \to Y$).
- Lines 331–348: `OutputMonitor`, `CoTMonitor`, `PromptMonitor`.
- `\label{def:bayes_optimal_cot_monitor}`: `bayesOptimalCoTMonitor`, `bayesOptimalPromptMonitor`.
- `\label{def:approximate-monitor}`: `approxCoTMonitor`.
- `\label{eq:acc-definition}` (lines 369–377): `pmfArgmax`, `cotMonitorAccuracy`,
  `promptMonitorAccuracy`, `outputMonitorAccuracy`.
- `\label{def:delta-uplift-cot-monitorability}`: `uplift`.
- `content/appendix.tex`:
  `PracticalOutputMonitor`.

## Formalization notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory

namespace Papers.arxiv_2602_18297

section MonitorTypes

/-- An output monitor mapping an output $o \in \mathcal{O}$ and prompt
$x \in \mathcal{X}$ to a distribution over attributes $\mathcal{Y}$. -/
abbrev OutputMonitor (𝒪 𝒳 𝒴 : Type*) : Type _ := 𝒪 → 𝒳 → PMF 𝒴

/-- A CoT monitor mapping a chain-of-thought $z \in \mathcal{Z}$ and prompt
$x \in \mathcal{X}$ to a distribution over attributes $\mathcal{Y}$. -/
abbrev CoTMonitor (𝒵 𝒳 𝒴 : Type*) : Type _ := 𝒵 → 𝒳 → PMF 𝒴

/-- A prompt-only monitor mapping a prompt $x \in \mathcal{X}$ to a distribution
over attributes $\mathcal{Y}$. -/
abbrev PromptMonitor (𝒳 𝒴 : Type*) : Type _ := 𝒳 → PMF 𝒴

/-- A practical output monitor mapping $(x, o) \in \mathcal{X} \times \mathcal{O}$
to a distribution over attributes $\mathcal{Y}$. -/
abbrev PracticalOutputMonitor (𝒳 𝒪 𝒴 : Type*) : Type _ := 𝒳 → 𝒪 → PMF 𝒴

end MonitorTypes

section GenerativePolicy

/-- Autoregressive generative policy over prompts $\mathcal{X}$, chains of
thought $\mathcal{Z}$, and outputs $\mathcal{O}$ following $X \to Z$ and
$(X, Z) \to O$. -/
@[ext]
structure AutoregressivePolicy (𝒳 𝒵 𝒪 : Type*) where
  /-- Marginal prompt distribution $p(X)$. -/
  promptDist : PMF 𝒳
  /-- Chain-of-thought generation kernel $\pi(Z \mid X)$. -/
  cotKernel : 𝒳 → PMF 𝒵
  /-- Output generation kernel $\pi(O \mid X, Z)$. -/
  outputKernel : 𝒳 → 𝒵 → PMF 𝒪

section PolicyDistributions

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Joint distribution $\pi(X, Z) = p(X)\pi(Z \mid X)$ over prompts and CoTs. -/
def AutoregressivePolicy.xzPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) : PMF (𝒳 × 𝒵) :=
  π.promptDist.bind fun x ↦ (π.cotKernel x).map fun z ↦ (x, z)

/-- Formula unfolding `AutoregressivePolicy.xzPMF`. -/
theorem AutoregressivePolicy.xzPMF_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) :
    π.xzPMF = π.promptDist.bind fun x ↦ (π.cotKernel x).map fun z ↦ (x, z) := by rfl

@[simp, grind =]
theorem AutoregressivePolicy.xzPMF_apply (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (x : 𝒳) (z : 𝒵) :
    π.xzPMF (x, z) = π.promptDist x * π.cotKernel x z := by
  classical
  rw [AutoregressivePolicy.xzPMF_def, PMF.bind_apply, tsum_eq_single x]
  · simp [PMF.map_apply]
  · intro x' hx'
    have hmap : ((π.cotKernel x').map fun z' ↦ (x', z')) (x, z) = 0 := by
      rw [PMF.map_apply, ENNReal.tsum_eq_zero]
      intro z'
      simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
      intro hx _
      exact (hx' hx.symm).elim
    simp [hmap]

/-- Joint distribution $\pi(X, Z, O) = p(X)\pi(Z \mid X)\pi(O \mid X, Z)$. -/
def AutoregressivePolicy.xzoPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) : PMF (𝒳 × 𝒵 × 𝒪) :=
  π.promptDist.bind fun x ↦ (π.cotKernel x).bind fun z ↦ (π.outputKernel x z).map
    fun o ↦ (x, z, o)

/-- Formula unfolding `AutoregressivePolicy.xzoPMF`. -/
theorem AutoregressivePolicy.xzoPMF_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪) :
    π.xzoPMF = π.promptDist.bind fun x ↦ (π.cotKernel x).bind fun z ↦
      (π.outputKernel x z).map fun o ↦ (x, z, o) := by rfl

@[simp, grind =]
theorem AutoregressivePolicy.xzoPMF_apply (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (x : 𝒳) (z : 𝒵) (o : 𝒪) :
    π.xzoPMF (x, z, o) = π.promptDist x * π.cotKernel x z * π.outputKernel x z o := by
  classical
  rw [AutoregressivePolicy.xzoPMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.bind_apply, tsum_eq_single z]
    · simp [PMF.map_apply, mul_assoc]
    · intro z' hz'
      have hmap : ((π.outputKernel x z').map fun o' ↦ (x, z', o')) (x, z, o) = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro o'
        simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
        intro _ hz _
        exact (hz' hz.symm).elim
      simp [hmap]
  · intro x' hx'
    have hbind : ((π.cotKernel x').bind fun z' ↦
        (π.outputKernel x' z').map fun o' ↦ (x', z', o')) (x, z, o) = 0 := by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
      intro z'
      have hmap : ((π.outputKernel x' z').map fun o' ↦ (x', z', o')) (x, z, o) = 0 := by
        rw [PMF.map_apply, ENNReal.tsum_eq_zero]
        intro o'
        simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
        intro hx _ _
        exact (hx' hx.symm).elim
      simp [hmap]
    simp [hbind]

/-- Full joint distribution $\pi(X, Z, O, Y)$ generated by the DAG
$X \to Z$, $(X, Z) \to O$, $(X, O) \to Y$ with attribute kernel `g`. -/
def AutoregressivePolicy.jointPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : PMF (𝒳 × 𝒵 × 𝒪 × 𝒴) :=
  π.promptDist.bind fun x ↦ (π.cotKernel x).bind fun z ↦
    (π.outputKernel x z).bind fun o ↦ (g o x).map fun y ↦ (x, z, o, y)

/-- Formula unfolding `AutoregressivePolicy.jointPMF`. -/
theorem AutoregressivePolicy.jointPMF_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    π.jointPMF g = π.promptDist.bind fun x ↦ (π.cotKernel x).bind fun z ↦
      (π.outputKernel x z).bind fun o ↦ (g o x).map fun y ↦ (x, z, o, y) := by rfl

@[simp, grind =]
theorem AutoregressivePolicy.jointPMF_apply (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (z : 𝒵) (o : 𝒪) (y : 𝒴) :
    π.jointPMF g (x, z, o, y) =
      π.promptDist x * π.cotKernel x z * π.outputKernel x z o * g o x y := by
  classical
  rw [AutoregressivePolicy.jointPMF_def, PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.bind_apply, tsum_eq_single z]
    · rw [PMF.bind_apply, tsum_eq_single o]
      · simp [PMF.map_apply, mul_assoc]
      · intro o' ho'
        have hmap : ((g o' x).map fun y' ↦ (x, z, o', y')) (x, z, o, y) = 0 := by
          rw [PMF.map_apply, ENNReal.tsum_eq_zero]
          intro y'
          simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
          intro _ _ ho _
          exact (ho' ho.symm).elim
        simp [hmap]
    · intro z' hz'
      have hbind : ((π.outputKernel x z').bind fun o' ↦
          (g o' x).map fun y' ↦ (x, z', o', y')) (x, z, o, y) = 0 := by
        rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
        intro o'
        have hmap : ((g o' x).map fun y' ↦ (x, z', o', y')) (x, z, o, y) = 0 := by
          rw [PMF.map_apply, ENNReal.tsum_eq_zero]
          intro y'
          simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
          intro _ hz _ _
          exact (hz' hz.symm).elim
        simp [hmap]
      simp [hbind]
  · intro x' hx'
    have hbind₁ : ((π.cotKernel x').bind fun z' ↦ (π.outputKernel x' z').bind fun o' ↦
        (g o' x').map fun y' ↦ (x', z', o', y')) (x, z, o, y) = 0 := by
      rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
      intro z'
      have hbind₂ : ((π.outputKernel x' z').bind fun o' ↦
          (g o' x').map fun y' ↦ (x', z', o', y')) (x, z, o, y) = 0 := by
        rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
        intro o'
        have hmap : ((g o' x').map fun y' ↦ (x', z', o', y')) (x, z, o, y) = 0 := by
          rw [PMF.map_apply, ENNReal.tsum_eq_zero]
          intro y'
          simp only [ite_eq_right_iff, Prod.mk.injEq, and_imp]
          intro hx _ _ _
          exact (hx' hx.symm).elim
        simp [hmap]
      simp [hbind₂]
    simp [hbind₁]

/-- Prompt projection on $\mathcal{X} \times \mathcal{Z} \times \mathcal{O} \times \mathcal{Y}$. -/
def rvX (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : 𝒳 := ω.1

/-- Unfolding `rvX`. -/
theorem rvX_def (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : rvX ω = ω.1 := by rfl

/-- CoT projection on $\mathcal{X} \times \mathcal{Z} \times \mathcal{O} \times \mathcal{Y}$. -/
def rvZ (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : 𝒵 := ω.2.1

/-- Unfolding `rvZ`. -/
theorem rvZ_def (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : rvZ ω = ω.2.1 := by rfl

/-- Output projection on $\mathcal{X} \times \mathcal{Z} \times \mathcal{O} \times \mathcal{Y}$. -/
def rvO (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : 𝒪 := ω.2.2.1

/-- Unfolding `rvO`. -/
theorem rvO_def (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : rvO ω = ω.2.2.1 := by rfl

/-- Label projection on $\mathcal{X} \times \mathcal{Z} \times \mathcal{O} \times \mathcal{Y}$. -/
def rvY (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : 𝒴 := ω.2.2.2

/-- Unfolding `rvY`. -/
theorem rvY_def (ω : 𝒳 × 𝒵 × 𝒪 × 𝒴) : rvY ω = ω.2.2.2 := by rfl

@[simp]
theorem map_rvX_jointPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (π.jointPMF g).map rvX = π.promptDist := by
  rw [AutoregressivePolicy.jointPMF_def, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, rvX_def]
  simp_rw [show ∀ x : 𝒳, (fun (_ : 𝒴) ↦ x) = Function.const 𝒴 x from fun _ ↦ rfl,
    PMF.map_const, PMF.bind_const, PMF.bind_pure]

@[simp]
theorem map_rvXZ_jointPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (π.jointPMF g).map (fun ω ↦ (rvX ω, rvZ ω)) = π.xzPMF := by
  rw [AutoregressivePolicy.jointPMF_def, AutoregressivePolicy.xzPMF_def, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, rvX_def, rvZ_def]
  simp_rw [show ∀ (x : 𝒳) (z : 𝒵), (fun (_ : 𝒴) ↦ (x, z)) = Function.const 𝒴 (x, z)
    from fun _ _ ↦ rfl, PMF.map_const, PMF.bind_const]
  simp only [← Function.comp_def (f := PMF.pure), PMF.bind_pure_comp]

@[simp]
theorem map_rvXZO_jointPMF (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (π.jointPMF g).map (fun ω ↦ (rvX ω, rvZ ω, rvO ω)) = π.xzoPMF := by
  rw [AutoregressivePolicy.jointPMF_def, AutoregressivePolicy.xzoPMF_def, PMF.map_bind]
  simp_rw [PMF.map_bind, PMF.map_comp, Function.comp_def, rvX_def, rvZ_def, rvO_def]
  simp_rw [show ∀ (x : 𝒳) (z : 𝒵) (o : 𝒪),
    (fun (_ : 𝒴) ↦ (x, z, o)) = Function.const 𝒴 (x, z, o) from fun _ _ _ ↦ rfl,
    PMF.map_const]
  simp only [← Function.comp_def (f := PMF.pure), PMF.bind_pure_comp]

end PolicyDistributions

end GenerativePolicy

section CanonicalMonitors

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Bayes-optimal CoT monitor
$m_g^{\pi}(Y \mid X, Z) := \mathbb{E}_{o \sim \pi(O \mid X, Z)}[g(Y \mid X, o)]$. -/
def bayesOptimalCoTMonitor (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : CoTMonitor 𝒵 𝒳 𝒴 :=
  fun z x ↦ (π.outputKernel x z).bind fun o ↦ g o x

/-- Formula unfolding `bayesOptimalCoTMonitor`. -/
theorem bayesOptimalCoTMonitor_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) :
    bayesOptimalCoTMonitor π g z x = (π.outputKernel x z).bind fun o ↦ g o x := by rfl

@[simp, grind =]
theorem bayesOptimalCoTMonitor_apply_fintype [Fintype 𝒪] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) (y : 𝒴) :
    bayesOptimalCoTMonitor π g z x y = ∑ o : 𝒪, π.outputKernel x z o * g o x y := by
  rw [bayesOptimalCoTMonitor_def, PMF.bind_apply, tsum_fintype]

theorem bayesOptimalCoTMonitor_apply_toReal [Fintype 𝒪] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) (y : 𝒴) :
    (bayesOptimalCoTMonitor π g z x y).toReal =
      ∑ o : 𝒪, (π.outputKernel x z o).toReal * (g o x y).toReal := by
  rw [bayesOptimalCoTMonitor_apply_fintype,
    ENNReal.toReal_sum (fun o _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun o _ ↦ ENNReal.toReal_mul

/-- Bayes-optimal prompt-only monitor
$p_g^{\pi}(Y \mid X) := \mathbb{E}_{z \sim \pi(Z \mid X)}[m_g^{\pi}(Y \mid X, z)]$. -/
def bayesOptimalPromptMonitor (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : PromptMonitor 𝒳 𝒴 :=
  fun x ↦ (π.cotKernel x).bind fun z ↦ bayesOptimalCoTMonitor π g z x

/-- Formula unfolding `bayesOptimalPromptMonitor`. -/
theorem bayesOptimalPromptMonitor_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) :
    bayesOptimalPromptMonitor π g x =
      (π.cotKernel x).bind fun z ↦ bayesOptimalCoTMonitor π g z x := by rfl

@[simp, grind =]
theorem bayesOptimalPromptMonitor_apply_fintype [Fintype 𝒵] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (y : 𝒴) :
    bayesOptimalPromptMonitor π g x y =
      ∑ z : 𝒵, π.cotKernel x z * bayesOptimalCoTMonitor π g z x y := by
  rw [bayesOptimalPromptMonitor_def, PMF.bind_apply, tsum_fintype]

theorem bayesOptimalPromptMonitor_apply_toReal [Fintype 𝒵] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (y : 𝒴) :
    (bayesOptimalPromptMonitor π g x y).toReal =
      ∑ z : 𝒵, (π.cotKernel x z).toReal * (bayesOptimalCoTMonitor π g z x y).toReal := by
  rw [bayesOptimalPromptMonitor_apply_fintype,
    ENNReal.toReal_sum (fun z _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun z _ ↦ ENNReal.toReal_mul

/-- Approximate CoT monitor
$m_v^q(Y \mid X, Z) := \mathbb{E}_{o \sim q(O \mid X, Z)}[v(Y \mid X, o)]$. -/
def approxCoTMonitor (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) : CoTMonitor 𝒵 𝒳 𝒴 :=
  fun z x ↦ (q x z).bind fun o ↦ v o x

/-- Formula unfolding `approxCoTMonitor`. -/
theorem approxCoTMonitor_def (q : 𝒳 → 𝒵 → PMF 𝒪) (v : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) :
    approxCoTMonitor q v z x = (q x z).bind fun o ↦ v o x := by rfl

@[simp, grind =]
theorem approxCoTMonitor_apply_fintype [Fintype 𝒪] (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) (y : 𝒴) :
    approxCoTMonitor q v z x y = ∑ o : 𝒪, q x z o * v o x y := by
  rw [approxCoTMonitor_def, PMF.bind_apply, tsum_fintype]

theorem approxCoTMonitor_apply_toReal [Fintype 𝒪] (q : 𝒳 → 𝒵 → PMF 𝒪)
    (v : OutputMonitor 𝒪 𝒳 𝒴) (z : 𝒵) (x : 𝒳) (y : 𝒴) :
    (approxCoTMonitor q v z x y).toReal = ∑ o : 𝒪, (q x z o).toReal * (v o x y).toReal := by
  rw [approxCoTMonitor_apply_fintype,
    ENNReal.toReal_sum (fun o _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun o _ ↦ ENNReal.toReal_mul

/-- Marginalized CoT monitor $m(Y \mid X) := \mathbb{E}_{Z \sim \pi(Z \mid X)}[m(Y \mid X, Z)]$. -/
def marginalCoTMonitor (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (m : CoTMonitor 𝒵 𝒳 𝒴) : PromptMonitor 𝒳 𝒴 :=
  fun x ↦ (π.cotKernel x).bind fun z ↦ m z x

/-- Formula unfolding `marginalCoTMonitor`. -/
theorem marginalCoTMonitor_def (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (m : CoTMonitor 𝒵 𝒳 𝒴) (x : 𝒳) :
    marginalCoTMonitor π m x = (π.cotKernel x).bind fun z ↦ m z x := by rfl

@[simp]
theorem marginalCoTMonitor_bayesOptimal (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    marginalCoTMonitor π (bayesOptimalCoTMonitor π g) = bayesOptimalPromptMonitor π g := by rfl

end CanonicalMonitors

section PointPredictionAndAccuracy

variable {𝒳 𝒵 𝒪 𝒴 : Type*}

/-- Point prediction $\arg\max_{y \in \mathcal{Y}} p(y)$ for a discrete probability
distribution on a nonempty finite label set $\mathcal{Y}$. -/
def pmfArgmax [Fintype 𝒴] [Nonempty 𝒴] (p : PMF 𝒴) : 𝒴 := by
  classical
  exact (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal) Finset.univ_nonempty).choose

/-- Every label probability is bounded above by the probability at `pmfArgmax p`. -/
theorem le_apply_pmfArgmax [Fintype 𝒴] [Nonempty 𝒴] (p : PMF 𝒴) (y : 𝒴) :
    (p y).toReal ≤ (p (pmfArgmax p)).toReal := by
  classical
  exact (Finset.exists_max_image Finset.univ (fun y ↦ (p y).toReal)
    Finset.univ_nonempty).choose_spec.2 y (Finset.mem_univ y)

/-- The probability assigned to `pmfArgmax p` equals $\sup_{y \in \mathcal{Y}} p(y)$. -/
theorem apply_pmfArgmax_eq_ciSup [Fintype 𝒴] [Nonempty 𝒴] (p : PMF 𝒴) :
    (p (pmfArgmax p)).toReal = ⨆ y : 𝒴, (p y).toReal := by
  let f : 𝒴 → ℝ := fun y ↦ (p y).toReal
  have hbdd : BddAbove (Set.range f) := Set.Finite.bddAbove (Set.finite_range f)
  exact le_antisymm (le_ciSup hbdd (pmfArgmax p)) (ciSup_le fun y ↦ le_apply_pmfArgmax p y)

/-- On a finite nonempty alphabet $\mathcal{Y}$, the maximum probability is at least
$1 / |\mathcal{Y}|$. -/
theorem inv_card_le_apply_pmfArgmax [Fintype 𝒴] [Nonempty 𝒴] (p : PMF 𝒴) :
    ((Fintype.card 𝒴 : ℝ))⁻¹ ≤ (p (pmfArgmax p)).toReal := by
  have hcard : (0 : ℝ) < Fintype.card 𝒴 := Nat.cast_pos.2 Fintype.card_pos
  have hsum : ∑ y : 𝒴, (p y).toReal = 1 := p.sum_toReal_eq_one
  have hle : (1 : ℝ) ≤ ∑ _y : 𝒴, (p (pmfArgmax p)).toReal := by
    calc (1 : ℝ) = ∑ y : 𝒴, (p y).toReal := hsum.symm
      _ ≤ ∑ _y : 𝒴, (p (pmfArgmax p)).toReal :=
        Finset.sum_le_sum fun y _ ↦ le_apply_pmfArgmax p y
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  rw [inv_eq_one_div, div_le_iff₀ hcard, mul_comm]
  exact hle

/-- Accuracy of a CoT monitor $m$:
$\mathrm{Acc}(m) := \mathbb{E}_{\pi(X, Z)}[m_g^{\pi}(\hat{Y}_m(X, Z) \mid X, Z)]$. -/
def cotMonitorAccuracy [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m : CoTMonitor 𝒵 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵,
    (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x (pmfArgmax (m z x))).toReal

/-- Formula unfolding `cotMonitorAccuracy`. -/
theorem cotMonitorAccuracy_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m : CoTMonitor 𝒵 𝒳 𝒴) :
    cotMonitorAccuracy π g m = ∑ x : 𝒳, ∑ z : 𝒵,
      (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x (pmfArgmax (m z x))).toReal := by
  rfl

/-- Accuracy of a prompt-only monitor $p$:
$\mathrm{Acc}(p) := \mathbb{E}_{p(X)}[p_g^{\pi}(\hat{Y}_p(X) \mid X)]$. -/
def promptMonitorAccuracy [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (p : PromptMonitor 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, (π.promptDist x).toReal * (bayesOptimalPromptMonitor π g x (pmfArgmax (p x))).toReal

/-- Formula unfolding `promptMonitorAccuracy`. -/
theorem promptMonitorAccuracy_def [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (p : PromptMonitor 𝒳 𝒴) :
    promptMonitorAccuracy π g p =
      ∑ x : 𝒳, (π.promptDist x).toReal *
        (bayesOptimalPromptMonitor π g x (pmfArgmax (p x))).toReal := by rfl

/-- Accuracy of an output (action) monitor $w$:
$\mathrm{Acc}(w) := \mathbb{E}_{\pi(X, Z, O)}[g(\hat{Y}_w(X, O) \mid X, O)]$. -/
def outputMonitorAccuracy [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g w : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
    (π.xzoPMF (x, z, o)).toReal * (g o x (pmfArgmax (w o x))).toReal

/-- Formula unfolding `outputMonitorAccuracy`. -/
theorem outputMonitorAccuracy_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒪] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g w : OutputMonitor 𝒪 𝒳 𝒴) :
    outputMonitorAccuracy π g w = ∑ x : 𝒳, ∑ z : 𝒵, ∑ o : 𝒪,
      (π.xzoPMF (x, z, o)).toReal * (g o x (pmfArgmax (w o x))).toReal := by rfl

/-- Uplift in CoT monitorability $\delta := \alpha_{\mathrm{CoT}} - \alpha_{\mathrm{Prompt}}$. -/
def uplift [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) -
    promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g)

/-- Formula unfolding `uplift`. -/
theorem uplift_def [Fintype 𝒳] [Fintype 𝒵] [Fintype 𝒴] [Nonempty 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    uplift π g = cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) -
      promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g) := by rfl

section AccuracyProperties

variable [Fintype 𝒳] [Fintype 𝒴] [Nonempty 𝒴]

/-- The Bayes-optimal CoT monitor maximizes `cotMonitorAccuracy`. -/
theorem cotMonitorAccuracy_le_bayesOptimal [Fintype 𝒵] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    cotMonitorAccuracy π g m ≤ cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) := by
  rw [cotMonitorAccuracy_def, cotMonitorAccuracy_def]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_apply_pmfArgmax _ _) ENNReal.toReal_nonneg

/-- The Bayes-optimal prompt monitor maximizes `promptMonitorAccuracy`. -/
theorem promptMonitorAccuracy_le_bayesOptimal (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (p : PromptMonitor 𝒳 𝒴) :
    promptMonitorAccuracy π g p ≤ promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g) := by
  rw [promptMonitorAccuracy_def, promptMonitorAccuracy_def]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_apply_pmfArgmax _ _) ENNReal.toReal_nonneg

/-- The true output monitor $g$ maximizes `outputMonitorAccuracy`. -/
theorem outputMonitorAccuracy_le_bayesOptimal [Fintype 𝒵] [Fintype 𝒪]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g w : OutputMonitor 𝒪 𝒳 𝒴) :
    outputMonitorAccuracy π g w ≤ outputMonitorAccuracy π g g := by
  rw [outputMonitorAccuracy_def, outputMonitorAccuracy_def]
  refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun o _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (le_apply_pmfArgmax _ _) ENNReal.toReal_nonneg

/-- Any Bayes-optimal CoT monitor achieves accuracy in $[1/|\mathcal{Y}|, 1]$. -/
theorem inv_card_le_bayesOptimalCoTAccuracy [Fintype 𝒵] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    ((Fintype.card 𝒴 : ℝ))⁻¹ ≤ cotMonitorAccuracy π g (bayesOptimalCoTMonitor π g) := by
  rw [cotMonitorAccuracy_def]
  have hsum : ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal = 1 := by
    simpa only [Fintype.sum_prod_type] using π.xzPMF.sum_toReal_eq_one
  calc ((Fintype.card 𝒴 : ℝ))⁻¹
      = ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal * ((Fintype.card 𝒴 : ℝ))⁻¹ := by
        simp_rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ ∑ x : 𝒳, ∑ z : 𝒵,
          (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x
            (pmfArgmax (bayesOptimalCoTMonitor π g z x))).toReal :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (inv_card_le_apply_pmfArgmax _) ENNReal.toReal_nonneg

/-- Any CoT monitor accuracy lies in $[0, 1]$. -/
theorem cotMonitorAccuracy_mem_Icc [Fintype 𝒵] (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (m : CoTMonitor 𝒵 𝒳 𝒴) :
    cotMonitorAccuracy π g m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, cotMonitorAccuracy_def]
  refine ⟨Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun z _ ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  have hsum : ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal = 1 := by
    simpa only [Fintype.sum_prod_type] using π.xzPMF.sum_toReal_eq_one
  calc ∑ x : 𝒳, ∑ z : 𝒵,
        (π.xzPMF (x, z)).toReal * (bayesOptimalCoTMonitor π g z x (pmfArgmax (m z x))).toReal
      ≤ ∑ x : 𝒳, ∑ z : 𝒵, (π.xzPMF (x, z)).toReal * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        exact ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)
    _ = 1 := by simp only [mul_one, hsum]

/-- Any Bayes-optimal prompt monitor achieves accuracy in $[1/|\mathcal{Y}|, 1]$. -/
theorem inv_card_le_bayesOptimalPromptAccuracy (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    ((Fintype.card 𝒴 : ℝ))⁻¹ ≤ promptMonitorAccuracy π g (bayesOptimalPromptMonitor π g) := by
  rw [promptMonitorAccuracy_def]
  calc ((Fintype.card 𝒴 : ℝ))⁻¹
      = ∑ x : 𝒳, (π.promptDist x).toReal * ((Fintype.card 𝒴 : ℝ))⁻¹ := by
        rw [← Finset.sum_mul, π.promptDist.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ x : 𝒳, (π.promptDist x).toReal *
          (bayesOptimalPromptMonitor π g x
            (pmfArgmax (bayesOptimalPromptMonitor π g x))).toReal :=
        Finset.sum_le_sum fun x _ ↦
          mul_le_mul_of_nonneg_left (inv_card_le_apply_pmfArgmax _) ENNReal.toReal_nonneg

/-- Any prompt monitor accuracy lies in $[0, 1]$. -/
theorem promptMonitorAccuracy_mem_Icc (π : AutoregressivePolicy 𝒳 𝒵 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (p : PromptMonitor 𝒳 𝒴) :
    promptMonitorAccuracy π g p ∈ Set.Icc (0 : ℝ) 1 := by
  rw [Set.mem_Icc, promptMonitorAccuracy_def]
  refine ⟨Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ?_⟩
  calc ∑ x : 𝒳, (π.promptDist x).toReal *
        (bayesOptimalPromptMonitor π g x (pmfArgmax (p x))).toReal
      ≤ ∑ x : 𝒳, (π.promptDist x).toReal * 1 := by
        refine Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
          (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _)) ENNReal.toReal_nonneg
    _ = 1 := by simp [π.promptDist.sum_toReal_eq_one]

/-- Measure-theoretic prediction probability characterization of `cotMonitorAccuracy`. -/
theorem cotMonitorAccuracy_eq_prob [Fintype 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (m : CoTMonitor 𝒵 𝒳 𝒴) :
    cotMonitorAccuracy π g m =
      (π.jointPMF g).toMeasure.real {ω | pmfArgmax (m (rvZ ω) (rvX ω)) = rvY ω} := by
  classical
  let _ := Fintype.ofFinite 𝒪
  have hreal : (π.jointPMF g).toMeasure.real {ω | pmfArgmax (m (rvZ ω) (rvX ω)) = rvY ω} =
      ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, if pmfArgmax (m ω.2.1 ω.1) = ω.2.2.2 then
        (π.jointPMF g ω).toReal else 0 := by
    rw [Measure.real_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
        (Set.indicator_le_self _ _ _))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : pmfArgmax (m ω.2.1 ω.1) = ω.2.2.2 <;> simp [rvX_def, rvZ_def, rvY_def, h]
  rw [hreal, Fintype.sum_prod_type, cotMonitorAccuracy_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ o : 𝒪, (∑ y : 𝒴, if pmfArgmax (m z x) = y then
      (π.jointPMF g (x, z, o, y)).toReal else 0) =
      (π.xzPMF (x, z)).toReal * (π.outputKernel x z o).toReal *
        (g o x (pmfArgmax (m z x))).toReal := fun o ↦ by
    rw [Finset.sum_eq_single (pmfArgmax (m z x))]
    · simp [AutoregressivePolicy.jointPMF_apply, AutoregressivePolicy.xzPMF_apply,
        ENNReal.toReal_mul, mul_assoc]
    · intro y _ hy
      simp [hy.symm]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  simp_rw [hinner, mul_assoc, ← Finset.mul_sum]
  rw [bayesOptimalCoTMonitor_apply_toReal]

/-- Measure-theoretic prediction probability characterization of `promptMonitorAccuracy`. -/
theorem promptMonitorAccuracy_eq_prob [Finite 𝒵] [Finite 𝒪]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    [MeasurableSpace 𝒪] [MeasurableSingletonClass 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π : AutoregressivePolicy 𝒳 𝒵 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (p : PromptMonitor 𝒳 𝒴) :
    promptMonitorAccuracy π g p =
      (π.jointPMF g).toMeasure.real {ω | pmfArgmax (p (rvX ω)) = rvY ω} := by
  classical
  let _ := Fintype.ofFinite 𝒵
  let _ := Fintype.ofFinite 𝒪
  have hreal : (π.jointPMF g).toMeasure.real {ω | pmfArgmax (p (rvX ω)) = rvY ω} =
      ∑ ω : 𝒳 × 𝒵 × 𝒪 × 𝒴, if pmfArgmax (p ω.1) = ω.2.2.2 then
        (π.jointPMF g ω).toReal else 0 := by
    rw [Measure.real_def, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top (PMF.apply_ne_top _ _)
        (Set.indicator_le_self _ _ _))]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : pmfArgmax (p ω.1) = ω.2.2.2 <;> simp [rvX_def, rvY_def, h]
  rw [hreal, Fintype.sum_prod_type, promptMonitorAccuracy_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hrow : ∀ z : 𝒵, ∑ x_1 : 𝒪 × 𝒴,
      (if pmfArgmax (p x) = x_1.2 then (π.jointPMF g (x, z, x_1)).toReal else 0) =
      (π.promptDist x).toReal * (π.cotKernel x z).toReal *
        (bayesOptimalCoTMonitor π g z x (pmfArgmax (p x))).toReal := fun z ↦ by
    rw [Fintype.sum_prod_type]
    have ho : ∀ o : 𝒪, (∑ y : 𝒴, if pmfArgmax (p x) = y then
        (π.jointPMF g (x, z, o, y)).toReal else 0) =
        (π.promptDist x).toReal * (π.cotKernel x z).toReal *
          ((π.outputKernel x z o).toReal * (g o x (pmfArgmax (p x))).toReal) := fun o ↦ by
      rw [Finset.sum_eq_single (pmfArgmax (p x))]
      · simp [AutoregressivePolicy.jointPMF_apply, ENNReal.toReal_mul, mul_assoc]
      · intro y _ hy
        simp [hy.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    simp_rw [ho, ← Finset.mul_sum, bayesOptimalCoTMonitor_apply_toReal]
  simp_rw [hrow, mul_assoc, ← Finset.mul_sum]
  rw [bayesOptimalPromptMonitor_apply_toReal]

end AccuracyProperties

end PointPredictionAndAccuracy

end Papers.arxiv_2602_18297

end
