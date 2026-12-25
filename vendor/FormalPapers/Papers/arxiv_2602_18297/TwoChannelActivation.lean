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
public import Papers.arxiv_2602_18297.Defs

import Papers.arxiv_2602_18297.GapBounds

/-!
# Two-Channel Activation vs. Textual Chain-of-Thought Monitor Gap

Formalizes the two-channel extension of the generative DAG from Appendix I.4 of
`arXiv:2602.18297v2`, splitting reasoning into a textual CoT channel $Z_T$ and a latent
activation channel $Z_L$, and bounds the accuracy gap between Bayes-optimal activation and
textual-CoT monitors by $\sqrt{2\,I(Y; Z_L \mid X, Z_T)}$.

## Main declarations
- `TwoChannelPolicy`, `TwoChannelPolicy.xztPMF`, `TwoChannelPolicy.jointPMF`.
- `TwoChannelPolicy.activationBayesMonitor`, `TwoChannelPolicy.cotChannelBayesMonitor`.
- `TwoChannelPolicy.cotChannelBayesAccuracy`, `TwoChannelPolicy.activationBayesAccuracy`.
- `rvX2`, `rvZT`, `rvZL`, `rvY2`.
- `bayesGap_activation_cot_nonneg`, `bayesGap_activation_cot_le_sqrt_two_cmi`.

## Source correspondence
From `content/appendix.tex` (`arXiv:2602.18297v2`, Appendix I.4):
- Proposition I.6 (`\label{prop:bayes-gap-activation-vs-cot}`, lines 2256–2307):
  `bayesGap_activation_cot_nonneg`, `bayesGap_activation_cot_le_sqrt_two_cmi`.

## Formalization notes
None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2602_18297

section TwoChannelActivation

/-- Two-channel generative policy splitting reasoning into textual CoT `𝒵T` and latent
activations `𝒵L` following $X \to Z_T$, $(X, Z_T) \to Z_L$, $(X, Z_T, Z_L) \to O$. -/
@[ext]
structure TwoChannelPolicy (𝒳 𝒵T 𝒵L 𝒪 : Type*) where
  /-- Marginal prompt distribution $p(X)$. -/
  promptDist : PMF 𝒳
  /-- Textual CoT kernel $\pi(Z_T \mid X)$. -/
  cotKernel : 𝒳 → PMF 𝒵T
  /-- Latent activation kernel $\pi(Z_L \mid X, Z_T)$. -/
  latentKernel : 𝒳 → 𝒵T → PMF 𝒵L
  /-- Output generation kernel $\pi(O \mid X, Z_T, Z_L)$. -/
  outputKernel : 𝒳 → 𝒵T → 𝒵L → PMF 𝒪

variable {𝒳 𝒵T 𝒵L 𝒪 𝒴 : Type*}

private lemma pmf_bind_eq_single {α β : Type*} (p : PMF α) (f : α → PMF β)
    (a : α) (b : β) (hf : ∀ a', a' ≠ a → f a' b = 0) :
    (p.bind f) b = p a * f a b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  intro a' ha'
  simp [hf a' ha']

private lemma pmf_bind_eq_zero {α β : Type*} (p : PMF α) (f : α → PMF β) (b : β)
    (hf : ∀ a, f a b = 0) : (p.bind f) b = 0 := by
  rw [PMF.bind_apply, ENNReal.tsum_eq_zero]
  intro a
  simp [hf a]

private lemma pmf_map_eq_zero {α β : Type*} (p : PMF α) (f : α → β) (b : β)
    (hf : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_eq_zero]
  intro a
  simp [(hf a).symm]

/-- Joint distribution $\pi(X, Z_T) = p(X)\pi(Z_T \mid X)$ over prompts and textual CoTs. -/
def TwoChannelPolicy.xztPMF (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) : PMF (𝒳 × 𝒵T) :=
  π₂.promptDist.bind fun x ↦ (π₂.cotKernel x).map fun zT ↦ (x, zT)

/-- Formula unfolding `TwoChannelPolicy.xztPMF`. -/
theorem TwoChannelPolicy.xztPMF_def (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) :
    π₂.xztPMF = π₂.promptDist.bind fun x ↦ (π₂.cotKernel x).map fun zT ↦ (x, zT) := by rfl

@[simp, grind =]
theorem TwoChannelPolicy.xztPMF_apply (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (x : 𝒳) (zT : 𝒵T) : π₂.xztPMF (x, zT) = π₂.promptDist x * π₂.cotKernel x zT := by
  classical
  rw [TwoChannelPolicy.xztPMF_def, pmf_bind_eq_single _ _ x _
    (fun x' hx' ↦ pmf_map_eq_zero _ _ _ fun _ h ↦ hx' (congrArg Prod.fst h)),
    PMF.map_apply, tsum_eq_single zT]
  · simp
  · intro zT' hzT'
    simp [hzT'.symm]

/-- Full joint distribution $\pi_2(X, Z_T, Z_L, O, Y)$ of the two-channel model. -/
def TwoChannelPolicy.jointPMF (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : PMF (𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) :=
  π₂.promptDist.bind fun x ↦ (π₂.cotKernel x).bind fun zT ↦
    (π₂.latentKernel x zT).bind fun zL ↦ (π₂.outputKernel x zT zL).bind fun o ↦
      (g o x).map fun y ↦ (x, zT, zL, o, y)

/-- Formula unfolding `TwoChannelPolicy.jointPMF`. -/
theorem TwoChannelPolicy.jointPMF_def (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    π₂.jointPMF g = π₂.promptDist.bind fun x ↦ (π₂.cotKernel x).bind fun zT ↦
      (π₂.latentKernel x zT).bind fun zL ↦ (π₂.outputKernel x zT zL).bind fun o ↦
        (g o x).map fun y ↦ (x, zT, zL, o, y) := by rfl

@[simp, grind =]
theorem TwoChannelPolicy.jointPMF_apply (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (zT : 𝒵T) (zL : 𝒵L) (o : 𝒪) (y : 𝒴) :
    π₂.jointPMF g (x, zT, zL, o, y) =
      π₂.promptDist x * π₂.cotKernel x zT * π₂.latentKernel x zT zL *
        π₂.outputKernel x zT zL o * g o x y := by
  classical
  rw [TwoChannelPolicy.jointPMF_def, pmf_bind_eq_single _ _ x _
    (fun x' hx' ↦ pmf_bind_eq_zero _ _ _ fun _ ↦ pmf_bind_eq_zero _ _ _ fun _ ↦
      pmf_bind_eq_zero _ _ _ fun _ ↦ pmf_map_eq_zero _ _ _ fun _ h ↦
        hx' (congrArg Prod.fst h)),
    pmf_bind_eq_single _ _ zT _ (fun zT' hzT' ↦ pmf_bind_eq_zero _ _ _ fun _ ↦
      pmf_bind_eq_zero _ _ _ fun _ ↦ pmf_map_eq_zero _ _ _ fun _ h ↦
        hzT' (congrArg (fun p ↦ p.2.1) h)),
    pmf_bind_eq_single _ _ zL _ (fun zL' hzL' ↦ pmf_bind_eq_zero _ _ _ fun _ ↦
      pmf_map_eq_zero _ _ _ fun _ h ↦ hzL' (congrArg (fun p ↦ p.2.2.1) h)),
    pmf_bind_eq_single _ _ o _ (fun o' ho' ↦ pmf_map_eq_zero _ _ _ fun _ h ↦
      ho' (congrArg (fun p ↦ p.2.2.2.1) h)),
    PMF.map_apply, tsum_eq_single y]
  · simp [mul_assoc]
  · intro y' hy'
    simp [hy'.symm]

/-- Bayes-optimal activation monitor posterior $p(Y \mid x, z_T, z_L)$. -/
def TwoChannelPolicy.activationBayesMonitor (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (zT : 𝒵T) (zL : 𝒵L) : PMF 𝒴 :=
  (π₂.outputKernel x zT zL).bind fun o ↦ g o x

/-- Formula unfolding `TwoChannelPolicy.activationBayesMonitor`. -/
theorem TwoChannelPolicy.activationBayesMonitor_def (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (zT : 𝒵T) (zL : 𝒵L) :
    π₂.activationBayesMonitor g x zT zL =
      (π₂.outputKernel x zT zL).bind fun o ↦ g o x := by rfl

@[simp, grind =]
theorem TwoChannelPolicy.activationBayesMonitor_apply_fintype [Fintype 𝒪]
    (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴)
    (x : 𝒳) (zT : 𝒵T) (zL : 𝒵L) (y : 𝒴) :
    π₂.activationBayesMonitor g x zT zL y = ∑ o : 𝒪, π₂.outputKernel x zT zL o * g o x y := by
  rw [TwoChannelPolicy.activationBayesMonitor_def, PMF.bind_apply, tsum_fintype]

/-- Bayes-optimal textual-CoT monitor posterior $p(Y \mid x, z_T)$. -/
def TwoChannelPolicy.cotChannelBayesMonitor (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (zT : 𝒵T) : PMF 𝒴 :=
  (π₂.latentKernel x zT).bind fun zL ↦ π₂.activationBayesMonitor g x zT zL

/-- Formula unfolding `TwoChannelPolicy.cotChannelBayesMonitor`. -/
theorem TwoChannelPolicy.cotChannelBayesMonitor_def (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) (x : 𝒳) (zT : 𝒵T) :
    π₂.cotChannelBayesMonitor g x zT =
      (π₂.latentKernel x zT).bind fun zL ↦ π₂.activationBayesMonitor g x zT zL := by rfl

/-- Bayes-optimal accuracy of the textual-CoT monitor $\mathrm{Acc}^\star_T$. -/
def TwoChannelPolicy.cotChannelBayesAccuracy [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒴] [Nonempty 𝒴]
    (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ zT : 𝒵T, (π₂.xztPMF (x, zT)).toReal *
    (π₂.cotChannelBayesMonitor g x zT (pmfArgmax (π₂.cotChannelBayesMonitor g x zT))).toReal

/-- Formula unfolding `TwoChannelPolicy.cotChannelBayesAccuracy`. -/
theorem TwoChannelPolicy.cotChannelBayesAccuracy_def [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒴]
    [Nonempty 𝒴] (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    π₂.cotChannelBayesAccuracy g = ∑ x : 𝒳, ∑ zT : 𝒵T, (π₂.xztPMF (x, zT)).toReal *
      (π₂.cotChannelBayesMonitor g x zT
        (pmfArgmax (π₂.cotChannelBayesMonitor g x zT))).toReal := by rfl

/-- Bayes-optimal accuracy of the activation monitor $\mathrm{Acc}^\star_{T, L}$. -/
def TwoChannelPolicy.activationBayesAccuracy [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒵L]
    [Fintype 𝒴] [Nonempty 𝒴] (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) : ℝ :=
  ∑ x : 𝒳, ∑ zT : 𝒵T, ∑ zL : 𝒵L,
    (π₂.xztPMF (x, zT)).toReal * (π₂.latentKernel x zT zL).toReal *
      (π₂.activationBayesMonitor g x zT zL
        (pmfArgmax (π₂.activationBayesMonitor g x zT zL))).toReal

/-- Formula unfolding `TwoChannelPolicy.activationBayesAccuracy`. -/
theorem TwoChannelPolicy.activationBayesAccuracy_def [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒵L]
    [Fintype 𝒴] [Nonempty 𝒴] (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    π₂.activationBayesAccuracy g = ∑ x : 𝒳, ∑ zT : 𝒵T, ∑ zL : 𝒵L,
      (π₂.xztPMF (x, zT)).toReal * (π₂.latentKernel x zT zL).toReal *
        (π₂.activationBayesMonitor g x zT zL
          (pmfArgmax (π₂.activationBayesMonitor g x zT zL))).toReal := by rfl

/-- Prompt projection on the two-channel joint space. -/
def rvX2 (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : 𝒳 := ω.1

/-- Unfolding `rvX2`. -/
theorem rvX2_def (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : rvX2 ω = ω.1 := by rfl

/-- Textual-CoT projection on the two-channel joint space. -/
def rvZT (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : 𝒵T := ω.2.1

/-- Unfolding `rvZT`. -/
theorem rvZT_def (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : rvZT ω = ω.2.1 := by rfl

/-- Latent-activation projection on the two-channel joint space. -/
def rvZL (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : 𝒵L := ω.2.2.1

/-- Unfolding `rvZL`. -/
theorem rvZL_def (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : rvZL ω = ω.2.2.1 := by rfl

/-- Label projection on the two-channel joint space. -/
def rvY2 (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : 𝒴 := ω.2.2.2.2

/-- Unfolding `rvY2`. -/
theorem rvY2_def (ω : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴) : rvY2 ω = ω.2.2.2.2 := by rfl

private lemma condMutualInfoRVReal_comp_eq_map' {Ω Ω' α β γ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {P : Measure Ω} {f : Ω → Ω'} (hf : Measurable f)
    {U : Ω' → α} (hU : Measurable U) {V : Ω' → β} (hV : Measurable V)
    {W : Ω' → γ} (hW : Measurable W) :
    condMutualInfoRVReal (fun ω ↦ U (f ω)) (fun ω ↦ V (f ω)) (fun ω ↦ W (f ω)) P =
      condMutualInfoRVReal U V W (P.map f) := by
  rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    condEntropyRVReal_def, Measure.map_map (hU.prodMk hW) hf, Measure.map_map (hV.prodMk hW) hf,
    Measure.map_map ((hU.prodMk hV).prodMk hW) hf]
  rfl

private lemma map_twoChannel_triple (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪)
    (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (π₂.jointPMF g).map (fun ω ↦ ((rvX2 ω, rvZT ω), rvZL ω, rvY2 ω)) =
      tripleJointPMF π₂.xztPMF (fun xz ↦ π₂.latentKernel xz.1 xz.2)
        (fun xz zL ↦ π₂.activationBayesMonitor g xz.1 xz.2 zL) := by
  classical
  ext ⟨⟨x, zT⟩, zL, y⟩
  let e : (𝒳 × 𝒵T × 𝒵L × 𝒴) × 𝒪 ≃ 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴 :=
    ⟨fun ⟨⟨x', zT', zL', y'⟩, o⟩ ↦ (x', zT', zL', o, y'),
     fun ⟨x', zT', zL', o, y'⟩ ↦ (⟨x', zT', zL', y'⟩, o),
     fun ⟨⟨_, _, _, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _, _, _⟩ ↦ rfl⟩
  rw [PMF.map_apply, tripleJointPMF_apply, ← e.tsum_eq, ENNReal.tsum_prod',
    tsum_eq_single (x, zT, zL, y)]
  · simp only [e, rvX2_def, rvZT_def, rvZL_def, rvY2_def]
    simp [ENNReal.tsum_mul_left, TwoChannelPolicy.activationBayesMonitor_def, PMF.bind_apply,
      mul_assoc]
  · intro t ht
    rw [ENNReal.tsum_eq_zero]
    intro o
    have hne : ((x, zT), zL, y) ≠ ((rvX2 (e (t, o)), rvZT (e (t, o))),
        rvZL (e (t, o)), rvY2 (e (t, o))) := by
      intro heq
      apply ht
      rcases t with ⟨x', zT', zL', y'⟩
      simp only [e, rvX2_def, rvZT_def, rvZL_def, rvY2_def, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      rfl
    simp [hne]

private lemma twoChannel_activation_sum_eq_ciSup [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒵L]
    [Fintype 𝒴] [Nonempty 𝒴] (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (∑ xz : 𝒳 × 𝒵T, ∑ zL : 𝒵L, (π₂.xztPMF xz).toReal *
        (π₂.latentKernel xz.1 xz.2 zL).toReal *
          ⨆ y : 𝒴, (π₂.activationBayesMonitor g xz.1 xz.2 zL y).toReal) =
      π₂.activationBayesAccuracy g := by
  rw [TwoChannelPolicy.activationBayesAccuracy_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun zT _ ↦
    Finset.sum_congr rfl fun zL _ ↦ ?_
  rw [apply_pmfArgmax_eq_ciSup]

private lemma twoChannel_cot_sum_eq_ciSup [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒴] [Nonempty 𝒴]
    (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    (∑ xz : 𝒳 × 𝒵T, (π₂.xztPMF xz).toReal * ⨆ y : 𝒴, ((π₂.latentKernel xz.1 xz.2).bind
        (fun zL ↦ π₂.activationBayesMonitor g xz.1 xz.2 zL) y).toReal) =
      π₂.cotChannelBayesAccuracy g := by
  rw [TwoChannelPolicy.cotChannelBayesAccuracy_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun zT _ ↦ ?_
  rw [apply_pmfArgmax_eq_ciSup, TwoChannelPolicy.cotChannelBayesMonitor_def]

/-- **Lower bound for activation vs. textual-CoT monitor**:
$0 \le \mathrm{Acc}^\star_{T, L} - \mathrm{Acc}^\star_T$. -/
theorem bayesGap_activation_cot_nonneg [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒵L] [Fintype 𝒴]
    [Nonempty 𝒴] (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    0 ≤ π₂.activationBayesAccuracy g - π₂.cotChannelBayesAccuracy g := by
  have h := bayesAccuracyGap_nonneg π₂.xztPMF (fun xz ↦ π₂.latentKernel xz.1 xz.2)
    (fun xz zL ↦ π₂.activationBayesMonitor g xz.1 xz.2 zL)
  simpa only [twoChannel_activation_sum_eq_ciSup, twoChannel_cot_sum_eq_ciSup] using h

/-- **Upper bound for activation vs. textual-CoT monitor**:
$\mathrm{Acc}^\star_{T, L} - \mathrm{Acc}^\star_T \le \sqrt{2\,I(Y; Z_L \mid X, Z_T)}$. -/
theorem bayesGap_activation_cot_le_sqrt_two_cmi
    [Fintype 𝒳] [Fintype 𝒵T] [Fintype 𝒵L] [Fintype 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
    [MeasurableSpace 𝒵T] [MeasurableSingletonClass 𝒵T]
    [MeasurableSpace 𝒵L] [MeasurableSingletonClass 𝒵L]
    [MeasurableSpace 𝒪]
    [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    (π₂ : TwoChannelPolicy 𝒳 𝒵T 𝒵L 𝒪) (g : OutputMonitor 𝒪 𝒳 𝒴) :
    π₂.activationBayesAccuracy g - π₂.cotChannelBayesAccuracy g ≤
      Real.sqrt (2 * condMutualInfoRVReal rvY2 rvZL (fun ω ↦ (rvX2 ω, rvZT ω))
        (π₂.jointPMF g).toMeasure) := by
  have h := bayesAccuracyGap_le_sqrt_two_cmi π₂.xztPMF (fun xz ↦ π₂.latentKernel xz.1 xz.2)
    (fun xz zL ↦ π₂.activationBayesMonitor g xz.1 xz.2 zL)
  have hcmi : condMutualInfoRVReal (fun ω : (𝒳 × 𝒵T) × 𝒵L × 𝒴 ↦ ω.2.2) (fun ω ↦ ω.2.1)
      (fun ω ↦ ω.1) (tripleJointPMF π₂.xztPMF (fun xz ↦ π₂.latentKernel xz.1 xz.2)
        (fun xz zL ↦ π₂.activationBayesMonitor g xz.1 xz.2 zL)).toMeasure =
      condMutualInfoRVReal rvY2 rvZL (fun ω ↦ (rvX2 ω, rvZT ω)) (π₂.jointPMF g).toMeasure := by
    let f : 𝒳 × 𝒵T × 𝒵L × 𝒪 × 𝒴 → (𝒳 × 𝒵T) × 𝒵L × 𝒴 :=
      fun ω ↦ ((rvX2 ω, rvZT ω), rvZL ω, rvY2 ω)
    have hf : Measurable f := by
      simp only [f, funext rvX2_def, funext rvZT_def, funext rvZL_def, funext rvY2_def]
      fun_prop
    rw [← map_twoChannel_triple π₂ g, ← PMF.toMeasure_map _ _ hf,
      ← condMutualInfoRVReal_comp_eq_map' hf (measurable_of_countable _)
        (measurable_of_countable _) (measurable_of_countable _)]
  simpa only [twoChannel_activation_sum_eq_ciSup, twoChannel_cot_sum_eq_ciSup, hcmi] using h

end TwoChannelActivation

end Papers.arxiv_2602_18297

end
