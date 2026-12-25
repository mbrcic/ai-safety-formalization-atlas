module

public import PaperLib.Statistics.InferentialModel.Calibration
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Randomized Hypothesis Testing, the Neyman–Pearson Lemma, and Confidence Duality

This module formalizes binary randomized hypothesis testing, the Neyman–Pearson fundamental lemma,
Kraft and Le Cam's total-variation identity for the minimum sum of Type I and Type II error
probabilities, Karlin and Rubin's monotone likelihood ratio theorem for composite one-sided
hypotheses, and Lehmann and Romano's duality between nonrandomized acceptance regions and
$(1 - \alpha)$-confidence regions:

1. **Randomized tests, power, likelihood-ratio thresholds, and optimality**:
   `ProbabilityTheory.IsRandomizedTest`, `ProbabilityTheory.testPower`,
   `ProbabilityTheory.IsMostPowerfulTest`, `ProbabilityTheory.IsUMPTest`,
   `ProbabilityTheory.npLikelihoodRatio`, `ProbabilityTheory.npTest`, and
   `ProbabilityTheory.npSingularTest`.
2. **The Neyman–Pearson fundamental lemma**: excess-power inequality, optimality, and
   $(P_0 + P_1)$-almost-everywhere uniqueness for finite measures, paired with constructive
   lower-quantile existence (`MeasureTheory.Measure.quantile`) of exact-size most powerful
   randomized tests at every significance level $\alpha \in [0, 1]$ for probability measures.
3. **Kraft–Le Cam total-variation minimax error identity**: the unit-threshold rule
   $\varphi^{\mathrm{NP}}_{1, 0}$ minimizes the sum of Type I and Type II error probabilities over
   all randomized tests, with minimum value
   $\int \min(p_0, p_1)\,d(P_0 + P_1) = 1 - \frac{1}{2}\,\mathrm{tvDist}(P_0, P_1)$.
4. **Monotone likelihood ratio power monotonicity and the Karlin–Rubin theorem**:
   `ProbabilityTheory.HasMonotoneLikelihoodRatio`, `ProbabilityTheory.statThresholdTest`,
   excess-power inequality, monotonicity of the power function on preordered parameter spaces, a
   `Measure.withDensity` representation bridge, and uniform optimality for one-sided hypotheses.
5. **Lehmann–Romano acceptance/confidence-region duality**:
   `ProbabilityTheory.dualConfidenceRegion`, `ProbabilityTheory.dualAcceptanceFamily`, exact
   round-trip identities, and equivalence between `ProbabilityTheory.IsConfidenceRegion` coverage at
   level $1 - \alpha$ and level-$\alpha$ size control of the indicator rejection tests.

## Main declarations

- `ProbabilityTheory.IsRandomizedTest`, `ProbabilityTheory.testPower`,
  `ProbabilityTheory.IsMostPowerfulTest`, `ProbabilityTheory.IsUMPTest`: randomized critical
  functions, rejection probabilities, simple most powerful tests, and uniformly most powerful tests.
- `ProbabilityTheory.npLikelihoodRatio`, `ProbabilityTheory.npTest`,
  `ProbabilityTheory.npSingularTest`, `ProbabilityTheory.npQuantileThreshold`,
  `ProbabilityTheory.npQuantileWeight`: Radon–Nikodym likelihood ratios, Neyman–Pearson threshold
  tests, singular-support tests, and lower-quantile threshold/tie-breaking constructions.
- `ProbabilityTheory.npTest_excess_power_le`, `ProbabilityTheory.isMostPowerfulTest_npTest`,
  `ProbabilityTheory.testPower_eq_and_ae_eq_of_npTest`,
  `ProbabilityTheory.isMostPowerfulTest_npTest_npQuantile`,
  `ProbabilityTheory.exists_isMostPowerfulTest_and_testPower_eq`: Neyman–Pearson optimality,
  almost-everywhere uniqueness, and exact-size quantile existence on $[0, 1]$.
- `ProbabilityTheory.isLeast_errorSum_npTest_one_zero`,
  `ProbabilityTheory.errorSum_npTest_one_zero_eq_integral_min`,
  `ProbabilityTheory.errorSum_npTest_one_zero_eq_one_sub_half_tvDist`: Kraft–Le Cam minimum error
  sum identities.
- `ProbabilityTheory.HasMonotoneLikelihoodRatio`, `ProbabilityTheory.statThresholdTest`,
  `ProbabilityTheory.statThresholdTest_excess_power_le`,
  `ProbabilityTheory.monotone_testPower_statThresholdTest`,
  `ProbabilityTheory.isUMPTest_statThresholdTest`: monotone likelihood ratios and Karlin–Rubin
  one-sided uniformly most powerful tests.
- `ProbabilityTheory.dualConfidenceRegion`, `ProbabilityTheory.dualAcceptanceFamily`,
  `ProbabilityTheory.isConfidenceRegion_dualConfidenceRegion_iff`: Lehmann–Romano confidence-region
  duality.

## References

* Weizhen Wang, *A Unified Approach for Constructing Confidence Intervals and Hypothesis Tests
  Using h-function*, arXiv:2108.11578 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

/-! ### Randomized tests, power, optimality, and Neyman–Pearson threshold functions -/

section Definitions

/-- A measurable function $\varphi : X \to \mathbb{R}$ is a randomized hypothesis test if
$0 \le \varphi(x) \le 1$ for every $x \in X$. -/
def IsRandomizedTest {X : Type*} [MeasurableSpace X] (φ : X → ℝ) : Prop :=
  Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1

/-- Definitional unfolding of `ProbabilityTheory.IsRandomizedTest`. -/
lemma isRandomizedTest_def {X : Type*} [MeasurableSpace X] (φ : X → ℝ) :
    IsRandomizedTest φ = (Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1) := (rfl)

/-- Equivalence characterization of `ProbabilityTheory.IsRandomizedTest`. -/
@[simp, grind =] lemma isRandomizedTest_iff {X : Type*} [MeasurableSpace X] {φ : X → ℝ} :
    IsRandomizedTest φ ↔ Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1 := (Iff.rfl)

/-- A randomized test is measurable. -/
lemma IsRandomizedTest.measurable {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) : Measurable φ := hφ.1

/-- Every value of a randomized test lies in $[0, 1]$. -/
lemma IsRandomizedTest.mem_Icc {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : φ x ∈ Icc (0 : ℝ) 1 := hφ.2 x

/-- Every value of a randomized test is nonnegative. -/
lemma IsRandomizedTest.nonneg {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : 0 ≤ φ x := (hφ.2 x).1

/-- Every value of a randomized test is at most $1$. -/
lemma IsRandomizedTest.le_one {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (x : X) : φ x ≤ 1 := (hφ.2 x).2

/-- A constant function taking values in $[0, 1]$ is a randomized test. -/
lemma isRandomizedTest_const {X : Type*} [MeasurableSpace X] {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (fun _ : X ↦ c) := ⟨measurable_const, fun _ ↦ hc⟩

/-- The `{0, 1}`-valued indicator of any measurable event is a randomized test. -/
lemma isRandomizedTest_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) : IsRandomizedTest (s.indicator (1 : X → ℝ)) :=
  ⟨measurable_const.indicator hs, fun x ↦ by by_cases hx : x ∈ s <;> simp [hx]⟩

/-- The power (rejection probability) $\beta_\varphi(\mu) = \int_X \varphi(x)\,d\mu(x)$ of a test
function $\varphi : X \to \mathbb{R}$ under a measure $\mu$ on $X$. -/
noncomputable def testPower {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (μ : Measure X) : ℝ :=
  ∫ x, φ x ∂μ

/-- Integral unfolding of `ProbabilityTheory.testPower`. -/
lemma testPower_def {X : Type*} [MeasurableSpace X] (φ : X → ℝ) (μ : Measure X) :
    testPower φ μ = ∫ x, φ x ∂μ := (rfl)

/-- The zero test has zero power under any measure. -/
@[simp, grind =] lemma testPower_zero_left {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    testPower 0 μ = 0 := by simp [testPower_def]

/-- Any test has zero power under the zero measure. -/
@[simp, grind =] lemma testPower_zero_right {X : Type*} [MeasurableSpace X] (φ : X → ℝ) :
    testPower φ (0 : Measure X) = 0 := by simp [testPower_def]

/-- The power of a constant function $c \in \mathbb{R}$ under $\mu$ equals
$c \cdot \mu^{\mathrm{r}}(X)$. -/
lemma testPower_const {X : Type*} [MeasurableSpace X] (c : ℝ) (μ : Measure X) :
    testPower (fun _ ↦ c) μ = c * μ.real univ := by
  rw [testPower_def, integral_const, smul_eq_mul, mul_comm]

/-- The power of `Function.const X c` under $\mu$ equals $c \cdot \mu^{\mathrm{r}}(X)$. -/
@[simp, grind =] lemma testPower_function_const {X : Type*} [MeasurableSpace X]
    (c : ℝ) (μ : Measure X) : testPower (Function.const X c) μ = c * μ.real univ :=
  testPower_const c μ

/-- The identically-one test has power $\mu^{\mathrm{r}}(X)$. -/
@[simp, grind =] lemma testPower_one_left {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    testPower 1 μ = μ.real univ := by
  change testPower (fun _ ↦ 1) μ = μ.real univ; simpa using testPower_const 1 μ

/-- The power of the indicator of a measurable set $s$ equals $\mu^{\mathrm{r}}(s)$. -/
@[simp, grind =] lemma testPower_indicator_one {X : Type*} [MeasurableSpace X] {s : Set X}
    (hs : MeasurableSet s) (μ : Measure X) : testPower (s.indicator 1) μ = μ.real s := by
  rw [testPower_def, integral_indicator_one hs]

/-- Every randomized test is integrable with respect to any finite measure. -/
lemma IsRandomizedTest.integrable {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsFiniteMeasure μ] : Integrable φ μ :=
  Integrable.of_mem_Icc 0 1 hφ.measurable.aemeasurable (ae_of_all μ hφ.mem_Icc)

/-- The power of any randomized test under any measure is nonnegative. -/
lemma IsRandomizedTest.testPower_nonneg {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) : 0 ≤ testPower φ μ := integral_nonneg hφ.nonneg

/-- The power of any randomized test under a probability measure is at most $1$. -/
lemma IsRandomizedTest.testPower_le_one {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsProbabilityMeasure μ] : testPower φ μ ≤ 1 :=
  (integral_mono (hφ.integrable μ) (integrable_const 1) hφ.le_one).trans_eq (by simp)

/-- The power of any randomized test under a probability measure lies in $[0, 1]$. -/
lemma IsRandomizedTest.testPower_mem_Icc {X : Type*} [MeasurableSpace X] {φ : X → ℝ}
    (hφ : IsRandomizedTest φ) (μ : Measure X) [IsProbabilityMeasure μ] :
    testPower φ μ ∈ Icc (0 : ℝ) 1 := ⟨hφ.testPower_nonneg μ, hφ.testPower_le_one μ⟩

/-- A randomized test $\varphi^*$ is most powerful at level $\alpha \in \mathbb{R}$ for testing
$P_0$ against $P_1$ if $\beta_{\varphi^*}(P_0) \le \alpha$ and $\beta_\varphi(P_1) \le
\beta_{\varphi^*}(P_1)$ for every randomized test $\varphi$ satisfying
$\beta_\varphi(P_0) \le \alpha$. -/
def IsMostPowerfulTest {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) (φStar : X → ℝ) : Prop :=
  IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
    ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁

/-- Definitional unfolding of `ProbabilityTheory.IsMostPowerfulTest`. -/
lemma isMostPowerfulTest_def {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) (φStar : X → ℝ) :
    IsMostPowerfulTest P₀ P₁ α φStar = (IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁) := (rfl)

/-- Equivalence characterization of `ProbabilityTheory.IsMostPowerfulTest`. -/
@[simp, grind =] lemma isMostPowerfulTest_iff {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} {α : ℝ} {φStar : X → ℝ} :
    IsMostPowerfulTest P₀ P₁ α φStar ↔ IsRandomizedTest φStar ∧ testPower φStar P₀ ≤ α ∧
      ∀ φ, IsRandomizedTest φ → testPower φ P₀ ≤ α → testPower φ P₁ ≤ testPower φStar P₁ :=
  (Iff.rfl)

/-- A randomized test $\varphi^*$ is uniformly most powerful ($\mathrm{UMP}$) at level
$\alpha \in \mathbb{R}$ for testing $\Theta_0 \subseteq \Theta$ against $\Theta_1 \subseteq \Theta$
under $(P_\theta)_{\theta \in \Theta}$ if $\beta_{\varphi^*}(P_\theta) \le \alpha$ for all
$\theta \in \Theta_0$ and $\beta_\varphi(P_{\theta_1}) \le \beta_{\varphi^*}(P_{\theta_1})$ for
every $\theta_1 \in \Theta_1$ and every randomized test $\varphi$ satisfying
$\beta_\varphi(P_\theta) \le \alpha$ for all $\theta \in \Theta_0$. -/
def IsUMPTest {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (Θ₀ Θ₁ : Set Θ) (α : ℝ) (φStar : X → ℝ) : Prop :=
  IsRandomizedTest φStar ∧ (∀ θ ∈ Θ₀, testPower φStar (P θ) ≤ α) ∧
    ∀ φ, IsRandomizedTest φ → (∀ θ ∈ Θ₀, testPower φ (P θ) ≤ α) →
      ∀ θ₁ ∈ Θ₁, testPower φ (P θ₁) ≤ testPower φStar (P θ₁)

/-- Definitional unfolding of `ProbabilityTheory.IsUMPTest`. -/
lemma isUMPTest_def {Θ X : Type*} [MeasurableSpace X]
    (P : Θ → Measure X) (Θ₀ Θ₁ : Set Θ) (α : ℝ) (φStar : X → ℝ) :
    IsUMPTest P Θ₀ Θ₁ α φStar = (IsRandomizedTest φStar ∧ (∀ θ ∈ Θ₀, testPower φStar (P θ) ≤ α) ∧
      ∀ φ, IsRandomizedTest φ → (∀ θ ∈ Θ₀, testPower φ (P θ) ≤ α) →
        ∀ θ₁ ∈ Θ₁, testPower φ (P θ₁) ≤ testPower φStar (P θ₁)) := (rfl)

/-- Equivalence characterization of `ProbabilityTheory.IsUMPTest`. -/
@[simp, grind =] lemma isUMPTest_iff {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {Θ₀ Θ₁ : Set Θ} {α : ℝ} {φStar : X → ℝ} :
    IsUMPTest P Θ₀ Θ₁ α φStar ↔ IsRandomizedTest φStar ∧ (∀ θ ∈ Θ₀, testPower φStar (P θ) ≤ α) ∧
      ∀ φ, IsRandomizedTest φ → (∀ θ ∈ Θ₀, testPower φ (P θ) ≤ α) →
        ∀ θ₁ ∈ Θ₁, testPower φ (P θ₁) ≤ testPower φStar (P θ₁) := (Iff.rfl)

/-- Uniformly most powerful testing between singleton hypotheses reduces to simple most powerful
testing. -/
lemma isUMPTest_singleton_iff {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} {θ₀ θ₁ : Θ} {α : ℝ} {φStar : X → ℝ} :
    IsUMPTest P {θ₀} {θ₁} α φStar ↔ IsMostPowerfulTest (P θ₀) (P θ₁) α φStar := by simp

/-- The Radon–Nikodym likelihood ratio $L(x) = p_1(x) / p_0(x)$ on $\{p_0 > 0\}$ (and $0$ on
$\{p_0 = 0\}$), where $p_i(x)$ is the real Radon–Nikodym density of $P_i$ with respect to
$P_0 + P_1$. -/
noncomputable def npLikelihoodRatio {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (x : X) : ℝ :=
  if 0 < (P₀.rnDeriv (P₀ + P₁) x).toReal then
    (P₁.rnDeriv (P₀ + P₁) x).toReal / (P₀.rnDeriv (P₀ + P₁) x).toReal
  else 0

/-- Definitional unfolding of `ProbabilityTheory.npLikelihoodRatio`. -/
lemma npLikelihoodRatio_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    npLikelihoodRatio P₀ P₁ = fun x ↦ if 0 < (P₀.rnDeriv (P₀ + P₁) x).toReal then
      (P₁.rnDeriv (P₀ + P₁) x).toReal / (P₀.rnDeriv (P₀ + P₁) x).toReal else 0 := (rfl)

/-- Evaluation formula for `ProbabilityTheory.npLikelihoodRatio` at a point `x`. -/
@[simp, grind =] lemma npLikelihoodRatio_apply {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (x : X) :
    npLikelihoodRatio P₀ P₁ x = if 0 < (P₀.rnDeriv (P₀ + P₁) x).toReal then
      (P₁.rnDeriv (P₀ + P₁) x).toReal / (P₀.rnDeriv (P₀ + P₁) x).toReal else 0 := (rfl)

/-- The Neyman–Pearson threshold function $\varphi^{\mathrm{NP}}_{k, \gamma} : X \to \mathbb{R}$
with threshold $k \in \mathbb{R}$ and tie-breaking weight $\gamma \in \mathbb{R}$ relative to the
real Radon–Nikodym densities $p_0, p_1$ of $P_0, P_1$ against $P_0 + P_1$. -/
noncomputable def npTest {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (k γ : ℝ) (x : X) : ℝ :=
  if k * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1
  else if k * (P₀.rnDeriv (P₀ + P₁) x).toReal = (P₁.rnDeriv (P₀ + P₁) x).toReal then γ else 0

/-- Definitional unfolding of `ProbabilityTheory.npTest`. -/
lemma npTest_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (k γ : ℝ) :
    npTest P₀ P₁ k γ = fun x ↦
      if k * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1
      else if k * (P₀.rnDeriv (P₀ + P₁) x).toReal = (P₁.rnDeriv (P₀ + P₁) x).toReal then γ
      else 0 := (rfl)

/-- Evaluation formula for `ProbabilityTheory.npTest` at a point `x`. -/
@[simp, grind =] lemma npTest_apply {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (k γ : ℝ) (x : X) :
    npTest P₀ P₁ k γ x =
      if k * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1
      else if k * (P₀.rnDeriv (P₀ + P₁) x).toReal = (P₁.rnDeriv (P₀ + P₁) x).toReal then γ
      else 0 := (rfl)

/-- The singular-support test $\varphi^{\mathrm{sing}}(x) = \mathbf{1}_{\{p_0(x) = 0 \wedge
p_1(x) > 0\}}$ rejecting where $P_0$ has zero density and $P_1$ has strictly positive density
against $P_0 + P_1$. -/
noncomputable def npSingularTest {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (x : X) : ℝ :=
  if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0

/-- Definitional unfolding of `ProbabilityTheory.npSingularTest`. -/
lemma npSingularTest_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    npSingularTest P₀ P₁ = fun x ↦
      if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0 :=
  (rfl)

/-- Evaluation formula for `ProbabilityTheory.npSingularTest` at a point `x`. -/
@[simp, grind =] lemma npSingularTest_apply {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (x : X) :
    npSingularTest P₀ P₁ x =
      if (P₀.rnDeriv (P₀ + P₁) x).toReal = 0 ∧ 0 < (P₁.rnDeriv (P₀ + P₁) x).toReal then 1 else 0 :=
  (rfl)

end Definitions

/-! ### The Neyman–Pearson fundamental lemma -/

section NeymanPearson

section ArbitraryMeasures
variable {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)

private lemma ac_add_right : P₀ ≪ P₀ + P₁ := Measure.AbsolutelyContinuous.rfl.add_right P₁

private lemma ac_add_left : P₁ ≪ P₀ + P₁ := by
  rw [add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right P₀

/-- Measurability of the Radon–Nikodym likelihood ratio `npLikelihoodRatio P₀ P₁`. -/
lemma measurable_npLikelihoodRatio : Measurable (npLikelihoodRatio P₀ P₁) := by
  have hm0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
  have hm1 := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  exact Measurable.ite (measurableSet_lt measurable_const hm0) (hm1.div hm0) measurable_const

/-- Nonnegativity of `npLikelihoodRatio P₀ P₁`. -/
lemma npLikelihoodRatio_nonneg (x : X) : 0 ≤ npLikelihoodRatio P₀ P₁ x := by
  rw [npLikelihoodRatio_apply]
  split_ifs with h
  · exact div_nonneg ENNReal.toReal_nonneg h.le
  · exact le_rfl

/-- For every threshold $k \in \mathbb{R}$ and tie-breaking weight $\gamma \in [0, 1]$, the
Neyman–Pearson threshold function `npTest P₀ P₁ k γ` is a randomized test. -/
theorem isRandomizedTest_npTest (k : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (npTest P₀ P₁ k γ) := by
  have hm0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
  have hm1 := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  refine ⟨Measurable.ite (measurableSet_lt (measurable_const.mul hm0) hm1) measurable_const
    (Measurable.ite (measurableSet_eq_fun (measurable_const.mul hm0) hm1)
      measurable_const measurable_const), fun x ↦ ?_⟩
  rw [npTest_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hγ
  · exact ⟨le_rfl, zero_le_one⟩

/-- The singular-support test `npSingularTest P₀ P₁` is a randomized test. -/
theorem isRandomizedTest_npSingularTest : IsRandomizedTest (npSingularTest P₀ P₁) := by
  have hm0 := (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
  have hm1 := (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  refine ⟨Measurable.ite ((measurableSet_eq_fun hm0 measurable_const).inter
      (measurableSet_lt measurable_const hm1)) measurable_const measurable_const, fun x ↦ ?_⟩
  rw [npSingularTest_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- At threshold $k = 0$ and tie-breaking weight $\gamma = 1$, `npTest P₀ P₁ 0 1` is identically
equal to $1$. -/
lemma npTest_zero_one_apply (x : X) : npTest P₀ P₁ 0 1 x = 1 := by
  rw [npTest_apply]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (P₁.rnDeriv (P₀ + P₁) x).toReal) with h1 | h1
  · simp [← h1]
  · simp [h1]

private lemma npTest_pointwise_mul_nonneg {k γ : ℝ} {φ : X → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (x : X) : 0 ≤ (npTest P₀ P₁ k γ x - φ x) *
      ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) := by
  rw [npTest_apply]
  by_cases hlt : k * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal
  · rw [if_pos hlt]; exact mul_nonneg (sub_nonneg.mpr (hφ x).2) (sub_nonneg.mpr hlt.le)
  · rw [if_neg hlt]
    by_cases heq : k * (P₀.rnDeriv (P₀ + P₁) x).toReal = (P₁.rnDeriv (P₀ + P₁) x).toReal
    · rw [if_pos heq, heq, sub_self, mul_zero]
    · rw [if_neg heq, zero_sub]
      have hgt := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ x).1) (sub_nonpos.mpr hgt.le)

end ArbitraryMeasures

section FiniteMeasures
variable {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
  [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]

private lemma integrable_mul_rnDeriv_left {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun x ↦ φ x * (P₀.rnDeriv (P₀ + P₁) x).toReal) (P₀ + P₁) :=
  ((integrable_toReal_rnDeriv_mul_iff (ac_add_right P₀ P₁)).2 (hφ.integrable P₀)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma integrable_mul_rnDeriv_right {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    Integrable (fun x ↦ φ x * (P₁.rnDeriv (P₀ + P₁) x).toReal) (P₀ + P₁) :=
  ((integrable_toReal_rnDeriv_mul_iff (ac_add_left P₀ P₁)).2 (hφ.integrable P₁)).congr
    (ae_of_all _ fun _ ↦ mul_comm _ _)

private lemma testPower_eq_integral_rnDeriv_left (φ : X → ℝ) :
    testPower φ P₀ = ∫ x, φ x * (P₀.rnDeriv (P₀ + P₁) x).toReal ∂(P₀ + P₁) := by
  rw [testPower_def, ← integral_toReal_rnDeriv_mul (ac_add_right P₀ P₁)]; congr 1 with x; ring

private lemma testPower_eq_integral_rnDeriv_right (φ : X → ℝ) :
    testPower φ P₁ = ∫ x, φ x * (P₁.rnDeriv (P₀ + P₁) x).toReal ∂(P₀ + P₁) := by
  rw [testPower_def, ← integral_toReal_rnDeriv_mul (ac_add_left P₀ P₁)]; congr 1 with x; ring

private lemma integral_npTest_gap_eq (k γ : ℝ) (hγ : γ ∈ Icc (0 : ℝ) 1)
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    ∫ x, (npTest P₀ P₁ k γ x - φ x) *
        ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁) =
      (testPower (npTest P₀ P₁ k γ) P₁ - testPower φ P₁) -
        k * (testPower (npTest P₀ P₁ k γ) P₀ - testPower φ P₀) := by
  have hnp := isRandomizedTest_npTest P₀ P₁ k hγ
  have hi1_np := integrable_mul_rnDeriv_right P₀ P₁ hnp
  have hi1_φ := integrable_mul_rnDeriv_right P₀ P₁ hφ
  have hi0_np := integrable_mul_rnDeriv_left P₀ P₁ hnp
  have hi0_φ := integrable_mul_rnDeriv_left P₀ P₁ hφ
  calc
    ∫ x, (npTest P₀ P₁ k γ x - φ x) *
        ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁)
      = ∫ x, ((npTest P₀ P₁ k γ x * (P₁.rnDeriv (P₀ + P₁) x).toReal -
            φ x * (P₁.rnDeriv (P₀ + P₁) x).toReal) -
          k * (npTest P₀ P₁ k γ x * (P₀.rnDeriv (P₀ + P₁) x).toReal -
            φ x * (P₀.rnDeriv (P₀ + P₁) x).toReal)) ∂(P₀ + P₁) := by congr 1 with x; ring
    _ = (∫ x, (npTest P₀ P₁ k γ x * (P₁.rnDeriv (P₀ + P₁) x).toReal -
            φ x * (P₁.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁)) -
          ∫ x, k * (npTest P₀ P₁ k γ x * (P₀.rnDeriv (P₀ + P₁) x).toReal -
            φ x * (P₀.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁) :=
          integral_sub (hi1_np.sub hi1_φ) ((hi0_np.sub hi0_φ).const_mul k)
    _ = (testPower (npTest P₀ P₁ k γ) P₁ - testPower φ P₁) -
          k * (testPower (npTest P₀ P₁ k γ) P₀ - testPower φ P₀) := by
          rw [integral_sub hi1_np hi1_φ, integral_const_mul, integral_sub hi0_np hi0_φ,
            ← testPower_eq_integral_rnDeriv_right P₀ P₁,
            ← testPower_eq_integral_rnDeriv_right P₀ P₁,
            ← testPower_eq_integral_rnDeriv_left P₀ P₁,
            ← testPower_eq_integral_rnDeriv_left P₀ P₁]

/-- **Neyman–Pearson Excess-Power Inequality**: for finite measures $P_0, P_1$, any threshold
$k \in \mathbb{R}$, any tie-breaking weight $\gamma \in [0, 1]$, and any randomized test $\varphi$,
$k(\beta_{\varphi^*}(P_0) - \beta_\varphi(P_0)) \le \beta_{\varphi^*}(P_1) - \beta_\varphi(P_1)$
for $\varphi^* = \varphi^{\mathrm{NP}}_{k, \gamma}$. -/
theorem npTest_excess_power_le (k : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1)
    {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    k * (testPower (npTest P₀ P₁ k γ) P₀ - testPower φ P₀) ≤
      testPower (npTest P₀ P₁ k γ) P₁ - testPower φ P₁ := by
  have hnonneg : 0 ≤ ∫ x, (npTest P₀ P₁ k γ x - φ x) *
      ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁) :=
    integral_nonneg (npTest_pointwise_mul_nonneg P₀ P₁ hφ.mem_Icc)
  rw [integral_npTest_gap_eq P₀ P₁ k γ hγ hφ] at hnonneg; linarith

/-- **Neyman–Pearson Optimality**: when $k \ge 0$ and $\gamma \in [0, 1]$, the threshold rule
$\varphi^{\mathrm{NP}}_{k, \gamma}$ is most powerful at its own Type I level
$\beta_{\varphi^{\mathrm{NP}}_{k, \gamma}}(P_0)$. -/
theorem isMostPowerfulTest_npTest {k γ : ℝ} (hk : 0 ≤ k) (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsMostPowerfulTest P₀ P₁ (testPower (npTest P₀ P₁ k γ) P₀) (npTest P₀ P₁ k γ) := by
  refine ⟨isRandomizedTest_npTest P₀ P₁ k hγ, le_rfl, fun φ hφ hle ↦ ?_⟩
  linarith [npTest_excess_power_le P₀ P₁ k hγ hφ, mul_nonneg hk (sub_nonneg.mpr hle)]

/-- **Neyman–Pearson Almost-Everywhere Uniqueness**: if $k > 0$, $\gamma \in [0, 1]$, and a
randomized test $\varphi$ satisfies $\beta_\varphi(P_0) \le \beta_{\varphi^*}(P_0)$ and
$\beta_\varphi(P_1) = \beta_{\varphi^*}(P_1)$ for $\varphi^* = \varphi^{\mathrm{NP}}_{k, \gamma}$,
then $\beta_\varphi(P_0) = \beta_{\varphi^*}(P_0)$ and
$(\varphi^*(x) - \varphi(x))(p_1(x) - k p_0(x)) = 0$ for $(P_0 + P_1)$-almost every $x$. -/
theorem testPower_eq_and_ae_eq_of_npTest {k γ : ℝ} (hk : 0 < k) (hγ : γ ∈ Icc (0 : ℝ) 1)
    {φ : X → ℝ} (hφ : IsRandomizedTest φ)
    (hP₀ : testPower φ P₀ ≤ testPower (npTest P₀ P₁ k γ) P₀)
    (hP₁ : testPower φ P₁ = testPower (npTest P₀ P₁ k γ) P₁) :
    testPower φ P₀ = testPower (npTest P₀ P₁ k γ) P₀ ∧
      ∀ᵐ x ∂(P₀ + P₁), (npTest P₀ P₁ k γ x - φ x) *
        ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal) = 0 := by
  have hex := npTest_excess_power_le P₀ P₁ k hγ hφ
  have hdiff_le : testPower (npTest P₀ P₁ k γ) P₀ - testPower φ P₀ ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith [hP₁]) hk
  have heq₀ : testPower φ P₀ = testPower (npTest P₀ P₁ k γ) P₀ := by linarith
  refine ⟨heq₀, ?_⟩
  let Δ : X → ℝ := fun x ↦ (npTest P₀ P₁ k γ x - φ x) *
    ((P₁.rnDeriv (P₀ + P₁) x).toReal - k * (P₀.rnDeriv (P₀ + P₁) x).toReal)
  have hnp := isRandomizedTest_npTest P₀ P₁ k hγ
  have hΔ_int : Integrable Δ (P₀ + P₁) := by
    refine (((integrable_mul_rnDeriv_right P₀ P₁ hnp).sub
      (integrable_mul_rnDeriv_right P₀ P₁ hφ)).sub
      (((integrable_mul_rnDeriv_left P₀ P₁ hnp).sub
        (integrable_mul_rnDeriv_left P₀ P₁ hφ)).const_mul k)).congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [Pi.sub_apply, Δ]; ring
  have hΔ_zero : ∫ x, Δ x ∂(P₀ + P₁) = 0 := by
    dsimp only [Δ]; rw [integral_npTest_gap_eq P₀ P₁ k γ hγ hφ, hP₁, heq₀]; ring
  exact (integral_eq_zero_iff_of_nonneg (npTest_pointwise_mul_nonneg P₀ P₁ hφ.mem_Icc)
    hΔ_int).1 hΔ_zero

private lemma ae_pos_toReal_rnDeriv_left : ∀ᵐ x ∂P₀, 0 < (P₀.rnDeriv (P₀ + P₁) x).toReal := by
  have hac := ac_add_right P₀ P₁
  filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (P₀.rnDeriv_lt_top (P₀ + P₁))] with x hx0 hxt
  exact ENNReal.toReal_pos hx0.ne' hxt.ne

/-- The singular-support test `npSingularTest P₀ P₁` has exact Type I size $0$ under $P_0$. -/
theorem testPower_npSingularTest_left : testPower (npSingularTest P₀ P₁) P₀ = 0 := by
  rw [testPower_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_pos_toReal_rnDeriv_left P₀ P₁] with x hx; simp [npSingularTest_apply, hx.ne']

/-- The singular-support test `npSingularTest P₀ P₁` is most powerful at level $\alpha = 0$. -/
theorem isMostPowerfulTest_npSingularTest :
    IsMostPowerfulTest P₀ P₁ 0 (npSingularTest P₀ P₁) := by
  have hsing := isRandomizedTest_npSingularTest P₀ P₁
  refine ⟨hsing, (testPower_npSingularTest_left P₀ P₁).le, fun φ hφ hφ0 ↦ ?_⟩
  have h0_eq : ∫ x, φ x ∂P₀ = 0 := le_antisymm hφ0 (integral_nonneg hφ.nonneg)
  have hφ_mul_zero : (fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal * φ x) =ᵐ[P₀ + P₁] 0 := by
    have hint_mul := (integrable_toReal_rnDeriv_mul_iff (ac_add_right P₀ P₁)).2 (hφ.integrable P₀)
    refine (integral_eq_zero_iff_of_nonneg
      (fun x ↦ mul_nonneg ENNReal.toReal_nonneg (hφ.nonneg x)) hint_mul).1 ?_
    rw [integral_toReal_rnDeriv_mul (ac_add_right P₀ P₁), h0_eq]
  have hac1 := ac_add_left P₀ P₁
  rw [testPower_def, testPower_def, ← integral_toReal_rnDeriv_mul hac1,
    ← integral_toReal_rnDeriv_mul hac1]
  refine integral_mono_ae ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hφ.integrable P₁))
    ((integrable_toReal_rnDeriv_mul_iff hac1).2 (hsing.integrable P₁)) ?_
  filter_upwards [hφ_mul_zero] with x hx
  dsimp only [Pi.zero_apply] at hx
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg : 0 ≤ (P₁.rnDeriv (P₀ + P₁) x).toReal) with h1 | h1
  · simp [← h1]
  · rcases eq_or_lt_of_le
        (ENNReal.toReal_nonneg : 0 ≤ (P₀.rnDeriv (P₀ + P₁) x).toReal) with h0 | h0
    · rw [npSingularTest_apply, if_pos ⟨h0.symm, h1⟩, mul_one]
      exact mul_le_of_le_one_right h1.le (hφ.le_one x)
    · rw [(mul_eq_zero.mp hx).resolve_left h0.ne', mul_zero, npSingularTest_apply,
        if_neg (fun h ↦ h0.ne' h.1), mul_zero]

end FiniteMeasures

section QuantileExistence

/-- The lower-quantile Neyman–Pearson threshold
$k_\alpha = q_{1 - \alpha}(P_0 \circ L^{-1})$ of the likelihood ratio law under $P_0$. -/
noncomputable def npQuantileThreshold {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  (P₀.map (npLikelihoodRatio P₀ P₁)).quantile (1 - α)

/-- Definitional unfolding of `ProbabilityTheory.npQuantileThreshold`. -/
lemma npQuantileThreshold_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (α : ℝ) :
    npQuantileThreshold P₀ P₁ α = (P₀.map (npLikelihoodRatio P₀ P₁)).quantile (1 - α) := (rfl)

/-- The Neyman–Pearson tie-breaking randomization weight $\gamma_\alpha \in [0, 1]$ associated with
the quantile threshold $k_\alpha = q_{1 - \alpha}(P_0 \circ L^{-1})$. -/
noncomputable def npQuantileWeight {X : Type*} [MeasurableSpace X]
    (P₀ P₁ : Measure X) (α : ℝ) : ℝ :=
  let μL := P₀.map (npLikelihoodRatio P₀ P₁)
  let k := npQuantileThreshold P₀ P₁ α
  if μL.real {k} = 0 then 0 else (α - μL.real (Ioi k)) / μL.real {k}

/-- Definitional unfolding of `ProbabilityTheory.npQuantileWeight`. -/
lemma npQuantileWeight_def {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (α : ℝ) :
    npQuantileWeight P₀ P₁ α =
      let μL := P₀.map (npLikelihoodRatio P₀ P₁)
      let k := npQuantileThreshold P₀ P₁ α
      if μL.real {k} = 0 then 0 else (α - μL.real (Ioi k)) / μL.real {k} := (rfl)

private lemma measureReal_quantile_tail_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    μ.real (Ioi (μ.quantile (1 - α))) ≤ α ∧
      α ≤ μ.real (Ioi (μ.quantile (1 - α))) + μ.real {μ.quantile (1 - α)} := by
  let k := μ.quantile (1 - α)
  have hIio := μ.measureReal_Iio_quantile_le (sub_pos.mpr hα.2)
  have hIic : 1 - α ≤ μ.real (Iic k) := by
    have h := μ.le_cdf_quantile (sub_lt_self 1 hα.1); rwa [cdf_eq_real] at h
  have hIoi : μ.real (Ioi k) ≤ α := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]; linarith
  have hIci_eq : μ.real (Ici k) = 1 - μ.real (Iio k) := by
    rw [← compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]
  have hIci_union : Ici k = {k} ∪ Ioi k := by ext y; simp [le_iff_eq_or_lt, eq_comm]
  have hIci_add : μ.real (Ici k) = μ.real {k} + μ.real (Ioi k) := by
    rw [hIci_union, measureReal_union (by simp) measurableSet_Ioi]
  exact ⟨hIoi, by linarith⟩

section NullProbabilityOnly
variable {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀]

/-- For every interior level $\alpha \in (0, 1)$, the quantile threshold
`npQuantileThreshold P₀ P₁ α` is nonnegative. -/
theorem npQuantileThreshold_nonneg {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    0 ≤ npQuantileThreshold P₀ P₁ α := by
  have hm := measurable_npLikelihoodRatio P₀ P₁
  have : IsProbabilityMeasure (P₀.map (npLikelihoodRatio P₀ P₁)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hae : ∀ᵐ u ∂P₀.map (npLikelihoodRatio P₀ P₁), u ∈ Ici (0 : ℝ) :=
    (ae_map_iff (p := (· ∈ Ici (0 : ℝ))) hm.aemeasurable measurableSet_Ici).2
      (ae_of_all P₀ (npLikelihoodRatio_nonneg P₀ P₁))
  exact ordConnected_Ici.quantile_mem hae (sub_pos.mpr hα.2) (sub_lt_self 1 hα.1)

/-- For every interior level $\alpha \in (0, 1)$, the tie-breaking weight `npQuantileWeight P₀ P₁ α`
lies in $[0, 1]$. -/
theorem npQuantileWeight_mem_Icc {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    npQuantileWeight P₀ P₁ α ∈ Icc (0 : ℝ) 1 := by
  have hm := measurable_npLikelihoodRatio P₀ P₁
  let μL := P₀.map (npLikelihoodRatio P₀ P₁)
  have : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨hIoi, hIci⟩ := measureReal_quantile_tail_bounds (μ := μL) hα
  rw [npQuantileWeight_def, npQuantileThreshold_def]; dsimp only
  split_ifs with hk0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hk_pos := lt_of_le_of_ne (measureReal_nonneg (μ := μL)) (Ne.symm hk0)
    exact ⟨div_nonneg (sub_nonneg.mpr hIoi) hk_pos.le, (div_le_one hk_pos).mpr (by linarith)⟩

/-- Under a probability measure $P_0$, the rule `npTest P₀ P₁ 0 1` has exact size $1$. -/
theorem testPower_npTest_zero_one : testPower (npTest P₀ P₁ 0 1) P₀ = 1 := by
  rw [funext (npTest_zero_one_apply P₀ P₁), testPower_const, probReal_univ, mul_one]

end NullProbabilityOnly

section BothProbabilities
variable {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

/-- For every $\alpha \in (0, 1)$, the quantile-calibrated Neyman–Pearson test achieves exact Type I
size $\alpha$ under $P_0$. -/
theorem testPower_npTest_npQuantile_eq {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    testPower (npTest P₀ P₁ (npQuantileThreshold P₀ P₁ α) (npQuantileWeight P₀ P₁ α)) P₀ = α := by
  have hm := measurable_npLikelihoodRatio P₀ P₁
  let μL := P₀.map (npLikelihoodRatio P₀ P₁)
  have : IsProbabilityMeasure μL :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  obtain ⟨hIoi, hIci⟩ := measureReal_quantile_tail_bounds (μ := μL) hα
  let k := npQuantileThreshold P₀ P₁ α
  let γ := npQuantileWeight P₀ P₁ α
  have hk_def : k = μL.quantile (1 - α) := rfl
  have hae_eq : npTest P₀ P₁ k γ =ᵐ[P₀]
      fun x ↦ (npLikelihoodRatio P₀ P₁ ⁻¹' Ioi k).indicator 1 x +
        γ * (npLikelihoodRatio P₀ P₁ ⁻¹' {k}).indicator 1 x := by
    filter_upwards [ae_pos_toReal_rnDeriv_left P₀ P₁] with x hx0
    have hL : npLikelihoodRatio P₀ P₁ x =
        (P₁.rnDeriv (P₀ + P₁) x).toReal / (P₀.rnDeriv (P₀ + P₁) x).toReal := by
      simp [npLikelihoodRatio_apply, hx0]
    have hlt_iff : k * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal ↔
        k < npLikelihoodRatio P₀ P₁ x := by rw [hL, lt_div_iff₀ hx0]
    have heq_iff : k * (P₀.rnDeriv (P₀ + P₁) x).toReal = (P₁.rnDeriv (P₀ + P₁) x).toReal ↔
        npLikelihoodRatio P₀ P₁ x = k := by rw [hL, div_eq_iff hx0.ne', eq_comm]
    rw [npTest_apply]
    by_cases h1 : k < npLikelihoodRatio P₀ P₁ x
    · have hnmem2 : x ∉ npLikelihoodRatio P₀ P₁ ⁻¹' {k} := by
        simpa [mem_preimage, mem_singleton_iff] using h1.ne'
      rw [if_pos (hlt_iff.mpr h1),
        indicator_of_mem (show x ∈ npLikelihoodRatio P₀ P₁ ⁻¹' Ioi k from h1),
        indicator_of_notMem hnmem2, Pi.one_apply, mul_zero, add_zero]
    · rw [if_neg (mt hlt_iff.mp h1),
        indicator_of_notMem (show x ∉ npLikelihoodRatio P₀ P₁ ⁻¹' Ioi k from h1), zero_add]
      by_cases h2 : npLikelihoodRatio P₀ P₁ x = k
      · rw [if_pos (heq_iff.mpr h2),
          indicator_of_mem (show x ∈ npLikelihoodRatio P₀ P₁ ⁻¹' {k} from h2), Pi.one_apply, mul_one]
      · rw [if_neg (mt heq_iff.mp h2),
          indicator_of_notMem (show x ∉ npLikelihoodRatio P₀ P₁ ⁻¹' {k} from h2), mul_zero]
  have hm_gt := hm (measurableSet_Ioi (a := k))
  have hm_eq := hm (measurableSet_singleton k)
  have hint_gt : Integrable ((npLikelihoodRatio P₀ P₁ ⁻¹' Ioi k).indicator (1 : X → ℝ)) P₀ :=
    (integrable_indicator_iff hm_gt).2 integrableOn_const
  have hint_eq : Integrable ((npLikelihoodRatio P₀ P₁ ⁻¹' {k}).indicator (1 : X → ℝ)) P₀ :=
    (integrable_indicator_iff hm_eq).2 integrableOn_const
  rw [testPower_def, integral_congr_ae hae_eq, integral_add hint_gt (hint_eq.const_mul γ),
    integral_const_mul, integral_indicator_one hm_gt, integral_indicator_one hm_eq,
    ← map_measureReal_apply hm measurableSet_Ioi,
    ← map_measureReal_apply hm (measurableSet_singleton k)]
  change μL.real (Ioi k) + γ * μL.real {k} = α
  dsimp only [γ, npQuantileWeight]
  change μL.real (Ioi k) +
      (if μL.real {k} = 0 then 0 else (α - μL.real (Ioi k)) / μL.real {k}) * μL.real {k} = α
  rw [← hk_def] at hIoi hIci
  split_ifs with hk0
  · rw [hk0] at hIci ⊢; linarith
  · rw [div_mul_cancel₀ _ hk0]; ring

/-- For every interior level $\alpha \in (0, 1)$, the quantile-calibrated Neyman–Pearson test is
most powerful at level $\alpha$. -/
theorem isMostPowerfulTest_npTest_npQuantile {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    IsMostPowerfulTest P₀ P₁ α
      (npTest P₀ P₁ (npQuantileThreshold P₀ P₁ α) (npQuantileWeight P₀ P₁ α)) := by
  have hmp := isMostPowerfulTest_npTest P₀ P₁ (npQuantileThreshold_nonneg P₀ P₁ hα)
    (npQuantileWeight_mem_Icc P₀ P₁ hα)
  rwa [testPower_npTest_npQuantile_eq P₀ P₁ hα] at hmp

/-- At level $\alpha = 1$, `npTest P₀ P₁ 0 1` is most powerful for testing $P_0$ against $P_1$. -/
theorem isMostPowerfulTest_npTest_zero_one : IsMostPowerfulTest P₀ P₁ 1 (npTest P₀ P₁ 0 1) := by
  have hmp := isMostPowerfulTest_npTest P₀ P₁ (le_rfl : (0 : ℝ) ≤ 0) (right_mem_Icc.mpr zero_le_one)
  rwa [testPower_npTest_zero_one P₀ P₁] at hmp

/-- **Neyman–Pearson Existence Theorem at Every Significance Level**: for any probability measures
$P_0, P_1$ on $X$ and any $\alpha \in [0, 1]$, there exists a randomized test $\varphi^*$ that is
most powerful at level $\alpha$ and has exact Type I size $\beta_{\varphi^*}(P_0) = \alpha$. -/
theorem exists_isMostPowerfulTest_and_testPower_eq {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    ∃ φStar : X → ℝ, IsMostPowerfulTest P₀ P₁ α φStar ∧ testPower φStar P₀ = α := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · exact ⟨npSingularTest P₀ P₁, isMostPowerfulTest_npSingularTest P₀ P₁,
      testPower_npSingularTest_left P₀ P₁⟩
  · rcases eq_or_lt_of_le hα.2 with rfl | hα1
    · exact ⟨npTest P₀ P₁ 0 1, isMostPowerfulTest_npTest_zero_one P₀ P₁,
        testPower_npTest_zero_one P₀ P₁⟩
    · exact ⟨npTest P₀ P₁ (npQuantileThreshold P₀ P₁ α) (npQuantileWeight P₀ P₁ α),
        isMostPowerfulTest_npTest_npQuantile P₀ P₁ ⟨hα0, hα1⟩,
        testPower_npTest_npQuantile_eq P₀ P₁ ⟨hα0, hα1⟩⟩

end BothProbabilities

end QuantileExistence

end NeymanPearson

/-! ### Kraft–Le Cam total-variation identity for minimum sum of testing errors -/

section TotalVariationMinimax

variable {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X)
  [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁]

/-- The unit-threshold Neyman–Pearson test $\varphi^* = \varphi^{\mathrm{NP}}_{1, 0}$ achieves no
larger sum of Type I and Type II error probabilities than any randomized test $\varphi$. -/
theorem errorSum_npTest_one_zero_le {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁) ≤
      testPower φ P₀ + (1 - testPower φ P₁) := by
  linarith [npTest_excess_power_le P₀ P₁ 1 (left_mem_Icc.mpr zero_le_one) hφ]

/-- The sum of Type I and Type II error probabilities of `npTest P₀ P₁ 1 0` is the minimum
(`IsLeast`) of $\beta_\varphi(P_0) + (1 - \beta_\varphi(P_1))$ over all randomized tests
$\varphi$. -/
theorem isLeast_errorSum_npTest_one_zero :
    IsLeast ((fun φ ↦ testPower φ P₀ + (1 - testPower φ P₁)) '' {φ | IsRandomizedTest φ})
      (testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁)) :=
  ⟨⟨npTest P₀ P₁ 1 0, isRandomizedTest_npTest P₀ P₁ 1 (left_mem_Icc.mpr zero_le_one), rfl⟩,
    by rintro _ ⟨φ, hφ, rfl⟩; exact errorSum_npTest_one_zero_le P₀ P₁ hφ⟩

/-- **Minimum Error Sum as Affinity Integral**: the minimum sum of Type I and Type II error
probabilities equals $\int_X \min(p_0(x), p_1(x))\,d(P_0 + P_1)(x)$. -/
theorem errorSum_npTest_one_zero_eq_integral_min :
    testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁) =
      ∫ x, min ((P₀.rnDeriv (P₀ + P₁) x).toReal) ((P₁.rnDeriv (P₀ + P₁) x).toReal) ∂(P₀ + P₁) := by
  let p₀ : X → ℝ := fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal
  let p₁ : X → ℝ := fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal
  let φStar := npTest P₀ P₁ 1 0
  have hnp : IsRandomizedTest φStar :=
    isRandomizedTest_npTest P₀ P₁ 1 (left_mem_Icc.mpr zero_le_one)
  have hp1_int : Integrable p₁ (P₀ + P₁) := Measure.integrable_toReal_rnDeriv
  have hint0 := integrable_mul_rnDeriv_left P₀ P₁ hnp
  have hint1 := integrable_mul_rnDeriv_right P₀ P₁ hnp
  have h1_eq : (1 : ℝ) = ∫ x, p₁ x ∂(P₀ + P₁) := by
    rw [Measure.integral_toReal_rnDeriv (ac_add_left P₀ P₁), probReal_univ]
  rw [testPower_eq_integral_rnDeriv_left P₀ P₁ φStar,
    testPower_eq_integral_rnDeriv_right P₀ P₁ φStar, h1_eq]
  calc
    (∫ x, φStar x * p₀ x ∂(P₀ + P₁)) +
        ((∫ x, p₁ x ∂(P₀ + P₁)) - ∫ x, φStar x * p₁ x ∂(P₀ + P₁))
      = (∫ x, φStar x * p₀ x ∂(P₀ + P₁)) + ∫ x, (p₁ x - φStar x * p₁ x) ∂(P₀ + P₁) := by
          rw [integral_sub hp1_int hint1]
    _ = ∫ x, (φStar x * p₀ x + (p₁ x - φStar x * p₁ x)) ∂(P₀ + P₁) :=
          (integral_add hint0 (hp1_int.sub hint1)).symm
    _ = ∫ x, min (p₀ x) (p₁ x) ∂(P₀ + P₁) := by
          congr 1 with x; dsimp only [φStar, p₀, p₁]; rw [npTest_apply]
          by_cases hlt : (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal
          · have hlt' : 1 * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
              simpa using hlt
            rw [if_pos hlt', min_eq_left hlt.le]; ring
          · have hlt' :
                ¬ 1 * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
              simpa using hlt
            rw [if_neg hlt', min_eq_right (not_lt.mp hlt)]
            split_ifs <;> ring

private lemma measureReal_sub_eq_setIntegral_rnDeriv {B : Set X} (hB : MeasurableSet B) :
    P₁.real B - P₀.real B =
      ∫ x in B, ((P₁.rnDeriv (P₀ + P₁) x).toReal - (P₀.rnDeriv (P₀ + P₁) x).toReal)
        ∂(P₀ + P₁) := by
  have hind := isRandomizedTest_indicator_one hB
  have hB1 : P₁.real B = ∫ x, B.indicator 1 x * (P₁.rnDeriv (P₀ + P₁) x).toReal ∂(P₀ + P₁) := by
    rw [← testPower_indicator_one hB P₁, testPower_eq_integral_rnDeriv_right P₀ P₁]
  have hB0 : P₀.real B = ∫ x, B.indicator 1 x * (P₀.rnDeriv (P₀ + P₁) x).toReal ∂(P₀ + P₁) := by
    rw [← testPower_indicator_one hB P₀, testPower_eq_integral_rnDeriv_left P₀ P₁]
  rw [hB1, hB0, ← integral_sub (integrable_mul_rnDeriv_right P₀ P₁ hind)
    (integrable_mul_rnDeriv_left P₀ P₁ hind), ← integral_indicator hB]
  congr 1 with x; by_cases hx : x ∈ B <;> simp [hx]

/-- **Kraft–Le Cam Total-Variation Identity**: for probability measures $P_0, P_1$, the minimum sum
of Type I and Type II error probabilities equals
$1 - \frac{1}{2}\,\mathrm{tvDist}(P_0, P_1)$. -/
theorem errorSum_npTest_one_zero_eq_one_sub_half_tvDist :
    testPower (npTest P₀ P₁ 1 0) P₀ + (1 - testPower (npTest P₀ P₁ 1 0) P₁) =
      1 - (1 / 2) * tvDist P₀ P₁ := by
  let p₀ : X → ℝ := fun x ↦ (P₀.rnDeriv (P₀ + P₁) x).toReal
  let p₁ : X → ℝ := fun x ↦ (P₁.rnDeriv (P₀ + P₁) x).toReal
  let AStar : Set X := {x | p₀ x < p₁ x}
  have hAStar_meas : MeasurableSet AStar :=
    measurableSet_lt (Measure.measurable_rnDeriv P₀ (P₀ + P₁)).ennreal_toReal
      (Measure.measurable_rnDeriv P₁ (P₀ + P₁)).ennreal_toReal
  have hφ_eq : npTest P₀ P₁ 1 0 = AStar.indicator 1 := by
    ext x; rw [npTest_apply]
    by_cases hlt : p₀ x < p₁ x
    · have hlt' : 1 * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
        simpa [p₀, p₁] using hlt
      rw [if_pos hlt', indicator_of_mem (show x ∈ AStar from hlt), Pi.one_apply]
    · have hlt' : ¬ 1 * (P₀.rnDeriv (P₀ + P₁) x).toReal < (P₁.rnDeriv (P₀ + P₁) x).toReal := by
        simpa [p₀, p₁] using hlt
      rw [if_neg hlt', indicator_of_notMem (show x ∉ AStar from hlt)]
      split_ifs <;> rfl
  have hpow0 : testPower (npTest P₀ P₁ 1 0) P₀ = P₀.real AStar := by
    rw [hφ_eq, testPower_indicator_one hAStar_meas]
  have hpow1 : testPower (npTest P₀ P₁ 1 0) P₁ = P₁.real AStar := by
    rw [hφ_eq, testPower_indicator_one hAStar_meas]
  have hS_nonneg : 0 ≤ P₁.real AStar - P₀.real AStar := by
    rw [measureReal_sub_eq_setIntegral_rnDeriv P₀ P₁ hAStar_meas]
    exact setIntegral_nonneg hAStar_meas fun x hx ↦ sub_nonneg.mpr (le_of_lt (hx : p₀ x < p₁ x))
  have hS_le : P₀ AStar ≤ P₁ AStar :=
    (ENNReal.toReal_le_toReal (measure_ne_top P₀ AStar) (measure_ne_top P₁ AStar)).1
      (sub_nonneg.mp hS_nonneg)
  have hetv : etvDist P₁ P₀ = 2 * (P₁ AStar - P₀ AStar) := by
    rw [etvDist_eq_two_mul_iSup_sub (by simp)]; congr 1
    refine le_antisymm (iSup₂_le fun A hA ↦ ?_)
      (le_iSup₂ (f := fun (A : Set X) (_ : MeasurableSet A) ↦ P₁ A - P₀ A) AStar hAStar_meas)
    have hdiff_le : P₁.real A - P₀.real A ≤ P₁.real AStar - P₀.real AStar := by
      rw [measureReal_sub_eq_setIntegral_rnDeriv P₀ P₁ hA,
        measureReal_sub_eq_setIntegral_rnDeriv P₀ P₁ hAStar_meas,
        ← integral_indicator hA, ← integral_indicator hAStar_meas]
      have hdiff_int : Integrable (fun x ↦ p₁ x - p₀ x) (P₀ + P₁) :=
        Measure.integrable_toReal_rnDeriv.sub Measure.integrable_toReal_rnDeriv
      refine integral_mono (hdiff_int.integrableOn.integrable_indicator hA)
        (hdiff_int.integrableOn.integrable_indicator hAStar_meas) fun x ↦ ?_
      by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ AStar
      · simp [hxA, hxS]
      · have hle : p₁ x - p₀ x ≤ 0 := sub_nonpos.mpr (not_lt.mp (hxS : ¬ p₀ x < p₁ x))
        simpa [p₀, p₁, hxA, hxS] using hle
      · have hge : 0 ≤ p₁ x - p₀ x := sub_nonneg.mpr (le_of_lt (hxS : p₀ x < p₁ x))
        simpa [p₀, p₁, hxA, hxS] using hge
      · simp [hxA, hxS]
    rcases le_or_gt (P₁ A) (P₀ A) with hle | hgt
    · simp [tsub_eq_zero_of_le hle]
    · rw [← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top P₁ A)),
        ← ENNReal.ofReal_toReal (ENNReal.sub_ne_top (measure_ne_top P₁ AStar)),
        ENNReal.toReal_sub_of_le hgt.le (measure_ne_top P₁ A),
        ENNReal.toReal_sub_of_le hS_le (measure_ne_top P₁ AStar)]
      exact ENNReal.ofReal_le_ofReal hdiff_le
  have htv : tvDist P₀ P₁ = 2 * (P₁.real AStar - P₀.real AStar) := by
    rw [tvDist_comm, tvDist, hetv, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_sub_of_le hS_le (measure_ne_top P₁ AStar)]; rfl
  rw [hpow0, hpow1, htv]; ring

end TotalVariationMinimax

/-! ### Monotone likelihood ratios and the Karlin–Rubin one-sided UMP theorem -/

section KarlinRubin

/-- A family of densities $f : \Theta \to X \to \mathbb{R}$ has monotone likelihood ratio
($\mathrm{MLR}$) in a real-valued statistic $T : X \to \mathbb{R}$ with respect to a reference
measure $\mu$ if whenever $\theta_0 \le \theta_1$ in $\Theta$, there exists a nondecreasing
nonnegative function $g : \mathbb{R} \to [0, \infty)$ such that
$f_{\theta_1}(x) = g(T(x))\,f_{\theta_0}(x)$ for $\mu$-almost every $x \in X$. -/
def HasMonotoneLikelihoodRatio {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    (μ : Measure X) (T : X → ℝ) (f : Θ → X → ℝ) : Prop :=
  ∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ →
    ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ f θ₁ =ᵐ[μ] fun x ↦ g (T x) * f θ₀ x

/-- Definitional equality for `ProbabilityTheory.HasMonotoneLikelihoodRatio`. -/
lemma hasMonotoneLikelihoodRatio_def {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    (μ : Measure X) (T : X → ℝ) (f : Θ → X → ℝ) :
    HasMonotoneLikelihoodRatio μ T f = (∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ →
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ f θ₁ =ᵐ[μ] fun x ↦ g (T x) * f θ₀ x) := (rfl)

/-- Equivalence characterization of `ProbabilityTheory.HasMonotoneLikelihoodRatio`. -/
@[simp, grind =] lemma hasMonotoneLikelihoodRatio_iff {Θ X : Type*} [Preorder Θ]
    [MeasurableSpace X] {μ : Measure X} {T : X → ℝ} {f : Θ → X → ℝ} :
    HasMonotoneLikelihoodRatio μ T f ↔ ∀ ⦃θ₀ θ₁ : Θ⦄, θ₀ ≤ θ₁ →
      ∃ g : ℝ → ℝ, Monotone g ∧ (∀ u, 0 ≤ g u) ∧ f θ₁ =ᵐ[μ] fun x ↦ g (T x) * f θ₀ x := (Iff.rfl)

/-- The one-sided statistic threshold test $\psi_{t, \gamma}(x)$ rejecting with probability $1$
when $T(x) > t$, probability $\gamma$ when $T(x) = t$, and probability $0$ when $T(x) < t$. -/
noncomputable def statThresholdTest {X : Type*} (T : X → ℝ) (t γ : ℝ) (x : X) : ℝ :=
  if t < T x then 1 else if T x = t then γ else 0

/-- Definitional equality for `ProbabilityTheory.statThresholdTest`. -/
lemma statThresholdTest_def {X : Type*} (T : X → ℝ) (t γ : ℝ) :
    statThresholdTest T t γ = fun x ↦ if t < T x then 1 else if T x = t then γ else 0 := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.statThresholdTest`. -/
@[simp, grind =] lemma statThresholdTest_apply {X : Type*} (T : X → ℝ) (t γ : ℝ) (x : X) :
    statThresholdTest T t γ x = if t < T x then 1 else if T x = t then γ else 0 := (rfl)

/-- For measurable $T : X \to \mathbb{R}$, threshold $t \in \mathbb{R}$, and tie-breaking weight
$\gamma \in [0, 1]$, `statThresholdTest T t γ` is a randomized test. -/
theorem isRandomizedTest_statThresholdTest {X : Type*} [MeasurableSpace X]
    {T : X → ℝ} (hT : Measurable T) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsRandomizedTest (statThresholdTest T t γ) := by
  refine ⟨Measurable.ite (measurableSet_lt measurable_const hT) measurable_const
    (Measurable.ite (measurableSet_eq_fun hT measurable_const) measurable_const measurable_const),
    fun x ↦ ?_⟩
  rw [statThresholdTest_apply]; split_ifs
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hγ
  · exact ⟨le_rfl, zero_le_one⟩

/-- **Karlin–Rubin Excess-Power Inequality**: if $f_{\theta_1} = (g \circ T) f_{\theta_0}$
$\mu$-almost everywhere for a monotone function $g : \mathbb{R} \to \mathbb{R}$ and nonnegative
$\mu$-integrable densities $f_{\theta_0}, f_{\theta_1}$ representing $P_{\theta_0}, P_{\theta_1}$,
then every randomized test $\varphi$ satisfies
$g(t)(\beta_{\psi_{t, \gamma}}(P_{\theta_0}) - \beta_\varphi(P_{\theta_0})) \le
\beta_{\psi_{t, \gamma}}(P_{\theta_1}) - \beta_\varphi(P_{\theta_1})$. -/
theorem statThresholdTest_excess_power_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P₀ P₁ : Measure X} {f₀ f₁ : X → ℝ}
    (hf₀_nonneg : ∀ x, 0 ≤ f₀ x) (hf₀_int : Integrable f₀ μ) (hf₁_int : Integrable f₁ μ)
    (hrep₀ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₀ = ∫ x, ψ x * f₀ x ∂μ)
    (hrep₁ : ∀ ψ, IsRandomizedTest ψ → testPower ψ P₁ = ∫ x, ψ x * f₁ x ∂μ)
    {g : ℝ → ℝ} (hg_mono : Monotone g) (hmlr : f₁ =ᵐ[μ] fun x ↦ g (T x) * f₀ x)
    (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {φ : X → ℝ} (hφ : IsRandomizedTest φ) :
    g t * (testPower (statThresholdTest T t γ) P₀ - testPower φ P₀) ≤
      testPower (statThresholdTest T t γ) P₁ - testPower φ P₁ := by
  let ψ := statThresholdTest T t γ
  have hψ : IsRandomizedTest ψ := isRandomizedTest_statThresholdTest hT t hγ
  have hint_bdd : ∀ {h f : X → ℝ}, IsRandomizedTest h → Integrable f μ →
      Integrable (fun x ↦ h x * f x) μ := fun hh hf ↦
    hf.bdd_mul hh.measurable.aestronglyMeasurable
      (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (hh.nonneg x)]; exact hh.le_one x)
  have hi_ψ0 := hint_bdd hψ hf₀_int
  have hi_φ0 := hint_bdd hφ hf₀_int
  have hi_ψ1 := hint_bdd hψ hf₁_int
  have hi_φ1 := hint_bdd hφ hf₁_int
  have hae_nonneg : ∀ᵐ x ∂μ,
      0 ≤ ((ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x)) := by
    filter_upwards [hmlr] with x hx
    have hfac : (ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x) =
        (ψ x - φ x) * (g (T x) - g t) * f₀ x := by rw [hx]; ring
    rw [hfac]; refine mul_nonneg ?_ (hf₀_nonneg x)
    dsimp only [ψ]; rw [statThresholdTest_apply]
    by_cases hgt : t < T x
    · rw [if_pos hgt]
      exact mul_nonneg (sub_nonneg.mpr (hφ.le_one x)) (sub_nonneg.mpr (hg_mono hgt.le))
    · rw [if_neg hgt]
      by_cases heq : T x = t
      · rw [if_pos heq, heq, sub_self, mul_zero]
      · rw [if_neg heq, zero_sub]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hφ.nonneg x))
          (sub_nonpos.mpr (hg_mono (lt_of_le_of_ne (not_lt.mp hgt) heq).le))
  have hint_eq : ∫ x, ((ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x)) ∂μ =
      (testPower ψ P₁ - testPower φ P₁) - g t * (testPower ψ P₀ - testPower φ P₀) := by
    calc
      ∫ x, ((ψ x * f₁ x - φ x * f₁ x) - g t * (ψ x * f₀ x - φ x * f₀ x)) ∂μ
        = (∫ x, (ψ x * f₁ x - φ x * f₁ x) ∂μ) - ∫ x, g t * (ψ x * f₀ x - φ x * f₀ x) ∂μ :=
            integral_sub (hi_ψ1.sub hi_φ1) ((hi_ψ0.sub hi_φ0).const_mul (g t))
      _ = (testPower ψ P₁ - testPower φ P₁) - g t * (testPower ψ P₀ - testPower φ P₀) := by
            rw [integral_sub hi_ψ1 hi_φ1, integral_const_mul, integral_sub hi_ψ0 hi_φ0,
              ← hrep₁ ψ hψ, ← hrep₁ φ hφ, ← hrep₀ ψ hψ, ← hrep₀ φ hφ]
  have hint_nonneg := integral_nonneg_of_ae hae_nonneg
  rw [hint_eq] at hint_nonneg; linarith

/-- **Monotone Likelihood Ratio Power Monotonicity**: for a family of probability measures
$(P_\theta)_{\theta \in \Theta}$ with monotone likelihood ratio in $T$, the power function
$\theta \mapsto \beta_{\psi_{t, \gamma}}(P_\theta)$ of `statThresholdTest T t γ` is monotone
nondecreasing on $(\Theta, \le)$. -/
theorem monotone_testPower_statThresholdTest {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Θ → X → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, Integrable (f θ) μ)
    (hrep : ∀ θ ψ, IsRandomizedTest ψ → testPower ψ (P θ) = ∫ x, ψ x * f θ x ∂μ)
    (hmlr : HasMonotoneLikelihoodRatio μ T f) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    Monotone (fun θ ↦ testPower (statThresholdTest T t γ) (P θ)) := by
  intro θ₀ θ₁ hθ
  obtain ⟨g, hg_mono, _, hg_ae⟩ := hmlr hθ
  let c := testPower (statThresholdTest T t γ) (P θ₀)
  have hc_mem := (isRandomizedTest_statThresholdTest hT t hγ).testPower_mem_Icc (P θ₀)
  have hex := statThresholdTest_excess_power_le hT (hf_nonneg θ₀) (hf_int θ₀) (hf_int θ₁)
    (hrep θ₀) (hrep θ₁) hg_mono hg_ae t hγ (isRandomizedTest_const hc_mem)
  have hc₀ : testPower (fun _ ↦ c) (P θ₀) = c := by rw [testPower_const, probReal_univ, mul_one]
  have hc₁ : testPower (fun _ ↦ c) (P θ₁) = c := by rw [testPower_const, probReal_univ, mul_one]
  rw [hc₀, hc₁] at hex
  change g t * (c - c) ≤ testPower (statThresholdTest T t γ) (P θ₁) - c at hex; linarith

/-- **Karlin–Rubin One-Sided $\mathrm{UMP}$ Theorem**: under monotone likelihood ratio in $T$, for
any $\theta_0 \in \Theta$, $t \in \mathbb{R}$, and $\gamma \in [0, 1]$, the statistic threshold test
$\psi_{t, \gamma}$ is uniformly most powerful at its boundary level
$\alpha = \beta_{\psi_{t, \gamma}}(P_{\theta_0})$ for testing $\{\theta \mid \theta \le \theta_0\}$
against $\{\theta \mid \theta_0 \le \theta\}$. -/
theorem isUMPTest_statThresholdTest {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {f : Θ → X → ℝ} (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, Integrable (f θ) μ)
    (hrep : ∀ θ ψ, IsRandomizedTest ψ → testPower ψ (P θ) = ∫ x, ψ x * f θ x ∂μ)
    (hmlr : HasMonotoneLikelihoodRatio μ T f) (θ₀ : Θ) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsUMPTest P {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ}
      (testPower (statThresholdTest T t γ) (P θ₀)) (statThresholdTest T t γ) := by
  have hmono := monotone_testPower_statThresholdTest hT hf_nonneg hf_int hrep hmlr t hγ
  refine ⟨isRandomizedTest_statThresholdTest hT t hγ, fun θ hθ ↦ hmono hθ,
    fun φ hφ hsize θ₁ hθ₁ ↦ ?_⟩
  obtain ⟨g, hg_mono, hg_nonneg, hg_ae⟩ := hmlr hθ₁
  have hex := statThresholdTest_excess_power_le hT (hf_nonneg θ₀) (hf_int θ₀) (hf_int θ₁)
    (hrep θ₀) (hrep θ₁) hg_mono hg_ae t hγ hφ
  linarith [mul_nonneg (hg_nonneg t) (sub_nonneg.mpr (hsize θ₀ le_rfl))]

/-- Bridge for measures explicitly given by `μ.withDensity (fun x ↦ ENNReal.ofReal (f x))`:
every function $\psi : X \to \mathbb{R}$ has power $\int \psi(x) f(x)\,d\mu(x)$. -/
theorem testPower_withDensity_ofReal {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x) (ψ : X → ℝ) :
    testPower ψ (μ.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x, ψ x * f x ∂μ := by
  rw [testPower_def, integral_withDensity_eq_integral_toReal_smul hf_meas.ennreal_ofReal
    (ae_of_all μ fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1 with x; rw [ENNReal.toReal_ofReal (hf_nonneg x), smul_eq_mul, mul_comm]

/-- Specialization of the Karlin–Rubin one-sided $\mathrm{UMP}$ theorem to probability families
defined directly via `μ.withDensity (fun x ↦ ENNReal.ofReal (f θ x))`. -/
theorem isUMPTest_statThresholdTest_withDensity {Θ X : Type*} [Preorder Θ] [MeasurableSpace X]
    {μ : Measure X} {T : X → ℝ} (hT : Measurable T)
    {f : Θ → X → ℝ} (hf_meas : ∀ θ, Measurable (f θ))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x) (hf_int : ∀ θ, Integrable (f θ) μ)
    [∀ θ, IsProbabilityMeasure (μ.withDensity fun x ↦ ENNReal.ofReal (f θ x))]
    (hmlr : HasMonotoneLikelihoodRatio μ T f) (θ₀ : Θ) (t : ℝ) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) :
    IsUMPTest (fun θ ↦ μ.withDensity fun x ↦ ENNReal.ofReal (f θ x))
      {θ | θ ≤ θ₀} {θ | θ₀ ≤ θ}
      (testPower (statThresholdTest T t γ)
        (μ.withDensity fun x ↦ ENNReal.ofReal (f θ₀ x)))
      (statThresholdTest T t γ) :=
  isUMPTest_statThresholdTest hT hf_nonneg hf_int
    (fun θ ψ _ ↦ testPower_withDensity_ofReal μ (hf_meas θ) (hf_nonneg θ) ψ) hmlr θ₀ t hγ

end KarlinRubin

/-! ### Lehmann–Romano duality between acceptance regions and confidence regions -/

section ConfidenceDuality

/-- The dual confidence region $C_A(x) = \{\theta \in \Theta_0 \mid x \in A(\theta)\}$ associated
with a restricted parameter subset $\Theta_0 \subseteq \Theta$ and a family of acceptance regions
$A : \Theta \to \mathcal{P}(X)$. -/
def dualConfidenceRegion {Θ X : Type*} (Θ₀ : Set Θ) (A : Θ → Set X) (x : X) : Set Θ :=
  {θ ∈ Θ₀ | x ∈ A θ}

/-- Definitional equality for `ProbabilityTheory.dualConfidenceRegion`. -/
lemma dualConfidenceRegion_def {Θ X : Type*} (Θ₀ : Set Θ) (A : Θ → Set X) (x : X) :
    dualConfidenceRegion Θ₀ A x = {θ ∈ Θ₀ | x ∈ A θ} := (rfl)

/-- Membership characterization for `ProbabilityTheory.dualConfidenceRegion`. -/
@[simp, grind =] lemma mem_dualConfidenceRegion_iff {Θ X : Type*}
    {Θ₀ : Set Θ} {A : Θ → Set X} {x : X} {θ : Θ} :
    θ ∈ dualConfidenceRegion Θ₀ A x ↔ θ ∈ Θ₀ ∧ x ∈ A θ := (Iff.rfl)

/-- The dual acceptance family $A_C(\theta) = \{x \in X \mid \theta \in C(x)\}$ associated with a
set-valued confidence region $C : X \to \mathcal{P}(\Theta)$. -/
def dualAcceptanceFamily {Θ X : Type*} (C : X → Set Θ) (θ : Θ) : Set X := {x : X | θ ∈ C x}

/-- Definitional equality for `ProbabilityTheory.dualAcceptanceFamily`. -/
lemma dualAcceptanceFamily_def {Θ X : Type*} (C : X → Set Θ) (θ : Θ) :
    dualAcceptanceFamily C θ = {x : X | θ ∈ C x} := (rfl)

/-- Membership characterization for `ProbabilityTheory.dualAcceptanceFamily`. -/
@[simp, grind =] lemma mem_dualAcceptanceFamily_iff {Θ X : Type*}
    {C : X → Set Θ} {θ : Θ} {x : X} : x ∈ dualAcceptanceFamily C θ ↔ θ ∈ C x := (Iff.rfl)

/-- Every value of `dualConfidenceRegion Θ₀ A` is contained in $\Theta_0$. -/
theorem dualConfidenceRegion_subset {Θ X : Type*} (Θ₀ : Set Θ) (A : Θ → Set X) (x : X) :
    dualConfidenceRegion Θ₀ A x ⊆ Θ₀ := fun _ hθ ↦ hθ.1

/-- Round-trip identity on $\Theta_0$: the dual acceptance region of `dualConfidenceRegion Θ₀ A` at
any $\theta \in \Theta_0$ recovers $A(\theta)$. -/
@[simp] theorem dualAcceptanceFamily_dualConfidenceRegion {Θ X : Type*}
    {Θ₀ : Set Θ} (A : Θ → Set X) {θ : Θ} (hθ : θ ∈ Θ₀) :
    dualAcceptanceFamily (dualConfidenceRegion Θ₀ A) θ = A θ := by ext x; simp [hθ]

/-- Round-trip identity for $\Theta_0$-valued regions: whenever $C(x) \subseteq \Theta_0$ for all
$x \in X$, `dualConfidenceRegion Θ₀ (dualAcceptanceFamily C)` recovers $C$. -/
theorem dualConfidenceRegion_dualAcceptanceFamily {Θ X : Type*}
    {Θ₀ : Set Θ} {C : X → Set Θ} (hC : ∀ x, C x ⊆ Θ₀) :
    dualConfidenceRegion Θ₀ (dualAcceptanceFamily C) = C := by
  ext x θ; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hC x h, h⟩⟩

/-- **Lehmann–Romano Confidence-Region Duality**: for probability sampling measures
$(P_\theta)_{\theta \in \Theta}$ and measurable acceptance sets $A(\theta)$ ($\theta \in \Theta_0$),
the dual region `dualConfidenceRegion Θ₀ A` is a $(1 - \alpha)$-confidence region on $\Theta_0$
(`ProbabilityTheory.IsConfidenceRegion`) if and only if for every $\theta \in \Theta_0$ the
nonrandomized rejection test $\mathbf{1}_{X \setminus A(\theta)}$ has size at most $\alpha$ under
$P_\theta$. -/
theorem isConfidenceRegion_dualConfidenceRegion_iff {Θ X : Type*} [MeasurableSpace X]
    {P : Θ → Measure X} [∀ θ, IsProbabilityMeasure (P θ)]
    {Θ₀ : Set Θ} {A : Θ → Set X} (hA : ∀ θ ∈ Θ₀, MeasurableSet (A θ)) (α : ℝ) :
    IsConfidenceRegion P Θ₀ (dualConfidenceRegion Θ₀ A) α ↔
      ∀ θ ∈ Θ₀, testPower ((A θ)ᶜ.indicator 1) (P θ) ≤ α := by
  rw [isConfidenceRegion_iff]
  refine ⟨fun ⟨_, hcov⟩ θ hθ ↦ ?_, fun hsize ↦ ⟨dualConfidenceRegion_subset Θ₀ A, fun θ hθ ↦ ?_⟩⟩
  · have hcov_θ := hcov θ hθ
    change 1 - α ≤ (P θ).real (dualAcceptanceFamily (dualConfidenceRegion Θ₀ A) θ) at hcov_θ
    rw [dualAcceptanceFamily_dualConfidenceRegion A hθ] at hcov_θ
    rw [testPower_indicator_one (hA θ hθ).compl, probReal_compl_eq_one_sub (hA θ hθ)]; linarith
  · have hsize_θ := hsize θ hθ
    rw [testPower_indicator_one (hA θ hθ).compl, probReal_compl_eq_one_sub (hA θ hθ)] at hsize_θ
    change 1 - α ≤ (P θ).real (dualAcceptanceFamily (dualConfidenceRegion Θ₀ A) θ)
    rw [dualAcceptanceFamily_dualConfidenceRegion A hθ]; linarith

end ConfidenceDuality

/-! ### Nontrivial witnesses on `Bool` -/

section Witnesses

private noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_uniformBoolMeasure :
    IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, Measure.coe_add, Pi.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]

/-- Positive nontrivial witness on `Bool` for `IsRandomizedTest`. -/
theorem exists_isRandomizedTest_bool : ∃ φ : Bool → ℝ, IsRandomizedTest φ :=
  ⟨fun b ↦ if b then 1 else 0, .of_discrete, fun b ↦ by cases b <;> simp⟩

/-- Negative nontrivial witness on `Bool` for `IsRandomizedTest`. -/
theorem exists_not_isRandomizedTest_bool : ∃ φ : Bool → ℝ, ¬ IsRandomizedTest φ :=
  ⟨fun _ ↦ 2, fun h ↦ by have hle := h.le_one true; norm_num at hle⟩

/-- Positive nontrivial witness on `Bool` for `IsMostPowerfulTest`. -/
theorem exists_isMostPowerfulTest_bool :
    ∃ (P₀ P₁ : Measure Bool) (α : ℝ) (φStar : Bool → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ α ∈ Icc (0 : ℝ) 1 ∧
        IsMostPowerfulTest P₀ P₁ α φStar := by
  refine ⟨Measure.dirac false, Measure.dirac true, 0, fun b ↦ if b then 1 else 0,
    inferInstance, inferInstance, ⟨le_rfl, zero_le_one⟩,
    ⟨.of_discrete, fun b ↦ by cases b <;> simp⟩, by simp [testPower_def], fun φ hφ _ ↦ ?_⟩
  simp only [testPower_def, integral_dirac]; simpa using hφ.le_one true

/-- Negative nontrivial witness on `Bool` for `IsMostPowerfulTest`. -/
theorem exists_not_isMostPowerfulTest_bool :
    ∃ (P₀ P₁ : Measure Bool) (α : ℝ) (φStar : Bool → ℝ),
      IsProbabilityMeasure P₀ ∧ IsProbabilityMeasure P₁ ∧ α ∈ Icc (0 : ℝ) 1 ∧
        IsRandomizedTest φStar ∧ ¬ IsMostPowerfulTest P₀ P₁ α φStar := by
  refine ⟨Measure.dirac false, Measure.dirac true, 0, fun _ ↦ 0,
    inferInstance, inferInstance, ⟨le_rfl, zero_le_one⟩,
    isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, fun h ↦ ?_⟩
  have hle := h.2.2 (fun b ↦ if b then 1 else 0)
    ⟨.of_discrete, fun b ↦ by cases b <;> simp⟩ (by simp [testPower_def])
  simp only [testPower_def, integral_dirac, ↓reduceIte] at hle; norm_num at hle

/-- Positive nontrivial witness on `Bool` for `IsUMPTest`. -/
theorem exists_isUMPTest_bool :
    ∃ (P : Bool → Measure Bool) (Θ₀ Θ₁ : Set Bool) (α : ℝ) (φStar : Bool → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ α ∈ Icc (0 : ℝ) 1 ∧
        IsUMPTest P Θ₀ Θ₁ α φStar := by
  refine ⟨fun θ ↦ Measure.dirac θ, {false}, {true}, 0, fun b ↦ if b then 1 else 0,
    fun _ ↦ inferInstance, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [isUMPTest_singleton_iff]
  refine ⟨⟨.of_discrete, fun b ↦ by cases b <;> simp⟩, by simp [testPower_def], fun φ hφ _ ↦ ?_⟩
  simp only [testPower_def, integral_dirac]; simpa using hφ.le_one true

/-- Negative nontrivial witness on `Bool` for `IsUMPTest`. -/
theorem exists_not_isUMPTest_bool :
    ∃ (P : Bool → Measure Bool) (Θ₀ Θ₁ : Set Bool) (α : ℝ) (φStar : Bool → ℝ),
      (∀ θ, IsProbabilityMeasure (P θ)) ∧ α ∈ Icc (0 : ℝ) 1 ∧
        IsRandomizedTest φStar ∧ ¬ IsUMPTest P Θ₀ Θ₁ α φStar := by
  refine ⟨fun θ ↦ Measure.dirac θ, {false}, {true}, 0, fun _ ↦ 0,
    fun _ ↦ inferInstance, ⟨le_rfl, zero_le_one⟩,
    isRandomizedTest_const ⟨le_rfl, zero_le_one⟩, fun h ↦ ?_⟩
  rw [isUMPTest_singleton_iff] at h
  have hle := h.2.2 (fun b ↦ if b then 1 else 0)
    ⟨.of_discrete, fun b ↦ by cases b <;> simp⟩ (by simp [testPower_def])
  simp only [testPower_def, integral_dirac, ↓reduceIte] at hle; norm_num at hle

/-- Positive nontrivial witness on `Bool` for `HasMonotoneLikelihoodRatio`. -/
theorem exists_hasMonotoneLikelihoodRatio_bool :
    ∃ (μ : Measure Bool) (T : Bool → ℝ) (f : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Measurable T ∧ HasMonotoneLikelihoodRatio μ T f := by
  refine ⟨uniformBoolMeasure, fun b ↦ if b then 1 else 0,
    fun θ b ↦ if θ then (if b then 3 / 2 else 1 / 2) else 1,
    isProbabilityMeasure_uniformBoolMeasure, .of_discrete, fun θ₀ θ₁ hθ ↦ ?_⟩
  cases θ₀ <;> cases θ₁
  · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one, ae_of_all _ fun b ↦ by simp⟩
  · refine ⟨fun u ↦ if u ≤ 0 then 1 / 2 else 3 / 2, fun u v huv ↦ ?_,
      fun u ↦ by dsimp only; split_ifs <;> norm_num,
      ae_of_all _ fun b ↦ by cases b <;> norm_num⟩
    dsimp only; split_ifs with hu hv hv
    · exact le_rfl
    · norm_num
    · linarith
    · exact le_rfl
  · exact absurd hθ (by decide)
  · exact ⟨fun _ ↦ 1, monotone_const, fun _ ↦ zero_le_one,
      ae_of_all _ fun b ↦ by cases b <;> simp⟩

/-- Negative nontrivial witness on `Bool` for `HasMonotoneLikelihoodRatio`. -/
theorem exists_not_hasMonotoneLikelihoodRatio_bool :
    ∃ (μ : Measure Bool) (T : Bool → ℝ) (f : Bool → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Measurable T ∧ ¬ HasMonotoneLikelihoodRatio μ T f := by
  let μ := uniformBoolMeasure
  let T : Bool → ℝ := fun b ↦ if b then 1 else 0
  let f : Bool → Bool → ℝ := fun θ b ↦ if θ then (if b then 1 / 2 else 3 / 2) else 1
  refine ⟨μ, T, f, isProbabilityMeasure_uniformBoolMeasure, .of_discrete, fun h ↦ ?_⟩
  obtain ⟨g, hg_mono, _, h_ae⟩ := h (Bool.false_le true)
  have hfalse : μ {false} ≠ 0 := by simp [μ, uniformBoolMeasure]
  have htrue : μ {true} ≠ 0 := by simp [μ, uniformBoolMeasure]
  have hf_eq : f true false = g (T false) * f false false := by
    by_contra hne
    exact hfalse (measure_mono_null (fun b hb ↦ by rwa [mem_singleton_iff.mp hb]) h_ae)
  have ht_eq : f true true = g (T true) * f false true := by
    by_contra hne
    exact htrue (measure_mono_null (fun b hb ↦ by rwa [mem_singleton_iff.mp hb]) h_ae)
  have hle : g 0 ≤ g 1 := hg_mono zero_le_one
  dsimp only [f, T] at hf_eq ht_eq; norm_num at hf_eq ht_eq; linarith

end Witnesses

end ProbabilityTheory
