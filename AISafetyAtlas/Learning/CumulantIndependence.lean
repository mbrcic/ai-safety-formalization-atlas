module

public import AISafetyAtlas.Learning.JointCumulants
public import Mathlib.Probability.Independence.CharacteristicFunction

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic

/-!
# Bounded variables with no mixed cumulant are independent

Christiano, Neyman and Xu (2022), Appendix D.5, p.48: if `X` and `Y` are independent, every cumulant involving both and no other
variable is `0`; "for bounded variables this is equivalent to independence". `JointCumulants.jointCumulant_union_eq_zero` has the first
half. This file has the converse, for two finite families of bounded variables in place of two variables.

* `copies` -- the variables of both families, each at infinitely many positions, so that a finite set of positions is any cumulant of
  the variables with repetitions.
* `integral_prod_mul_prod` -- with no mixed cumulant, every mixed moment `E[∏ X_{f k} ∏ Z_{g k}]` is the product of the two moments.
* `indepFun_of_jointCumulant_eq_zero` -- **bounded families with no mixed cumulant are independent.**
* `indepFun_iff_jointCumulant_eq_zero` -- the two halves together.

The proof compares characteristic functions: a linear form of each family is bounded, so its exponential is the limit of the partial sums
of its series, uniformly, and the moments of the two forms factor.
-/

namespace AISafetyAtlas.Learning.CumulantIndependence

open MeasureTheory ProbabilityTheory Finset Complex
open scoped Nat
open AISafetyAtlas.Learning.JointCumulants

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## The exponential of a bounded variable -/

private noncomputable def expSum (N : ℕ) (x : ℝ) : ℂ := ∑ n ∈ range N, (I ^ n / n !) * ((x ^ n : ℝ) : ℂ)

private theorem continuous_expSum (N : ℕ) : Continuous (expSum N) :=
  continuous_finsetSum _ fun _ _ => by fun_prop

private theorem tendsto_expSum (x : ℝ) : Filter.Tendsto (fun N => expSum N x) Filter.atTop (nhds (exp (x * I))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((x : ℂ) * I)).tendsto_sum_nat
  rw [← exp_eq_exp_ℂ] at h
  convert h using 2 with N
  refine sum_congr rfl fun n _ => ?_
  push_cast
  ring

private theorem norm_expSum_le (N : ℕ) (x : ℝ) : ‖expSum N x‖ ≤ Real.exp |x| := by
  refine (norm_sum_le _ _).trans (le_trans (le_of_eq (sum_congr rfl fun n _ => ?_)) (Real.sum_le_exp_of_nonneg (abs_nonneg x) N))
  rw [norm_mul, norm_div, norm_pow, norm_I, one_pow, Complex.norm_real, Real.norm_eq_abs, abs_pow, Complex.norm_natCast]
  ring

private theorem integrable_of_bound [IsFiniteMeasure μ] {F : Ω → ℝ} (hF : AEMeasurable F μ) {K : ℝ} (hK : ∀ᵐ ω ∂μ, |F ω| ≤ K) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable K (by simpa [Real.norm_eq_abs] using hK)

/-- **The exponential of a sum, for bounded variables whose moments factor.** -/
private theorem integral_exp_add [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) {C : ℝ}
    (hUC : ∀ᵐ ω ∂μ, |U ω| ≤ C) (hVC : ∀ᵐ ω ∂μ, |V ω| ≤ C)
    (h : ∀ a b : ℕ, ∫ ω, U ω ^ a * V ω ^ b ∂μ = (∫ ω, U ω ^ a ∂μ) * ∫ ω, V ω ^ b ∂μ) :
    ∫ ω, exp (((U ω + V ω : ℝ) : ℂ) * I) ∂μ = (∫ ω, exp ((U ω : ℂ) * I) ∂μ) * ∫ ω, exp ((V ω : ℂ) * I) ∂μ := by
  have hpow : ∀ a b : ℕ, Integrable (fun ω => U ω ^ a * V ω ^ b) μ := fun a b =>
    integrable_of_bound ((hU.pow_const a).mul (hV.pow_const b)) (K := C ^ a * C ^ b) (by
      filter_upwards [hUC, hVC] with ω hu hv
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu a) (pow_le_pow_left₀ (abs_nonneg _) hv b) (by positivity)
        (pow_nonneg ((abs_nonneg _).trans hu) a))
  have hpow1 : ∀ a : ℕ, Integrable (fun ω => U ω ^ a) μ := fun a => by simpa using hpow a 0
  have hpow2 : ∀ b : ℕ, Integrable (fun ω => V ω ^ b) μ := fun b => by simpa using hpow 0 b
  have hsum : ∀ (W : Ω → ℝ), (∀ n : ℕ, Integrable (fun ω => W ω ^ n) μ) → ∀ N,
      ∫ ω, expSum N (W ω) ∂μ = ∑ n ∈ range N, (I ^ n / n !) * ((∫ ω, W ω ^ n ∂μ : ℝ) : ℂ) := by
    intro W hW N
    simp only [expSum]
    rw [integral_finsetSum _ fun n _ => by exact ((hW n).ofReal (𝕜 := ℂ)).const_mul _]
    simp only [integral_const_mul, integral_complex_ofReal]
  have step : ∀ N, ∫ ω, expSum N (U ω) * expSum N (V ω) ∂μ = (∫ ω, expSum N (U ω) ∂μ) * ∫ ω, expSum N (V ω) ∂μ := by
    intro N
    have e : ∀ ω, expSum N (U ω) * expSum N (V ω) =
        ∑ n ∈ range N, ∑ m ∈ range N, (I ^ n / n ! * (I ^ m / m !)) * ((U ω ^ n * V ω ^ m : ℝ) : ℂ) := fun ω => by
      simp only [expSum, sum_mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      push_cast
      ring
    have hi : ∀ n m : ℕ, Integrable (fun ω => (I ^ n / n ! * (I ^ m / m !)) * ((U ω ^ n * V ω ^ m : ℝ) : ℂ)) μ := fun n m =>
      by exact ((hpow n m).ofReal (𝕜 := ℂ)).const_mul _
    simp only [e]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hi n m, hsum U hpow1, hsum V hpow2, sum_mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [integral_finsetSum _ fun m _ => hi n m]
    refine sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, integral_complex_ofReal, h]
    push_cast
    ring
  have hmeas : ∀ (W : Ω → ℝ), AEMeasurable W μ → ∀ N, AEStronglyMeasurable (fun ω => expSum N (W ω)) μ := fun W hW N =>
    ((continuous_expSum N).measurable.comp_aemeasurable hW).aestronglyMeasurable
  have lim1 : ∀ (W : Ω → ℝ), AEMeasurable W μ → (∀ᵐ ω ∂μ, |W ω| ≤ C) →
      Filter.Tendsto (fun N => ∫ ω, expSum N (W ω) ∂μ) Filter.atTop (nhds (∫ ω, exp ((W ω : ℂ) * I) ∂μ)) := by
    intro W hW hWC
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp C) (hmeas W hW) (integrable_const _) (fun N => ?_)
      (ae_of_all _ fun ω => tendsto_expSum (W ω))
    filter_upwards [hWC] with ω hω
    exact (norm_expSum_le N _).trans (Real.exp_le_exp.2 hω)
  have lim2 : Filter.Tendsto (fun N => ∫ ω, expSum N (U ω) * expSum N (V ω) ∂μ) Filter.atTop
      (nhds (∫ ω, exp (((U ω + V ω : ℝ) : ℂ) * I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp C * Real.exp C) (fun N => (hmeas U hU N).mul (hmeas V hV N))
      (integrable_const _) (fun N => ?_) (ae_of_all _ fun ω => ?_)
    · filter_upwards [hUC, hVC] with ω hu hv
      rw [norm_mul]
      exact mul_le_mul ((norm_expSum_le N _).trans (Real.exp_le_exp.2 hu)) ((norm_expSum_le N _).trans (Real.exp_le_exp.2 hv))
        (norm_nonneg _) (Real.exp_pos _).le
    · have e : exp (((U ω + V ω : ℝ) : ℂ) * I) = exp ((U ω : ℂ) * I) * exp ((V ω : ℂ) * I) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      rw [e]
      exact (tendsto_expSum (U ω)).mul (tendsto_expSum (V ω))
  have lim3 := (lim1 U hU hUC).mul (lim1 V hV hVC)
  simp_rw [← step] at lim3
  exact tendsto_nhds_unique lim2 lim3

/-! ## Two families of bounded variables -/

variable {ι κ : Type*}

/-- The variables of the two families at the positions `(ℕ × ι) ⊕ (ℕ × κ)`: `X i` at every `inl (n, i)` and `Z j` at every `inr (n, j)`.
A finite set of positions is then any finite list of the variables, with repetitions, so `κ(X₁, X₁, Z₁)` is a joint cumulant of
`copies X Z`. -/
@[expose] public def copies (X : ι → Ω → ℝ) (Z : κ → Ω → ℝ) : (ℕ × ι) ⊕ (ℕ × κ) → Ω → ℝ :=
  Sum.elim (fun p => X p.2) (fun q => Z q.2)

variable [DecidableEq ι] [DecidableEq κ]

/-- **With no mixed cumulant, mixed moments factor**: if every joint cumulant of variables from both families is `0`, then
`E[∏ X_{f k} ∏ Z_{g k}] = E[∏ X_{f k}] E[∏ Z_{g k}]` for all finite lists of indices. No moment needs to be finite. -/
public theorem integral_prod_mul_prod [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {Z : κ → Ω → ℝ}
    (h : ∀ S : Finset ((ℕ × ι) ⊕ (ℕ × κ)), (∃ p, Sum.inl p ∈ S) → (∃ q, Sum.inr q ∈ S) → jointCumulant μ (copies X Z) S = 0)
    {a b : ℕ} (f : Fin a → ι) (g : Fin b → κ) :
    ∫ ω, (∏ k, X (f k) ω) * ∏ k, Z (g k) ω ∂μ = (∫ ω, ∏ k, X (f k) ω ∂μ) * ∫ ω, ∏ k, Z (g k) ω ∂μ := by
  set U : Finset ((ℕ × ι) ⊕ (ℕ × κ)) := univ.image fun k : Fin a => Sum.inl (k.val, f k)
  set V : Finset ((ℕ × ι) ⊕ (ℕ × κ)) := univ.image fun k : Fin b => Sum.inr (k.val, g k)
  have hUV : Disjoint U V := by
    rw [disjoint_left]
    intro x hx hy
    simp only [U, V, mem_image, mem_univ, true_and] at hx hy
    obtain ⟨k, rfl⟩ := hx
    obtain ⟨l, hl⟩ := hy
    cases hl
  have key := moment_union_eq_mul (JointCumulants.moment μ (copies X Z)) (moment_empty _) hUV (fun A' hA' B' hB' hA hB => ?_)
    subset_rfl subset_rfl
  · have pU : ∀ ω, ∏ p ∈ U, copies X Z p ω = ∏ k, X (f k) ω := fun ω => by
      rw [prod_image fun k _ l _ e => Fin.ext (Prod.ext_iff.1 (Sum.inl_injective e)).1]
      rfl
    have pV : ∀ ω, ∏ p ∈ V, copies X Z p ω = ∏ k, Z (g k) ω := fun ω => by
      rw [prod_image fun k _ l _ e => Fin.ext (Prod.ext_iff.1 (Sum.inr_injective e)).1]
      rfl
    simp only [JointCumulants.moment, prod_union hUV, pU, pV] at key
    exact key
  · obtain ⟨x, hx⟩ := hA
    obtain ⟨y, hy⟩ := hB
    have hx' := hA' hx
    have hy' := hB' hy
    simp only [U, V, mem_image, mem_univ, true_and] at hx' hy'
    obtain ⟨k, rfl⟩ := hx'
    obtain ⟨l, rfl⟩ := hy'
    exact h _ ⟨_, mem_union_left _ hx⟩ ⟨_, mem_union_right _ hy⟩

private theorem pow_sum_mul {ι : Type*} [Fintype ι] (c x : ι → ℝ) (a : ℕ) :
    (∑ i, c i * x i) ^ a = ∑ f : Fin a → ι, (∏ k, c (f k)) * ∏ k, x (f k) := by
  rw [← Fin.prod_const, prod_univ_sum]
  simp [prod_mul_distrib]

private theorem abs_sum_mul_le {ι : Type*} [Fintype ι] (c x : ι → ℝ) {C : ℝ} (hx : ∀ i, |x i| ≤ C) :
    |∑ i, c i * x i| ≤ (∑ i, |c i|) * |C| := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hx i).trans (le_abs_self C)) (abs_nonneg _)

private theorem abs_prod_le {n : ℕ} (x : Fin n → ℝ) {C : ℝ} (hx : ∀ k, |x k| ≤ C) : |∏ k, x k| ≤ C ^ n := by
  rw [abs_prod]
  simpa using prod_le_prod (s := univ) (fun k _ => abs_nonneg (x k)) fun k _ => hx k

/-- **Bounded families with no mixed cumulant are independent.** If the variables `X i` and `Z j` are bounded by one constant, and every
joint cumulant of a list of them that takes at least one from each family is `0`, then the vector of the `X i` is independent of the vector
of the `Z j`. -/
public theorem indepFun_of_jointCumulant_eq_zero [Fintype ι] [Fintype κ] [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {Z : κ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : ∀ j, AEMeasurable (Z j) μ) {C : ℝ} (hXC : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ C)
    (hZC : ∀ j, ∀ᵐ ω ∂μ, |Z j ω| ≤ C)
    (h : ∀ S : Finset ((ℕ × ι) ⊕ (ℕ × κ)), (∃ p, Sum.inl p ∈ S) → (∃ q, Sum.inr q ∈ S) → jointCumulant μ (copies X Z) S = 0) :
    IndepFun (fun ω i => X i ω) (fun ω j => Z j ω) μ := by
  have bX : ∀ᵐ ω ∂μ, ∀ i, |X i ω| ≤ C := ae_all_iff.2 hXC
  have bZ : ∀ᵐ ω ∂μ, ∀ j, |Z j ω| ≤ C := ae_all_iff.2 hZC
  have mP : ∀ {a : ℕ} (f : Fin a → ι), AEMeasurable (fun ω => ∏ k, X (f k) ω) μ := fun f =>
    Finset.aemeasurable_fun_prod _ fun k _ => hX (f k)
  have mQ : ∀ {b : ℕ} (g : Fin b → κ), AEMeasurable (fun ω => ∏ k, Z (g k) ω) μ := fun g =>
    Finset.aemeasurable_fun_prod _ fun k _ => hZ (g k)
  have iP : ∀ {a : ℕ} (f : Fin a → ι), Integrable (fun ω => ∏ k, X (f k) ω) μ := fun f =>
    integrable_of_bound (mP f) (by filter_upwards [bX] with ω hω using abs_prod_le _ fun k => hω (f k))
  have iQ : ∀ {b : ℕ} (g : Fin b → κ), Integrable (fun ω => ∏ k, Z (g k) ω) μ := fun g =>
    integrable_of_bound (mQ g) (by filter_upwards [bZ] with ω hω using abs_prod_le _ fun k => hω (g k))
  have iPQ : ∀ {a b : ℕ} (f : Fin a → ι) (g : Fin b → κ), Integrable (fun ω => (∏ k, X (f k) ω) * ∏ k, Z (g k) ω) μ :=
    fun f g => integrable_of_bound ((mP f).mul (mQ g)) (by
      filter_upwards [bX, bZ] with ω hx hz
      rw [abs_mul]
      exact mul_le_mul (abs_prod_le _ fun k => (hx (f k)).trans (le_abs_self C))
        (abs_prod_le _ fun k => (hz (g k)).trans (le_abs_self C)) (abs_nonneg _) (by positivity))
  -- the moments of two linear forms factor
  have hmom : ∀ (c : ι → ℝ) (d : κ → ℝ) (a b : ℕ), ∫ ω, (∑ i, c i * X i ω) ^ a * (∑ j, d j * Z j ω) ^ b ∂μ =
      (∫ ω, (∑ i, c i * X i ω) ^ a ∂μ) * ∫ ω, (∑ j, d j * Z j ω) ^ b ∂μ := by
    intro c d a b
    have hfg : ∀ (f : Fin a → ι) (g : Fin b → κ),
        Integrable (fun ω => (∏ k, c (f k)) * (∏ k, X (f k) ω) * ((∏ k, d (g k)) * ∏ k, Z (g k) ω)) μ := fun f g =>
      ((iPQ f g).const_mul ((∏ k, c (f k)) * ∏ k, d (g k))).congr (ae_of_all _ fun ω => by simp only; ring)
    simp only [pow_sum_mul, sum_mul_sum]
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => hfg f g,
      integral_finsetSum _ fun f _ => (iP f).const_mul _, integral_finsetSum _ fun g _ => (iQ g).const_mul _, sum_mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [integral_finsetSum _ fun g _ => hfg f g]
    refine sum_congr rfl fun g _ => ?_
    have e : ∀ ω, (∏ k, c (f k)) * (∏ k, X (f k) ω) * ((∏ k, d (g k)) * ∏ k, Z (g k) ω) =
        ((∏ k, c (f k)) * ∏ k, d (g k)) * ((∏ k, X (f k) ω) * ∏ k, Z (g k) ω) := fun ω => by ring
    simp only [e, integral_const_mul, integral_prod_mul_prod h]
    ring
  have mX : AEMeasurable (fun ω i => X i ω) μ := aemeasurable_pi_lambda _ hX
  have mZ : AEMeasurable (fun ω j => Z j ω) μ := aemeasurable_pi_lambda _ hZ
  rw [indepFun_iff_charFunDual_prod mX mZ]
  intro L
  simp only [charFunDual_apply]
  rw [integral_map (mX.prodMk mZ) (by fun_prop), integral_map mX (by fun_prop), integral_map mZ (by fun_prop)]
  set c : ι → ℝ := fun i => L ((fun j => if i = j then 1 else 0), 0)
  set d : κ → ℝ := fun j => L (0, fun i => if j = i then 1 else 0)
  have hLX : ∀ x : ι → ℝ, (L.comp (.inl ℝ _ _)) x = ∑ i, c i * x i := fun x => by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    exact sum_congr rfl fun i _ => by simp [c, mul_comm]
  have hLZ : ∀ z : κ → ℝ, (L.comp (.inr ℝ _ _)) z = ∑ j, d j * z j := fun z => by
    rw [← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ]
    exact sum_congr rfl fun j _ => by simp [d, mul_comm]
  have hL : ∀ (x : ι → ℝ) (z : κ → ℝ), L (x, z) = (∑ i, c i * x i) + ∑ j, d j * z j := fun x z => by
    rw [← hLX, ← hLZ]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [hL, hLX, hLZ]
  refine integral_exp_add (C := (∑ i, |c i|) * |C| + (∑ j, |d j|) * |C|) ?_ ?_ ?_ ?_ (hmom c d)
  · exact Finset.aemeasurable_fun_sum _ fun i _ => (hX i).const_mul _
  · exact Finset.aemeasurable_fun_sum _ fun j _ => (hZ j).const_mul _
  · filter_upwards [bX] with ω hω
    exact (abs_sum_mul_le c _ hω).trans (le_add_of_nonneg_right (by positivity))
  · filter_upwards [bZ] with ω hω
    exact (abs_sum_mul_le d _ hω).trans (le_add_of_nonneg_left (by positivity))

/-- **Independence is the absence of mixed cumulants, for bounded families**: print's "for bounded variables this is equivalent to
independence", for two finite families. -/
public theorem indepFun_iff_jointCumulant_eq_zero [Fintype ι] [Fintype κ] [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} {Z : κ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) (hZ : ∀ j, AEMeasurable (Z j) μ) {C : ℝ} (hXC : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ C)
    (hZC : ∀ j, ∀ᵐ ω ∂μ, |Z j ω| ≤ C) :
    IndepFun (fun ω i => X i ω) (fun ω j => Z j ω) μ ↔
      ∀ S : Finset ((ℕ × ι) ⊕ (ℕ × κ)), (∃ p, Sum.inl p ∈ S) → (∃ q, Sum.inr q ∈ S) → jointCumulant μ (copies X Z) S = 0 := by
  refine ⟨fun hind S ⟨p, hp⟩ ⟨q, hq⟩ => ?_, indepFun_of_jointCumulant_eq_zero hX hZ hXC hZC⟩
  set A := S.filter fun x => x.isLeft
  set B := S.filter fun x => ¬ x.isLeft
  have hAB : Disjoint A B := disjoint_filter_filter_not S S _
  have hφ : Measurable fun (x : ι → ℝ) (i : A) => Sum.elim (fun p : ℕ × ι => x p.2) (fun _ => 0) i.1 :=
    measurable_pi_lambda _ fun i => by
      rcases i with ⟨⟨n, k⟩ | r, hi⟩
      exacts [measurable_pi_apply k, measurable_const]
  have hψ : Measurable fun (z : κ → ℝ) (j : B) => Sum.elim (fun _ => 0) (fun q : ℕ × κ => z q.2) j.1 :=
    measurable_pi_lambda _ fun j => by
      rcases j with ⟨r | ⟨n, k⟩, hj⟩
      exacts [measurable_const, measurable_pi_apply k]
  have hind' : IndepFun (fun ω (i : A) => copies X Z i ω) (fun ω (j : B) => copies X Z j ω) μ := by
    convert hind.comp hφ hψ using 1
    · funext ω i
      rcases i with ⟨⟨n, k⟩ | r, hi⟩
      · rfl
      · simp [A] at hi
    · funext ω j
      rcases j with ⟨r | ⟨n, k⟩, hj⟩
      · simp [B] at hj
      · rfl
  have hY : ∀ x, AEMeasurable (copies X Z x) μ := fun x => by
    rcases x with ⟨n, k⟩ | ⟨n, k⟩
    exacts [hX k, hZ k]
  have := jointCumulant_union_eq_zero hY hAB hind' subset_rfl subset_rfl ⟨_, mem_filter.2 ⟨hp, rfl⟩⟩
    ⟨_, mem_filter.2 ⟨hq, by simp⟩⟩
  rwa [filter_union_filter_not_eq] at this

end AISafetyAtlas.Learning.CumulantIndependence
