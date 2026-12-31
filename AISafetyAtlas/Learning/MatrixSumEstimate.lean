module

public import AISafetyAtlas.Learning.Isserlis

import Mathlib.Tactic

/-!
# The matrix sum estimate of the permanent

The matrix sum estimate guesses the permanent of an `n × n` matrix from the sum of its entries alone:
`E_ms(A) = n! / n^(2n) · (∑ A_ij)^n`. For a matrix of independent standard normal entries this module computes the means it needs, and finds
which accuracy properties the estimate has.

* `integral_pow_of_hasGaussianLaw` -- **the moments of a Gaussian**: for a real Gaussian `Y` of mean `0` and variance `v`, `E[Y^m]` is `0` for odd `m`
  and `v^k (2k - 1)‼` for `m = 2k` (`pairCount_even`, `pairCount_odd`). It is Isserlis' theorem with every factor the same.
* `integral_permanent_mul_pow` -- `E[perm(A) · S^n] = (n!)²`, where `S` is the sum of the entries.
* `matrixSum_selfAccurate_iff` -- **the matrix sum estimate is self-accurate only for `n ≤ 1`**: `E[(perm - E_ms) E_ms] = 0` if and only if
  `n! = (2n - 1)‼`.
* `matrixSum_accurate_one_iff` -- it is `1`-accurate exactly for odd `n`, and for `n = 0`.
* `msOLS_accurate` -- **equation (15)**: print's correction of the estimate is accurate for `1`, for the estimate, and for itself.
* `rowColMs`, `rowColMs_neg` -- **equation (16)** and footnote 26 of §5.2: for every odd `n ≥ 3` the merge of equation (16) is negative
  on every matrix with a zero row, a zero column and a positive sum of entries; print's example is a single entry `1`.
* `rowColOLS_leastSquares`, `rowColOLS_accurate` -- **the merge of the row sum and column sum estimates**, `nⁿ/(nⁿ + n!)` times their sum, for any
  independent entries of mean `0` and mean square `1`. `rowColOLS_accurate_matrixSum_iff`: it is not accurate for the matrix sum estimate.
* `rowColMsOLS_leastSquares`, `rowColMsOLS_accurate` -- **the least squares merge of all three estimates.**
* `rowColMs_accurate_iff` -- equation (16) as printed is that merge only for `n = 2`: a factor stands at the wrong side of a bracket.

## Provenance

P. Christiano, J. Hilton, A. Lincoln, E. Neyman and M. Xu, *Towards a law of iterated expectations for heuristic estimators*, arXiv 2410.01290 (2024),
§5.1, pp. 26–27. With `r = n!/nⁿ` and `b` the coefficient of equation (15), print has the coefficient `(1 − r) b` for the row sum and column sum
estimates in equation (16). It must be `1 − r b`, which is what the denominator of the same equation has.
Print says the estimate is not self-accurate for `n > 2`; it is not for `n = 2` either. The entries may live on any probability space.
-/

namespace AISafetyAtlas.Learning.MatrixSumEstimate

open MeasureTheory ProbabilityTheory Finset
open scoped Nat

/-! ## The moments of a Gaussian -/

/-- The sum over the pairings of `m` points when every pair weighs `c`: `0` for odd `m`, and `c^k (2k - 1)‼` for `m = 2k`. -/
@[expose] public def pairCount (c : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | m + 2 => (m + 1) * c * pairCount c m

public theorem pairCount_even (c : ℝ) (k : ℕ) : pairCount c (2 * k) = c ^ k * (2 * k - 1)‼ := by
  induction k with
  | zero => simp [pairCount]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, pairCount, ih]
    rcases k with _ | k
    · simp
    · rw [show 2 * (k + 1) + 2 - 1 = (2 * k + 1) + 2 by omega, Nat.doubleFactorial_add_two, show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      push_cast; ring

public theorem pairCount_odd (c : ℝ) (k : ℕ) : pairCount c (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pairCount, ih, mul_zero]

private theorem pairingSum_const (c : ℝ) (m : ℕ) : ∀ s : Finset ℕ, #s = m → ELU.pairingSum (fun _ _ => c) s = pairCount c m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro s hs
    rcases s.eq_empty_or_nonempty with rfl | hne
    · subst hs; exact Isserlis.pairingSum_empty _
    set a := s.min' hne
    have hsa : s = insert a (s.erase a) := (insert_erase (min'_mem s hne)).symm
    have ha : ∀ b ∈ s.erase a, a < b := fun b hb => min'_lt_of_mem_erase_min' s hne hb
    rw [hsa, Isserlis.pairingSum_insert_of_lt _ ha]
    have hc : #(s.erase a) = m - 1 := by rw [card_erase_of_mem (min'_mem s hne), hs]
    rcases m with _ | _ | m
    · simp at hs; exact absurd hs hne.ne_empty
    · rw [card_eq_zero.1 (by omega : #(s.erase a) = 0)]; rfl
    · rw [sum_congr rfl fun j hj => by rw [ih m (by omega) _ (by rw [card_erase_of_mem hj, hc]; omega)], sum_const, hc, nsmul_eq_mul, pairCount]
      push_cast; ring

/-- **The moments of a Gaussian.** For a real Gaussian `Y` of mean `0`, `E[Y^m]` is the sum over the pairings of `m` points, each pair weighing the
variance: `0` for odd `m` and `Var(Y)^k (2k - 1)‼` for `m = 2k`. -/
public theorem integral_pow_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} (h : HasGaussianLaw Y μ) (hm : ∫ ω, Y ω ∂μ = 0)
    (m : ℕ) : ∫ ω, Y ω ^ m ∂μ = pairCount Var[Y; μ] m := by
  let X : Ω → Unit → ℝ := fun ω _ => Y ω
  have hX : HasGaussianLaw X μ := h.map_fun (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ ℝ)
  have e := Isserlis.integral_prod_eq_sum_powerset hX (range m) (fun _ => ())
  simp only [X, prod_const, card_range, hm] at e
  rw [e, sum_eq_single (range m)]
  · rw [sdiff_self, bot_eq_empty, card_empty, pow_zero, mul_one, covariance_self h.aemeasurable]
    exact pairingSum_const _ m _ (card_range m)
  · intro t ht hne
    have : (range m \ t).Nonempty := sdiff_nonempty.2 fun hsub => hne (subset_antisymm (mem_powerset.1 ht) hsub)
    rw [zero_pow (card_ne_zero.2 this), mul_zero]
  · intro h'; exact absurd (mem_powerset_self _) h'

/-! ## A matrix of independent standard normal entries -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {A : Ω → Fin n → Fin n → ℝ}

/-- The entries of the random matrix `A` are independent standard normal numbers. -/
public structure StandardNormal (μ : Measure Ω) (A : Ω → Fin n → Fin n → ℝ) : Prop where
  law : ∀ e : Fin n × Fin n, HasLaw (fun ω => A ω e.1 e.2) (gaussianReal 0 1) μ
  indep : iIndepFun (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) μ

/-- The sum of the entries of a matrix. -/
@[expose] public def entrySum (a : Fin n → Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i j

private def Moments (μ : Measure Ω) (f : Ω → ℝ) : Prop := ∀ p : NNReal, 0 < p → MemLp f p μ

section Moments
variable {f g : Ω → ℝ}

private theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) : Moments μ fun ω => f ω * g ω := fun p hp => by
  have : ENNReal.HolderTriple (2 * p : NNReal) (2 * p : NNReal) p := ⟨by
    rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv hp.ne', ← ENNReal.coe_add]; congr 1; field_simp; norm_num⟩
  exact (hg (2 * p) (by positivity)).mul' (hf (2 * p) (by positivity))

private theorem Moments.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i, Moments μ (f i)) : Moments μ fun ω => ∑ i ∈ s, f i ω :=
  fun p hp => memLp_finsetSum _ fun i _ => h i p hp

private theorem Moments.prod [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i, Moments μ (f i)) :
    Moments μ fun ω => ∏ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => intro p _; simpa using memLp_const (μ := μ) (p := (p : ENNReal)) (1 : ℝ)
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

private theorem Moments.const' [IsProbabilityMeasure μ] (c : ℝ) : Moments μ fun _ => c := fun _ _ => memLp_const c

private theorem Moments.add (hf : Moments μ f) (hg : Moments μ g) : Moments μ fun ω => f ω + g ω := fun p hp => (hf p hp).add (hg p hp)

private theorem Moments.sub' (hf : Moments μ f) (hg : Moments μ g) : Moments μ fun ω => f ω - g ω := fun p hp => (hf p hp).sub (hg p hp)

private theorem Moments.integrable (h : Moments μ f) : Integrable f μ := by
  simpa using memLp_one_iff_integrable.1 (by simpa using h 1 one_pos)

end Moments

private theorem StandardNormal.gaussian (h : StandardNormal μ A) (e : Fin n × Fin n) : HasGaussianLaw (fun ω => A ω e.1 e.2) μ :=
  (h.law e).hasGaussianLaw

private theorem StandardNormal.mean (h : StandardNormal μ A) (e : Fin n × Fin n) : ∫ ω, A ω e.1 e.2 ∂μ = 0 := by
  rw [(h.law e).integral_eq, integral_id_gaussianReal]

private theorem StandardNormal.moments (h : StandardNormal μ A) (e : Fin n × Fin n) : Moments μ fun ω => A ω e.1 e.2 :=
  fun _ _ => (h.gaussian e).memLp ENNReal.coe_ne_top

private theorem StandardNormal.integral_pow (h : StandardNormal μ A) (e : Fin n × Fin n) (k : ℕ) : ∫ ω, A ω e.1 e.2 ^ k ∂μ = pairCount 1 k := by
  rw [integral_pow_of_hasGaussianLaw (h.gaussian e) (h.mean e), (h.law e).variance_eq, variance_id_gaussianReal]; simp

private theorem prod_fibres {m : ℕ} (a : Fin n → Fin n → ℝ) (g : Fin m → Fin n × Fin n) :
    ∏ i, a (g i).1 (g i).2 = ∏ e, a e.1 e.2 ^ #{i | g i = e} := by
  rw [← prod_fiberwise univ g]
  refine prod_congr rfl fun e _ => ?_
  rw [prod_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], prod_const]

/-- The mean of a product of entries: the product over the entries of the moments of the number of times each occurs. -/
private theorem StandardNormal.integral_prod_mul_prod (h : StandardNormal μ A) {m : ℕ} (g : Fin n → Fin n × Fin n) (f : Fin m → Fin n × Fin n) :
    ∫ ω, (∏ i, A ω (g i).1 (g i).2) * ∏ k, A ω (f k).1 (f k).2 ∂μ = ∏ e, pairCount 1 (#{i | g i = e} + #{k | f k = e}) := by
  simp_rw [prod_fibres, ← prod_mul_distrib, ← pow_add]
  rw [h.indep.integral_fun_prod_comp (f := fun e x => x ^ (#{i | g i = e} + #{k | f k = e})) (fun e => (h.law e).aemeasurable)
    (fun _ => (continuous_pow _).aestronglyMeasurable)]
  exact prod_congr rfl fun e _ => h.integral_pow e _

private theorem fibre_total (g : Fin n → Fin n × Fin n) : ∑ e, #{i | g i = e} = n := by
  rw [← card_eq_sum_card_fiberwise (f := g) (fun _ _ => mem_univ _), card_univ, Fintype.card_fin]

/-- With `g` one-to-one and `f` as long, the product of the moments is `1` if `f` hits every entry as often as `g` does, and `0` otherwise. -/
private theorem prod_pairCount {g f : Fin n → Fin n × Fin n} (hg : Function.Injective g) :
    ∏ e, pairCount 1 (#{i | g i = e} + #{k | f k = e}) = if ∀ e, #{k | f k = e} = #{i | g i = e} then 1 else 0 := by
  have le1 (e) : #{i | g i = e} ≤ 1 := card_le_one.2 fun a ha b hb => hg ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
  split_ifs with hc
  · refine prod_eq_one fun e _ => ?_
    rw [hc e]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (le1 e) with h0 | h1
    · rw [h0]; rfl
    · rw [h1]; simp [pairCount]
  · have : ¬ ∀ e ∈ univ, #{i | g i = e} ≤ #{k | f k = e} := fun hle =>
      hc fun e => ((sum_eq_sum_iff_of_le hle).1 (by rw [fibre_total, fibre_total]) e (mem_univ e)).symm
    push Not at this
    obtain ⟨e, -, he⟩ := this
    refine prod_eq_zero (mem_univ e) ?_
    have := le1 e
    rw [show #{k | f k = e} = 0 by omega, show #{i | g i = e} = 1 by omega]
    rfl

/-- The maps that hit every entry as often as a one-to-one `g` are `g` after a permutation, so there are `n!` of them. -/
private theorem card_sameFibres {g : Fin n → Fin n × Fin n} (hg : Function.Injective g) :
    #{f : Fin n → Fin n × Fin n | ∀ e, #{k | f k = e} = #{i | g i = e}} = n ! := by
  have im : ({f : Fin n → Fin n × Fin n | ∀ e, #{k | f k = e} = #{i | g i = e}} : Finset _) = univ.image fun π : Equiv.Perm (Fin n) => g ∘ π := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hf
      have hit (k : Fin n) : ∃ i, g i = f k := by
        have : 0 < #{i | g i = f k} := by rw [← hf]; exact card_pos.2 ⟨k, by simp⟩
        obtain ⟨i, hi⟩ := card_pos.1 this
        exact ⟨i, (mem_filter.1 hi).2⟩
      choose π hπ using hit
      have inj : Function.Injective π := fun a b hab => by
        have hle : #{k | f k = f a} ≤ 1 := by
          rw [hf]; exact card_le_one.2 fun x hx y hy => hg ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
        exact card_le_one.1 hle a (by simp) b (by simp [← hπ, hab])
      refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), funext fun k => ?_⟩
      simp [hπ]
    · rintro ⟨π, rfl⟩ e
      simp only [Function.comp_apply, card_filter]
      exact Equiv.sum_comp π (fun i => if g i = e then 1 else 0)
  have inj : Function.Injective fun π : Equiv.Perm (Fin n) => g ∘ π := fun π π' hpp => Equiv.ext fun k => hg (congrFun hpp k)
  rw [im, card_image_of_injective _ inj, card_univ, Fintype.card_perm, Fintype.card_fin]

private theorem StandardNormal.moments_entrySum [IsProbabilityMeasure μ] (h : StandardNormal μ A) : Moments μ fun ω => entrySum (A ω) :=
  Moments.sum _ fun i => Moments.sum _ fun j => h.moments (i, j)

private theorem StandardNormal.moments_permanent [IsProbabilityMeasure μ] (h : StandardNormal μ A) :
    Moments μ fun ω => AccurateEstimates.permanent (A ω) :=
  Moments.sum _ fun σ => Moments.prod _ fun i => h.moments (σ i, i)

private theorem entrySum_eq (a : Fin n → Fin n → ℝ) : entrySum a = ∑ e : Fin n × Fin n, a e.1 e.2 := by
  rw [entrySum, Fintype.sum_prod_type]

/-- A sum of products of `n` different entries, one for each `g t`: its mean product with `S^n` is `n!` for each of them. -/
private theorem StandardNormal.integral_sum_mul_pow (h : StandardNormal μ A) {T : Type*} [Fintype T] {g : T → Fin n → Fin n × Fin n}
    (hg : ∀ t, Function.Injective (g t)) :
    ∫ ω, (∑ t, ∏ i, A ω (g t i).1 (g t i).2) * entrySum (A ω) ^ n ∂μ = Fintype.card T * (n ! : ℝ) := by
  have := h.indep.isProbabilityMeasure
  have expand (ω : Ω) : (∑ t, ∏ i, A ω (g t i).1 (g t i).2) * entrySum (A ω) ^ n =
      ∑ t, ∑ f : Fin n → Fin n × Fin n, (∏ i, A ω (g t i).1 (g t i).2) * ∏ k, A ω (f k).1 (f k).2 := by
    rw [entrySum_eq, ← Fin.prod_const, Fintype.prod_sum, sum_mul]
    exact sum_congr rfl fun t _ => mul_sum _ _ _
  have mt (t : T) (f : Fin n → Fin n × Fin n) : Integrable (fun ω => (∏ i, A ω (g t i).1 (g t i).2) * ∏ k, A ω (f k).1 (f k).2) μ :=
    ((Moments.prod _ fun i => h.moments (g t i)).mul (Moments.prod _ fun k => h.moments (f k))).integrable
  simp_rw [expand]
  rw [integral_finsetSum _ fun t _ => integrable_finsetSum _ fun f _ => mt t f]
  have term (t : T) : ∫ ω, ∑ f : Fin n → Fin n × Fin n, (∏ i, A ω (g t i).1 (g t i).2) * ∏ k, A ω (f k).1 (f k).2 ∂μ = n ! := by
    rw [integral_finsetSum _ fun f _ => mt t f]
    calc ∑ f : Fin n → Fin n × Fin n, ∫ ω, (∏ i, A ω (g t i).1 (g t i).2) * ∏ k, A ω (f k).1 (f k).2 ∂μ
        = ∑ f : Fin n → Fin n × Fin n, if ∀ e, #{k | f k = e} = #{i | g t i = e} then (1 : ℝ) else 0 :=
          sum_congr rfl fun f _ => (h.integral_prod_mul_prod (g t) f).trans (prod_pairCount (hg t))
      _ = n ! := by rw [sum_boole, card_sameFibres (hg t)]
  rw [sum_congr rfl fun t _ => term t, sum_const, card_univ, nsmul_eq_mul]

/-- `E[perm(A) · S^n] = (n!)²`, where `S` is the sum of the entries: of the `n^(2n) · n!` terms only `n! · n!` have a mean, and it is `1`. -/
public theorem integral_permanent_mul_pow (h : StandardNormal μ A) :
    ∫ ω, AccurateEstimates.permanent (A ω) * entrySum (A ω) ^ n ∂μ = (n ! : ℝ) ^ 2 := by
  have := h.integral_sum_mul_pow (g := fun (σ : Equiv.Perm (Fin n)) i => (σ i, i)) fun σ a b hab => (Prod.ext_iff.1 hab).2
  rw [Fintype.card_perm, Fintype.card_fin, ← sq] at this
  exact this

/-- The products of the row sums and of the column sums: `E[∏ᵢ rowᵢ · S^n] = nⁿ n!`, and the same for the columns. -/
private theorem StandardNormal.integral_rows_mul_pow (h : StandardNormal μ A) :
    ∫ ω, (∏ i, ∑ j, A ω i j) * entrySum (A ω) ^ n ∂μ = (n : ℝ) ^ n * (n !) ∧
      ∫ ω, (∏ j, ∑ i, A ω i j) * entrySum (A ω) ^ n ∂μ = (n : ℝ) ^ n * (n !) := by
  have r := h.integral_sum_mul_pow (g := fun (g : Fin n → Fin n) i => (i, g i)) fun g a b hab => (Prod.ext_iff.1 hab).1
  have c := h.integral_sum_mul_pow (g := fun (g : Fin n → Fin n) i => (g i, i)) fun g a b hab => (Prod.ext_iff.1 hab).2
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at r c
  simp only [Fintype.prod_sum]
  exact ⟨r, c⟩

/-- For `n ≥ 1` the permanent has mean `0`. -/
public theorem integral_permanent (h : StandardNormal μ A) (hn : 1 ≤ n) : ∫ ω, AccurateEstimates.permanent (A ω) ∂μ = 0 := by
  have := h.indep.isProbabilityMeasure
  have one (σ : Equiv.Perm (Fin n)) : (fun ω => ∏ i, A ω (σ i) i) =
      fun ω => (∏ i, A ω (σ i, i).1 (σ i, i).2) * ∏ k : Fin 0, A ω (Fin.elim0 k : Fin n × Fin n).1 (Fin.elim0 k : Fin n × Fin n).2 := by
    funext ω; simp
  simp only [AccurateEstimates.permanent, Matrix.permanent, Matrix.of_apply]
  rw [integral_finsetSum _ fun σ _ => (Moments.prod _ fun i => h.moments (σ i, i)).integrable]
  refine sum_eq_zero fun σ _ => ?_
  rw [one σ, h.integral_prod_mul_prod]
  refine prod_eq_zero (mem_univ (σ ⟨0, hn⟩, ⟨0, hn⟩)) ?_
  convert (rfl : pairCount 1 1 = 0) using 2
  all_goals first | rfl | simp [Finset.filter_eq']

/-- The sum of the entries is Gaussian, with mean `0` and variance `n²`, so `E[S^m]` is `0` for odd `m` and `n^(2k) (2k - 1)‼` for `m = 2k`. -/
public theorem integral_entrySum_pow (h : StandardNormal μ A) (m : ℕ) : ∫ ω, entrySum (A ω) ^ m ∂μ = pairCount ((n : ℝ) ^ 2) m := by
  have := h.indep.isProbabilityMeasure
  have hS : HasGaussianLaw (fun ω => entrySum (A ω)) μ := by
    simp_rw [entrySum_eq]; exact h.indep.hasGaussianLaw_fun_sum h.gaussian
  have mean : ∫ ω, entrySum (A ω) ∂μ = 0 := by
    simp_rw [entrySum_eq]; rw [integral_finsetSum _ fun e _ => (h.gaussian e).integrable]; simp [h.mean]
  have var : Var[fun ω => entrySum (A ω); μ] = (n : ℝ) ^ 2 := by
    have e : (fun ω => entrySum (A ω)) = ∑ e : Fin n × Fin n, fun ω => A ω e.1 e.2 := by funext ω; simp [entrySum_eq]
    rw [e, IndepFun.variance_sum (fun e _ => (h.gaussian e).memLp_two) fun a _ b _ hab => h.indep.indepFun hab]
    simp_rw [fun e => (h.law e).variance_eq, variance_id_gaussianReal]
    simp [sq]
  rw [integral_pow_of_hasGaussianLaw hS mean, var]

/-! ## Which accuracy properties the estimate has -/

private theorem factorial_le_doubleFactorial : ∀ n : ℕ, n ! ≤ (2 * n - 1)‼ ∧ (2 ≤ n → n ! < (2 * n - 1)‼)
  | 0 => ⟨le_rfl, by omega⟩
  | 1 => ⟨le_rfl, by omega⟩
  | n + 2 => by
    have ih := (factorial_le_doubleFactorial (n + 1)).1
    rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] at ih
    rw [show 2 * (n + 2) - 1 = 2 * n + 1 + 2 by omega, Nat.doubleFactorial_add_two, Nat.factorial_succ]
    have : n + 2 < 2 * n + 1 + 2 := by omega
    exact ⟨Nat.mul_le_mul this.le ih, fun _ => Nat.mul_lt_mul_of_lt_of_le this ih ((Nat.factorial_pos _).trans_le ih)⟩

private theorem doubleFactorial_le_succ : ∀ n : ℕ, n‼ ≤ (n + 1)‼
  | 0 => le_rfl
  | 1 => by decide
  | n + 2 => by
    rw [Nat.doubleFactorial_add_two, show n + 2 + 1 = n + 1 + 2 by ring, Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) (doubleFactorial_le_succ n)

/-- The spread `(2n - 1)‼ - (n - 1)‼²` of `S^n` for even `n ≥ 2`, over `n^(2n)`, is positive. -/
private theorem sq_doubleFactorial_lt {n : ℕ} (hn : 2 ≤ n) : (n - 1)‼ ^ 2 < (2 * n - 1)‼ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, sq]
  calc m‼ * m‼ ≤ (m + 1)‼ * m‼ := Nat.mul_le_mul_right _ (doubleFactorial_le_succ m)
    _ = (m + 1) ! := (Nat.factorial_eq_mul_doubleFactorial m).symm
    _ < _ := (factorial_le_doubleFactorial (m + 1)).2 hn

private theorem StandardNormal.moments_pow [IsProbabilityMeasure μ] (h : StandardNormal μ A) (k : ℕ) : Moments μ fun ω => entrySum (A ω) ^ k := by
  simpa using Moments.prod (range k) fun _ => h.moments_entrySum

/-- The error of an estimate `α S^n + β` against a predictor `γ S^n + δ`, from the means above. -/
private theorem StandardNormal.integral_affine (h : StandardNormal μ A) (hn : 1 ≤ n) (α β γ δ : ℝ) :
    ∫ ω, (AccurateEstimates.permanent (A ω) - (α * entrySum (A ω) ^ n + β)) * (γ * entrySum (A ω) ^ n + δ) ∂μ =
      γ * (n ! : ℝ) ^ 2 - (α * γ * pairCount ((n : ℝ) ^ 2) (2 * n) + (α * δ + β * γ) * pairCount ((n : ℝ) ^ 2) n + β * δ) := by
  have := h.indep.isProbabilityMeasure
  have e (ω : Ω) : (AccurateEstimates.permanent (A ω) - (α * entrySum (A ω) ^ n + β)) * (γ * entrySum (A ω) ^ n + δ) =
      (γ * (AccurateEstimates.permanent (A ω) * entrySum (A ω) ^ n) + δ * AccurateEstimates.permanent (A ω)) -
        (α * γ * entrySum (A ω) ^ (2 * n) + (α * δ + β * γ) * entrySum (A ω) ^ n + β * δ) := by ring
  have iPS := (h.moments_permanent.mul (h.moments_pow n)).integrable
  have iP := h.moments_permanent.integrable
  have iS2 := (h.moments_pow (2 * n)).integrable
  have iS := (h.moments_pow n).integrable
  have j1 : Integrable (fun ω => γ * (AccurateEstimates.permanent (A ω) * entrySum (A ω) ^ n) + δ * AccurateEstimates.permanent (A ω)) μ :=
    (iPS.const_mul γ).add (iP.const_mul δ)
  have j2 : Integrable (fun ω => α * γ * entrySum (A ω) ^ (2 * n) + (α * δ + β * γ) * entrySum (A ω) ^ n) μ := (iS2.const_mul _).add (iS.const_mul _)
  have j3 : Integrable (fun ω => α * γ * entrySum (A ω) ^ (2 * n) + (α * δ + β * γ) * entrySum (A ω) ^ n + β * δ) μ := j2.add (integrable_const _)
  simp_rw [e]
  rw [integral_sub j1 j3, integral_add (iPS.const_mul γ) (iP.const_mul δ), integral_add j2 (integrable_const _),
    integral_add (iS2.const_mul _) (iS.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    integral_permanent_mul_pow h, integral_permanent h hn, integral_entrySum_pow h, integral_entrySum_pow h]
  simp

private theorem matrixSum_eq (a : Fin n → Fin n → ℝ) : AccurateEstimates.matrixSum a = n ! / (n : ℝ) ^ (2 * n) * entrySum a ^ n := rfl

/-- **The matrix sum estimate is self-accurate only for `n ≤ 1`.** For a matrix of independent standard normal entries,
`E[(perm - E_ms) E_ms] = (n!)² (n! - (2n - 1)‼) / n^(2n)`, which is `0` only when `n! = (2n - 1)‼`. Print says it is not self-accurate for `n > 2`. -/
public theorem matrixSum_selfAccurate_iff (h : StandardNormal μ A) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω))
      (fun ω => AccurateEstimates.matrixSum (A ω)) ↔ n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AccurateEstimates.Accurate, AccurateEstimates.permanent, AccurateEstimates.matrixSum, Matrix.permanent]
  have e := h.integral_affine hn (n ! / (n : ℝ) ^ (2 * n)) 0 (n ! / (n : ℝ) ^ (2 * n)) 0
  simp only [add_zero, mul_zero, zero_mul, ← matrixSum_eq, pairCount_even, ← pow_mul] at e
  rw [AccurateEstimates.Accurate, e]
  have hp : (n : ℝ) ^ (2 * n) ≠ 0 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  have key : (n ! / (n : ℝ) ^ (2 * n)) * (n ! : ℝ) ^ 2 - n ! / (n : ℝ) ^ (2 * n) * (n ! / (n : ℝ) ^ (2 * n)) * ((n : ℝ) ^ (2 * n) * (2 * n - 1)‼) =
      (n ! : ℝ) ^ 2 / (n : ℝ) ^ (2 * n) * ((n ! : ℝ) - (2 * n - 1)‼) := by field_simp
  rw [key, mul_eq_zero, or_iff_right (div_ne_zero (pow_ne_zero 2 hf) hp), sub_eq_zero]
  norm_cast
  constructor
  · intro heq; by_contra hlt; exact absurd heq ((factorial_le_doubleFactorial n).2 (by omega)).ne
  · intro hle; obtain rfl : n = 1 := by omega
    rfl

/-- For even `n` the matrix sum estimate is never negative. -/
public theorem matrixSum_nonneg (hn : Even n) (a : Fin n → Fin n → ℝ) : 0 ≤ AccurateEstimates.matrixSum a :=
  mul_nonneg (by positivity) (hn.pow_nonneg _)

/-- **The matrix sum estimate is `1`-accurate only for odd `n`** (and for `n = 0`): for even `n ≥ 2` its mean is `n! (n - 1)‼ / n^n`, while the
permanent has mean `0`. -/
public theorem matrixSum_accurate_one_iff (h : StandardNormal μ A) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω)) (fun _ => 1) ↔
      n = 0 ∨ Odd n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [AccurateEstimates.Accurate, AccurateEstimates.permanent, AccurateEstimates.matrixSum, Matrix.permanent]
  have e := h.integral_affine hn (n ! / (n : ℝ) ^ (2 * n)) 0 0 1
  simp only [add_zero, mul_zero, zero_mul, mul_one, zero_add, ← matrixSum_eq] at e
  rw [AccurateEstimates.Accurate]
  simp_rw [mul_one]
  rw [e, zero_sub, neg_eq_zero, mul_eq_zero, or_iff_right (div_ne_zero (by positivity) (by positivity)), or_iff_right hn.ne']
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [pairCount_even]
    have hk : ((2 * k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hd : (((2 * k - 1)‼ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ((Nat.factorial_pos k).trans_le (factorial_le_doubleFactorial k).1).ne'
    exact ⟨fun h0 => absurd h0 (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hk)) hd),
      fun ho => absurd ho (Nat.not_odd_iff_even.2 (even_two_mul k))⟩
  · simp [pairCount_odd]

/-- The mean of the matrix sum estimate: `n! (n - 1)‼ / n^n` for even `n`, `0` for odd `n`. -/
@[expose] public noncomputable def msMean (n : ℕ) : ℝ := if Even n then n ! * (n - 1)‼ / (n : ℝ) ^ n else 0

/-- The coefficient of equation (15): `n! / ((2n - 1)‼ - (n - 1)‼²)` for even `n`, and `n! / (2n - 1)‼` for odd `n`. -/
@[expose] public noncomputable def msSlope (n : ℕ) : ℝ := n ! / ((2 * n - 1)‼ - if Even n then ((n - 1)‼ : ℝ) ^ 2 else 0)

/-- **Equation (15)**: the least squares estimate of the permanent from `1` and the matrix sum estimate. -/
@[expose] public noncomputable def msOLS (a : Fin n → Fin n → ℝ) : ℝ := msSlope n * (AccurateEstimates.matrixSum a - msMean n)

/-- **Equation (15) is accurate** for `1`, for the matrix sum estimate and for itself, for every `n ≥ 1`, so it is the least squares estimate from these two
predictors. -/
public theorem msOLS_accurate (h : StandardNormal μ A) (hn : 1 ≤ n) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => msOLS (A ω)) (fun _ => 1) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => msOLS (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => msOLS (A ω)) (fun ω => msOLS (A ω)) := by
  set c : ℝ := n ! / (n : ℝ) ^ (2 * n)
  have hO (ω : Ω) : msOLS (A ω) = msSlope n * c * entrySum (A ω) ^ n + -(msSlope n * msMean n) := by
    rw [msOLS, matrixSum_eq]; ring
  have hp : (n : ℝ) ^ n ≠ 0 := by positivity
  have hf : (n ! : ℝ) ≠ 0 := by positivity
  -- the mean of `S^n` scaled is the mean of the estimate
  have mean : c * pairCount ((n : ℝ) ^ 2) n = msMean n := by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [pairCount_even, msMean, if_pos (even_two_mul k), ← pow_mul]
      simp only [c]; field_simp; ring
    · rw [pairCount_odd, msMean, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), mul_zero]
  have spread : c * pairCount ((n : ℝ) ^ 2) (2 * n) - msMean n * pairCount ((n : ℝ) ^ 2) n =
      n ! * ((2 * n - 1)‼ - if Even n then ((n - 1)‼ : ℝ) ^ 2 else 0) := by
    rw [pairCount_even, ← pow_mul]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [pairCount_even, msMean, if_pos (even_two_mul k), if_pos (even_two_mul k), ← pow_mul]
      simp only [c]; field_simp
    · rw [pairCount_odd, msMean, if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)),
        if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))]
      simp only [c]; field_simp; ring
  have hD : ((2 * n - 1)‼ - if Even n then ((n - 1)‼ : ℝ) ^ 2 else 0) ≠ 0 := by
    split_ifs with he
    · have : 2 ≤ n := by obtain ⟨k, rfl⟩ := he; omega
      have := sq_doubleFactorial_lt this
      rw [sub_ne_zero]; exact_mod_cast this.ne'
    · simp only [sub_zero, Nat.cast_ne_zero]
      exact ((Nat.factorial_pos n).trans_le (factorial_le_doubleFactorial n).1).ne'
  have a1 : ∫ ω, (AccurateEstimates.permanent (A ω) - msOLS (A ω)) * 1 ∂μ = 0 := by
    have e := h.integral_affine hn (msSlope n * c) (-(msSlope n * msMean n)) 0 1
    simp only [← hO, zero_mul, add_zero, mul_zero, mul_one, zero_add] at e
    simp_rw [mul_one]
    rw [e, mul_assoc, mean]; ring
  have a2 : ∫ ω, (AccurateEstimates.permanent (A ω) - msOLS (A ω)) * AccurateEstimates.matrixSum (A ω) ∂μ = 0 := by
    have e := h.integral_affine hn (msSlope n * c) (-(msSlope n * msMean n)) c 0
    simp only [← hO, add_zero, mul_zero] at e
    simp_rw [matrixSum_eq]
    rw [e]
    have : msSlope n * c * c * pairCount ((n : ℝ) ^ 2) (2 * n) + (0 + -(msSlope n * msMean n) * c) * pairCount ((n : ℝ) ^ 2) n =
        c * (msSlope n * (c * pairCount ((n : ℝ) ^ 2) (2 * n) - msMean n * pairCount ((n : ℝ) ^ 2) n)) := by ring
    rw [this, spread, msSlope]
    field_simp; ring
  refine ⟨a1, a2, ?_⟩
  have hsplit : (fun ω => (AccurateEstimates.permanent (A ω) - msOLS (A ω)) * msOLS (A ω)) =
      fun ω => msSlope n * ((AccurateEstimates.permanent (A ω) - msOLS (A ω)) * AccurateEstimates.matrixSum (A ω)) -
        msSlope n * msMean n * ((AccurateEstimates.permanent (A ω) - msOLS (A ω)) * 1) := by
    funext ω; rw [msOLS]; ring
  have := h.indep.isProbabilityMeasure
  have iE : Integrable (fun ω => AccurateEstimates.permanent (A ω) - msOLS (A ω)) μ := by
    simp_rw [hO]
    exact h.moments_permanent.integrable.sub (((h.moments_pow n).integrable.const_mul _).add (integrable_const _))
  have iEM : Integrable (fun ω => (AccurateEstimates.permanent (A ω) - msOLS (A ω)) * AccurateEstimates.matrixSum (A ω)) μ := by
    simp_rw [hO, matrixSum_eq]
    exact ((h.moments_permanent.sub' ((Moments.const' _).mul (h.moments_pow n) |>.add (Moments.const' _))).mul
      ((Moments.const' _).mul (h.moments_pow n))).integrable
  rw [AccurateEstimates.Accurate, hsplit, integral_sub (iEM.const_mul _) ((iE.mul_const 1).const_mul _), integral_const_mul, integral_const_mul, a1, a2]
  ring

/-! ## Equation (16) -/

/-- **Equation (16)**: print's merge of the row sum, column sum and corrected matrix sum estimates,
`((1 − r) b (E_row + E_col) − (1 − r) E'_ms) / (2 (1 − r b) − (1 − r))` with `r = n!/nⁿ` and `b` the coefficient of equation (15). -/
@[expose] public noncomputable def rowColMs (a : Fin n → Fin n → ℝ) : ℝ :=
  ((1 - n ! / (n : ℝ) ^ n) * msSlope n * (AccurateEstimates.rowSum a + AccurateEstimates.colSum a) -
      (1 - n ! / (n : ℝ) ^ n) * msOLS a) /
    (2 * (1 - n ! / (n : ℝ) ^ n * msSlope n) - (1 - n ! / (n : ℝ) ^ n))

private theorem factorial_lt_pow_self : ∀ k : ℕ, (k + 2)! < (k + 2) ^ (k + 2) := fun k => by
  calc (k + 2)! = (k + 2) * (k + 1)! := Nat.factorial_succ _
    _ ≤ (k + 2) * (k + 1) ^ (k + 1) := Nat.mul_le_mul_left _ (Nat.factorial_le_pow _)
    _ < (k + 2) * (k + 2) ^ (k + 1) :=
      Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by omega)) (by omega)
    _ = (k + 2) ^ (k + 2) := by ring

/-- **Equation (16) can be negative on a matrix with a positive sum** (footnote 26): for odd `n ≥ 3`, a matrix with a zero row, a zero
column and a positive sum of entries gets a negative estimate. Print's example is a single entry `1`. -/
public theorem rowColMs_neg {n : ℕ} (hodd : ¬ Even n) (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ} {i₀ j₀ : Fin n}
    (hrow : ∀ j, a i₀ j = 0) (hcol : ∀ i, a i j₀ = 0) (hsum : 0 < ∑ i, ∑ j, a i j) : rowColMs a < 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  set r : ℝ := (k + 2)! / ((k + 2 : ℕ) : ℝ) ^ (k + 2) with hr
  have hpow : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) ^ (k + 2) := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hpow]; exact_mod_cast factorial_lt_pow_self k
  have hr0 : 0 < r := by positivity
  have hd : (0 : ℝ) < ((2 * (k + 2) - 1)‼ : ℕ) := by
    exact_mod_cast (Nat.factorial_pos _).trans_le (factorial_le_doubleFactorial (k + 2)).1
  have hb : msSlope (k + 2) = (k + 2)! / ((2 * (k + 2) - 1)‼ : ℕ) := by simp [msSlope, hodd]
  have hb0 : 0 < msSlope (k + 2) := by rw [hb]; positivity
  have hb1 : msSlope (k + 2) ≤ 1 := by
    rw [hb, div_le_one hd]; exact_mod_cast (factorial_le_doubleFactorial (k + 2)).1
  have hrow0 : AccurateEstimates.rowSum a = 0 := by
    simp only [AccurateEstimates.rowSum]
    rw [prod_eq_zero (mem_univ i₀) (by simp [hrow]), mul_zero]
  have hcol0 : AccurateEstimates.colSum a = 0 := by
    simp only [AccurateEstimates.colSum]
    rw [prod_eq_zero (mem_univ j₀) (by simp [hcol]), mul_zero]
  have hms : 0 < msOLS a := by
    simp only [msOLS, msMean, if_neg hodd, sub_zero, AccurateEstimates.matrixSum]
    have : 0 < (∑ i, ∑ j, a i j) ^ (k + 2) := pow_pos hsum _
    positivity
  have hden : 0 < 2 * (1 - r * msSlope (k + 2)) - (1 - r) := by nlinarith
  simp only [rowColMs, hrow0, hcol0, add_zero, mul_zero, zero_sub]
  rw [← hr]
  exact div_neg_of_neg_of_pos (by nlinarith) hden

/-! ## The merge of the row sum and column sum estimates

The products of the rows, the products of the columns and the permanent are all sums over sets of `n` entries: one entry in each row, one in
each column, or both. So for independent entries of mean `0` and mean square `1` their mean products count the sets that they share. -/

/-- One entry in each row: in row `i` the entry `g i`. -/
private def rowSet (g : Fin n → Fin n) : Finset (Fin n × Fin n) := univ.image fun i => (i, g i)

/-- One entry in each column: in column `j` the entry `f j`. -/
private def colSet (f : Fin n → Fin n) : Finset (Fin n × Fin n) := univ.image fun j => (f j, j)

private theorem mem_rowSet {g : Fin n → Fin n} {e : Fin n × Fin n} : e ∈ rowSet g ↔ g e.1 = e.2 := by
  simp only [rowSet, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨i, rfl⟩; rfl, fun h => ⟨e.1, Prod.ext rfl h⟩⟩

private theorem mem_colSet {f : Fin n → Fin n} {e : Fin n × Fin n} : e ∈ colSet f ↔ f e.2 = e.1 := by
  simp only [colSet, mem_image, mem_univ, true_and]
  exact ⟨by rintro ⟨i, rfl⟩; rfl, fun h => ⟨e.2, Prod.ext h rfl⟩⟩

private theorem rowSet_injective : Function.Injective (rowSet (n := n)) := fun g g' h => funext fun i =>
  (mem_rowSet.1 (h ▸ mem_rowSet.2 rfl : (i, g i) ∈ rowSet g')).symm

private theorem colSet_injective : Function.Injective (colSet (n := n)) := fun f f' h => funext fun j =>
  (mem_colSet.1 (h ▸ mem_colSet.2 rfl : (f j, j) ∈ colSet f')).symm

private def rowSets (n : ℕ) : Finset (Finset (Fin n × Fin n)) := univ.image rowSet
private def colSets (n : ℕ) : Finset (Finset (Fin n × Fin n)) := univ.image colSet
private def permSets (n : ℕ) : Finset (Finset (Fin n × Fin n)) := univ.image fun σ : Equiv.Perm (Fin n) => colSet σ

private theorem card_rowSets : #(rowSets n) = n ^ n := by rw [rowSets, card_image_of_injective _ rowSet_injective]; simp
private theorem card_colSets : #(colSets n) = n ^ n := by rw [colSets, card_image_of_injective _ colSet_injective]; simp

private theorem colSet_perm_injective : Function.Injective fun σ : Equiv.Perm (Fin n) => colSet σ :=
  colSet_injective.comp DFunLike.coe_injective

private theorem card_permSets : #(permSets n) = n ! := by
  rw [permSets, card_image_of_injective _ colSet_perm_injective, card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The sets with one entry in each row and one in each column are the permutations. -/
private theorem rowSets_inter_colSets : rowSets n ∩ colSets n = permSets n := by
  ext p
  simp only [rowSets, colSets, permSets, mem_inter, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨g, rfl⟩, f, hf⟩
    have fg (i) : f (g i) = i := mem_colSet.1 (hf ▸ mem_rowSet.2 rfl : (i, g i) ∈ colSet f)
    have gf (j) : g (f j) = j := mem_rowSet.1 (hf ▸ mem_colSet.2 rfl : (f j, j) ∈ rowSet g)
    exact ⟨⟨f, g, gf, fg⟩, hf⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨⟨σ.symm, ?_⟩, σ, rfl⟩
    ext e
    rw [mem_rowSet, mem_colSet, Equiv.symm_apply_eq, eq_comm]

private theorem permSets_subset : permSets n ⊆ rowSets n ∧ permSets n ⊆ colSets n := by
  rw [← rowSets_inter_colSets]; exact ⟨inter_subset_left, inter_subset_right⟩

private theorem empty_notMem (hn : 1 ≤ n) : ∅ ∉ rowSets n ∧ ∅ ∉ colSets n := by
  simp only [rowSets, colSets, mem_image, mem_univ, true_and, not_exists]
  exact ⟨fun g h => notMem_empty _ (h ▸ mem_rowSet.2 rfl : ((⟨0, hn⟩ : Fin n), g ⟨0, hn⟩) ∈ (∅ : Finset _)),
    fun f h => notMem_empty _ (h ▸ mem_colSet.2 rfl : (f ⟨0, hn⟩, (⟨0, hn⟩ : Fin n)) ∈ (∅ : Finset _))⟩

omit [MeasurableSpace Ω] in
private theorem prod_rows_eq (ω : Ω) : ∏ i, ∑ j, A ω i j = AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) (rowSets n) ω := by
  rw [AccurateEstimates.partialSum, rowSets, sum_image rowSet_injective.injOn, Fintype.prod_sum]
  exact sum_congr rfl fun g _ => by rw [rowSet, prod_image fun i _ j _ h => (Prod.ext_iff.1 h).1]

omit [MeasurableSpace Ω] in
private theorem prod_cols_eq (ω : Ω) : ∏ j, ∑ i, A ω i j = AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) (colSets n) ω := by
  rw [AccurateEstimates.partialSum, colSets, sum_image colSet_injective.injOn, Fintype.prod_sum]
  exact sum_congr rfl fun g _ => by rw [colSet, prod_image fun i _ j _ h => (Prod.ext_iff.1 h).2]

omit [MeasurableSpace Ω] in
private theorem permanent_eq (ω : Ω) :
    AccurateEstimates.permanent (A ω) = AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) (permSets n) ω := by
  rw [AccurateEstimates.partialSum, permSets, sum_image colSet_perm_injective.injOn, AccurateEstimates.permanent, Matrix.permanent]
  exact sum_congr rfl fun g _ => by rw [colSet, prod_image fun i _ j _ h => (Prod.ext_iff.1 h).2]; rfl

/-- The mean products of the permanent `P` and of the row sum and column sum estimates `R` and `C`, with `r = n! / n ^ n`. -/
private structure Table (μ : Measure Ω) (A : Ω → Fin n → Fin n → ℝ) : Prop where
  memP : MemLp (fun ω => AccurateEstimates.permanent (A ω)) 2 μ
  memR : MemLp (fun ω => AccurateEstimates.rowSum (A ω)) 2 μ
  memC : MemLp (fun ω => AccurateEstimates.colSum (A ω)) 2 μ
  PR : ∫ ω, AccurateEstimates.permanent (A ω) * AccurateEstimates.rowSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n * (n !) : ℝ)
  PC : ∫ ω, AccurateEstimates.permanent (A ω) * AccurateEstimates.colSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n * (n !) : ℝ)
  RR : ∫ ω, AccurateEstimates.rowSum (A ω) * AccurateEstimates.rowSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n * (n !) : ℝ)
  CC : ∫ ω, AccurateEstimates.colSum (A ω) * AccurateEstimates.colSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n * (n !) : ℝ)
  RC : ∫ ω, AccurateEstimates.rowSum (A ω) * AccurateEstimates.colSum (A ω) ∂μ = ((n ! / (n : ℝ) ^ n) ^ 2 * (n !) : ℝ)
  mean : 1 ≤ n → ∫ ω, AccurateEstimates.permanent (A ω) ∂μ = 0 ∧ ∫ ω, AccurateEstimates.rowSum (A ω) ∂μ = 0 ∧ ∫ ω, AccurateEstimates.colSum (A ω) ∂μ = 0

private theorem table [IsProbabilityMeasure μ] (h : AccurateEstimates.Standard μ fun (e : Fin n × Fin n) ω => A ω e.1 e.2) : Table μ A := by
  have hp : (n : ℝ) ^ n ≠ 0 := by rcases Nat.eq_zero_or_pos n with rfl | hn <;> positivity
  have m (S T : Finset (Finset (Fin n × Fin n))) := AccurateEstimates.integral_partialSum_mul h S T
  have one (ω : Ω) : (1 : ℝ) = AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) {∅} ω := by simp [AccurateEstimates.partialSum]
  have z (S : Finset (Finset (Fin n × Fin n))) (hS : ∅ ∉ S) : ∫ ω, AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) S ω ∂μ = 0 := by
    have := m S {∅}
    simp only [← one, mul_one] at this
    rw [this, inter_singleton_of_notMem hS]; simp
  have hR (ω) : AccurateEstimates.rowSum (A ω) = n ! / (n : ℝ) ^ n * AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) (rowSets n) ω := by
    rw [← prod_rows_eq]; rfl
  have hC (ω) : AccurateEstimates.colSum (A ω) = n ! / (n : ℝ) ^ n * AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) (colSets n) ω := by
    rw [← prod_cols_eq]; rfl
  have two (r : ℝ) (S T : Finset (Finset (Fin n × Fin n))) : ∫ ω, r * AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) S ω *
      (r * AccurateEstimates.partialSum (fun (e : Fin n × Fin n) ω => A ω e.1 e.2) T ω) ∂μ = r ^ 2 * #(S ∩ T) := by
    rw [← m S T, ← integral_const_mul]; congr 1; funext ω; ring
  constructor
  · simp only [permanent_eq]; exact AccurateEstimates.memLp_partialSum h _
  · simp only [hR]; exact (AccurateEstimates.memLp_partialSum h _).const_mul _
  · simp only [hC]; exact (AccurateEstimates.memLp_partialSum h _).const_mul _
  · simp only [permanent_eq, hR, mul_left_comm _ (_ / _ : ℝ)]
    rw [integral_const_mul, m, inter_eq_left.2 permSets_subset.1, card_permSets]
  · simp only [permanent_eq, hC, mul_left_comm _ (_ / _ : ℝ)]
    rw [integral_const_mul, m, inter_eq_left.2 permSets_subset.2, card_permSets]
  · simp only [hR]
    rw [two, inter_self, card_rowSets]; push_cast; field_simp
  · simp only [hC]
    rw [two, inter_self, card_colSets]; push_cast; field_simp
  · simp only [hR, hC]
    rw [two, rowSets_inter_colSets, card_permSets]
  · intro hn
    simp only [permanent_eq, hR, hC, integral_const_mul]
    rw [z _ (empty_notMem hn).1, z _ (empty_notMem hn).2, z _ fun q => (empty_notMem hn).1 (permSets_subset.1 q)]
    simp

/-- The error of a combination of three estimates against `X`. -/
private theorem integral_error {P U V W X : Ω → ℝ} (hP : MemLp P 2 μ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) (hX : MemLp X 2 μ) (α β γ : ℝ) :
    ∫ ω, (P ω - (α * U ω + β * V ω + γ * W ω)) * X ω ∂μ =
      ∫ ω, P ω * X ω ∂μ - (α * ∫ ω, U ω * X ω ∂μ + β * ∫ ω, V ω * X ω ∂μ + γ * ∫ ω, W ω * X ω ∂μ) := by
  have iP : Integrable (fun ω => P ω * X ω) μ := hP.integrable_mul hX
  have iU : Integrable (fun ω => α * (U ω * X ω)) μ := (hU.integrable_mul hX).const_mul α
  have iV : Integrable (fun ω => β * (V ω * X ω)) μ := (hV.integrable_mul hX).const_mul β
  have iW : Integrable (fun ω => γ * (W ω * X ω)) μ := (hW.integrable_mul hX).const_mul γ
  have iUV : Integrable (fun ω => α * (U ω * X ω) + β * (V ω * X ω)) μ := iU.add iV
  have iUVW : Integrable (fun ω => α * (U ω * X ω) + β * (V ω * X ω) + γ * (W ω * X ω)) μ := iUV.add iW
  have e (ω) : (P ω - (α * U ω + β * V ω + γ * W ω)) * X ω = P ω * X ω - (α * (U ω * X ω) + β * (V ω * X ω) + γ * (W ω * X ω)) := by ring
  simp only [e]
  rw [integral_sub iP iUVW, integral_add iUV iW, integral_add iU iV, integral_const_mul, integral_const_mul, integral_const_mul]

/-- A combination of estimates that the estimate `f` is accurate for has the same property. -/
private theorem accurate_combination {P U V W f : Ω → ℝ} (hP : MemLp P 2 μ) (hf : MemLp f 2 μ) (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hW : MemLp W 2 μ) {α β γ : ℝ}
    (aU : AccurateEstimates.Accurate μ P f U) (aV : AccurateEstimates.Accurate μ P f V) (aW : AccurateEstimates.Accurate μ P f W) :
    AccurateEstimates.Accurate μ P f fun ω => α * U ω + β * V ω + γ * W ω := by
  have iU : Integrable (fun ω => α * ((P ω - f ω) * U ω)) μ := ((hP.sub hf).integrable_mul hU).const_mul α
  have iV : Integrable (fun ω => β * ((P ω - f ω) * V ω)) μ := ((hP.sub hf).integrable_mul hV).const_mul β
  have iW : Integrable (fun ω => γ * ((P ω - f ω) * W ω)) μ := ((hP.sub hf).integrable_mul hW).const_mul γ
  have iUV : Integrable (fun ω => α * ((P ω - f ω) * U ω) + β * ((P ω - f ω) * V ω)) μ := iU.add iV
  have e (ω) : (P ω - f ω) * (α * U ω + β * V ω + γ * W ω) = α * ((P ω - f ω) * U ω) + β * ((P ω - f ω) * V ω) + γ * ((P ω - f ω) * W ω) := by ring
  unfold AccurateEstimates.Accurate at *
  simp only [e]
  rw [integral_add iUV iW, integral_add iU iV, integral_const_mul, integral_const_mul, integral_const_mul, aU, aV, aW]; simp

/-- **The merge of the row sum and column sum estimates** (§5.1): `nⁿ / (nⁿ + n!)` times their sum. -/
@[expose] public noncomputable def rowColOLS (a : Fin n → Fin n → ℝ) : ℝ :=
  (n : ℝ) ^ n / ((n : ℝ) ^ n + n !) * (AccurateEstimates.rowSum a + AccurateEstimates.colSum a)

/-- **The merge of the row sum and column sum estimates is accurate** for `1`, for both and for itself. The entries need only be independent with
mean `0` and mean square `1`; print has standard normal ones. -/
public theorem rowColOLS_accurate [IsProbabilityMeasure μ] (h : AccurateEstimates.Standard μ fun (e : Fin n × Fin n) ω => A ω e.1 e.2) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun _ => 1) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => AccurateEstimates.rowSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => AccurateEstimates.colSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => rowColOLS (A ω)) := by
  have t := table h
  have m1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const 1
  have hp : (0 : ℝ) < (n : ℝ) ^ n := by rcases Nat.eq_zero_or_pos n with rfl | hn <;> positivity
  have hf : (0 : ℝ) < n ! := by positivity
  set γ : ℝ := (n : ℝ) ^ n / ((n : ℝ) ^ n + n !) with hγ
  have e : (fun ω => rowColOLS (A ω)) = fun ω => γ * AccurateEstimates.rowSum (A ω) + γ * AccurateEstimates.colSum (A ω) + 0 * 1 := by
    funext ω; rw [rowColOLS]; ring
  have CR := (integral_congr_ae (μ := μ) (.of_forall fun ω => mul_comm (AccurateEstimates.colSum (A ω)) (AccurateEstimates.rowSum (A ω)))).trans t.RC
  have mE : MemLp (fun ω => rowColOLS (A ω)) 2 μ := by rw [e]; exact ((t.memR.const_mul γ).add (t.memC.const_mul γ)).add (m1.const_mul 0)
  have a1 : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun _ => 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [AccurateEstimates.Accurate, rowColOLS, AccurateEstimates.permanent, AccurateEstimates.rowSum, AccurateEstimates.colSum, Matrix.permanent]; norm_num
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC m1 m1]
    simp only [mul_one]
    rw [(t.mean hn).1, (t.mean hn).2.1, (t.mean hn).2.2]; simp
  have aR : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => AccurateEstimates.rowSum (A ω)) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC m1 t.memR, t.PR, t.RR, CR, hγ]; field_simp; ring
  have aC : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => AccurateEstimates.colSum (A ω)) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC m1 t.memC, t.PC, t.RC, t.CC, hγ]; field_simp; ring
  refine ⟨a1, aR, aC, ?_⟩
  have := accurate_combination (α := γ) (β := γ) (γ := 0) t.memP mE t.memR t.memC m1 aR aC a1
  rwa [← e] at this

/-- **It is the least squares estimate** of the permanent from `1`, the row sum estimate and the column sum estimate. -/
public theorem rowColOLS_leastSquares [IsProbabilityMeasure μ] (h : AccurateEstimates.Standard μ fun (e : Fin n × Fin n) ω => A ω e.1 e.2) :
    AccurateEstimates.LeastSquares μ (fun ω => AccurateEstimates.permanent (A ω))
      ![fun _ => 1, fun ω => AccurateEstimates.rowSum (A ω), fun ω => AccurateEstimates.colSum (A ω)] (fun ω => rowColOLS (A ω)) := by
  have t := table h
  have a := rowColOLS_accurate h
  refine .of_accurate t.memP (fun i => ?_) (c := ![0, (n : ℝ) ^ n / ((n : ℝ) ^ n + n !), (n : ℝ) ^ n / ((n : ℝ) ^ n + n !)]) (.of_forall fun ω => ?_) fun k => ?_
  · fin_cases i; exacts [memLp_const 1, t.memR, t.memC]
  · simp [Fin.sum_univ_three, rowColOLS, mul_add]
  · fin_cases k; exacts [a.1, a.2.1, a.2.2.1]

/-! ## The merge with the matrix sum estimate -/

/-- Entries that are standard normal numbers almost surely agree with measurable ones. -/
private theorem StandardNormal.exists_standard (h : StandardNormal μ A) :
    ∃ B : Ω → Fin n → Fin n → ℝ, (AccurateEstimates.Standard μ fun (e : Fin n × Fin n) ω => B ω e.1 e.2) ∧ A =ᵐ[μ] B := by
  have ae (e : Fin n × Fin n) := (h.law e).aemeasurable
  refine ⟨fun ω i j => (ae (i, j)).mk _ ω, ⟨fun e => (ae e).measurable_mk, h.indep.congr fun e => (ae e).ae_eq_mk, fun e => ?_, fun e => ?_⟩, ?_⟩
  · rw [← h.mean e]; exact integral_congr_ae (ae e).ae_eq_mk.symm
  · have := h.integral_pow e 2
    simp only [pairCount] at this
    rw [show (1 : ℝ) = ∫ ω, A ω e.1 e.2 ^ 2 ∂μ by rw [this]; norm_num]
    exact integral_congr_ae (by filter_upwards [(ae e).ae_eq_mk] with ω hω using by rw [← hω])
  · filter_upwards [eventually_countable_forall.2 fun e => (ae e).ae_eq_mk] with ω hω
    funext i j; exact hω (i, j)

private theorem StandardNormal.table (h : StandardNormal μ A) : Table μ A := by
  have := h.indep.isProbabilityMeasure
  obtain ⟨B, hB, e⟩ := h.exists_standard
  have t := MatrixSumEstimate.table hB
  have c (F : (Fin n → Fin n → ℝ) → ℝ) : (fun ω => F (A ω)) =ᵐ[μ] fun ω => F (B ω) := by filter_upwards [e] with ω hω using by rw [hω]
  have i (F : (Fin n → Fin n → ℝ) → ℝ) : ∫ ω, F (A ω) ∂μ = ∫ ω, F (B ω) ∂μ := integral_congr_ae (c F)
  exact ⟨(memLp_congr_ae (c _)).2 t.memP, (memLp_congr_ae (c _)).2 t.memR, (memLp_congr_ae (c _)).2 t.memC,
    (i fun a => AccurateEstimates.permanent a * AccurateEstimates.rowSum a).trans t.PR, (i fun a => AccurateEstimates.permanent a * AccurateEstimates.colSum a).trans t.PC,
    (i fun a => AccurateEstimates.rowSum a * AccurateEstimates.rowSum a).trans t.RR, (i fun a => AccurateEstimates.colSum a * AccurateEstimates.colSum a).trans t.CC,
    (i fun a => AccurateEstimates.rowSum a * AccurateEstimates.colSum a).trans t.RC,
    fun hn => ⟨(i _).trans (t.mean hn).1, (i _).trans (t.mean hn).2.1, (i _).trans (t.mean hn).2.2⟩⟩

/-- The mean products with the matrix sum estimate `M`: the same for the permanent, the row sum and the column sum estimate, and positive. -/
private theorem StandardNormal.table_matrixSum (h : StandardNormal μ A) :
    MemLp (fun ω => AccurateEstimates.matrixSum (A ω)) 2 μ ∧
      ∫ ω, AccurateEstimates.permanent (A ω) * AccurateEstimates.matrixSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n) ^ 2 * (n !) ∧
      ∫ ω, AccurateEstimates.rowSum (A ω) * AccurateEstimates.matrixSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n) ^ 2 * (n !) ∧
      ∫ ω, AccurateEstimates.colSum (A ω) * AccurateEstimates.matrixSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n) ^ 2 * (n !) := by
  have := h.indep.isProbabilityMeasure
  have hp : (n : ℝ) ^ n ≠ 0 := by rcases Nat.eq_zero_or_pos n with rfl | hn <;> positivity
  have hp2 : (n : ℝ) ^ (2 * n) = (n : ℝ) ^ n * (n : ℝ) ^ n := by rw [two_mul, pow_add]
  have rc := h.integral_rows_mul_pow
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [matrixSum_eq]
    simpa using ((h.moments_pow n) 2 two_pos).const_mul (n ! / (n : ℝ) ^ (2 * n))
  · simp only [matrixSum_eq, mul_left_comm _ (_ / _ : ℝ)]
    rw [integral_const_mul, integral_permanent_mul_pow h, hp2]; field_simp
  · have e (ω) : AccurateEstimates.rowSum (A ω) * AccurateEstimates.matrixSum (A ω) =
        n ! / (n : ℝ) ^ n * (n ! / (n : ℝ) ^ (2 * n)) * ((∏ i, ∑ j, A ω i j) * entrySum (A ω) ^ n) := by rw [AccurateEstimates.rowSum, matrixSum_eq]; ring
    simp only [e]
    rw [integral_const_mul, rc.1, hp2]; field_simp
  · have e (ω) : AccurateEstimates.colSum (A ω) * AccurateEstimates.matrixSum (A ω) =
        n ! / (n : ℝ) ^ n * (n ! / (n : ℝ) ^ (2 * n)) * ((∏ j, ∑ i, A ω i j) * entrySum (A ω) ^ n) := by rw [AccurateEstimates.colSum, matrixSum_eq]; ring
    simp only [e]
    rw [integral_const_mul, rc.2, hp2]; field_simp

private theorem factorial_div_pow_lt_one (hn : 2 ≤ n) : (n ! : ℝ) / (n : ℝ) ^ n < 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [div_lt_one (by positivity)]; exact_mod_cast factorial_lt_pow_self k

/-- **The merge of the row sum and column sum estimates is not accurate for the matrix sum estimate** when `n ≥ 2`, although both estimates are. -/
public theorem rowColOLS_accurate_matrixSum_iff (h : StandardNormal μ A) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColOLS (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω)) ↔ n ≤ 1 := by
  have := h.indep.isProbabilityMeasure
  have t := h.table
  obtain ⟨mM, PM, RM, CM⟩ := h.table_matrixSum
  have hf : (0 : ℝ) < n ! := by positivity
  have hp : (0 : ℝ) < (n : ℝ) ^ n := by rcases Nat.eq_zero_or_pos n with rfl | hn <;> positivity
  have e : (fun ω => rowColOLS (A ω)) = fun ω => (n : ℝ) ^ n / ((n : ℝ) ^ n + n !) * AccurateEstimates.rowSum (A ω) +
      (n : ℝ) ^ n / ((n : ℝ) ^ n + n !) * AccurateEstimates.colSum (A ω) + 0 * AccurateEstimates.matrixSum (A ω) := by
    funext ω; rw [rowColOLS]; ring
  rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mM mM, PM, RM, CM]
  have k : ((n ! / (n : ℝ) ^ n) ^ 2 * (n !) - ((n : ℝ) ^ n / ((n : ℝ) ^ n + n !) * ((n ! / (n : ℝ) ^ n) ^ 2 * (n !)) +
      (n : ℝ) ^ n / ((n : ℝ) ^ n + n !) * ((n ! / (n : ℝ) ^ n) ^ 2 * (n !)) + 0 * ∫ ω, AccurateEstimates.matrixSum (A ω) * AccurateEstimates.matrixSum (A ω) ∂μ) : ℝ) =
      (n ! / (n : ℝ) ^ n) ^ 2 * (n !) / ((n : ℝ) ^ n + n !) * ((n ! : ℝ) - (n : ℝ) ^ n) := by field_simp; ring
  rw [k, mul_eq_zero, or_iff_right (by positivity), sub_eq_zero]
  constructor
  · intro q
    by_contra hn
    have := factorial_div_pow_lt_one (n := n) (by omega)
    rw [q, div_self hp.ne'] at this
    exact lt_irrefl _ this
  · intro hn
    interval_cases n <;> simp

/-! ### Equation (16) -/

private theorem msSlope_two : msSlope 2 = 1 := by norm_num [msSlope, Nat.doubleFactorial, Nat.factorial]

private theorem two_mul_factorial_lt : ∀ k : ℕ, 2 * (k + 3)! < (2 * (k + 3) - 1)‼
  | 0 => by decide
  | k + 1 => by
    have ih := two_mul_factorial_lt k
    rw [show 2 * (k + 3) - 1 = 2 * k + 5 by omega] at ih
    rw [show 2 * (k + 1 + 3) - 1 = 2 * k + 5 + 2 by omega, Nat.doubleFactorial_add_two, show k + 1 + 3 = k + 3 + 1 by ring, Nat.factorial_succ]
    nlinarith [Nat.factorial_pos (k + 3)]

/-- The coefficient of equation (15) is positive, and below `1` from `n = 3` on. -/
private theorem msSlope_bounds (hn : 2 ≤ n) : 0 < msSlope n ∧ msSlope n ≤ 1 ∧ (msSlope n = 1 → n = 2) := by
  rcases hn.eq_or_lt with rfl | hn
  · rw [msSlope_two]; norm_num
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  have hlt : ((k + 3)! : ℝ) < (2 * (k + 3) - 1)‼ - if Even (k + 3) then (((k + 3) - 1)‼ : ℝ) ^ 2 else 0 := by
    have a : (2 * (k + 3)! : ℝ) < (2 * (k + 3) - 1)‼ := by exact_mod_cast two_mul_factorial_lt k
    have b : (((k + 3) - 1)‼ : ℝ) ^ 2 ≤ (k + 3)! := by
      have : (k + 2)‼ * (k + 2)‼ ≤ (k + 3)! := by
        rw [Nat.factorial_eq_mul_doubleFactorial (k + 2)]; exact Nat.mul_le_mul_right _ (doubleFactorial_le_succ _)
      rw [sq]; exact_mod_cast this
    split_ifs <;> linarith
  have hf : (0 : ℝ) < (k + 3)! := by positivity
  have : msSlope (k + 3) < 1 := by rw [msSlope, div_lt_one (hf.trans hlt)]; exact hlt
  exact ⟨div_pos hf (hf.trans hlt), this.le, fun q => absurd q this.ne⟩

/-- **The least squares merge of the row sum, column sum and matrix sum estimates**: `((1 − r b) (E_row + E_col) − (1 − r) E'_ms) / (2 (1 − r b) − (1 − r))`
with `r = n!/nⁿ` and `b` the coefficient of equation (15). Print's equation (16) has `(1 − r) b` for the first `1 − r b`; see `rowColMs_accurate_iff`. -/
@[expose] public noncomputable def rowColMsOLS (a : Fin n → Fin n → ℝ) : ℝ :=
  ((1 - n ! / (n : ℝ) ^ n * msSlope n) * (AccurateEstimates.rowSum a + AccurateEstimates.colSum a) - (1 - n ! / (n : ℝ) ^ n) * msOLS a) /
    (2 * (1 - n ! / (n : ℝ) ^ n * msSlope n) - (1 - n ! / (n : ℝ) ^ n))

private theorem denominator_pos (hn : 2 ≤ n) : 0 < 2 * (1 - n ! / (n : ℝ) ^ n * msSlope n) - (1 - n ! / (n : ℝ) ^ n) := by
  have r1 := factorial_div_pow_lt_one hn
  have r0 : (0 : ℝ) < n ! / (n : ℝ) ^ n := by positivity
  obtain ⟨b0, b1, -⟩ := msSlope_bounds hn
  nlinarith

/-- The mean products with equation (15), `O = b (M - m)`. -/
private theorem StandardNormal.table_msOLS (h : StandardNormal μ A) (hn : 1 ≤ n) :
    MemLp (fun ω => msOLS (A ω)) 2 μ ∧ ∫ ω, msOLS (A ω) ∂μ = 0 ∧
      ∫ ω, msOLS (A ω) * AccurateEstimates.matrixSum (A ω) ∂μ = (n ! / (n : ℝ) ^ n) ^ 2 * (n !) ∧
      ∫ ω, msOLS (A ω) * AccurateEstimates.rowSum (A ω) ∂μ = msSlope n * ((n ! / (n : ℝ) ^ n) ^ 2 * (n !)) ∧
      ∫ ω, msOLS (A ω) * AccurateEstimates.colSum (A ω) ∂μ = msSlope n * ((n ! / (n : ℝ) ^ n) ^ 2 * (n !)) := by
  have := h.indep.isProbabilityMeasure
  have t := h.table
  obtain ⟨mM, PM, RM, CM⟩ := h.table_matrixSum
  obtain ⟨a1, aM, -⟩ := msOLS_accurate h hn
  have mO : MemLp (fun ω => msOLS (A ω)) 2 μ := (mM.sub (memLp_const (msMean n))).const_mul (msSlope n)
  have s {X : Ω → ℝ} (mX : MemLp X 2 μ) (a : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => msOLS (A ω)) X) :
      ∫ ω, msOLS (A ω) * X ω ∂μ = ∫ ω, AccurateEstimates.permanent (A ω) * X ω ∂μ := by
    unfold AccurateEstimates.Accurate at a
    simp only [sub_mul] at a
    have iP : Integrable (fun ω => AccurateEstimates.permanent (A ω) * X ω) μ := t.memP.integrable_mul mX
    have iO : Integrable (fun ω => msOLS (A ω) * X ω) μ := mO.integrable_mul mX
    rw [integral_sub iP iO, sub_eq_zero] at a
    exact a.symm
  have k {X : Ω → ℝ} (mX : MemLp X 2 μ) (z : ∫ ω, X ω ∂μ = 0) : ∫ ω, msOLS (A ω) * X ω ∂μ = msSlope n * ∫ ω, X ω * AccurateEstimates.matrixSum (A ω) ∂μ := by
    have e (ω) : msOLS (A ω) * X ω = msSlope n * (X ω * AccurateEstimates.matrixSum (A ω)) - msSlope n * msMean n * X ω := by rw [msOLS]; ring
    simp only [e]
    have i1 : Integrable (fun ω => msSlope n * (X ω * AccurateEstimates.matrixSum (A ω))) μ := (mX.integrable_mul mM).const_mul _
    rw [integral_sub i1 ((mX.integrable (by norm_num)).const_mul _), integral_const_mul, integral_const_mul, z]; simp
  refine ⟨mO, ?_, (s mM aM).trans PM, (k t.memR (t.mean hn).2.1).trans (by rw [RM]), (k t.memC (t.mean hn).2.2).trans (by rw [CM])⟩
  have := s (memLp_const 1) a1
  simp only [mul_one] at this
  rw [this, (t.mean hn).1]

/-- **Equation (15) is the least squares estimate** of the permanent from `1` and the matrix sum estimate. -/
public theorem msOLS_leastSquares (h : StandardNormal μ A) (hn : 1 ≤ n) :
    AccurateEstimates.LeastSquares μ (fun ω => AccurateEstimates.permanent (A ω)) ![fun _ => 1, fun ω => AccurateEstimates.matrixSum (A ω)] (fun ω => msOLS (A ω)) := by
  have := h.indep.isProbabilityMeasure
  have a := msOLS_accurate h hn
  refine .of_accurate h.table.memP (fun i => ?_) (c := ![-(msSlope n * msMean n), msSlope n]) (.of_forall fun ω => ?_) fun k => ?_
  · fin_cases i; exacts [memLp_const 1, h.table_matrixSum.1]
  · simp [msOLS]; ring
  · fin_cases k; exacts [a.1, a.2.1]

/-- **The merge of the three estimates is accurate** for `1`, for each of them and for itself, for every `n ≥ 2`. At `n = 1` its denominator is `0`. -/
public theorem rowColMsOLS_accurate (h : StandardNormal μ A) (hn : 2 ≤ n) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun _ => 1) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.rowSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.colSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω)) ∧
      AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => rowColMsOLS (A ω)) := by
  have := h.indep.isProbabilityMeasure
  have h1 : 1 ≤ n := by omega
  have t := h.table
  have m1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const 1
  obtain ⟨mM, PM, RM, CM⟩ := h.table_matrixSum
  obtain ⟨mO, O1, OM, OR, OC⟩ := h.table_msOLS h1
  have CR := (integral_congr_ae (μ := μ) (.of_forall fun ω => mul_comm (AccurateEstimates.colSum (A ω)) (AccurateEstimates.rowSum (A ω)))).trans t.RC
  have hD := (denominator_pos hn).ne'
  set r : ℝ := n ! / (n : ℝ) ^ n with hr
  set b : ℝ := msSlope n with hb
  set D : ℝ := 2 * (1 - r * b) - (1 - r) with hDd
  have e : (fun ω => rowColMsOLS (A ω)) = fun ω => (1 - r * b) / D * AccurateEstimates.rowSum (A ω) + (1 - r * b) / D * AccurateEstimates.colSum (A ω) +
      -(1 - r) / D * msOLS (A ω) := by
    funext ω; rw [rowColMsOLS, ← hr, ← hb, ← hDd]; ring
  have mE : MemLp (fun ω => rowColMsOLS (A ω)) 2 μ := by rw [e]; exact ((t.memR.const_mul _).add (t.memC.const_mul _)).add (mO.const_mul _)
  have a1 : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun _ => 1) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mO m1]
    simp only [mul_one]
    rw [(t.mean h1).1, (t.mean h1).2.1, (t.mean h1).2.2, O1]; simp
  have aR : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.rowSum (A ω)) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mO t.memR, t.PR, t.RR, CR, OR, ← hr]; field_simp; rw [hDd]; ring
  have aC : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.colSum (A ω)) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mO t.memC, t.PC, t.RC, t.CC, OC, ← hr]; field_simp; rw [hDd]; ring
  have aM : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => AccurateEstimates.matrixSum (A ω)) := by
    rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mO mM, PM, RM, CM, OM]; field_simp; rw [hDd]; ring
  have aO : AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMsOLS (A ω)) (fun ω => msOLS (A ω)) := by
    have := accurate_combination (α := b) (β := -(b * msMean n)) (γ := 0) t.memP mE mM m1 m1 aM a1 a1
    have q : (fun ω => msOLS (A ω)) = fun ω => b * AccurateEstimates.matrixSum (A ω) + -(b * msMean n) * 1 + 0 * 1 := by funext ω; rw [msOLS]; ring
    rwa [q]
  refine ⟨a1, aR, aC, aM, ?_⟩
  have := accurate_combination (α := (1 - r * b) / D) (β := (1 - r * b) / D) (γ := -(1 - r) / D) t.memP mE t.memR t.memC mO aR aC aO
  rwa [← e] at this

/-- **It is the least squares estimate** of the permanent from `1` and the row sum, column sum and matrix sum estimates. -/
public theorem rowColMsOLS_leastSquares (h : StandardNormal μ A) (hn : 2 ≤ n) :
    AccurateEstimates.LeastSquares μ (fun ω => AccurateEstimates.permanent (A ω))
      ![fun _ => 1, fun ω => AccurateEstimates.rowSum (A ω), fun ω => AccurateEstimates.colSum (A ω), fun ω => AccurateEstimates.matrixSum (A ω)]
      (fun ω => rowColMsOLS (A ω)) := by
  have := h.indep.isProbabilityMeasure
  have t := h.table
  have a := rowColMsOLS_accurate h hn
  set r : ℝ := n ! / (n : ℝ) ^ n with hr
  set b : ℝ := msSlope n with hb
  set D : ℝ := 2 * (1 - r * b) - (1 - r) with hD
  refine .of_accurate t.memP (fun i => ?_) (c := ![(1 - r) / D * (b * msMean n), (1 - r * b) / D, (1 - r * b) / D, -(1 - r) / D * b]) (.of_forall fun ω => ?_) fun k => ?_
  · fin_cases i; exacts [memLp_const 1, t.memR, t.memC, h.table_matrixSum.1]
  · simp only [Fin.sum_univ_four, rowColMsOLS, msOLS, ← hr, ← hb, ← hD]
    simp
    ring
  · fin_cases k; exacts [a.1, a.2.1, a.2.2.1, a.2.2.2.1]

/-- **Equation (16) as printed is the least squares merge only for `n = 2`.** For `n ≥ 3` it is not even accurate for the row sum estimate. -/
public theorem rowColMs_accurate_iff (h : StandardNormal μ A) (hn : 2 ≤ n) :
    AccurateEstimates.Accurate μ (fun ω => AccurateEstimates.permanent (A ω)) (fun ω => rowColMs (A ω)) (fun ω => AccurateEstimates.rowSum (A ω)) ↔ n = 2 := by
  have := h.indep.isProbabilityMeasure
  have h1 : 1 ≤ n := by omega
  have t := h.table
  obtain ⟨mO, -, -, OR, -⟩ := h.table_msOLS h1
  have CR := (integral_congr_ae (μ := μ) (.of_forall fun ω => mul_comm (AccurateEstimates.colSum (A ω)) (AccurateEstimates.rowSum (A ω)))).trans t.RC
  have hD := (denominator_pos hn).ne'
  have r0 : (0 : ℝ) < n ! / (n : ℝ) ^ n := by positivity
  have hf : (0 : ℝ) < n ! := by positivity
  set r : ℝ := n ! / (n : ℝ) ^ n with hr
  have hb2 : msSlope n = 1 ↔ n = 2 := ⟨(msSlope_bounds hn).2.2, by rintro rfl; exact msSlope_two⟩
  rw [← hb2]
  set b : ℝ := msSlope n with hb
  set D : ℝ := 2 * (1 - r * b) - (1 - r) with hDd
  have e : (fun ω => rowColMs (A ω)) = fun ω => (1 - r) * b / D * AccurateEstimates.rowSum (A ω) + (1 - r) * b / D * AccurateEstimates.colSum (A ω) +
      -(1 - r) / D * msOLS (A ω) := by
    funext ω; rw [rowColMs, ← hr, ← hb, ← hDd]; ring
  rw [e, AccurateEstimates.Accurate, integral_error t.memP t.memR t.memC mO t.memR, t.PR, t.RR, CR, OR]
  have k : r * (n ! : ℝ) - ((1 - r) * b / D * (r * (n ! : ℝ)) + (1 - r) * b / D * (r ^ 2 * (n ! : ℝ)) + -(1 - r) / D * (b * (r ^ 2 * (n ! : ℝ)))) =
      r * (n ! : ℝ) * (1 + r) / D * (1 - b) := by field_simp; rw [hDd]; ring
  rw [k, mul_eq_zero, or_iff_right (div_ne_zero (by positivity) hD), sub_eq_zero, eq_comm]

/-- On a matrix with a zero row and a zero column the merge has the same value as equation (16), so it is negative there too (footnote 26). -/
public theorem rowColMsOLS_neg {n : ℕ} (hodd : ¬ Even n) (hn : 2 ≤ n) {a : Fin n → Fin n → ℝ} {i₀ j₀ : Fin n}
    (hrow : ∀ j, a i₀ j = 0) (hcol : ∀ i, a i j₀ = 0) (hsum : 0 < ∑ i, ∑ j, a i j) : rowColMsOLS a < 0 := by
  have hr : AccurateEstimates.rowSum a = 0 := by rw [AccurateEstimates.rowSum, prod_eq_zero (mem_univ i₀) (by simp [hrow]), mul_zero]
  have hc : AccurateEstimates.colSum a = 0 := by rw [AccurateEstimates.colSum, prod_eq_zero (mem_univ j₀) (by simp [hcol]), mul_zero]
  have e : rowColMsOLS a = rowColMs a := by rw [rowColMsOLS, rowColMs, hr, hc]; simp
  exact e ▸ rowColMs_neg hodd hn hrow hcol hsum

end AISafetyAtlas.Learning.MatrixSumEstimate
