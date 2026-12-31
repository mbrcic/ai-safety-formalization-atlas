module

public import AISafetyAtlas.Learning.AccurateEstimates
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic

/-!
# Examples: accurate estimates, with normal entries

* `noisy_sum` -- `Y` is a standard normal number, and the noise is three times another one. The two arguments give the noise and the noisy sum. Merging their single estimates leaves nine tenths of the error, though
  both together give `Y`.
* `ten_percent_low` -- an estimate that is ten percent too low is nearly accurate for the number itself, with `ε = 1 / 9`, and no correction by it gains more than `1 / 100`.
* `ten_percent_low_multiaccurate` -- the same as a nearly multiaccurate estimator, in the sense of Definition 4.12.
* `only_accurate_combination` -- the least squares estimate is the only combination of the predictors that is accurate for all of them.
* `better_with_more` -- merging predictors: the estimates are accurate for all predictors used, and the error falls by what the estimate moves.
* `normal_hafnian` -- sums over some of the pairings, for a symmetric matrix with standard normal entries.
* `normal_permanent` -- the row sum estimate of the permanent of a matrix with standard normal entries is accurate for `1`, for itself and for the matrix sum estimate, so no combination of these improves it.
* `normal_permanent_columns` -- the same for the column sum estimate.
* `two_points_multiaccurate`, `two_points_nearly_accurate` -- Proposition 3.4 and the meaning of Definition 4.12 for counting measure
  on two points, a measure of total mass `2`; `two_points_leastSquares` has the least squares estimate there.
* `ten_percent_correction` -- the best correction for an estimate that is ten percent too low, and its size.
* `not_transitive` -- accuracy is not transitive (Remark 3.3, print's example).
* `covariance_hafnian` -- Claims 4.5 and 4.6 with any entries on the diagonal, such as those that make a covariance matrix.
* `sign_hafnian` -- Claims 4.5 and 4.6 for a symmetric matrix with independent fair signs in place of normal entries.
* `bit_permanent` -- Claim 5.1 for a matrix with independent fair bits `0` or `1`: the row sum estimate has the mean of the permanent.
-/

namespace AISafetyAtlas.Examples.Learning.AccurateEstimates

open AISafetyAtlas.Learning.AccurateEstimates MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {κ : Type*} [Fintype κ]

/-- Independent standard normal numbers, one for each index. -/
public noncomputable def normals (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

private instance : IsProbabilityMeasure (normals κ) := by unfold normals; infer_instance

private theorem eval_normals (e : κ) : MeasurePreserving (Function.eval e) (normals κ) (gaussianReal 0 1) := measurePreserving_eval _ e

private theorem sq_normal : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at this
  simpa using this

private theorem standard_normals : Standard (normals κ) fun e a => a e where
  measurable e := measurable_pi_apply e
  indep := iIndepFun_pi (X := fun _ x => x) fun _ => by fun_prop
  mean e := by
    have := (eval_normals e).map_eq ▸ integral_map (μ := normals κ) (φ := Function.eval e) (measurable_pi_apply e).aemeasurable (f := fun x => x) (by fun_prop)
    rw [← this]; simp
  sq e := by
    have := (eval_normals e).map_eq ▸ integral_map (μ := normals κ) (φ := Function.eval e) (measurable_pi_apply e).aemeasurable (f := fun x => x ^ 2) (by fun_prop)
    rw [← this]; exact sq_normal

/-- **Nine tenths of the error stay.** The second argument alone leaves the error `9 / 10`, and with the first one it stays there, as the rule merges single estimates and that of the noise is `0`. From both predictors the least squares
estimate has no error. -/
public theorem noisy_sum : ∃ G : Finset (Fin 2) → (Fin 2 → ℝ) → ℝ, (∀ S : Finset (Fin 2), LeastSquares (normals (Fin 2)) (fun a => a 0) (fun i : S => G {↑i}) (G S)) ∧
    (∀ S T : Finset (Fin 2), S ⊆ T → Accurate (normals (Fin 2)) (fun a => a 0) (G T) (G S)) ∧ ∫ a, (a 0 - G univ a) ^ 2 ∂normals (Fin 2) = 9 / 10 ∧
    ¬ Accurate (normals (Fin 2)) (fun a => a 0) (G univ) (fun a => 3 * a 1) ∧
    ∀ f, LeastSquares (normals (Fin 2)) (fun a => a 0) ![fun a => 3 * a 1, fun a => a 0 + 3 * a 1] f → ∫ a, (a 0 - f a) ^ 2 ∂normals (Fin 2) = 0 := by
  have h := standard_normals (κ := Fin 2)
  have l (e : Fin 2) : MemLp (fun a : Fin 2 → ℝ => a e) 2 (normals (Fin 2)) := by
    have := memLp_partialSum h {{e}}
    have e' : partialSum (fun (e : Fin 2) (a : Fin 2 → ℝ) => a e) {{e}} = fun a => a e := by funext a; simp [partialSum]
    rwa [e'] at this
  have n : ∫ a, (3 * a 1) ^ 2 ∂normals (Fin 2) = 9 := by simp only [mul_pow, integral_const_mul, h.sq]; norm_num
  have yn : ∫ a, a 0 * (3 * a 1) ∂normals (Fin 2) = 0 := by
    have := integral_partialSum_mul h {{0}} {{1}}
    simp only [partialSum, sum_singleton, prod_singleton] at this
    simp only [mul_left_comm _ (3 : ℝ), integral_const_mul, this]; simp
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := merged_estimates_lose (l 0) ((l 1).const_mul 3) (h.sq 0) yn (by rw [n]; norm_num)
  refine ⟨G, g2, fun S T sub => merge_selfAccurate (l 0) (fun i => (g1 i).memLp fun _ => ?_) g2 sub, by rw [g3, n]; norm_num, g4, g5⟩
  fin_cases i
  exacts [(l 1).const_mul 3, (l 0).add ((l 1).const_mul 3)]

/-- **Ten percent too low.** `Y` is a standard normal number and the estimate is `9 / 10` of it. No multiple of `Y` added to the estimate lowers the mean squared error by more than `1 / 100`, and this much can be gained. -/
public theorem ten_percent_low : (∀ c : ℝ, ∫ a, (a 0 - 9 / 10 * a 0) ^ 2 ∂normals (Fin 1) - ∫ a, (a 0 - (9 / 10 * a 0 + c * a 0)) ^ 2 ∂normals (Fin 1) ≤ 1 / 100) ∧
    ∫ a, (a 0 - 9 / 10 * a 0) ^ 2 ∂normals (Fin 1) - ∫ a, (a 0 - (9 / 10 * a 0 + 1 / 10 * a 0)) ^ 2 ∂normals (Fin 1) = 1 / 100 := by
  have h := standard_normals (κ := Fin 1)
  have l : MemLp (fun a : Fin 1 → ℝ => a 0) 2 (normals (Fin 1)) := by
    have := memLp_partialSum h {{0}}
    have e' : partialSum (fun (e : Fin 1) (a : Fin 1 → ℝ) => a e) {{0}} = fun a => a 0 := by funext a; simp [partialSum]
    rwa [e'] at this
  have s (r : ℝ) : ∫ a, r * a 0 ^ 2 ∂normals (Fin 1) = r := by rw [integral_const_mul, h.sq, mul_one]
  constructor
  · have := (nearly_accurate_iff l (l.const_mul (9 / 10)) l (1 / 9)).1 (by
      rw [show (fun a : Fin 1 → ℝ => (a 0 - 9 / 10 * a 0) * a 0) = fun a => 1 / 10 * a 0 ^ 2 by funext a; ring,
        show (fun a : Fin 1 → ℝ => (9 / 10 * a 0) ^ 2) = fun a => 81 / 100 * a 0 ^ 2 by funext a; ring, s, s, h.sq]; norm_num)
    rw [show (fun a : Fin 1 → ℝ => (9 / 10 * a 0) ^ 2) = fun a => 81 / 100 * a 0 ^ 2 by funext a; ring, s] at this
    exact fun c => (this c).trans (by norm_num)
  · rw [show (fun a : Fin 1 → ℝ => (a 0 - 9 / 10 * a 0) ^ 2) = fun a => 1 / 100 * a 0 ^ 2 by funext a; ring, s,
      show (fun a : Fin 1 → ℝ => (a 0 - (9 / 10 * a 0 + 1 / 10 * a 0)) ^ 2) = fun _ => 0 by funext a; ring]; simp

/-- **Ten percent too low, as Definition 4.12.** The estimate `9 / 10` of a standard normal number is `(1 / 9, Y)`-accurate with certainty, whatever the random draw. -/
public theorem ten_percent_low_multiaccurate {R : Type*} [MeasurableSpace R] (ρ : Measure R) :
    NearlyMultiaccurate ρ (normals (Fin 1)) (fun a => a 0) (fun _ a => 9 / 10 * a 0) (fun _ => {fun a => a 0}) 0 (1 / 9) := by
  have h := standard_normals (κ := Fin 1)
  have l : MemLp (fun a : Fin 1 → ℝ => a 0) 2 (normals (Fin 1)) := by
    have := memLp_partialSum h {{0}}
    have e' : partialSum (fun (e : Fin 1) (a : Fin 1 → ℝ) => a e) {{0}} = fun a => a 0 := by funext a; simp [partialSum]
    rwa [e'] at this
  rw [nearlyMultiaccurate_iff l (fun _ => l.const_mul _) (fun _ X hX => by rw [Set.mem_singleton_iff.1 hX]; exact l)]
  have e : {r : R | ¬ ∀ X ∈ ({fun a : Fin 1 → ℝ => a 0} : Set ((Fin 1 → ℝ) → ℝ)), ∀ c : ℝ, ∫ a, (a 0 - 9 / 10 * a 0) ^ 2 ∂normals (Fin 1) - ∫ a, (a 0 - (9 / 10 * a 0 + c * X a)) ^ 2 ∂normals (Fin 1) ≤ (1 / 9) ^ 2 * ∫ a, (9 / 10 * a 0) ^ 2 ∂normals (Fin 1)} = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun r hr => hr fun X hX c => ?_
    rw [Set.mem_singleton_iff.1 hX]
    refine (ten_percent_low.1 c).trans (le_of_eq ?_)
    rw [show (fun a : Fin 1 → ℝ => (9 / 10 * a 0) ^ 2) = fun a => 81 / 100 * a 0 ^ 2 by funext a; ring, integral_const_mul, h.sq]; norm_num
  rw [e]; simp

/-- **Only one combination is accurate.** For any predictors with finite mean squares, the least squares estimate is accurate for each of them, and any combination of them that is accurate for each of them is equal to it almost surely. -/
public theorem only_accurate_combination {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {g : κ → Ω → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) :
    ∃ f, LeastSquares μ Y g f ∧ (∀ c c' : κ → ℝ, (∀ k, Accurate μ Y (fun ω => ∑ j, c j * g j ω) (g k)) → (∀ k, Accurate μ Y (fun ω => ∑ j, c' j * g j ω) (g k)) → (fun ω => ∑ j, c j * g j ω) =ᵐ[μ] fun ω => ∑ j, c' j * g j ω) ∧
      ∀ c : κ → ℝ, (∀ k, Accurate μ Y (fun ω => ∑ j, c j * g j ω) (g k)) → (fun ω => ∑ j, c j * g j ω) =ᵐ[μ] f := by
  obtain ⟨f, hf⟩ := exists_leastSquares μ Y g
  exact ⟨f, hf, fun c c' a a' => accurate_combination_unique hY hg a a', fun c a => hf.eq_of_accurate hY hg a⟩

/-- **The best correction of an estimate that is ten percent too low.** It adds `1/9` of the estimate, and its mean square is `1/81` of that of the estimate, so the estimate is nearly accurate for itself with `ε = 1/9`. -/
public theorem ten_percent_correction {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 μ) :
    ∫ ω, ((∫ ω, (Y ω - 0.9 * Y ω) * (0.9 * Y ω) ∂μ) / (∫ ω, (0.9 * Y ω) ^ 2 ∂μ) * (0.9 * Y ω)) ^ 2 ∂μ ≤ (1 / 9) ^ 2 * ∫ ω, (0.9 * Y ω) ^ 2 ∂μ := by
  refine (AISafetyAtlas.Learning.AccurateEstimates.best_correction hY (hY.const_mul 0.9) (hY.const_mul 0.9) (1 / 9)).2.1 (le_of_eq ?_)
  have a : ∫ ω, (Y ω - 0.9 * Y ω) * (0.9 * Y ω) ∂μ = 0.09 * ∫ ω, Y ω ^ 2 ∂μ := by rw [← integral_const_mul]; congr 1; funext ω; ring
  have b : ∫ ω, (0.9 * Y ω) ^ 2 ∂μ = 0.81 * ∫ ω, Y ω ^ 2 ∂μ := by rw [← integral_const_mul]; congr 1; funext ω; ring
  rw [a, b]; ring

/-- **Accuracy is not transitive** (Remark 3.3, print's example). Let `Y` be a standard normal number. As an estimate of `Y`, `Y + 1` is accurate for `Y`, and `Y` is accurate for `1`, but `Y + 1` is not accurate for `1`. -/
public theorem not_transitive : Accurate (normals (Fin 1)) (fun a => a 0) (fun a => a 0 + 1) (fun a => a 0) ∧ Accurate (normals (Fin 1)) (fun a => a 0) (fun a => a 0) (fun _ => 1) ∧
    ¬ Accurate (normals (Fin 1)) (fun a => a 0) (fun a => a 0 + 1) (fun _ => 1) := by
  refine ⟨?_, by simp [Accurate], by simp [Accurate]⟩
  have := standard_normals.mean (0 : Fin 1)
  simp only [Accurate, sub_add_cancel_left, neg_one_mul, integral_neg, this, neg_zero]

/-- **Merging predictors.** For any predictors with finite mean squares there are least squares estimates for all finite sets of them. Each is accurate for the predictors it uses, and with more predictors the mean squared error falls by the mean
squared change of the estimate. -/
public theorem better_with_more {Ω A : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} (hY : MemLp Y 2 μ) {X : A → Ω → ℝ} (hX : ∀ π, MemLp (X π) 2 μ) : ∃ G : Finset A → Ω → ℝ,
    (∀ T, ∀ π ∈ T, Accurate μ Y (G T) (X π)) ∧ ∀ S T, S ⊆ T → ∫ ω, (Y ω - G S ω) ^ 2 ∂μ = ∫ ω, (Y ω - G T ω) ^ 2 ∂μ + ∫ ω, (G T ω - G S ω) ^ 2 ∂μ := by
  choose G hG using fun S : Finset A => exists_leastSquares μ Y fun π : S => X π
  have l (S) : MemLp (G S) 2 μ := (hG S).memLp fun π => hX π
  exact ⟨G, fun T => (merge_accurate hY hX hG subset_rfl).1, fun S T sub => error_eq_add hY (l S) (l T) (merge_accurate hY hX hG sub).2 (merge_accurate hY hX hG subset_rfl).2⟩

/-- **The hafnian of a matrix with standard normal entries.** The sum over any set `S` of pairings is accurate for `1` and for itself, and its mean squared error is the number of pairings that it leaves out. -/
public theorem normal_hafnian {n : ℕ} (hn : 0 < n) {S : Finset (Finset (Sym2 (Fin n)))} (hS : S ⊆ pairings n) :
    Accurate (normals (Sym2 (Fin n))) (hafnian fun e a => a e) (partialSum (fun e a => a e) S) (fun _ => 1) ∧
      Accurate (normals (Sym2 (Fin n))) (hafnian fun e a => a e) (partialSum (fun e a => a e) S) (partialSum (fun e a => a e) S) ∧
      ∫ a, (hafnian (fun e a => a e) a - partialSum (fun e a => a e) S a) ^ 2 ∂normals (Sym2 (Fin n)) = #(pairings n \ S) :=
  have h := hafnian_accurate hn (standard_normals.precomp Subtype.val_injective) hS hS
  ⟨h.1, h.2.1, partialSum_error standard_normals hS⟩

/-- The symmetric matrix with the entries `a` off the diagonal and the entries `d a` on it. -/
@[expose] public noncomputable def withDiagonal {n : ℕ} (d : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → ℝ) → Sym2 (Fin n) → ℝ) (e : Sym2 (Fin n)) (a : {e : Sym2 (Fin n) // ¬ e.IsDiag} → ℝ) : ℝ :=
  open Classical in if h : e.IsDiag then d a e else a ⟨e, h⟩

/-- **Print's matrices.** The entries off the diagonal are independent and standard normal, and those on it are any function `d` of the others, so they can be large enough for a covariance matrix. The sum over any set `S` of pairings is accurate for `1` and
for itself, and two such sums have the mean product `|S ∩ S'|`. -/
public theorem covariance_hafnian {n : ℕ} (hn : 0 < n) (d : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → ℝ) → Sym2 (Fin n) → ℝ) {S S' : Finset (Finset (Sym2 (Fin n)))} (hS : S ⊆ pairings n) (hS' : S' ⊆ pairings n) :
    Accurate (normals _) (hafnian (withDiagonal d)) (partialSum (withDiagonal d) S) (fun _ => 1) ∧ Accurate (normals _) (hafnian (withDiagonal d)) (partialSum (withDiagonal d) S) (partialSum (withDiagonal d) S) ∧
      ∫ a, partialSum (withDiagonal d) S a * partialSum (withDiagonal d) S' a ∂normals _ = #(S ∩ S') := by
  classical
  refine AISafetyAtlas.Learning.AccurateEstimates.hafnian_accurate hn ?_ hS hS'
  have e : (fun e : {e : Sym2 (Fin n) // ¬ e.IsDiag} => withDiagonal d e) = fun e a => a e := by
    funext e a; simp [withDiagonal, e.2]
  rw [e]; exact standard_normals

/-! ### The permanent -/

/-- The law of an `n` by `n` matrix with independent standard normal entries. -/
public noncomputable def normalMatrix (n : ℕ) : Measure (Fin n → Fin n → ℝ) := Measure.pi fun _ => normals (Fin n)

private instance {n : ℕ} : IsProbabilityMeasure (normalMatrix n) := by unfold normalMatrix; infer_instance

private theorem shuffle_normals {n : ℕ} (τ : Fin n → Equiv.Perm (Fin n)) : MeasurePreserving (fun a i j => a i (τ i j)) (normalMatrix n) (normalMatrix n) := by
  refine measurePreserving_pi (fun _ => normals (Fin n)) (fun _ => normals (Fin n)) (f := fun i b j => b (τ i j)) fun i => ?_
  have := measurePreserving_piCongrLeft (fun _ : Fin n => gaussianReal 0 1) (τ i).symm
  unfold normals
  convert this using 1
  funext b j
  have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => ℝ) (τ i).symm b (τ i j)
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

/-- All moments are finite. -/
private def Moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : Prop := ∀ p : ℝ≥0, 0 < p → MemLp f p μ

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}

private theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) : Moments μ fun ω => f ω * g ω := fun p hp => by
  have : ENNReal.HolderTriple (2 * p : ℝ≥0) (2 * p : ℝ≥0) p := ⟨by
    rw [← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv hp.ne', ← ENNReal.coe_add]; congr 1; field_simp; norm_num⟩
  exact (hg (2 * p) (by positivity)).mul' (hf (2 * p) (by positivity))

private theorem Moments.sum {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i, Moments μ (f i)) : Moments μ fun ω => ∑ i ∈ s, f i ω := fun p hp => memLp_finsetSum _ fun i _ => h i p hp

private theorem Moments.const [IsProbabilityMeasure μ] (c : ℝ) : Moments μ fun _ => c := fun _ _ => memLp_const c

private theorem Moments.prod [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (h : ∀ i, Moments μ (f i)) : Moments μ fun ω => ∏ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Moments.const 1
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

private theorem Moments.pow [IsProbabilityMeasure μ] (h : Moments μ f) (k : ℕ) : Moments μ fun ω => f ω ^ k := by
  simpa using Moments.prod (range k) fun _ => h

private theorem Moments.two (h : Moments μ f) : MemLp f 2 μ := by simpa using h 2 two_pos
end

private theorem moments_entry {n : ℕ} (i j : Fin n) : Moments (normalMatrix n) fun a => a i j := fun p _ =>
  ((memLp_id_gaussianReal p).comp_measurePreserving (eval_normals j)).comp_measurePreserving (measurePreserving_eval (fun _ => normals (Fin n)) i)

/-- **The row sum estimate for a matrix with standard normal entries** (Claim 5.1). It is accurate for `1`, for itself and for the matrix sum estimate, so no linear combination of these improves it. -/
public theorem normal_permanent (n : ℕ) : (∀ X ∈ ({fun _ => 1, rowSum, matrixSum} : Set ((Fin n → Fin n → ℝ) → ℝ)), Accurate (normalMatrix n) permanent rowSum X) ∧
    ∀ c d e : ℝ, ∫ a, (permanent a - rowSum a) ^ 2 ∂normalMatrix n ≤ ∫ a, (permanent a - (rowSum a + (c + d * rowSum a + e * matrixSum a))) ^ 2 ∂normalMatrix n := by
  have mP : Moments (normalMatrix n) permanent := by
    have : Moments (normalMatrix n) fun a => ∑ σ : Equiv.Perm (Fin n), ∏ i, a (σ i) i := .sum _ fun σ => .prod _ fun i => moments_entry _ _
    exact this
  have mR : Moments (normalMatrix n) rowSum := (Moments.const _).mul (.prod _ fun i => .sum _ fun j => moments_entry i j)
  have mM : Moments (normalMatrix n) matrixSum := (Moments.const _).mul (.pow (.sum _ fun i => .sum _ fun j => moments_entry i j) n)
  have m : ∀ X ∈ ({fun _ => 1, rowSum, matrixSum} : Set ((Fin n → Fin n → ℝ) → ℝ)), MemLp X 2 (normalMatrix n) := by
    rintro X (rfl | rfl | rfl); exacts [(Moments.const 1).two, mR.two, mM.two]
  have a : ∀ X ∈ ({fun _ => 1, rowSum, matrixSum} : Set ((Fin n → Fin n → ℝ) → ℝ)), Accurate (normalMatrix n) permanent rowSum X := fun X hX => by
    refine rowSum_accurate shuffle_normals (fun τ a => ?_) (mP.two.integrable_mul (m X hX))
    rcases hX with rfl | rfl | rfl; exacts [rfl, (rowSum_shuffle τ a).1, (rowSum_shuffle τ a).2]
  refine ⟨a, fun c d e => ?_⟩
  have t := (multiaccurate_tfae mP.two mR.two m).out 0 2
  have := t.1 a 3 ![fun _ => 1, rowSum, matrixSum] (fun i => by fin_cases i <;> simp) ![c, d, e]
  simpa [Fin.sum_univ_three] using this

/-- The entries of the matrix may be moved in any way. -/
private theorem move_normals {n : ℕ} (σ : Fin n × Fin n ≃ Fin n × Fin n) : MeasurePreserving (fun a i j => a (σ (i, j)).1 (σ (i, j)).2) (normalMatrix n) (normalMatrix n) := by
  let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ => gaussianReal 0 1
  have mc : Measurable (Function.curry : (Fin n × Fin n → ℝ) → Fin n → Fin n → ℝ) := measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply (i, j)
  have mg : Measurable fun (a : Fin n → Fin n → ℝ) i j => a (σ (i, j)).1 (σ (i, j)).2 :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have c : P.map Function.curry = normalMatrix n := by
    have := Measure.infinitePi_map_curry fun (_ : Fin n) (_ : Fin n) => gaussianReal 0 1
    simp only [Measure.infinitePi_eq_pi] at this
    exact this
  have m : MeasurePreserving (fun (b : Fin n × Fin n → ℝ) q => b (σ q)) P P := by
    convert measurePreserving_piCongrLeft (fun _ : Fin n × Fin n => gaussianReal 0 1) σ.symm using 1
    funext b q
    have := Equiv.piCongrLeft_apply_apply (fun _ : Fin n × Fin n => ℝ) σ.symm b (σ q)
    rw [Equiv.symm_apply_apply] at this
    exact this.symm
  refine ⟨mg, ?_⟩
  rw [← c, Measure.map_map mg mc]
  conv_rhs => rw [← m.map_eq, Measure.map_map mc m.measurable]
  rfl

/-- **The column sum estimate for a matrix with standard normal entries** (the second half of Claim 5.1). -/
public theorem normal_permanent_columns (n : ℕ) : ∀ X ∈ ({fun _ => 1, colSum, matrixSum} : Set ((Fin n → Fin n → ℝ) → ℝ)), Accurate (normalMatrix n) permanent colSum X := by
  have mP : Moments (normalMatrix n) permanent := by
    have : Moments (normalMatrix n) fun a => ∑ σ : Equiv.Perm (Fin n), ∏ i, a (σ i) i := .sum _ fun σ => .prod _ fun i => moments_entry _ _
    exact this
  have mC : Moments (normalMatrix n) colSum := (Moments.const _).mul (.prod _ fun j => .sum _ fun i => moments_entry i j)
  have mM : Moments (normalMatrix n) matrixSum := (Moments.const _).mul (.pow (.sum _ fun i => .sum _ fun j => moments_entry i j) n)
  have shuffle (τ : Fin n → Equiv.Perm (Fin n)) : MeasurePreserving (fun a i j => a (τ j i) j) (normalMatrix n) (normalMatrix n) :=
    move_normals ⟨fun q => (τ q.2 q.1, q.2), fun q => ((τ q.2).symm q.1, q.2), fun q => by simp, fun q => by simp⟩
  rintro X (rfl | rfl | rfl)
  · exact colSum_accurate shuffle (fun _ _ => rfl) (mP.two.integrable_mul (Moments.const 1).two)
  · exact colSum_accurate shuffle (fun τ a => (colSum_shuffle τ a).1) (mP.two.integrable_mul mC.two)
  · exact colSum_accurate shuffle (fun τ a => (colSum_shuffle τ a).2) (mP.two.integrable_mul mM.two)

/-! ### Outside the normal law and outside probability measures -/

private theorem integral_count_two (g : Fin 2 → ℝ) : ∫ ω, g ω ∂(Measure.count : Measure (Fin 2)) = g 0 + g 1 := by
  rw [integral_fintype .of_finite]; simp [Measure.real, Fin.sum_univ_two]

/-- **Nearly accurate for a measure of total mass `2`** (p. 23): counting measure on two points, `Y = (1, 1)`, the estimate
`f = (1, 0)` and the predictor `X = (0, 1)`. `f` is `(1, X)`-accurate, so no multiple of `X` lowers the error by more than `∫ f² = 1`. -/
public theorem two_points_nearly_accurate (c : ℝ) :
    ∫ ω, (![1, 1] ω - ![1, 0] ω) ^ 2 ∂(Measure.count : Measure (Fin 2)) -
      ∫ ω, (![1, 1] ω - (![1, 0] ω + c * ![0, 1] ω)) ^ 2 ∂(Measure.count : Measure (Fin 2)) ≤
        1 ^ 2 * ∫ ω, (![1, 0] ω : ℝ) ^ 2 ∂(Measure.count : Measure (Fin 2)) :=
  (nearly_accurate_iff .of_discrete .of_discrete .of_discrete 1).1 (by simp) c

/-- **Proposition 3.4 for a measure of total mass `2`**: on the same two points `f = (1, 0)` is accurate for `X = (1, 0)`, so no
multiple of `X` improves it. -/
public theorem two_points_multiaccurate (c : ℝ) :
    ∫ ω, (![1, 1] ω - ![1, 0] ω) ^ 2 ∂(Measure.count : Measure (Fin 2)) ≤
      ∫ ω, (![1, 1] ω - (![1, 0] ω + c * ![1, 0] ω)) ^ 2 ∂(Measure.count : Measure (Fin 2)) := by
  have a : Accurate Measure.count (![1, 1] : Fin 2 → ℝ) ![1, 0] ![1, 0] := by
    unfold Accurate; rw [integral_count_two]; simp
  have t := (multiaccurate_tfae (μ := (Measure.count : Measure (Fin 2))) (Y := ![1, 1]) (f := ![1, 0]) .of_discrete .of_discrete
    (S := {![1, 0]}) fun _ _ => .of_discrete).out 0 1
  exact t.1 (fun X hX => by rw [Set.mem_singleton_iff.1 hX]; exact a) _ rfl c

/-- **From accurate to least squares**, on the same two points: `(1, 0)` is the least squares estimate of `(1, 1)` from the predictor `(1, 0)`. -/
public theorem two_points_leastSquares : LeastSquares (Measure.count : Measure (Fin 2)) ![1, 1] (fun _ : Fin 1 => ![1, 0]) ![1, 0] := by
  refine AISafetyAtlas.Learning.AccurateEstimates.LeastSquares.of_accurate .of_discrete (fun _ => .of_discrete) (c := fun _ => 1) (.of_forall fun ω => by simp) fun _ => ?_
  unfold Accurate; rw [integral_count_two]; simp

/-- A fair sign: `1` or `-1`, each with chance `1 / 2`. -/
public noncomputable def sign : Measure ℝ := (1 / 2 : ENNReal) • (Measure.dirac 1 + Measure.dirac (-1))

public instance : IsProbabilityMeasure sign := ⟨by
  simp only [sign, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]⟩

private theorem integral_sign (g : ℝ → ℝ) : ∫ x, g x ∂sign = (g 1 + g (-1)) / 2 := by
  rw [sign, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp; ring

/-- Independent fair signs, one for each index. -/
public noncomputable def signs (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => sign

public instance : IsProbabilityMeasure (signs κ) := by unfold signs; infer_instance

/-- Fair signs are independent with mean `0` and mean square `1`. -/
public theorem standard_signs : Standard (signs κ) fun e a => a e where
  measurable e := measurable_pi_apply e
  indep := iIndepFun_pi (X := fun _ x => x) fun _ => by fun_prop
  mean e := by
    have := (measurePreserving_eval (fun _ : κ => sign) e).map_eq ▸ integral_map (μ := signs κ) (φ := Function.eval e)
      (measurable_pi_apply e).aemeasurable (f := fun x => x) (by fun_prop)
    exact this.symm.trans (by rw [integral_sign]; norm_num)
  sq e := by
    have := (measurePreserving_eval (fun _ : κ => sign) e).map_eq ▸ integral_map (μ := signs κ) (φ := Function.eval e)
      (measurable_pi_apply e).aemeasurable (f := fun x => x ^ 2) (by fun_prop)
    exact this.symm.trans (by rw [integral_sign]; norm_num)

/-- **Claims 4.5 and 4.6 with signs in place of normal entries.** For a symmetric `n × n` matrix with independent fair signs, the
sum over any set `S` of pairings is accurate for `1` and for itself, and two such sums have the mean product `|S ∩ S'|`. -/
public theorem sign_hafnian {n : ℕ} (hn : 0 < n) {S S' : Finset (Finset (Sym2 (Fin n)))} (hS : S ⊆ pairings n) (hS' : S' ⊆ pairings n) :
    Accurate (signs (Sym2 (Fin n))) (hafnian fun e a => a e) (partialSum (fun e a => a e) S) (fun _ => 1) ∧
      Accurate (signs (Sym2 (Fin n))) (hafnian fun e a => a e) (partialSum (fun e a => a e) S) (partialSum (fun e a => a e) S) ∧
      ∫ a, partialSum (fun e a => a e) S a * partialSum (fun e a => a e) S' a ∂signs (Sym2 (Fin n)) = #(S ∩ S') :=
  AISafetyAtlas.Learning.AccurateEstimates.hafnian_accurate hn (standard_signs.precomp Subtype.val_injective) hS hS'

/-- A matrix whose entries are independent fair bits `0` or `1`. -/
public noncomputable def bitMatrix (n : ℕ) : Measure (Fin n → Fin n → ℝ) :=
  (uniformOn (Set.univ : Set (Fin n → Fin n → Bool))).map fun b i j => if b i j then 1 else 0

private theorem shuffle_bits {n : ℕ} (τ : Fin n → Equiv.Perm (Fin n)) :
    MeasurePreserving (fun a i j => a i (τ i j)) (bitMatrix n) (bitMatrix n) := by
  have mg : Measurable fun (b : Fin n → Fin n → Bool) i j => if b i j then (1 : ℝ) else 0 := measurable_of_finite _
  have ms : Measurable fun (a : Fin n → Fin n → ℝ) i j => a i (τ i j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp (measurable_pi_apply _)
  refine ⟨ms, ?_⟩
  rw [bitMatrix, Measure.map_map ms mg]
  rw [show (fun a i j => a i (τ i j)) ∘ (fun (b : Fin n → Fin n → Bool) i j => if b i j then (1 : ℝ) else 0) =
      (fun b i j => if b i j then (1 : ℝ) else 0) ∘ fun (b : Fin n → Fin n → Bool) i j => b i (τ i j) from rfl,
    ← Measure.map_map mg (measurable_of_finite _)]
  congr 1
  refine Measure.ext_of_singleton fun b => ?_
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton b)]
  have : (fun (c : Fin n → Fin n → Bool) i j => c i (τ i j)) ⁻¹' {b} = {fun i j => b i ((τ i).symm j)} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro rfl; funext i j; simp
    · rintro rfl; funext i j; simp
  rw [this, uniformOn_univ, uniformOn_univ, Measure.count_singleton, Measure.count_singleton]

/-- **Claim 5.1 for a law that is not normal**: the entries are independent fair bits `0` or `1`. The row sum estimate is accurate
for `1`, so it has the mean of the permanent. -/
public theorem bit_permanent (n : ℕ) : Accurate (bitMatrix n) permanent rowSum fun _ => 1 := by
  have mg : Measurable fun (b : Fin n → Fin n → Bool) i j => if b i j then (1 : ℝ) else 0 := measurable_of_finite _
  have mp : Measurable fun a : Fin n → Fin n → ℝ => permanent a * 1 := by
    simp only [permanent, Matrix.permanent, Matrix.of_apply, mul_one]; fun_prop
  exact AISafetyAtlas.Learning.AccurateEstimates.rowSum_accurate shuffle_bits (fun _ _ => rfl)
    ((integrable_map_measure mp.aestronglyMeasurable mg.aemeasurable).2 .of_finite)

end AISafetyAtlas.Examples.Learning.AccurateEstimates
