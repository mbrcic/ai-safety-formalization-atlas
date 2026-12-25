module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Mixture

/-!
# Piecewise linear curves and mixtures of powers

Print's Theorem 2 relates concave polygons to curves whose best-of-`N` accuracy is
`1 - (1 - π) ∑ i, w i * x i ^ (N - 1)`, with weights `w i` that sum to `1`, points
`x i` in `(0, 1]` and `∑ i, w i / x i ≤ 1 / (1 - π)`. The two directions are:

* `exists_mixture`, `exists_mixture_of_corners_to_one` -- from a polygon to the weights. The
  corners approach `0` in the first and `1` in the second. Print's proof numbers the pieces from
  the end `F = 0`, which is the second case; finitely many corners fall under both.
* `exists_curve_of_mixture` -- from the weights to a concave curve. That the curve is again a
  polygon is not stated.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {π : ℝ} {T : ℝ → ℝ}

/-- A concave polygon with countably many corners `b 0 = 1 ≥ b 1 ≥ ...` that
approach `0`. The slope on `[b (i + 1), b i]` is `t i`; slopes that grow towards
`0` are what makes the polygon concave. Finitely many corners are the case where
`b` is eventually `0`. -/
public structure IsConcavePolygon (T : ℝ → ℝ) (b t : ℕ → ℝ) : Prop where
  anti : Antitone b
  zero : b 0 = 1
  lim : Tendsto b atTop (𝓝 0)
  slope_mono : Monotone t
  slope_nonneg : 0 ≤ t 0
  segment : ∀ i, ∀ F ∈ Icc (b (i + 1)) (b i), T F = T (b (i + 1)) + t i * (F - b (i + 1))
  cont : ContinuousWithinAt T (Ici 0) 0

/-- A concave polygon with countably many corners `b 0 = 0 ≤ b 1 ≤ ...` that
approach `1`. The slope on `[b i, b (i + 1)]` is `t i`; slopes that shrink towards
`1` are what makes the polygon concave. Finitely many corners are the case where
`b` is eventually `1`. -/
public structure IsConcavePolygonToOne (T : ℝ → ℝ) (b t : ℕ → ℝ) : Prop where
  mono : Monotone b
  zero : b 0 = 0
  lim : Tendsto b atTop (𝓝 1)
  slope_anti : Antitone t
  slope_nonneg : ∀ i, 0 ≤ t i
  segment : ∀ i, ∀ F ∈ Icc (b i) (b (i + 1)), T F = T (b i) + t i * (F - b i)
  cont : ContinuousWithinAt T (Iic 1) 1

/-- Weights that are only nonnegative can be made positive: every zero weight is
moved to a point that carries mass and takes a little of it. -/
private theorem exists_pos_weights {w x : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i) (hw1 : HasSum w 1) :
    ∃ w' x' : ℕ → ℝ, (∀ i, 0 < w' i) ∧ (∀ i, x' i ∈ range x) ∧
      ∀ (g : ℝ → ℝ) (S : ℝ), HasSum (fun i => w i * g (x i)) S →
        HasSum (fun i => w' i * g (x' i)) S := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, 0 < w j := by
    by_contra! h
    have : w = fun _ => 0 := funext fun i => le_antisymm (h i) (hw i)
    rw [this] at hw1
    exact zero_ne_one (hasSum_zero.unique hw1)
  let c : ℕ → ℝ := fun i => if w i = 0 then w j / 2 * (1 / 2 / 2 ^ i) else 0
  have hgeo : HasSum (fun i : ℕ => w j / 2 * (1 / 2 / 2 ^ i)) (w j / 2 * 1) :=
    (hasSum_geometric_two' (1 : ℝ)).mul_left _
  have hc0 : ∀ i, 0 ≤ c i := fun i => by
    simp only [c]; split_ifs
    · positivity
    · exact le_rfl
  have hcle : ∀ i, c i ≤ w j / 2 * (1 / 2 / 2 ^ i) := fun i => by
    simp only [c]; split_ifs
    · exact le_rfl
    · positivity
  have hcs : Summable c := Summable.of_nonneg_of_le hc0 hcle hgeo.summable
  have hσ : ∑' i, c i ≤ w j / 2 := by
    refine (hcs.tsum_le_tsum hcle hgeo.summable).trans_eq ?_
    rw [hgeo.tsum_eq, mul_one]
  set σ := ∑' i, c i with hσdef
  refine ⟨fun i => w i + c i - if i = j then σ else 0, fun i => if w i = 0 then x j else x i,
    fun i => ?_, fun i => ?_, fun g S hS => ?_⟩
  · by_cases h : w i = 0
    · have hij : i ≠ j := fun h' => by rw [h'] at h; exact hj.ne' h
      simp only [h, if_neg hij, c, if_true]
      have : 0 < w j / 2 * (1 / 2 / 2 ^ i) := by positivity
      linarith
    · have hpos : 0 < w i := (hw i).lt_of_ne (Ne.symm h)
      by_cases hij : i = j
      · subst hij; simp only [if_true]; linarith [hc0 i]
      · simp only [if_neg hij]; linarith [hc0 i]
  · by_cases h : w i = 0
    · exact ⟨j, by simp [h]⟩
    · exact ⟨i, by simp [h]⟩
  · have h1 : HasSum (fun i => c i * g (x j)) (σ * g (x j)) := hcs.hasSum.mul_right _
    have h2 : HasSum (fun i => if i = j then σ * g (x j) else 0) (σ * g (x j)) :=
      hasSum_ite_eq j _
    have h3 := (hS.add h1).sub h2
    rw [add_sub_cancel_right] at h3
    refine (congrArg (HasSum · S) (funext fun i => ?_)).mp h3
    by_cases h : w i = 0
    · have hij : i ≠ j := fun h' => by rw [h'] at h; exact hj.ne' h
      simp [h, hij]
    · by_cases hij : i = j
      · subst hij; simp [h, c]; ring
      · simp [h, hij, c]

/-- The last step of both directions below: points `y i` in `[0, 1]` and weights `d i` whose
power sums are the integrals of the reweighed curve give the mixture. A point at `0` is moved to
`1`, where its weight `y i * d i` is `0`. -/
private theorem mixture_of_powerSums (h1 : π < 1) {y d : ℕ → ℝ} {D : ℝ}
    (hy : ∀ i, y i ∈ Icc (0 : ℝ) 1) (hd : ∀ i, 0 ≤ d i) (hsumd : HasSum d D)
    (hD : D ≤ 1 / (1 - π))
    (hsumy : ∀ k : ℕ, HasSum (fun i => y i ^ (k + 1) * d i)
      (((k + 1 : ℕ) : ℝ) * ∫ F in (0 : ℝ)..1, reject π T F ^ k)) :
    ∃ w x : ℕ → ℝ, (∀ i, 0 < w i) ∧ (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ HasSum w 1 ∧
      Summable (fun i => w i / x i) ∧ ∑' i, w i / x i ≤ 1 / (1 - π) ∧
      ∀ N : ℕ, 1 ≤ N → HasSum (fun i => w i * x i ^ (N - 1)) ((1 - bonAcc π T N) / (1 - π)) := by
  have hπ : 0 < 1 - π := sub_pos.2 h1
  let x : ℕ → ℝ := fun i : ℕ => if (0 : ℝ) < y i then y i else 1
  have hx : ∀ i, x i ∈ Ioc (0 : ℝ) 1 := fun i : ℕ => by
    by_cases h : 0 < y i
    · simp only [x, if_pos h]; exact ⟨h, (hy i).2⟩
    · simp only [x, if_neg h]; exact ⟨zero_lt_one, le_rfl⟩
  have hpow : ∀ k i, y i * d i * x i ^ k = y i ^ (k + 1) * d i := fun k i => by
    simp only [x]; split_ifs with h
    · ring
    · have : y i = 0 := le_antisymm (not_lt.1 h) (hy i).1
      simp [this]
  have hmain : ∀ N : ℕ, 1 ≤ N → HasSum (fun i => y i * d i * x i ^ (N - 1))
      ((1 - bonAcc π T N) / (1 - π)) := fun N hN => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have := hsumy k
    simp only [Nat.add_sub_cancel, hpow]
    convert this using 1
    rw [bonAcc, Nat.add_sub_cancel]; field_simp; ring
  have hle : ∀ i, y i * d i / x i ≤ d i := fun i => by
    rw [div_le_iff₀ (hx i).1, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hd i)
    simp only [x]; split_ifs with h
    · exact le_rfl
    · exact (hy i).2
  have hnn : ∀ i, 0 ≤ y i * d i := fun i => mul_nonneg (hy i).1 (hd i)
  have hS : Summable fun i => y i * d i / x i :=
    Summable.of_nonneg_of_le (fun i => div_nonneg (hnn i) (hx i).1.le) hle hsumd.summable
  have hone : HasSum (fun i => y i * d i) 1 := by
    have := hmain 1 le_rfl
    simp only [Nat.sub_self, pow_zero, mul_one, bonAcc_one] at this
    rwa [div_self hπ.ne'] at this
  have hbound : ∑' i, y i * d i / x i ≤ 1 / (1 - π) := by
    refine (hS.tsum_le_tsum hle hsumd.summable).trans ?_
    rwa [hsumd.tsum_eq]
  obtain ⟨w', x', hw', hx', htr⟩ := exists_pos_weights (x := x) hnn hone
  have hinv := htr (fun u => u⁻¹) _ (by simpa [div_eq_mul_inv] using hS.hasSum)
  refine ⟨w', x', hw', fun i => ?_, by simpa using htr (fun _ => 1) 1 (by simpa using hone),
    by simpa [div_eq_mul_inv] using hinv.summable, ?_, fun N hN =>
      htr (fun u => u ^ (N - 1)) _ (hmain N hN)⟩
  · obtain ⟨j, hj⟩ := hx' i
    rw [← hj]; exact hx j
  · have e : ∑' i, w' i / x' i = ∑' i, y i * d i / x i := by
      simpa [div_eq_mul_inv] using hinv.tsum_eq
    rw [e]; exact hbound

/-- **A concave polygon makes best-of-`N` accuracy a mixture of powers** (print's
Theorem 2, first part), when the corners approach `F = 0`. -/
public theorem exists_mixture (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1) {b t : ℕ → ℝ}
    (hP : IsConcavePolygon T b t) :
    ∃ w x : ℕ → ℝ, (∀ i, 0 < w i) ∧ (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ HasSum w 1 ∧
      Summable (fun i => w i / x i) ∧ ∑' i, w i / x i ≤ 1 / (1 - π) ∧
      ∀ N : ℕ, 1 ≤ N → HasSum (fun i => w i * x i ^ (N - 1)) ((1 - bonAcc π T N) / (1 - π)) := by
  have hπ : 0 < 1 - π := sub_pos.2 h1
  have hb0 : ∀ i, 0 ≤ b i := fun i => hP.anti.le_of_tendsto hP.lim i
  have hb1 : ∀ i, b i ≤ 1 := fun i => hP.zero ▸ hP.anti (Nat.zero_le i)
  have hbm : ∀ i, b i ∈ Icc (0 : ℝ) 1 := fun i => ⟨hb0 i, hb1 i⟩
  have ht0 : ∀ i, 0 ≤ t i := fun i => hP.slope_nonneg.trans (hP.slope_mono (Nat.zero_le i))
  -- slopes and corner values of the reweighed curve
  let m : ℕ → ℝ := fun i => 1 - π + π * t i
  let r : ℕ → ℝ := fun i => (m i)⁻¹
  let X : ℕ → ℝ := fun i => reject π T (b i)
  have hm : ∀ i, 1 - π ≤ m i := fun i => by simp only [m]; linarith [mul_nonneg h0 (ht0 i)]
  have hmpos : ∀ i, 0 < m i := fun i => hπ.trans_le (hm i)
  have hr0 : ∀ i, 0 ≤ r i := fun i => (inv_pos.2 (hmpos i)).le
  have hr : Antitone r := fun i j hij => by
    refine inv_anti₀ (hmpos i) ?_
    have := mul_le_mul_of_nonneg_left (hP.slope_mono hij) h0
    simp only [m]; linarith
  have hrbdd : BddBelow (range r) := ⟨0, by rintro _ ⟨i, rfl⟩; exact hr0 i⟩
  have hrlim : Tendsto r atTop (𝓝 (⨅ i, r i)) := tendsto_atTop_ciInf hr hrbdd
  set rl := ⨅ i, r i with hrl
  have hrl0 : 0 ≤ rl := ge_of_tendsto' hrlim hr0
  have hX : ∀ i, X i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨reject_nonneg hT h0 h1.le (hbm i), reject_le_one hT h0 h1.le (hbm i)⟩
  have hX0 : X 0 = 0 := by simp only [X, hP.zero]; exact reject_one hT
  have hblim : Tendsto b atTop (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hP.lim, .of_forall hb0⟩
  set Xl := reject π T 0 with hXl
  have hXl' : Xl ∈ Icc (0 : ℝ) 1 :=
    ⟨reject_nonneg hT h0 h1.le (left_mem_Icc.2 zero_le_one),
      reject_le_one hT h0 h1.le (left_mem_Icc.2 zero_le_one)⟩
  have hXlim : Tendsto X atTop (𝓝 Xl) := by
    have hTl : Tendsto (fun i => T (b i)) atTop (𝓝 (T 0)) := hP.cont.tendsto.comp hblim
    exact ((hP.lim.const_sub 1).const_mul (1 - π)).add ((hTl.const_sub 1).const_mul π)
  -- the integral over one segment, and over the first `n`
  have hseg : ∀ (k i : ℕ), ((k + 1 : ℕ) : ℝ) * ∫ F in b (i + 1)..b i, reject π T F ^ k =
      (X (i + 1) ^ (k + 1) - X i ^ (k + 1)) * r i := by
    intro k i
    have hval : ∀ F ∈ Icc (b (i + 1)) (b i),
        reject π T F = X (i + 1) - m i * (F - b (i + 1)) := fun F hF => by
      simp only [X, m, reject, hP.segment i F hF]; ring
    have hle := hP.anti (Nat.le_succ i)
    rw [intervalIntegral.integral_congr (g := fun F => (X (i + 1) - m i * (F - b (i + 1))) ^ k)
      fun F hF => by rw [uIcc_of_le hle] at hF; simp only; rw [hval F hF],
      integral_affine_pow (hmpos i).ne', ← hval (b i) ⟨hle, le_rfl⟩]
  have hpart : ∀ (k n : ℕ), ∑ i ∈ Finset.range n, (X (i + 1) ^ (k + 1) - X i ^ (k + 1)) * r i =
      ((k + 1 : ℕ) : ℝ) * ∫ F in b n..1, reject π T F ^ k := by
    intro k n
    induction n with
    | zero => simp [hP.zero]
    | succ n ih =>
      have hI := fun i j => reject_pow_intervalIntegrable hT h0 h1.le k (hbm i) (hbm j)
      have hI1 : IntervalIntegrable (fun F => reject π T F ^ k) volume (b n) 1 := by
        rw [← hP.zero]; exact hI n 0
      rw [Finset.sum_range_succ, ih, ← hseg, ← mul_add,
        ← intervalIntegral.integral_add_adjacent_intervals (hI (n + 1) n) hI1,
        add_comm (∫ F in b n..1, reject π T F ^ k)]
  have habel : ∀ (k n : ℕ), ∑ i ∈ Finset.range n, X (i + 1) ^ (k + 1) * (r i - r (i + 1)) =
      ∑ i ∈ Finset.range n, (X (i + 1) ^ (k + 1) - X i ^ (k + 1)) * r i -
        X n ^ (k + 1) * r n := by
    intro k n
    induction n with
    | zero => simp [hX0]
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hintlim : ∀ k : ℕ, Tendsto (fun n => ∫ F in b n..1, reject π T F ^ k) atTop
      (𝓝 (∫ F in (0 : ℝ)..1, reject π T F ^ k)) := by
    intro k
    have hint := reject_pow_intervalIntegrable hT h0 h1.le k (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one)
    have hbound : ∀ n, |∫ F in (0 : ℝ)..b n, reject π T F ^ k| ≤ b n := fun n => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := b n) (C := 1)
        (f := fun F => reject π T F ^ k) fun F hF => by
          rw [uIoc_of_le (hb0 n)] at hF
          have hF' : F ∈ Icc (0 : ℝ) 1 := ⟨hF.1.le, hF.2.trans (hb1 n)⟩
          have h2 := reject_nonneg hT h0 h1.le hF'
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 k)]
          exact pow_le_one₀ h2 (reject_le_one hT h0 h1.le hF')
      simpa [abs_of_nonneg (hb0 n)] using this
    have hz : Tendsto (fun n => ∫ F in (0 : ℝ)..b n, reject π T F ^ k) atTop (𝓝 0) :=
      squeeze_zero_norm hbound hP.lim
    have h2 := hz.const_sub (∫ F in (0 : ℝ)..1, reject π T F ^ k)
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    have a1 := reject_pow_intervalIntegrable hT h0 h1.le k (left_mem_Icc.2 zero_le_one) (hbm n)
    have a2 := reject_pow_intervalIntegrable hT h0 h1.le k (hbm n) (right_mem_Icc.2 zero_le_one)
    linarith [intervalIntegral.integral_add_adjacent_intervals a1 a2]
  -- weights before normalising the powers
  let y : ℕ → ℝ := fun i => match i with
    | 0 => Xl
    | i + 1 => X (i + 1)
  let d : ℕ → ℝ := fun i => match i with
    | 0 => rl
    | i + 1 => r i - r (i + 1)
  have hy : ∀ i, y i ∈ Icc (0 : ℝ) 1 := fun i => by cases i; exacts [hXl', hX _]
  have hd : ∀ i, 0 ≤ d i := fun i => by
    cases i; exacts [hrl0, sub_nonneg.2 (hr (Nat.le_succ _))]
  have hsumd : HasSum d (r 0) := by
    have h2 : HasSum (fun i => d (i + 1)) (r 0 - rl) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun i => hd (i + 1)]
      refine (hrlim.const_sub (r 0)).congr fun n => ?_
      exact (Finset.sum_range_sub' r n).symm
    have h3 := h2.zero_add
    have e : d 0 + (r 0 - rl) = r 0 := by change rl + (r 0 - rl) = r 0; ring
    rwa [e] at h3
  have hsumy : ∀ k : ℕ, HasSum (fun i => y i ^ (k + 1) * d i)
      (((k + 1 : ℕ) : ℝ) * ∫ F in (0 : ℝ)..1, reject π T F ^ k) := by
    intro k
    have h2 : HasSum (fun i => y (i + 1) ^ (k + 1) * d (i + 1))
        (((k + 1 : ℕ) : ℝ) * (∫ F in (0 : ℝ)..1, reject π T F ^ k) - Xl ^ (k + 1) * rl) := by
      have hnn : ∀ i, 0 ≤ y (i + 1) ^ (k + 1) * d (i + 1) := fun i =>
        mul_nonneg (pow_nonneg (hy (i + 1)).1 (k + 1)) (hd (i + 1))
      rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
      refine (((hintlim k).const_mul _).sub ((hXlim.pow (k + 1)).mul hrlim)).congr fun n => ?_
      rw [← hpart, ← habel]
    have h3 := h2.zero_add (f := fun i => y i ^ (k + 1) * d i)
    have e : y 0 ^ (k + 1) * d 0 + (((k + 1 : ℕ) : ℝ) * (∫ F in (0 : ℝ)..1, reject π T F ^ k) -
        Xl ^ (k + 1) * rl) = ((k + 1 : ℕ) : ℝ) * ∫ F in (0 : ℝ)..1, reject π T F ^ k := by
      change Xl ^ (k + 1) * rl + _ = _; ring
    rwa [e] at h3
  refine mixture_of_powerSums h1 hy hd hsumd ?_ hsumy
  rw [one_div]
  exact inv_anti₀ hπ (hm 0)

/-- **A concave polygon makes best-of-`N` accuracy a mixture of powers**, with the corners
numbered as in print's proof of Theorem 2: from `F = 0` towards `F = 1`. -/
public theorem exists_mixture_of_corners_to_one (hT : IsRocCurve T) (h0 : 0 ≤ π) (h1 : π < 1)
    {b t : ℕ → ℝ} (hP : IsConcavePolygonToOne T b t) :
    ∃ w x : ℕ → ℝ, (∀ i, 0 < w i) ∧ (∀ i, x i ∈ Ioc (0 : ℝ) 1) ∧ HasSum w 1 ∧
      Summable (fun i => w i / x i) ∧ ∑' i, w i / x i ≤ 1 / (1 - π) ∧
      ∀ N : ℕ, 1 ≤ N → HasSum (fun i => w i * x i ^ (N - 1)) ((1 - bonAcc π T N) / (1 - π)) := by
  have hπ : 0 < 1 - π := sub_pos.2 h1
  have hb1 : ∀ i, b i ≤ 1 := fun i => hP.mono.ge_of_tendsto hP.lim i
  have hb0 : ∀ i, 0 ≤ b i := fun i => hP.zero ▸ hP.mono (Nat.zero_le i)
  have hbm : ∀ i, b i ∈ Icc (0 : ℝ) 1 := fun i => ⟨hb0 i, hb1 i⟩
  let m : ℕ → ℝ := fun i => 1 - π + π * t i
  let r : ℕ → ℝ := fun i => (m i)⁻¹
  let X : ℕ → ℝ := fun i => reject π T (b i)
  have hm : ∀ i, 1 - π ≤ m i := fun i => by
    simp only [m]; linarith [mul_nonneg h0 (hP.slope_nonneg i)]
  have hmpos : ∀ i, 0 < m i := fun i => hπ.trans_le (hm i)
  have hr0 : ∀ i, 0 ≤ r i := fun i => (inv_pos.2 (hmpos i)).le
  have hr1 : ∀ i, r i ≤ (1 - π)⁻¹ := fun i => inv_anti₀ hπ (hm i)
  have hr : Monotone r := fun i j hij => by
    refine inv_anti₀ (hmpos j) ?_
    have := mul_le_mul_of_nonneg_left (hP.slope_anti hij) h0
    simp only [m]; linarith
  have hrbdd : BddAbove (range r) := ⟨_, by rintro _ ⟨i, rfl⟩; exact hr1 i⟩
  have hrlim : Tendsto r atTop (𝓝 (⨆ i, r i)) := tendsto_atTop_ciSup hr hrbdd
  set rl := ⨆ i, r i with hrl
  have hX : ∀ i, X i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨reject_nonneg hT h0 h1.le (hbm i), reject_le_one hT h0 h1.le (hbm i)⟩
  have hXlim : Tendsto X atTop (𝓝 0) := by
    have hblim : Tendsto b atTop (𝓝[≤] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hP.lim, .of_forall hb1⟩
    have hTl : Tendsto (fun i => T (b i)) atTop (𝓝 (T 1)) := hP.cont.tendsto.comp hblim
    have h := ((hP.lim.const_sub 1).const_mul (1 - π)).add ((hTl.const_sub 1).const_mul π)
    rw [hT.one, sub_self, mul_zero, mul_zero, add_zero] at h
    exact h
  -- the integral over one segment, and over the first `n`
  have hseg : ∀ (k i : ℕ), ((k + 1 : ℕ) : ℝ) * ∫ F in b i..b (i + 1), reject π T F ^ k =
      (X i ^ (k + 1) - X (i + 1) ^ (k + 1)) * r i := by
    intro k i
    have hval : ∀ F ∈ Icc (b i) (b (i + 1)), reject π T F = X i - m i * (F - b i) :=
      fun F hF => by simp only [X, m, reject, hP.segment i F hF]; ring
    have hle := hP.mono (Nat.le_succ i)
    rw [intervalIntegral.integral_congr (g := fun F => (X i - m i * (F - b i)) ^ k)
      fun F hF => by rw [uIcc_of_le hle] at hF; simp only; rw [hval F hF],
      integral_affine_pow (hmpos i).ne', ← hval (b (i + 1)) ⟨hle, le_rfl⟩]
  have hpart : ∀ (k n : ℕ), ∑ i ∈ Finset.range n, (X i ^ (k + 1) - X (i + 1) ^ (k + 1)) * r i =
      ((k + 1 : ℕ) : ℝ) * ∫ F in (0 : ℝ)..b n, reject π T F ^ k := by
    intro k n
    induction n with
    | zero => simp [hP.zero]
    | succ n ih =>
      have hI := fun i j => reject_pow_intervalIntegrable hT h0 h1.le k (hbm i) (hbm j)
      have hI1 : IntervalIntegrable (fun F => reject π T F ^ k) volume 0 (b n) := by
        rw [← hP.zero]; exact hI 0 n
      rw [Finset.sum_range_succ, ih, ← hseg, ← mul_add,
        intervalIntegral.integral_add_adjacent_intervals hI1 (hI n (n + 1))]
  have habel : ∀ (k n : ℕ), ∑ i ∈ Finset.range n, X (i + 1) ^ (k + 1) * (r (i + 1) - r i) =
      ∑ i ∈ Finset.range n, (X i ^ (k + 1) - X (i + 1) ^ (k + 1)) * r i +
        X n ^ (k + 1) * r n - X 0 ^ (k + 1) * r 0 := by
    intro k n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; ring
  have hintlim : ∀ k : ℕ, Tendsto (fun n => ∫ F in (0 : ℝ)..b n, reject π T F ^ k) atTop
      (𝓝 (∫ F in (0 : ℝ)..1, reject π T F ^ k)) := by
    intro k
    have hbound : ∀ n, |∫ F in b n..1, reject π T F ^ k| ≤ 1 - b n := fun n => by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := b n) (b := 1) (C := 1)
        (f := fun F => reject π T F ^ k) fun F hF => by
          rw [uIoc_of_le (hb1 n)] at hF
          have hF' : F ∈ Icc (0 : ℝ) 1 := ⟨(hb0 n).trans hF.1.le, hF.2⟩
          have h2 := reject_nonneg hT h0 h1.le hF'
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h2 k)]
          exact pow_le_one₀ h2 (reject_le_one hT h0 h1.le hF')
      simpa [abs_of_nonneg (sub_nonneg.2 (hb1 n))] using this
    have hz : Tendsto (fun n => ∫ F in b n..1, reject π T F ^ k) atTop (𝓝 0) :=
      squeeze_zero_norm hbound (by simpa using hP.lim.const_sub 1)
    have h2 := hz.const_sub (∫ F in (0 : ℝ)..1, reject π T F ^ k)
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    have a1 := reject_pow_intervalIntegrable hT h0 h1.le k (left_mem_Icc.2 zero_le_one) (hbm n)
    have a2 := reject_pow_intervalIntegrable hT h0 h1.le k (hbm n) (right_mem_Icc.2 zero_le_one)
    linarith [intervalIntegral.integral_add_adjacent_intervals a1 a2]
  -- the corner at `F = 0` carries the first slope, every later corner a change of slope
  let d : ℕ → ℝ := fun i => match i with
    | 0 => r 0
    | i + 1 => r (i + 1) - r i
  have hd : ∀ i, 0 ≤ d i := fun i => by
    cases i; exacts [hr0 0, sub_nonneg.2 (hr (Nat.le_succ _))]
  have hsumd : HasSum d rl := by
    have h2 : HasSum (fun i => d (i + 1)) (rl - r 0) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg fun i => hd (i + 1)]
      exact (hrlim.sub_const (r 0)).congr fun n => (Finset.sum_range_sub r n).symm
    have h3 := h2.zero_add
    have e : d 0 + (rl - r 0) = rl := by change r 0 + (rl - r 0) = rl; ring
    rwa [e] at h3
  refine mixture_of_powerSums (y := X) h1 hX hd hsumd
    ((ciSup_le hr1).trans_eq (one_div _).symm) fun k => ?_
  have h2 : HasSum (fun i => X (i + 1) ^ (k + 1) * d (i + 1))
      (((k + 1 : ℕ) : ℝ) * (∫ F in (0 : ℝ)..1, reject π T F ^ k) - X 0 ^ (k + 1) * r 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun i =>
      mul_nonneg (pow_nonneg (hX (i + 1)).1 (k + 1)) (hd (i + 1))]
    have h := (((hintlim k).const_mul ((k + 1 : ℕ) : ℝ)).add
      ((hXlim.pow (k + 1)).mul hrlim)).sub_const (X 0 ^ (k + 1) * r 0)
    rw [zero_pow (Nat.succ_ne_zero k), zero_mul, add_zero] at h
    refine h.congr fun n => ?_
    rw [← hpart, ← habel]
  have h3 := h2.zero_add (f := fun i => X i ^ (k + 1) * d i)
  have e : X 0 ^ (k + 1) * d 0 + (((k + 1 : ℕ) : ℝ) * (∫ F in (0 : ℝ)..1, reject π T F ^ k) -
      X 0 ^ (k + 1) * r 0) = ((k + 1 : ℕ) : ℝ) * ∫ F in (0 : ℝ)..1, reject π T F ^ k := by
    change X 0 ^ (k + 1) * r 0 + _ = _; ring
  rwa [e] at h3


/-! ## From a mixture back to a verifier -/

/-- The integral of one hinge `max 0 (1 - a / x)` against `a ^ n`. -/
private theorem integral_hinge {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) (n : ℕ) :
    ∫ a in (0 : ℝ)..1, max 0 (1 - a / x) * a ^ n = x ^ (n + 1) / ((n + 1) * (n + 2)) := by
  have hx0 := hx.1.ne'
  have hI : ∀ u v : ℝ, IntervalIntegrable (fun a : ℝ => max 0 (1 - a / x) * a ^ n) volume u v :=
    fun u v => Continuous.intervalIntegrable (by fun_prop) _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 x) (hI x 1)]
  have h1 : ∫ a in x..1, max 0 (1 - a / x) * a ^ n = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun a ha => ?_]
    · simp
    · rw [uIcc_of_le hx.2] at ha
      have : 1 - a / x ≤ 0 := by rw [sub_nonpos, one_le_div₀ hx.1]; exact ha.1
      simp only [max_eq_left this, zero_mul]
  have h2 : ∫ a in (0 : ℝ)..x, max 0 (1 - a / x) * a ^ n =
      ∫ a in (0 : ℝ)..x, (a ^ n - x⁻¹ * a ^ (n + 1)) := by
    refine intervalIntegral.integral_congr fun a ha => ?_
    rw [uIcc_of_le hx.1.le] at ha
    have : 0 ≤ 1 - a / x := by rw [sub_nonneg, div_le_one₀ hx.1]; exact ha.2
    simp only [max_eq_right this]; field_simp; ring
  rw [h1, h2, add_zero, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  have : (n + 1 : ℝ) ≠ 0 := by positivity
  have : (n + 2 : ℝ) ≠ 0 := by positivity
  have : (n + 1 + 1 : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **Every such mixture comes from a concave ROC curve** (print's Theorem 2,
converse). `exists_verifier` turns the curve into a generator and a score. -/
public theorem exists_curve_of_mixture (h0 : 0 < π) (h1 : π < 1) {w x : ℕ → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, x i ∈ Ioc (0 : ℝ) 1) (hw1 : HasSum w 1)
    (hS : Summable fun i => w i / x i) (hS1 : ∑' i, w i / x i ≤ 1 / (1 - π)) :
    ∃ T : ℝ → ℝ, IsRocCurve T ∧ (∀ F ∈ Ico (0 : ℝ) 1, ContinuousWithinAt T (Ici F) F) ∧
      ConcaveOn ℝ (Icc 0 1) T ∧
      ∀ N : ℕ, 1 ≤ N → bonAcc π T N = 1 - (1 - π) * ∑' i, w i * x i ^ (N - 1) := by
  have hπ : 0 < 1 - π := sub_pos.2 h1
  have hh0 : ∀ i a, 0 ≤ max 0 (1 - a / x i) := fun i a => le_max_left _ _
  have hh1 : ∀ i, ∀ a : ℝ, 0 ≤ a → max 0 (1 - a / x i) ≤ 1 := fun i a ha =>
    max_le zero_le_one (by linarith [div_nonneg ha (hx i).1.le])
  have hsum : ∀ a : ℝ, 0 ≤ a → Summable fun i => w i * max 0 (1 - a / x i) := fun a ha =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hw i) (hh0 i a))
      (fun i => mul_le_of_le_one_right (hw i) (hh1 i a ha)) hw1.summable
  set q : ℝ → ℝ := fun a => ∑' i, w i * max 0 (1 - a / x i) with hq
  have hq_nonneg : ∀ a, 0 ≤ q a := fun a => tsum_nonneg fun i => mul_nonneg (hw i) (hh0 i a)
  have hq0 : q 0 = 1 := by simp [hq, hw1.tsum_eq]
  have hq1 : q 1 = 0 := by
    have : ∀ i, max 0 (1 - 1 / x i) = 0 := fun i => max_eq_left (by
      rw [sub_nonpos]; exact (one_le_div₀ (hx i).1).2 (hx i).2)
    simp only [hq, this, mul_zero, tsum_zero]
  have hq_anti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → q b ≤ q a := fun a b ha hab =>
    (hsum b (ha.trans hab)).tsum_le_tsum (fun i => mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right hab (hx i).1.le) 1)) (hw i))
      (hsum a ha)
  have hq_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b → q a - q b ≤ (b - a) / (1 - π) := fun a b ha hab => by
    have h2 : q a - q b ≤ (b - a) * ∑' i, w i / x i := by
      rw [← tsum_mul_left, hq]
      simp only
      rw [← (hsum a ha).tsum_sub (hsum b (ha.trans hab))]
      refine ((hsum a ha).sub (hsum b (ha.trans hab))).tsum_le_tsum (fun i => ?_) (hS.mul_left _)
      have h3 : max 0 (1 - a / x i) - max 0 (1 - b / x i) ≤ (b - a) / x i := by
        have : (b - a) / x i = (1 - a / x i) - (1 - b / x i) := by ring
        have h4 : 0 ≤ (b - a) / x i := div_nonneg (by linarith) (hx i).1.le
        rcases le_total 0 (1 - a / x i) with h | h
        · rw [max_eq_right h]; linarith [le_max_right 0 (1 - b / x i)]
        · rw [max_eq_left h]; linarith [le_max_left 0 (1 - b / x i)]
      calc _ = w i * (max 0 (1 - a / x i) - max 0 (1 - b / x i)) := by ring
        _ ≤ w i * ((b - a) / x i) := mul_le_mul_of_nonneg_left h3 (hw i)
        _ = _ := by ring
    refine h2.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hS1 (by linarith)
  have hq_conv : ConvexOn ℝ (Icc 0 1) q := by
    refine ⟨convex_Icc 0 1, fun a ha b hb p s hp hs hps => ?_⟩
    have hc : 0 ≤ p • a + s • b := add_nonneg (mul_nonneg hp ha.1) (mul_nonneg hs hb.1)
    simp only [smul_eq_mul] at hc ⊢
    rw [hq]
    simp only
    rw [← tsum_mul_left, ← tsum_mul_left, ← ((hsum a ha.1).mul_left p).tsum_add
      ((hsum b hb.1).mul_left s)]
    refine (hsum _ hc).tsum_le_tsum (fun i => ?_) (((hsum a ha.1).mul_left p).add
      ((hsum b hb.1).mul_left s))
    have h3 : max 0 (1 - (p * a + s * b) / x i) ≤
        p * max 0 (1 - a / x i) + s * max 0 (1 - b / x i) := by
      refine max_le (add_nonneg (mul_nonneg hp (hh0 i a)) (mul_nonneg hs (hh0 i b))) ?_
      have e : 1 - (p * a + s * b) / x i = p * (1 - a / x i) + s * (1 - b / x i) := by
        have : s = 1 - p := by linarith
        subst this; ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hp)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hs)
    calc _ ≤ w i * (p * max 0 (1 - a / x i) + s * max 0 (1 - b / x i)) :=
          mul_le_mul_of_nonneg_left h3 (hw i)
      _ = _ := by ring
  -- the level at which `q` first falls to `F`
  let L : ℝ → Set ℝ := fun F => {a ∈ Icc (0 : ℝ) 1 | q a ≤ F}
  let A : ℝ → ℝ := fun F => sInf (L F)
  have hLb : ∀ F, BddBelow (L F) := fun F => ⟨0, fun a ha => ha.1.1⟩
  have hLn : ∀ F, 0 ≤ F → (L F).Nonempty := fun F hF =>
    ⟨1, right_mem_Icc.2 zero_le_one, by rw [hq1]; exact hF⟩
  have hA0 : ∀ F, 0 ≤ F → 0 ≤ A F := fun F hF => le_csInf (hLn F hF) fun a ha => ha.1.1
  have hA1 : ∀ F, 0 ≤ F → A F ≤ 1 := fun F hF =>
    csInf_le (hLb F) ⟨right_mem_Icc.2 zero_le_one, by rw [hq1]; exact hF⟩
  have hlt : ∀ F a, 0 ≤ F → 0 ≤ a → a < A F → F < q a := fun F a hF ha h => by
    by_contra! h2
    exact h.not_ge (csInf_le (hLb F) ⟨⟨ha, (h.trans_le (hA1 F hF)).le⟩, h2⟩)
  have hqA : ∀ F ∈ Icc (0 : ℝ) 1, q (A F) = F := fun F hF => by
    refine le_antisymm ?_ ?_
    · by_contra! h
      obtain ⟨a, ha, hlt'⟩ := exists_lt_of_csInf_lt (hLn F hF.1)
        (show A F < A F + (1 - π) * (q (A F) - F) by nlinarith)
      have h2 := hq_lip (A F) a (hA0 F hF.1) (csInf_le (hLb F) ha)
      rw [le_div_iff₀ hπ] at h2
      nlinarith [ha.2]
    · by_contra! h
      have hpos : 0 < A F := (hA0 F hF.1).lt_of_ne fun h' => by
        rw [← h', hq0] at h; linarith [hF.2]
      set e := min (A F) ((1 - π) * (F - q (A F)) / 2) with he
      have he0 : 0 < e := lt_min hpos (by nlinarith)
      have h2 := hq_lip (A F - e) (A F) (by linarith [min_le_left (A F) ((1 - π) * (F - q (A F)) / 2)])
        (by linarith)
      have h3 := hlt F (A F - e) hF.1
        (by linarith [min_le_left (A F) ((1 - π) * (F - q (A F)) / 2)]) (by linarith)
      rw [le_div_iff₀ hπ] at h2
      have h4 := min_le_right (A F) ((1 - π) * (F - q (A F)) / 2)
      nlinarith
  have hAslope : ∀ F ∈ Icc (0 : ℝ) 1, ∀ G ∈ Icc (0 : ℝ) 1, F ≤ G →
      (1 - π) * (G - F) ≤ A F - A G := fun F hF G hG hFG => by
    have hle : A G ≤ A F := csInf_le_csInf (hLb G) (hLn F hF.1) fun a ha => ⟨ha.1, ha.2.trans hFG⟩
    have := hq_lip (A G) (A F) (hA0 G hG.1) hle
    rw [hqA F hF, hqA G hG, le_div_iff₀ hπ] at this
    linarith
  have hA_one : A 1 = 0 := le_antisymm
    (csInf_le (hLb 1) ⟨left_mem_Icc.2 zero_le_one, hq0.le⟩) (hA0 1 zero_le_one)
  let T : ℝ → ℝ := fun F => (1 - (1 - π) * F - A F) / π
  have hrej : ∀ F, reject π T F = A F := fun F => by
    simp only [reject, T]; field_simp; ring
  have l := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have hT : IsRocCurve T := by
    refine ⟨fun F hF G hG hFG => ?_, ?_, ?_⟩
    · have := hAslope F hF G hG hFG
      exact div_le_div_of_nonneg_right (by linarith) h0.le
    · exact div_nonneg (by have := hA1 0 le_rfl; linarith) h0.le
    · simp only [T, hA_one]; field_simp; ring
  have hc : ConcaveOn ℝ (Icc 0 1) T := by
    refine ⟨convex_Icc 0 1, fun F hF G hG p s hp hs hps => ?_⟩
    have hm : p • F + s • G ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hF hG hp hs hps
    have hmA : p • A F + s • A G ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1)
      ⟨hA0 F hF.1, hA1 F hF.1⟩ ⟨hA0 G hG.1, hA1 G hG.1⟩ hp hs hps
    have h2 : A (p • F + s • G) ≤ p • A F + s • A G := by
      refine csInf_le (hLb _) ⟨hmA, ?_⟩
      have := hq_conv.2 ⟨hA0 F hF.1, hA1 F hF.1⟩ ⟨hA0 G hG.1, hA1 G hG.1⟩ hp hs hps
      rwa [hqA F hF, hqA G hG] at this
    simp only [smul_eq_mul, T] at h2 ⊢
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h0.le
    have : s = 1 - p := by linarith
    subst this
    nlinarith
  have hAcont : ∀ F ∈ Ico (0 : ℝ) 1, ContinuousWithinAt A (Ici F) F := fun F hF => by
    rw [ContinuousWithinAt, tendsto_order]
    constructor
    · intro c hc
      rcases lt_or_ge c 0 with h | h
      · filter_upwards [self_mem_nhdsWithin] with G hG
        exact h.trans_le (hA0 G (hF.1.trans hG))
      · have hc2 := exists_between hc
        obtain ⟨c', hc1, hc2⟩ := hc2
        have h3 := hlt F c' hF.1 (h.trans hc1.le) hc2
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h3)]
          with G hG hG2
        refine hc1.trans_le (le_csInf (hLn G (hF.1.trans hG)) fun a ha => ?_)
        by_contra! hlt'
        exact hG2.not_ge ((hq_anti a c' ha.1.1 hlt'.le).trans ha.2)
    · intro c hc
      filter_upwards [self_mem_nhdsWithin] with G hG
      exact (csInf_le_csInf (hLb G) (hLn F hF.1) fun a ha => ⟨ha.1, ha.2.trans hG⟩).trans_lt hc
  have hr : ∀ F ∈ Ico (0 : ℝ) 1, ContinuousWithinAt T (Ici F) F := fun F hF =>
    ((continuousWithinAt_const.sub (continuousWithinAt_const.mul continuousWithinAt_id)).sub
      (hAcont F hF)).div_const π
  have hc0 : 1 - π * T 0 = A 0 := by simp only [T]; field_simp; ring
  have hqz : ∀ a, A 0 ≤ a → q a = 0 := fun a ha =>
    le_antisymm ((hq_anti (A 0) a (hA0 0 le_rfl) ha).trans_eq (hqA 0 l)) (hq_nonneg a)
  have hinv : InvertsReject π T q := by
    intro a ha
    rw [hc0] at ha
    have ha1 : a ≤ 1 := ha.2.le.trans (hA1 0 le_rfl)
    refine ⟨⟨hq_nonneg a, hq0 ▸ hq_anti 0 a le_rfl ha.1.le⟩, fun F hF => ?_⟩
    rw [hrej]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [← hqA F hF]; exact hq_anti a (A F) ha.1.le h
    · by_contra! hlt'
      have hF0 : 0 < F := hF.1.lt_of_ne fun h' => by rw [← h'] at hlt'; exact hlt'.not_gt ha.2
      -- strictly between `A F` and `A 0`, convexity puts `q` strictly below `F`
      have hd : 0 < A 0 - A F := by linarith [ha.2]
      have h2 := hq_conv.2 ⟨hA0 F hF.1, hA1 F hF.1⟩ ⟨hA0 0 le_rfl, hA1 0 le_rfl⟩
        (div_nonneg (sub_nonneg.2 ha.2.le) hd.le) (div_nonneg (sub_nonneg.2 hlt'.le) hd.le)
        (by field_simp; ring)
      have e : (A 0 - a) / (A 0 - A F) * A F + (a - A F) / (A 0 - A F) * A 0 = a := by
        have := hd.ne'
        field_simp; ring
      simp only [smul_eq_mul] at h2
      rw [e, hqA F hF, hqA 0 l, mul_zero, add_zero, div_mul_eq_mul_div, le_div_iff₀ hd] at h2
      nlinarith
  refine ⟨T, hT, hr, hc, fun N hN => ?_⟩
  obtain rfl | ⟨n, rfl⟩ : N = 1 ∨ ∃ n, N = n + 2 := by
    rcases N with _ | _ | n
    · omega
    · exact Or.inl rfl
    · exact Or.inr ⟨n, rfl⟩
  · simp [bonAcc_one, hw1.tsum_eq]
  · have hint : HasSum (fun i => ∫ a in (0 : ℝ)..1, w i * max 0 (1 - a / x i) * a ^ n)
        (∫ a in (0 : ℝ)..1, q a * a ^ n) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i _ => w i)
        (fun i => (Continuous.aestronglyMeasurable (by fun_prop))) (fun i => .of_forall fun a ha => ?_)
        (.of_forall fun _ _ => hw1.summable) intervalIntegrable_const (.of_forall fun a ha => ?_)
      · rw [uIoc_of_le zero_le_one] at ha
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hw i) (hh0 i a))
          (pow_nonneg ha.1.le n))]
        exact mul_le_of_le_one_right (mul_nonneg (hw i) (hh0 i a))
          (pow_le_one₀ ha.1.le ha.2) |>.trans (mul_le_of_le_one_right (hw i) (hh1 i a ha.1.le))
      · rw [uIoc_of_le zero_le_one] at ha
        exact (hsum a ha.1.le).hasSum.mul_right (a ^ n)
    have hterm : ∀ i, ∫ a in (0 : ℝ)..1, w i * max 0 (1 - a / x i) * a ^ n =
        w i * x i ^ (n + 1) * (1 / ((n + 1) * (n + 2))) := fun i => by
      simp_rw [mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_hinge (hx i)]
      ring
    simp_rw [hterm] at hint
    have hcut : ∫ a in (0 : ℝ)..(1 - π * T 0), q a * a ^ n = ∫ a in (0 : ℝ)..1, q a * a ^ n := by
      rw [hc0]
      have hz : ∫ a in A 0..1, q a * a ^ n = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => 0) fun a ha => ?_]
        · simp
        · rw [uIcc_of_le (hA1 0 le_rfl)] at ha
          simp only [hqz a ha.1, zero_mul]
      have hqm : AntitoneOn q (Icc 0 1) := fun a ha b _ hab => hq_anti a b ha.1 hab
      have hI : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
          IntervalIntegrable (fun a => q a * a ^ n) volume u v := fun u hu v hv =>
        ((hqm.mono (uIcc_subset_Icc hu hv)).intervalIntegrable).mul_continuousOn (by fun_prop)
      have hAm : A 0 ∈ Icc (0 : ℝ) 1 := ⟨hA0 0 le_rfl, hA1 0 le_rfl⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 l _ hAm)
        (hI _ hAm 1 (right_mem_Icc.2 zero_le_one)), hz, add_zero]
    rw [bonAcc_eq_integral_inv hT h0.le h1 hinv, hcut, ← hint.tsum_eq, tsum_mul_right]
    have e1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have e2 : (n + 2 : ℝ) ≠ 0 := by positivity
    rw [show n + 2 - 1 = n + 1 from rfl]
    push_cast
    field_simp
    ring

end AISafetyAtlas.Goodhart.TestTimeScaling
