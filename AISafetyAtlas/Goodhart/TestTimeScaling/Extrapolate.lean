module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Rejection
public import AISafetyAtlas.Goodhart.TestTimeScaling.Realize

/-!
# Small-scale performance does not predict large-scale performance

* `rs_no_extrapolation`, `rs_no_extrapolation_concave` -- print's Proposition 3.
  What rejection sampling does up to a budget is compatible with accuracy `0` and
  with accuracy `1` at unlimited compute. Among concave curves it is compatible with
  no further gain and with accuracy `1`.
* `bon_no_extrapolation` -- print's Proposition 6, the same for best of `N` up to an
  error `ε`.

The statements are about curves; `exists_verifier` makes them statements about
verifiers of one generator. The curves here are simpler than print's: a curve is
replaced to the left of one point (`graft`), or mixed with the constant `1`.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {π : ℝ} {T : ℝ → ℝ}

/-- Replace a curve to the left of `b` by `g`. -/
@[expose] public noncomputable def graft (b : ℝ) (g T : ℝ → ℝ) (F : ℝ) : ℝ :=
  if F < b then g F else T F

public theorem graft_of_lt {b F : ℝ} (g T : ℝ → ℝ) (h : F < b) : graft b g T F = g F := if_pos h

public theorem graft_of_ge {b F : ℝ} (g T : ℝ → ℝ) (h : b ≤ F) : graft b g T F = T F :=
  if_neg h.not_gt

/-- Grafting a nonnegative nondecreasing `g` that ends below `T b` keeps a ROC curve. -/
public theorem isRocCurve_graft (hT : IsRocCurve T) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ}
    (hg : MonotoneOn g (Icc 0 b)) (hg0 : 0 ≤ g 0) (hgb : g b ≤ T b) :
    IsRocCurve (graft b g T) := by
  refine ⟨fun x hx y hy hxy => ?_, ?_, by rw [graft_of_ge _ _ hb.2, hT.one]⟩
  · rcases lt_or_ge y b with h | h
    · rw [graft_of_lt _ _ h, graft_of_lt _ _ (hxy.trans_lt h)]
      exact hg ⟨hx.1, (hxy.trans_lt h).le⟩ ⟨hy.1, h.le⟩ hxy
    rw [graft_of_ge _ _ h]
    rcases lt_or_ge x b with h2 | h2
    · rw [graft_of_lt _ _ h2]
      exact (hg ⟨hx.1, h2.le⟩ (right_mem_Icc.2 hb.1) h2.le).trans (hgb.trans (hT.mono hb hy h))
    · rw [graft_of_ge _ _ h2]; exact hT.mono hx hy hxy
  · rcases hb.1.eq_or_lt with h | h
    · rw [graft_of_ge _ _ h.symm.le]; exact hT.nonneg_zero
    · rwa [graft_of_lt _ _ h]

public theorem rightCont_graft (hT : RightCont T) {b : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    RightCont (graft b g T) := by
  intro x hx
  rcases lt_or_ge x b with h | h
  · refine hg.continuousWithinAt.congr_of_eventuallyEq ?_ (graft_of_lt _ _ h)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with y hy using graft_of_lt _ _ hy
  · refine (hT x hx).congr_of_eventuallyEq ?_ (graft_of_ge _ _ h)
    filter_upwards [self_mem_nhdsWithin] with y hy using graft_of_ge _ _ (h.trans hy)

/-- A grafted curve has the same cost and accuracy at every threshold right of `b`. -/
public theorem graft_agree (g T : ℝ → ℝ) {b F : ℝ} (hF : b ≤ F) :
    cost π (graft b g T) F = cost π T F ∧ rsAcc π (graft b g T) F = rsAcc π T F := by
  simp only [cost, rsAcc, acceptRate, graft_of_ge g T hF, and_self]

/-- Left of `b` the grafted curve costs more than the budget `cost π T b`. -/
public theorem graft_cost_gt (h0 : 0 ≤ π) (h1 : π < 1) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) {g : ℝ → ℝ} (hG : IsRocCurve (graft b g T)) {F : ℝ}
    (hF : F ∈ Ioo (0 : ℝ) b) : cost π T b < cost π (graft b g T) F := by
  rw [← (graft_agree (π := π) g T le_rfl).1]
  have hsub : ∀ x ∈ Ioc (0 : ℝ) 1, x ∈ finiteCost π (graft b g T) := fun x hx =>
    ⟨⟨hx.1.le, hx.2⟩, acceptRate_pos hG h0 h1 hx⟩
  exact cost_strictAntiOn hG h0 h1 (hsub _ ⟨hF.1, hF.2.le.trans hb.2⟩)
    (hsub _ ⟨hF.1.trans hF.2, hb.2⟩) hF.2

/-- **Small budgets leave the ceiling of rejection sampling open** (print's
Proposition 3, first part). Two curves agree with `T` at every threshold whose
cost is at most the budget `cost π T b`; as compute grows, one falls to accuracy
`0` and the other rises to `1`. -/
public theorem rs_no_extrapolation (hT : IsRocCurve T) (hr : RightCont T) (h0 : 0 < π) (h1 : π < 1)
    {b : ℝ} (hb : b ∈ Ioc (0 : ℝ) 1) (hA : 0 < rsAcc π T b) :
    ∃ T₀ T₁ : ℝ → ℝ, (IsRocCurve T₀ ∧ RightCont T₀ ∧ EqOn T₀ T (Icc b 1) ∧
        Tendsto (rsAcc π T₀) (𝓝[>] 0) (𝓝 0)) ∧
      (IsRocCurve T₁ ∧ RightCont T₁ ∧ EqOn T₁ T (Icc b 1) ∧
        Tendsto (rsAcc π T₁) (𝓝[>] 0) (𝓝 1)) := by
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
  have hTb : 0 < T b := by
    refine (hT.nonneg hb').lt_of_ne fun h => ?_
    simp [rsAcc, ← h] at hA
  have hG1 := isRocCurve_graft hT hb' (g := fun _ => T b) (fun _ _ _ _ _ => le_rfl) hTb.le le_rfl
  refine ⟨graft b (fun _ => 0) T, graft b (fun _ => T b) T,
    ⟨isRocCurve_graft hT hb' (fun _ _ _ _ _ => le_rfl) le_rfl hTb.le,
      rightCont_graft hr continuous_const, fun F hF => graft_of_ge _ _ hF.1, ?_⟩,
    ⟨hG1, rightCont_graft hr continuous_const, fun F hF => graft_of_ge _ _ hF.1, ?_⟩⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb.1] with F hF
    rw [rsAcc, graft_of_lt _ _ hF.2, mul_zero, zero_div]
  · refine rsAcc_tendsto_one h0 h1 hG1 ?_
    rwa [graft_of_lt _ _ hb.1]

/-- Grafting a line that is at least as steep as the curve keeps concavity. -/
public theorem concaveOn_graft (hc : ConcaveOn ℝ (Icc 0 1) T) {b m : ℝ} (hb : b ∈ Icc (0 : ℝ) 1)
    (hm : ∀ x ∈ Icc b 1, T x ≤ T b + m * (x - b)) :
    ConcaveOn ℝ (Icc 0 1) (graft b (fun x => T b + m * (x - b)) T) := by
  set G := graft b (fun x => T b + m * (x - b)) T with hG
  have hle : ∀ x ∈ Icc (0 : ℝ) 1, G x ≤ T b + m * (x - b) := fun x hx => by
    rcases lt_or_ge x b with h | h
    · exact (graft_of_lt _ _ h).le
    · rw [hG, graft_of_ge _ _ h]; exact hm x ⟨h, hx.2⟩
  refine LinearOrder.concaveOn_of_lt (convex_Icc 0 1) fun x hx y hy hxy p q hp hq hpq => ?_
  simp only [smul_eq_mul]
  have hz : p * x + q * y ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hx hy hp.le hq.le hpq
  have hq' : q = 1 - p := by linarith
  rcases lt_or_ge (p * x + q * y) b with h | h
  · rw [hG, graft_of_lt _ _ h, ← hG]
    have h1 := mul_le_mul_of_nonneg_left (hle x hx) hp.le
    have h2 := mul_le_mul_of_nonneg_left (hle y hy) hq.le
    refine (add_le_add h1 h2).trans_eq ?_
    rw [hq']; ring
  · have hyb : b ≤ y := h.trans (by rw [hq']; nlinarith)
    rcases le_or_gt b x with hbx | hbx
    · rw [hG, graft_of_ge _ _ h, graft_of_ge _ _ hbx, graft_of_ge _ _ hyb]
      exact hc.2 hx hy hp.le hq.le hpq
    · -- `x < b ≤ z ≤ y`: compare the chord over `[b, y]` with the line left of `b`
      rw [hG, graft_of_ge _ _ h, graft_of_ge _ _ hyb, graft_of_lt _ _ hbx]
      set z := p * x + q * y with hz'
      have hby : b < y := lt_of_le_of_ne hyb fun h' => by rw [← h', hq'] at hz'; nlinarith
      have hd : 0 < y - b := by linarith
      have hchord : (y - z) / (y - b) * T b + (z - b) / (y - b) * T y ≤ T z := by
        have hyz : 0 ≤ y - z := by rw [hz', hq']; nlinarith
        have h3 := hc.2 hb hy (div_nonneg hyz hd.le) (div_nonneg (sub_nonneg.2 h) hd.le)
          (by field_simp; ring)
        simp only [smul_eq_mul] at h3
        have e : (y - z) / (y - b) * b + (z - b) / (y - b) * y = z := by
          have := hd.ne'
          field_simp; ring
        rwa [e] at h3
      refine le_trans ?_ hchord
      have h4 := hm y ⟨hyb, hy.2⟩
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hd]
      have h5 : z - b = p * (x - b) + q * (y - b) := by rw [hz', hq']; ring
      have h6 : y - z = p * (y - x) := by rw [hz', hq']; ring
      rw [h5, h6]
      have h7 : 0 ≤ p * (b - x) * (T b + m * (y - b) - T y) :=
        mul_nonneg (mul_nonneg hp.le (by linarith)) (by linarith)
      rw [hq']
      nlinarith [h7]

/-- **Concavity does not close the question** (print's Proposition 3, second part).
Two concave curves agree with the concave `T` at every threshold whose cost is at
most the budget; the first keeps the accuracy at the budget forever, the second,
available whenever accuracy is still rising at the budget, reaches `1`. Here `m`
is the slope of `T` just right of `b`. -/
public theorem rs_no_extrapolation_concave (hT : IsRocCurve T) (hr : RightCont T)
    (hc : ConcaveOn ℝ (Icc 0 1) T) (h0 : 0 < π) (h1 : π < 1) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) {m : ℝ}
    (hm : HasDerivWithinAt T m (Ici b) b)
    (hrise : 0 < π * ((1 - π) * (T b - b * m) / (1 + π * m - π))) :
    ∃ T₀ T₁ : ℝ → ℝ, (IsRocCurve T₀ ∧ RightCont T₀ ∧ ConcaveOn ℝ (Icc 0 1) T₀ ∧
        EqOn T₀ T (Icc b 1) ∧ ∀ F ∈ Ioc 0 b, rsAcc π T₀ F = rsAcc π T b) ∧
      (IsRocCurve T₁ ∧ RightCont T₁ ∧ ConcaveOn ℝ (Icc 0 1) T₁ ∧ EqOn T₁ T (Icc b 1) ∧
        Tendsto (rsAcc π T₁) (𝓝[>] 0) (𝓝 1)) := by
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2.le⟩
  have htan : ∀ x ∈ Icc b 1, T x ≤ T b + m * (x - b) := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | hlt
    · simp
    have h := hc.slope_le_of_hasDerivWithinAt_Ioi hb' ⟨hb.1.le.trans hx.1, hx.2⟩ hlt
      (hm.mono Ioi_subset_Ici_self)
    rw [slope_def_field, div_le_iff₀ (by linarith)] at h
    linarith
  have hm0 : 0 ≤ m := by
    have := htan 1 ⟨hb.2.le, le_rfl⟩
    rw [hT.one] at this
    have h2 := hT.le_one hb'
    by_contra! h
    nlinarith [hb.2]
  have hgap : 0 < T b - b * m := by
    have h2 : 0 < 1 + π * m - π := by nlinarith [mul_nonneg h0.le hm0]
    have h3 := pos_of_mul_pos_right hrise h0.le
    have h4 := (div_pos_iff_of_pos_right h2).1 h3
    exact pos_of_mul_pos_right h4 (by linarith)
  have hTb : 0 < T b := by nlinarith [mul_nonneg hb.1.le hm0]
  have hline : ∀ k : ℝ, 0 ≤ k → k * b ≤ T b → m ≤ k →
      IsRocCurve (graft b (fun x => T b + k * (x - b)) T) ∧
      RightCont (graft b (fun x => T b + k * (x - b)) T) ∧
      ConcaveOn ℝ (Icc 0 1) (graft b (fun x => T b + k * (x - b)) T) := fun k hk hkb hmk =>
    ⟨isRocCurve_graft hT hb' (fun x _ y _ hxy => by
        have := mul_le_mul_of_nonneg_left hxy hk
        linarith) (by linarith) (by simp),
      rightCont_graft hr (by fun_prop),
      concaveOn_graft hc hb' fun x hx => (htan x hx).trans (by
        have := mul_le_mul_of_nonneg_right hmk (sub_nonneg.2 hx.1); linarith)⟩
  have hk : m ≤ T b / b := by rw [le_div_iff₀ hb.1]; linarith
  obtain ⟨a1, a2, a3⟩ := hline (T b / b) (div_nonneg hTb.le hb.1.le)
    (div_mul_cancel₀ _ hb.1.ne').le hk
  obtain ⟨b1, b2, b3⟩ := hline m hm0 (by linarith) le_rfl
  refine ⟨_, _, ⟨a1, a2, a3, fun F hF => graft_of_ge _ _ hF.1, fun F hF => ?_⟩,
    ⟨b1, b2, b3, fun F hF => graft_of_ge _ _ hF.1, ?_⟩⟩
  · have hv : graft b (fun x => T b + T b / b * (x - b)) T F = T b / b * F := by
      rcases hF.2.eq_or_lt with rfl | h
      · rw [graft_of_ge _ _ le_rfl, div_mul_cancel₀ _ hb.1.ne']
      · rw [graft_of_lt _ _ h]; have := hb.1.ne'; field_simp; ring
    have hb0 := hb.1.ne'
    have hF0 := hF.1.ne'
    rw [rsAcc, rsAcc, acceptRate, acceptRate, hv]
    have e1 : π * (T b / b * F) = F / b * (π * T b) := by ring
    have e2 : (1 - π) * F = F / b * ((1 - π) * b) := by field_simp
    rw [e1, e2, ← mul_add, mul_div_mul_left _ _ (div_ne_zero hF0 hb0)]
  · refine rsAcc_tendsto_one h0 h1 b1 ?_
    rw [graft_of_lt _ _ hb.1]
    linarith

/-! ## Best of `N` -/

private theorem abs_pow_sub_le {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    |x ^ n - y ^ n| ≤ n * |x - y| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + y * (x ^ n - y ^ n) := by ring
    rw [h]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx.1 n), abs_of_nonneg hy.1]
    have h1 := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := n) hx.1 hx.2) (abs_nonneg (x - y))
    have h2 := mul_le_of_le_one_left (abs_nonneg (x ^ n - y ^ n)) hy.2
    push_cast; linarith

/-- Best-of-`N` accuracy moves by at most `(1 - π) N` times the integrated change
of the integrand. -/
private theorem bonAcc_sub_abs (hT : IsRocCurve T) {G : ℝ → ℝ} (hG : IsRocCurve G) (h0 : 0 ≤ π)
    (h1 : π ≤ 1) (N : ℕ) {f : ℝ → ℝ} {K : ℝ} (hfi : IntervalIntegrable f volume 0 1)
    (hf : ∫ x in (0 : ℝ)..1, f x ≤ K)
    (h : ∀ x ∈ Icc (0 : ℝ) 1, |reject π G x ^ (N - 1) - reject π T x ^ (N - 1)| ≤ f x) :
    |bonAcc π T N - bonAcc π G N| ≤ (1 - π) * N * K := by
  have l := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have r := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have iT := reject_pow_intervalIntegrable hT h0 h1 (N - 1) l r
  have iG := reject_pow_intervalIntegrable hG h0 h1 (N - 1) l r
  have e : bonAcc π T N - bonAcc π G N = (1 - π) * N *
      ∫ x in (0 : ℝ)..1, (reject π G x ^ (N - 1) - reject π T x ^ (N - 1)) := by
    rw [intervalIntegral.integral_sub iG iT]; unfold bonAcc; ring
  have hk : 0 ≤ (1 - π) * N := mul_nonneg (by linarith) (Nat.cast_nonneg N)
  rw [e, abs_mul, abs_of_nonneg hk]
  refine mul_le_mul_of_nonneg_left ?_ hk
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  exact (intervalIntegral.integral_mono_on zero_le_one (iG.sub iT).abs hfi h).trans hf

/-- **Small sample counts leave the ceiling of best of `N` open** (print's
Proposition 6). Two curves have best-of-`N` accuracy within `ε` of that of `T` for
every `N ≤ n`, yet in the limit one has accuracy `0` and the other `1`. The second
is concave when `T` is. Print also assumes that `T` itself has a ceiling below
`1`; that is not needed. -/
public theorem bon_no_extrapolation (hT : IsRocCurve T) (hr : RightCont T) (h0 : 0 < π) (h1 : π < 1)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ T₁ : ℝ → ℝ, (IsRocCurve T₀ ∧ RightCont T₀ ∧
        (∀ N ≤ n, |bonAcc π T N - bonAcc π T₀ N| ≤ ε) ∧ Tendsto (bonAcc π T₀) atTop (𝓝 0)) ∧
      (IsRocCurve T₁ ∧ RightCont T₁ ∧ (ConcaveOn ℝ (Icc 0 1) T → ConcaveOn ℝ (Icc 0 1) T₁) ∧
        (∀ N ≤ n, |bonAcc π T N - bonAcc π T₁ N| ≤ ε) ∧ Tendsto (bonAcc π T₁) atTop (𝓝 1)) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  set δ := min (1 / 2) (ε / (n + 1) ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδε : (n + 1) ^ 2 * δ ≤ ε := by
    have := mul_le_mul_of_nonneg_left (min_le_right (1 / 2 : ℝ) (ε / (n + 1) ^ 2))
      (by positivity : (0 : ℝ) ≤ (n + 1) ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have hδm : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ0.le, by linarith⟩
  -- the bound that both parts use
  have hfin : ∀ N ≤ n, ∀ K : ℝ, K ≤ (n + 1) * δ → 0 ≤ K → (1 - π) * N * K ≤ ε := fun N hN K hK hK0 => by
    have hN' : (N : ℝ) ≤ n := by exact_mod_cast hN
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have a : (1 - π) * N ≤ n + 1 := by nlinarith
    calc (1 - π) * N * K ≤ (n + 1) * ((n + 1) * δ) :=
          mul_le_mul a hK hK0 hn.le
      _ ≤ ε := by linarith [hδε, sq ((n : ℝ) + 1)]
  have hG0 := isRocCurve_graft hT hδm (g := fun _ => 0) (fun _ _ _ _ _ => le_rfl) le_rfl
    (hT.nonneg hδm)
  have hG1 : IsRocCurve fun x => (1 - δ) * T x + δ :=
    ⟨fun x hx y hy hxy => by
      have := mul_le_mul_of_nonneg_left (hT.mono hx hy hxy) (by linarith : (0 : ℝ) ≤ 1 - δ)
      linarith,
      by have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) hT.nonneg_zero
         linarith,
      by simp only [hT.one]; ring⟩
  refine ⟨graft δ (fun _ => 0) T, fun x => (1 - δ) * T x + δ,
    ⟨hG0, rightCont_graft hr continuous_const, fun N hN => ?_, ?_⟩,
    ⟨hG1, fun x hx => ((hr x hx).const_mul (1 - δ)).add_const δ, fun hc => ?_, fun N hN => ?_, ?_⟩⟩
  · refine (bonAcc_sub_abs hT hG0 h0.le h1.le N (f := (Iio δ).indicator fun _ => 1) (K := δ)
      ?_ ?_ fun x hx => ?_).trans (hfin N hN δ (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) hδ0.le)
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (integrable_const (1 : ℝ)).indicator measurableSet_Iio
    · rw [intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iio,
        Measure.restrict_restrict measurableSet_Iio]
      have : Iio δ ∩ Ioc 0 1 = Ioo 0 δ := by
        ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, by linarith⟩⟩
      simp [this, hδ0.le]
    · rcases lt_or_ge x δ with h | h
      · rw [indicator_of_mem (show x ∈ Iio δ from h)]
        have a1 := reject_nonneg hG0 h0.le h1.le hx
        have a2 := reject_le_one hG0 h0.le h1.le hx
        have b1 := reject_nonneg hT h0.le h1.le hx
        have b2 := reject_le_one hT h0.le h1.le hx
        rw [abs_le]
        constructor <;> linarith [pow_nonneg a1 (N - 1), pow_nonneg b1 (N - 1),
          pow_le_one₀ (n := N - 1) a1 a2, pow_le_one₀ (n := N - 1) b1 b2]
      · rw [indicator_of_notMem (show x ∉ Iio δ from h.not_gt), reject, reject, graft_of_ge _ _ h]
        simp
  · have hd : HasDerivWithinAt (graft δ (fun _ => 0) T) 0 (Ici 0) 0 := by
      refine (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_eventuallyEq ?_
        (graft_of_lt _ _ hδ0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ0)] with y hy
        using graft_of_lt _ _ hy
    have := bonAcc_tendsto_slope hG0 h0.le h1 (graft_of_lt _ _ hδ0) hd
    simpa using this
  · exact (hc.smul (by linarith : (0 : ℝ) ≤ 1 - δ)).add_const δ
  · refine (bonAcc_sub_abs hT hG1 h0.le h1.le N (f := fun _ => ((N - 1 : ℕ) : ℝ) * δ)
      (K := ((N - 1 : ℕ) : ℝ) * δ) intervalIntegrable_const (by simp) fun x hx => ?_).trans
      (hfin N hN _ ?_ (by positivity))
    · refine (abs_pow_sub_le ⟨reject_nonneg hG1 h0.le h1.le hx, reject_le_one hG1 h0.le h1.le hx⟩
        ⟨reject_nonneg hT h0.le h1.le hx, reject_le_one hT h0.le h1.le hx⟩ _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have e : reject π (fun x => (1 - δ) * T x + δ) x - reject π T x = -(π * δ * (1 - T x)) := by
        unfold reject; ring
      have h2 := hT.nonneg hx
      have h3 := hT.le_one hx
      have h4 : 0 ≤ π * δ := by positivity
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg h4 (by linarith))]
      nlinarith [mul_le_mul_of_nonneg_right h1.le hδ0.le, mul_nonneg h4 h2]
    · refine mul_le_mul_of_nonneg_right ?_ hδ0.le
      have : N - 1 ≤ n + 1 := by omega
      exact_mod_cast this
  · refine bonAcc_tendsto_one hG1 h0 h1.le ?_
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - δ) hT.nonneg_zero
    linarith

end AISafetyAtlas.Goodhart.TestTimeScaling
