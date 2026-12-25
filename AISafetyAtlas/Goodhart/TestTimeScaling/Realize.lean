module

public import AISafetyAtlas.Goodhart.TestTimeScaling.Roc
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Dirac

/-!
# Every ROC curve is the curve of some verifier

Statements about curves are statements about verifiers because of three facts.

* `exists_verifier` -- for any generator, every right-continuous curve is the curve
  of some randomized verifier of its answers, with a score that has a density.
* `rightCont_roc` -- the curve of any score is right-continuous, so nothing is lost by
  asking for it.
* `exists_threshold` -- every false positive rate strictly between `0` and `1` is
  reached by a threshold that lies on the curve, if the scores of wrong answers have no atom.
-/

open Filter MeasureTheory ProbabilityTheory Set AISafetyAtlas.Goodhart.BestOfN
open scoped Topology ENNReal

namespace AISafetyAtlas.Goodhart.TestTimeScaling

variable {T : ℝ → ℝ}

/-- Continuity from the right on `[0, 1)`. The curve of every score has it
(`rightCont_roc`), and every curve that has it is the curve of a score with a density
(`exists_verifier`). -/
@[expose] public def RightCont (T : ℝ → ℝ) : Prop :=
  ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt T (Ici x) x

/-- The points of the curve in the order in which a threshold meets them: `inv T v` is
the false positive rate at which `F + T F` reaches `v`. -/
private noncomputable def inv (T : ℝ → ℝ) (v : ℝ) : ℝ := sInf {F | F ∈ Icc (0 : ℝ) 1 ∧ v ≤ F + T F}

private theorem inv_bdd (v : ℝ) : BddBelow {F | F ∈ Icc (0 : ℝ) 1 ∧ v ≤ F + T F} :=
  ⟨0, fun _ h => h.1.1⟩

private theorem one_mem (hT : IsRocCurve T) {v : ℝ} (hv : v ≤ 2) :
    (1 : ℝ) ∈ {F | F ∈ Icc (0 : ℝ) 1 ∧ v ≤ F + T F} :=
  ⟨right_mem_Icc.2 zero_le_one, by rw [hT.one]; linarith⟩

private theorem inv_mem_Icc (hT : IsRocCurve T) {v : ℝ} (hv : v ≤ 2) : inv T v ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, one_mem hT hv⟩ fun _ h => h.1.1, csInf_le (inv_bdd v) (one_mem hT hv)⟩

/-- Right continuity: the rate `inv T v` itself reaches `v`. -/
private theorem le_inv_add (hT : IsRocCurve T) (hr : RightCont T) {v : ℝ} (hv : v ≤ 2) :
    v ≤ inv T v + T (inv T v) := by
  have hm := inv_mem_Icc hT hv
  rcases hm.2.eq_or_lt with h | h
  · rw [h, hT.one]; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : ContinuousWithinAt (fun F => F + T F) (Ici (inv T v)) (inv T v) :=
    continuousWithinAt_id.add (hr _ ⟨hm.1, h⟩)
  have he := (tendsto_order.1 hc).2 (inv T v + T (inv T v) + ε) (by linarith)
  obtain ⟨δ, hδ, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset' h).1 he
  obtain ⟨F, hF, hFδ⟩ := exists_lt_of_csInf_lt ⟨1, one_mem hT hv⟩ (show inv T v < δ from hδ)
  have h2 : F + T F < inv T v + T (inv T v) + ε := hsub ⟨csInf_le (inv_bdd v) hF, hFδ⟩
  linarith [hF.2]

private theorem inv_le_iff (hT : IsRocCurve T) (hr : RightCont T) {v F : ℝ} (hv : v ≤ 2)
    (hF : F ∈ Icc (0 : ℝ) 1) : inv T v ≤ F ↔ v ≤ F + T F :=
  ⟨fun h => (le_inv_add hT hr hv).trans (add_le_add h (hT.mono (inv_mem_Icc hT hv) hF h)),
    fun h => csInf_le (inv_bdd v) ⟨hF, h⟩⟩

private theorem inv_mono (hT : IsRocCurve T) {v w : ℝ} (hw : w ≤ 2) (h : v ≤ w) :
    inv T v ≤ inv T w :=
  csInf_le_csInf (inv_bdd v) ⟨1, one_mem hT hw⟩ fun _ hF => ⟨hF.1, h.trans hF.2⟩

private theorem inv_lip (hT : IsRocCurve T) (hr : RightCont T) {v w : ℝ} (hw : w ≤ 2) (h : v ≤ w) :
    inv T w ≤ inv T v + (w - v) := by
  have hm := inv_mem_Icc hT (h.trans hw)
  rcases le_total 1 (inv T v + (w - v)) with h1 | h1
  · exact (inv_mem_Icc hT hw).2.trans h1
  have hm' : inv T v + (w - v) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm.1], h1⟩
  refine (inv_le_iff hT hr hw hm').2 ?_
  linarith [le_inv_add hT hr (h.trans hw), hT.mono hm hm' (by linarith)]

private theorem inv_self (hT : IsRocCurve T) (hr : RightCont T) {F : ℝ} (hF : F ∈ Icc (0 : ℝ) 1) :
    inv T (F + T F) = F := by
  have hv : F + T F ≤ 2 := by linarith [hF.2, hT.le_one hF]
  have hle := (inv_le_iff hT hr hv hF).2 le_rfl
  refine le_antisymm hle ?_
  linarith [le_inv_add hT hr hv, hT.mono (inv_mem_Icc hT hv) hF hle]

/-- `2 u`, cut off at `0` and `2`. -/
private noncomputable def dbl (u : ℝ) : ℝ := max 0 (min 2 (2 * u))

private theorem dbl_le (u : ℝ) : dbl u ≤ 2 := max_le zero_le_two (min_le_left _ _)

private theorem dbl_mono {u v : ℝ} (h : u ≤ v) : dbl u ≤ dbl v :=
  max_le_max le_rfl (min_le_min le_rfl (by linarith))

private theorem dbl_lip {u v : ℝ} (h : u ≤ v) : dbl v - dbl u ≤ 2 * v - 2 * u := by
  unfold dbl
  rcases max_cases 0 (min 2 (2 * v)) with h1 | h1 <;>
  rcases max_cases 0 (min 2 (2 * u)) with h2 | h2 <;>
  rcases min_cases 2 (2 * v) with h3 | h3 <;>
  rcases min_cases 2 (2 * u) with h4 | h4 <;> linarith

private theorem dbl_cont : Continuous dbl := by unfold dbl; fun_prop

private theorem inv_dbl_cont (hT : IsRocCurve T) (hr : RightCont T) :
    Continuous fun u => inv T (dbl u) := by
  have : LipschitzWith 1 fun v : Iic (2 : ℝ) => inv T v := by
    refine LipschitzWith.of_le_add fun a b => ?_
    rw [Subtype.dist_eq, Real.dist_eq]
    rcases le_total a.1 b.1 with h | h
    · linarith [inv_mono hT b.2 h, abs_nonneg (a.1 - b.1)]
    · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact inv_lip hT hr a.2 h
  exact this.continuous.comp (dbl_cont.subtype_mk dbl_le)

/-- Distribution function of the wrong answers' position. -/
private noncomputable def lawWrong (hT : IsRocCurve T) (hr : RightCont T) : StieltjesFunction ℝ where
  toFun u := inv T (dbl u)
  mono' _ _ h := inv_mono hT (dbl_le _) (dbl_mono h)
  right_continuous' _ := (inv_dbl_cont hT hr).continuousWithinAt

/-- Distribution function of the right answers' position. -/
private noncomputable def lawRight (hT : IsRocCurve T) (hr : RightCont T) : StieltjesFunction ℝ where
  toFun u := dbl u - inv T (dbl u)
  mono' u v h := by
    have := inv_lip hT hr (dbl_le v) (dbl_mono h)
    change dbl u - inv T (dbl u) ≤ dbl v - inv T (dbl v)
    linarith
  right_continuous' _ := (dbl_cont.sub (inv_dbl_cont hT hr)).continuousWithinAt

private theorem dbl_of_nonpos {u : ℝ} (h : u ≤ 0) : dbl u = 0 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

private theorem dbl_of_one_le {u : ℝ} (h : 1 ≤ u) : dbl u = 2 := by
  rw [dbl, min_eq_left (by linarith), max_eq_right zero_le_two]

private theorem inv_zero (hT : IsRocCurve T) : inv T 0 = 0 :=
  le_antisymm (csInf_le (inv_bdd 0) ⟨left_mem_Icc.2 zero_le_one, by linarith [hT.nonneg_zero]⟩)
    (inv_mem_Icc hT zero_le_two).1

private theorem inv_two (hT : IsRocCurve T) (hr : RightCont T) : inv T 2 = 1 := by
  have := inv_self hT hr (right_mem_Icc.2 zero_le_one)
  rwa [hT.one, one_add_one_eq_two] at this

/-- A position law that is `0` up to `0`, `1` from `1` on, and grows at most twice as
fast as length. -/
private structure Spread (f : StieltjesFunction ℝ) : Prop where
  low : ∀ u ≤ 0, f u = 0
  high : ∀ u, 1 ≤ u → f u = 1
  lip : ∀ u v, u ≤ v → f v - f u ≤ 2 * v - 2 * u

private theorem spreadWrong (hT : IsRocCurve T) (hr : RightCont T) : Spread (lawWrong hT hr) where
  low u hu := by change inv T (dbl u) = 0; rw [dbl_of_nonpos hu, inv_zero hT]
  high u hu := by change inv T (dbl u) = 1; rw [dbl_of_one_le hu, inv_two hT hr]
  lip u v h := by
    change inv T (dbl v) - inv T (dbl u) ≤ _
    linarith [inv_lip hT hr (dbl_le v) (dbl_mono h), dbl_lip h]

private theorem spreadRight (hT : IsRocCurve T) (hr : RightCont T) : Spread (lawRight hT hr) where
  low u hu := by
    change dbl u - inv T (dbl u) = 0; rw [dbl_of_nonpos hu, inv_zero hT, sub_zero]
  high u hu := by
    change dbl u - inv T (dbl u) = 1; rw [dbl_of_one_le hu, inv_two hT hr]; norm_num
  lip u v h := by
    change dbl v - inv T (dbl v) - (dbl u - inv T (dbl u)) ≤ _
    linarith [inv_mono hT (dbl_le v) (dbl_mono h), dbl_lip h]

namespace Spread

variable {f : StieltjesFunction ℝ}

private theorem atBot (h : Spread f) : Tendsto f atBot (𝓝 0) :=
  tendsto_const_nhds.congr' ((eventually_le_atBot 0).mono fun u hu => (h.low u hu).symm)

private theorem atTop (h : Spread f) : Tendsto f atTop (𝓝 1) :=
  tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun u hu => (h.high u hu).symm)

private theorem prob (h : Spread f) : IsProbabilityMeasure f.measure :=
  f.isProbabilityMeasure h.atBot h.atTop

private theorem ac (h : Spread f) : f.measure ≪ volume := by
  let g : StieltjesFunction ℝ :=
    { toFun := fun u => 2 * u - f u
      mono' := fun u v huv => by
        change 2 * u - f u ≤ 2 * v - f v
        linarith [h.lip u v huv]
      right_continuous' := fun u =>
        (by fun_prop : Continuous fun u : ℝ => 2 * u).continuousWithinAt.sub (f.right_continuous u) }
  have e : f + g = (2 : NNReal) • StieltjesFunction.id := by
    ext u
    change f u + (2 * u - f u) = 2 * u
    ring
  have h1 : f.measure + g.measure = (2 : NNReal) • volume := by
    rw [← StieltjesFunction.measure_add, e, StieltjesFunction.measure_smul,
      Real.volume_eq_stieltjes_id]
  have h2 : f.measure ≤ (2 : NNReal) • volume := h1 ▸ Measure.le_add_right le_rfl
  exact (Measure.absolutelyContinuous_of_le h2).trans Measure.smul_absolutelyContinuous

/-- The score of a position: `1` minus it, cut off to `[0, 1]`. -/
private noncomputable def score (y : ℝ) : ℝ := max 0 (min 1 (1 - y))

private theorem score_measurable : Measurable score := by unfold score; fun_prop

private theorem score_mem (y : ℝ) : score y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem accept_score (h : Spread f) (τ : ℝ) :
    (f.measure {y | τ ≤ score y}).toReal = f (1 - τ) := by
  have := h.prob
  rcases le_or_gt τ 0 with h0 | h0
  · have : {y | τ ≤ score y} = univ := eq_univ_of_forall fun y => h0.trans (score_mem y).1
    rw [this, measure_univ, ENNReal.toReal_one, h.high _ (by linarith)]
  rcases le_or_gt τ 1 with h1 | h1
  · have : {y | τ ≤ score y} = Iic (1 - τ) := by
      ext y
      change τ ≤ max 0 (min 1 (1 - y)) ↔ y ≤ 1 - τ
      rw [le_max_iff, le_min_iff]
      constructor
      · rintro (h | h)
        · exact absurd h h0.not_ge
        · linarith [h.2]
      · intro h; exact Or.inr ⟨h1, by linarith⟩
    rw [this, f.measure_Iic h.atBot, sub_zero, ENNReal.toReal_ofReal]
    rw [← h.low 0 le_rfl]; exact f.mono (by linarith)
  · have : {y | τ ≤ score y} = ∅ :=
      eq_empty_of_forall_notMem fun y hy => absurd (hy.trans (score_mem y).2) h1.not_ge
    rw [this, measure_empty, ENNReal.toReal_zero, h.low _ (by linarith)]

private theorem score_null (h : Spread f) {A : Set ℝ} (hA : volume A = 0) :
    f.measure (score ⁻¹' A) = 0 := by
  have h01 : f.measure (Ioc 0 1)ᶜ = 0 := by
    have := h.prob
    rw [prob_compl_eq_zero_iff measurableSet_Ioc, f.measure_Ioc, h.high 1 le_rfl, h.low 0 le_rfl]
    simp
  have hB : volume ((fun y : ℝ => 1 - y) ⁻¹' A) = 0 :=
    (Measure.measurePreserving_sub_left volume (1 : ℝ)).quasiMeasurePreserving.preimage_null hA
  refine measure_mono_null (fun y hy => ?_) (measure_union_null (h.ac hB) h01)
  by_cases hm : y ∈ Ioc (0 : ℝ) 1
  · left
    have : score y = 1 - y := by
      rw [score, min_eq_right (by linarith [hm.1]), max_eq_right (by linarith [hm.2])]
    change 1 - y ∈ A
    rwa [← this]
  · exact Or.inr hm

end Spread

/-- **Every right-continuous ROC curve comes from a verifier of the given
generator.** Whatever the law `μ` of the answers and the set `R` of right ones, a
randomized verifier -- a score of the answer and of private randomness `ν` that is
drawn afresh for each answer -- has the curve `T`. Its scores lie in `[0, 1]` and
have a density, as print's setup and Assumption 1 ask. The randomness cannot be
dropped: a generator with two possible answers has only a few scores without it. -/
public theorem exists_verifier {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {R : Set α} (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc0 : μ Rᶜ ≠ 0)
    (hT : IsRocCurve T) (hr : RightCont T) :
    ∃ (ν : Measure (ℝ × ℝ)) (s : α × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧ Measurable s ∧
      (∀ p, s p ∈ Icc (0 : ℝ) 1) ∧ (μ.prod ν).map s ≪ volume ∧
      EqOn (roc (μ.prod ν) (R ×ˢ univ) s) T (Icc 0 1) := by
  classical
  have sw := spreadWrong hT hr
  have sr := spreadRight hT hr
  let ν1 := (lawRight hT hr).measure
  let ν0 := (lawWrong hT hr).measure
  have h1 : IsProbabilityMeasure ν1 := sr.prob
  have h0 : IsProbabilityMeasure ν0 := sw.prob
  -- right answers are placed by the first coordinate, wrong ones by the second
  let s : α × (ℝ × ℝ) → ℝ := fun p => if p.1 ∈ R then Spread.score p.2.1 else Spread.score p.2.2
  let R' : Set (α × (ℝ × ℝ)) := R ×ˢ univ
  have hRm : MeasurableSet R' := hR.prod .univ
  have hsm : Measurable s := Measurable.ite (measurable_fst hR)
    (Spread.score_measurable.comp (measurable_fst.comp measurable_snd))
    (Spread.score_measurable.comp (measurable_snd.comp measurable_snd))
  have hRc : R'ᶜ = Rᶜ ×ˢ (univ : Set (ℝ × ℝ)) := by ext ⟨x, y⟩; simp [R']
  have hR1 : ∀ A : Set ℝ, (μ.prod (ν1.prod ν0)) (R' ∩ s ⁻¹' A) = μ R * ν1 (Spread.score ⁻¹' A) :=
    fun A => by
    have : R' ∩ s ⁻¹' A = R ×ˢ ((Spread.score ⁻¹' A) ×ˢ univ) := by
      ext ⟨x, a, b⟩
      by_cases hx : x ∈ R <;> simp [R', s, hx]
    rw [this, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  have hR2 : ∀ A : Set ℝ, (μ.prod (ν1.prod ν0)) (R'ᶜ ∩ s ⁻¹' A) = μ Rᶜ * ν0 (Spread.score ⁻¹' A) :=
    fun A => by
    have : R'ᶜ ∩ s ⁻¹' A = Rᶜ ×ˢ (univ ×ˢ (Spread.score ⁻¹' A)) := by
      rw [hRc]; ext ⟨x, a, b⟩
      by_cases hx : x ∈ R <;> simp [s, hx]
    rw [this, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  have hμR : (μ.prod (ν1.prod ν0)) R' = μ R := by simpa using hR1 univ
  have hμRc : (μ.prod (ν1.prod ν0)) R'ᶜ = μ Rᶜ := by simpa using hR2 univ
  have htpr : ∀ τ, tpr (μ.prod (ν1.prod ν0)) R' s τ = lawRight hT hr (1 - τ) := fun τ => by
    rw [tpr, accept, measureReal_def, cond_apply hRm]
    change ((_ : ENNReal)⁻¹ * (μ.prod (ν1.prod ν0)) (R' ∩ s ⁻¹' (Ici τ))).toReal = _
    rw [hR1, hμR, ENNReal.inv_mul_cancel_left hR0 (measure_ne_top _ _)]
    exact sr.accept_score τ
  have hfpr : ∀ τ, fpr (μ.prod (ν1.prod ν0)) R' s τ = lawWrong hT hr (1 - τ) := fun τ => by
    rw [fpr, accept, measureReal_def, cond_apply hRm.compl]
    change ((_ : ENNReal)⁻¹ * (μ.prod (ν1.prod ν0)) (R'ᶜ ∩ s ⁻¹' (Ici τ))).toReal = _
    rw [hR2, hμRc, ENNReal.inv_mul_cancel_left hRc0 (measure_ne_top _ _)]
    exact sw.accept_score τ
  refine ⟨ν1.prod ν0, s, inferInstance, hsm, fun p => ?_, ?_, fun F hF => ?_⟩
  · change (if _ then _ else _) ∈ _
    split_ifs <;> exact Spread.score_mem _
  · refine Measure.AbsolutelyContinuous.mk fun A hA hA0 => ?_
    rw [Measure.map_apply hsm hA]
    refine measure_mono_null (fun p hp => ?_)
      (measure_union_null ((hR1 A).trans (by rw [sr.score_null hA0, mul_zero]))
        ((hR2 A).trans (by rw [sw.score_null hA0, mul_zero])))
    by_cases h : p ∈ R'
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, hp⟩
  · have hv2 : F + T F ≤ 2 := by linarith [hF.2, hT.le_one hF]
    refine le_antisymm (Real.sSup_le ?_ (hT.nonneg hF)) ?_
    · rintro _ ⟨τ, hτ, rfl⟩
      rw [mem_ofPred_eq, hfpr] at hτ
      rw [htpr]
      change dbl (1 - τ) - inv T (dbl (1 - τ)) ≤ T F
      have hle := (inv_le_iff hT hr (dbl_le _) hF).1 hτ
      linarith [inv_lip hT hr hv2 hle, inv_self hT hr hF]
    · have hd : dbl ((F + T F) / 2) = F + T F := by
        rw [dbl, mul_div_cancel₀ _ two_ne_zero, min_eq_right hv2,
          max_eq_right (add_nonneg hF.1 (hT.nonneg hF))]
      have h := tpr_le_roc (μ := μ.prod (ν1.prod ν0)) (R := R') (s := s)
        (τ := 1 - (F + T F) / 2) (F := F) (by
          rw [hfpr, sub_sub_cancel]
          change inv T (dbl _) ≤ F
          rw [hd, inv_self hT hr hF])
      refine le_trans (le_of_eq ?_) h
      rw [htpr, sub_sub_cancel]
      change _ = dbl _ - inv T (dbl _)
      rw [hd, inv_self hT hr hF, add_sub_cancel_left]

/-- A score with a density has no atoms among the wrong answers. -/
public theorem no_atom_of_ac {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : α → ℝ}
    (hs : Measurable s) (h : μ.map s ≪ volume) (R : Set α) (c : ℝ) : μ (Rᶜ ∩ s ⁻¹' {c}) = 0 := by
  have := h (measure_singleton (μ := volume) c)
  rw [Measure.map_apply hs (measurableSet_singleton c)] at this
  exact measure_mono_null inter_subset_right this


/-- Best-of-`N` accuracy depends only on the curve over `[0, 1]`. -/
public theorem bonAcc_congr {T' : ℝ → ℝ} (h : EqOn T T' (Icc 0 1)) (π : ℝ) (N : ℕ) :
    bonAcc π T N = bonAcc π T' N := by
  have : ∫ F in (0 : ℝ)..1, reject π T F ^ (N - 1) = ∫ F in (0 : ℝ)..1, reject π T' F ^ (N - 1) :=
    intervalIntegral.integral_congr fun F hF => by
      rw [uIcc_of_le zero_le_one] at hF
      simp only [reject, h hF]
  rw [bonAcc, bonAcc, this]

/-- **A claim about curves is a claim about verifiers.** For every generator and
every curve there is a verifier under which best of `N` is right with probability
`bonAcc π T N`, for all `N` at once. -/
public theorem exists_verifier_bonAcc {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {R : Set α} (hR : MeasurableSet R) (hR0 : μ R ≠ 0) (hRc : μ Rᶜ ≠ 0)
    (hT : IsRocCurve T) (hr : RightCont T) :
    ∃ (ν : Measure (ℝ × ℝ)) (s : α × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧ Measurable s ∧
      (∀ p, s p ∈ Icc (0 : ℝ) 1) ∧ (μ.prod ν).map s ≪ volume ∧
      EqOn (roc (μ.prod ν) (R ×ˢ univ) s) T (Icc 0 1) ∧
      ∀ N : ℕ, 1 ≤ N → ∀ sel : (Fin N → α × (ℝ × ℝ)) → Fin N, KeepsBest s sel →
        (draws (μ.prod ν) N).real {v | v (sel v) ∈ R ×ˢ univ} = bonAcc (μ.real R) T N := by
  obtain ⟨ν, s, hν, hs, h01, hac, hroc⟩ := exists_verifier μ hR hR0 hRc hT hr
  have hc : (R ×ˢ (univ : Set (ℝ × ℝ)))ᶜ = Rᶜ ×ˢ univ := by ext ⟨x, y⟩; simp
  have e : (μ.prod ν).real (R ×ˢ univ) = μ.real R := by
    rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, measureReal_def]
  refine ⟨ν, s, hν, hs, h01, hac, hroc, fun N hN sel hsel => ?_⟩
  rw [bestOfN_eq_bonAcc (hR.prod .univ) hs (by rwa [Measure.prod_prod, measure_univ, mul_one])
    (by rwa [hc, Measure.prod_prod, measure_univ, mul_one]) (no_atom_of_ac hs hac _) hN hsel, e, bonAcc_congr hroc]

section Genuine

universe u

variable {α : Type u} [MeasurableSpace α] {μ : Measure α} {R : Set α} {s : α → ℝ}

private theorem tendsto_accept_left (ν : Measure α) [IsProbabilityMeasure ν] (hs : Measurable s)
    (τ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ τ' < τ, accept ν s τ' < accept ν s τ + ε := by
  have hlim := tendsto_measure_iInter_atTop (μ := ν)
    (s := fun n : ℕ => {x | τ - 1 / ((n : ℝ) + 1) ≤ s x})
    (fun n => (measurableSet_le measurable_const hs).nullMeasurableSet)
    (fun m n hmn x (hx : τ - 1 / ((n : ℝ) + 1) ≤ s x) => by
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := Nat.one_div_le_one_div hmn
      change τ - 1 / ((m : ℝ) + 1) ≤ s x
      linarith) ⟨0, measure_ne_top _ _⟩
  have hset : ⋂ n : ℕ, {x | τ - 1 / ((n : ℝ) + 1) ≤ s x} = {x | τ ≤ s x} := by
    ext x
    simp only [mem_iInter]
    refine ⟨fun h => ?_, fun h n => ?_⟩
    · change τ ≤ s x
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      have : τ - 1 / ((n : ℝ) + 1) ≤ s x := h n
      linarith
    · have h' : τ ≤ s x := h
      have : 0 < 1 / ((n : ℝ) + 1) := Nat.one_div_pos_of_nat
      change τ - 1 / ((n : ℝ) + 1) ≤ s x
      linarith
  rw [hset] at hlim
  have hreal := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp hlim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 hreal).2 (accept ν s τ + ε)
    (by change accept ν s τ < _; linarith)).exists
  exact ⟨τ - 1 / ((n : ℝ) + 1), by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)], hn⟩

private theorem tendsto_accept_atTop (ν : Measure α) [IsProbabilityMeasure ν] (hs : Measurable s) :
    Tendsto (accept ν s) atTop (𝓝 0) := by
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (s := fun τ : ℝ => {x | τ ≤ s x})
    (fun τ => (measurableSet_le measurable_const hs).nullMeasurableSet)
    (fun a b hab x (hx : b ≤ s x) => hab.trans hx) ⟨0, measure_ne_top _ _⟩
  have hset : ⋂ τ : ℝ, {x | τ ≤ s x} = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro h
    have h' : s x + 1 ≤ s x := h (s x + 1)
    linarith
  rw [hset, measure_empty] at hlim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- **The curve of a score is continuous from the right**, whatever ties the score has. -/
public theorem rightCont_roc [IsProbabilityMeasure μ] (hs : Measurable s) (hR : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) : RightCont (roc μ R s) := by
  have := cond_isProbabilityMeasure hR
  have := cond_isProbabilityMeasure hRc
  have hmono := (isRocCurve_roc hs hR hRc).mono
  intro F hF
  have hF1 : F ∈ Icc (0 : ℝ) 1 := ⟨hF.1, hF.2.le⟩
  -- a rate `H > F` below which the curve stays within `ε`
  have key : ∀ ε > 0, ∃ H, F < H ∧ ∀ G < H, roc μ R s G < roc μ R s F + ε := by
    intro ε hε
    have viaτ : ∀ τ, F < fpr μ R s τ → tpr μ R s τ < roc μ R s F + ε →
        ∃ H, F < H ∧ ∀ G < H, roc μ R s G < roc μ R s F + ε := fun τ h1 h2 => by
      refine ⟨_, h1, fun G hG => (Real.sSup_le ?_ (accept_nonneg _ _ _)).trans_lt h2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      refine accept_antitone _ s (le_of_not_gt fun hlt => ?_)
      exact (hG.trans_le (accept_antitone (μ[|Rᶜ]) s hlt.le)).not_ge hτ'
    by_cases hne : {τ | fpr μ R s τ ≤ F}.Nonempty
    · obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_accept_atBot (μ[|Rᶜ]) hs)).1 F hF.2).exists_forall_of_atBot
      have hb : BddBelow {τ | fpr μ R s τ ≤ F} := ⟨a, fun τ hτ => by
        by_contra! h
        exact (ha τ h.le).not_ge hτ⟩
      set τ₀ := sInf {τ | fpr μ R s τ ≤ F}
      rcases le_or_gt (fpr μ R s τ₀) F with hc | hc
      · obtain ⟨τ', h1, h2⟩ := tendsto_accept_left (μ[|R]) hs τ₀ hε
        refine viaτ τ' ?_ (h2.trans_le (by gcongr; exact tpr_le_roc hc))
        by_contra! h
        exact (notMem_of_lt_csInf h1 hb) h
      · refine ⟨_, hc, fun G hG => ?_⟩
        refine lt_of_le_of_lt (Real.sSup_le ?_ (roc_nonneg F)) (lt_add_of_pos_right _ hε)
        rintro _ ⟨τ', hτ', rfl⟩
        refine tpr_le_roc ?_
        have h1 : τ₀ < τ' := lt_of_not_ge fun h =>
          (hG.trans_le (accept_antitone (μ[|Rᶜ]) s h)).not_ge hτ'
        obtain ⟨τ, hτ, hlt⟩ := exists_lt_of_csInf_lt hne h1
        exact (accept_antitone (μ[|Rᶜ]) s hlt.le).trans hτ
    · obtain ⟨τ, hτ⟩ := ((tendsto_order.1 (tendsto_accept_atTop (μ[|R]) hs)).2 ε hε).exists
      refine viaτ τ ?_ (hτ.trans_le (by linarith [roc_nonneg (μ := μ) (R := R) (s := s) F]))
      by_contra! h
      exact hne ⟨τ, h⟩
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro c hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hF.2)] with G hG hG1
    exact hc.trans_le (hmono hF1 ⟨hF.1.trans hG, hG1.le⟩ hG)
  · intro c hc
    obtain ⟨H, h1, h2⟩ := key (c - roc μ R s F) (sub_pos.2 hc)
    rw [add_sub_cancel] at h2
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h1)] with G hG using h2 G hG

/-- **Every false positive rate strictly between `0` and `1` is reached by a
threshold on the curve**, so rejection sampling at that rate exists. -/
public theorem exists_threshold [IsProbabilityMeasure μ] (hs : Measurable s) (hR : μ R ≠ 0)
    (hRc : μ Rᶜ ≠ 0) (hna : ∀ c, μ[|Rᶜ] (s ⁻¹' {c}) = 0) {F : ℝ} (hF : F ∈ Ioo (0 : ℝ) 1) :
    ∃ τ, fpr μ R s τ = F ∧ tpr μ R s τ = roc μ R s F := by
  have := cond_isProbabilityMeasure hR
  have := cond_isProbabilityMeasure hRc
  have hcont : Continuous (fpr μ R s) := accept_continuous hs hna
  obtain ⟨τ₁, h1⟩ := exists_accept_eq (ν := μ[|Rᶜ]) hs hna hF
  obtain ⟨a, ha⟩ := ((tendsto_order.1 (tendsto_accept_atBot (μ[|Rᶜ]) hs)).1 F hF.2).exists_forall_of_atBot
  have hb : BddBelow {τ | fpr μ R s τ ≤ F} := ⟨a, fun τ hτ => by
    by_contra! h
    exact (ha τ h.le).not_ge hτ⟩
  have h1' : τ₁ ∈ {τ | fpr μ R s τ ≤ F} := le_of_eq h1
  have hmem := (isClosed_le hcont continuous_const).csInf_mem ⟨τ₁, h1'⟩ hb
  refine ⟨_, le_antisymm hmem ?_, le_antisymm (tpr_le_roc hmem) ?_⟩
  · exact h1.symm.trans_le (accept_antitone _ s (csInf_le hb h1'))
  · refine Real.sSup_le ?_ (accept_nonneg _ _ _)
    rintro _ ⟨τ, hτ, rfl⟩
    exact accept_antitone _ s (csInf_le hb hτ)

end Genuine

end AISafetyAtlas.Goodhart.TestTimeScaling
