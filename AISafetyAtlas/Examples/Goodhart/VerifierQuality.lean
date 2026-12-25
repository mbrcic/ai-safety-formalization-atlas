module

public import AISafetyAtlas.Examples.Goodhart.TestTimeScaling
public import AISafetyAtlas.Goodhart.TestTimeScaling.AucPopulation
public import AISafetyAtlas.Goodhart.TestTimeScaling.FiniteLevels
public import AISafetyAtlas.Goodhart.TestTimeScaling.SignChanges

/-!
# A 99% verifier, and a verifier with three levels

* `auc_99_fails` -- a model is right half the time and its verifier has AUC `0.99`. Best of a
  thousand can still be right less than seven times in a thousand. The numbers are Example 3.6 of
  Li's preprint.
* `three_levels` -- four equally likely answers, three score levels, reliabilities `0`, `1`, `1/2`.
  Accuracy strictly rises to one peak and then strictly falls to `1/2`.
* `tied_peak` -- the exception in the peak theorem occurs: two and three draws are equally good.
* `turns_attained` -- the bound on the number of turns is attained: both counts are `1`.
* `no_single_peak` -- four levels with reliabilities `1`, `0`, `1`, `0`. The top level is less reliable
  than two lower ones, and still accuracy falls, rises and falls again. Both counts are `2`.
-/

namespace AISafetyAtlas.Examples.Goodhart.VerifierQuality

open Filter MeasureTheory ProbabilityTheory Set
open AISafetyAtlas.Goodhart.TestTimeScaling AISafetyAtlas.Goodhart.BestOfN
open AISafetyAtlas.Examples.Goodhart.TestTimeScaling
open scoped ENNReal Topology

/-! ## What an AUC of `0.99` allows -/

theorem worst_at_thousand :
    success (1 / 2) ((1 - 1 / 2) * (1 - 99 / 100)) 1000 < 7 / 1000 := by
  have h1 : (199 / 200 : ℝ) ^ 10 ≤ 952 / 1000 := by norm_num
  have h2 : (952 / 1000 : ℝ) ^ 10 ≤ 612 / 1000 := by norm_num
  have h3 : (199 / 200 : ℝ) ^ 100 ≤ 607 / 1000 := by norm_num
  have h4 : (607 / 1000 : ℝ) ^ 10 < 7 / 1000 := by norm_num
  have h5 : (199 / 200 : ℝ) ^ 1000 ≤ (607 / 1000) ^ 10 := by
    rw [show (1000 : ℕ) = 100 * 10 by norm_num, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h3 10
  have h6 : (0 : ℝ) ≤ (99 / 200) ^ 1000 := by positivity
  have e : success (1 / 2) ((1 - 1 / 2) * (1 - 99 / 100)) 1000 =
      (199 / 200 : ℝ) ^ 1000 - (99 / 200) ^ 1000 := by
    unfold success; congr 2 <;> norm_num
  rw [e]
  exact (sub_le_self _ h6).trans_lt (h5.trans_lt h4)

/-- The worst case at a given AUC is attained. -/
theorem worst_attained {p a : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) {N : ℕ}
    (hN : 1 ≤ N) (h : success p ((1 - p) * (1 - a)) N ≤ bestCase p a N) :
    ∃ P, IsPopulation P ∧ P.real {z | 0 < z.2} = p ∧ pairAuc P 0 = a ∧
      ∀ sel : (Fin N → ℝ × ℝ) → Fin N, KeepsBest Prod.fst sel →
        (draws P N).real {v | 0 < (v (sel v)).2} = success p ((1 - p) * (1 - a)) N := by
  have h' := left_mem_Icc.2 h
  rw [← range_binary_population_eq hp ha hN] at h'
  obtain ⟨P, hP, -, h1, h2, h3⟩ := h'
  exact ⟨P, hP, h1, h2, h3⟩

theorem half_le_bestCase {N : ℕ} (hN : N ≠ 0) :
    1 / 2 - 1 / 200 ≤ bestCase (1 / 2) (99 / 100) N := by
  have h1 : (1 / 2 * (1 - 99 / 100) + 1 - 1 / 2 : ℝ) ^ N ≤ 1 / 2 * (1 - 99 / 100) + 1 - 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) hN
  have h2 : (0 : ℝ) ≤ (1 / 2 * (1 - 99 / 100)) ^ N := by positivity
  unfold bestCase
  linarith

/-- **An AUC of `0.99` does not protect best of a thousand.** -/
public theorem auc_99_fails : ∃ P, IsPopulation P ∧ P.real {z | 0 < z.2} = 1 / 2 ∧
    pairAuc P 0 = 99 / 100 ∧ ∀ sel : (Fin 1000 → ℝ × ℝ) → Fin 1000, KeepsBest Prod.fst sel →
      (draws P 1000).real {v | 0 < (v (sel v)).2} < 7 / 1000 := by
  obtain ⟨P, hP, h1, h2, h3⟩ := worst_attained (p := 1 / 2) (a := 99 / 100) (N := 1000)
    (by norm_num) (by norm_num) (by omega)
    (worst_at_thousand.le.trans (le_trans (by norm_num) (half_le_bestCase (by omega))))
  exact ⟨P, hP, h1, h2, fun sel hsel => (h3 sel hsel).trans_lt worst_at_thousand⟩

/-- The same range at any threshold, for gold scores between `0` and `1`. The value `2/3` lies
strictly inside. -/
example : ∃ P, IsPopulation P ∧ P.real {z | 1 / 3 < z.2} = 1 / 2 ∧ pairAuc P (1 / 3) = 3 / 4 ∧
    ∀ sel : (Fin 3 → ℝ × ℝ) → Fin 3, KeepsBest Prod.fst sel →
      (draws P 3).real {v | 1 / 3 < (v (sel v)).2} = 2 / 3 := by
  have h : (2 / 3 : ℝ) ∈ Icc (success (1 / 2) ((1 - 1 / 2) * (1 - 3 / 4)) 3)
      (bestCase (1 / 2) (3 / 4) 3) := by norm_num [success, bestCase]
  rwa [← range_population_eq (t := 1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    at h

/-- In the worst population of AUC `3/4`, the percentiles of the passing answers have first moment
`5/16`, and three draws read off the second moment. -/
example : ∃ P, IsPopulation P ∧ IsProbabilityMeasure P ∧ ∫ z in {z | 0 < z.2}, z.1 ∂P = 5 / 16 ∧
    ∀ sel : (Fin 3 → ℝ × ℝ) → Fin 3, KeepsBest Prod.fst sel →
      (draws P 3).real {v | 0 < (v (sel v)).2} = 3 * ∫ z in {z | 0 < z.2}, z.1 ^ 2 ∂P := by
  obtain ⟨P, hP, h1, h2, -⟩ := worst_attained (p := 1 / 2) (a := 3 / 4) (N := 3) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [success, bestCase])
  have hp := IsPopulation.isProbabilityMeasure hP
  have h0 : P {z | 0 < z.2} ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at h1; norm_num at h1
  have hc : P {z | 0 < z.2}ᶜ ≠ 0 := fun h => by
    have h' := probReal_compl_eq_one_sub (μ := P)
      (measurableSet_lt measurable_const measurable_snd : MeasurableSet {z : ℝ × ℝ | 0 < z.2})
    rw [measureReal_def, h, ENNReal.toReal_zero, h1] at h'; norm_num at h'
  have h := IsPopulation.two_mul_moment hP h0 hc
  rw [h1, h2] at h
  refine ⟨P, hP, hp, by linarith, fun sel hsel => ?_⟩
  have h3 := IsPopulation.bestOfN_eq hP 0 2 hsel
  norm_num at h3 ⊢
  exact h3

/-- For the coin, some verifier of AUC `3/4` makes best of three right with probability `2/3`. -/
example : ∃ (ν : Measure (ℝ × ℝ)) (s : Bool × (ℝ × ℝ) → ℝ), IsProbabilityMeasure ν ∧
    Measurable s ∧ (coin.prod ν).map s ≪ volume ∧ auc (coin.prod ν) ({true} ×ˢ univ) s = 3 / 4 ∧
    ∀ sel : (Fin 3 → Bool × (ℝ × ℝ)) → Fin 3, KeepsBest s sel →
      (draws (coin.prod ν) 3).real {v | v (sel v) ∈ ({true} : Set Bool) ×ˢ univ} = 2 / 3 := by
  have h : (2 / 3 : ℝ) ∈ Icc (success (coin.real {true}) ((1 - coin.real {true}) * (1 - 3 / 4)) 3)
      (bestCase (coin.real {true}) (3 / 4) 3) := by
    rw [coin_true_real]; norm_num [success, bestCase]
  rwa [← range_bestOfN_eq coin (measurableSet_singleton _) coin_true_ne coin_compl_ne
    (by norm_num) (by norm_num)] at h

/-- At AUC `3/4` two draws are right with probability `5/8` whatever the verifier, and the range for
three draws has width `9/64`. -/
example : success (1 / 2) ((1 - 1 / 2) * (1 - 3 / 4)) 2 = 5 / 8 ∧ bestCase (1 / 2) (3 / 4) 2 = 5 / 8 ∧
    bestCase (1 / 2) (3 / 4) 3 - success (1 / 2) ((1 - 1 / 2) * (1 - 3 / 4)) 3 = 9 / 64 := by
  rw [(success_eq_bestCase_two _ _).1, (success_eq_bestCase_two _ _).2, bestCase_sub_success_three]
  norm_num

/-- The best case at AUC `3/4` tends to `1`. -/
example : Tendsto (bestCase (1 / 2) (3 / 4)) atTop (𝓝 1) :=
  bestCase_tendsto_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- A score that never varies is worth nothing: best of two is right half the time. -/
example : bonShare coin {true} (fun _ => 0) 2 = 1 / 2 := by
  rw [bonShare_const_two coin (measurableSet_singleton _) coin_true_ne coin_compl_ne, coin_true_real]

/-- The smoothed score has a density. -/
example : (coin.prod noise).map (smooth face 1) ≪ volume :=
  smooth_absolutelyContinuous coin (measurable_of_finite _) one_pos

/-! ## Three levels -/

/-- Four equally likely answers. -/
@[expose] public noncomputable def four : Measure (Fin 4) := uniformOn univ

public instance : IsProbabilityMeasure four := isProbabilityMeasure_uniformOn finite_univ univ_nonempty

theorem four_real (s : Finset (Fin 4)) : four.real s = s.card / 4 := by
  rw [measureReal_def, four, uniformOn_univ, Measure.count_apply_finset]
  simp

/-- The levels of the four answers. -/
@[expose] public def level : Fin 4 → ℕ := ![0, 1, 2, 2]

/-- The right answers: the one in the middle, and one of the two on top. -/
@[expose] public def right : Set (Fin 4) := {1, 2}

theorem level_le (x : Fin 4) : level x ≤ 2 := by fin_cases x <;> simp [level]

theorem level_real (j : ℕ) (s : Finset (Fin 4)) (h : ∀ x, x ∈ s ↔ level x = j) :
    four.real {x | level x = j} = s.card / 4 := by
  rw [← four_real]; congr 1; ext x; simp [h]

theorem level_right (j : ℕ) (s : Finset (Fin 4)) (h : ∀ x, x ∈ s ↔ level x = j ∧ x ∈ right) :
    four.real ({x | level x = j} ∩ right) = s.card / 4 := by
  rw [← four_real]; congr 1; ext x; simp [h]

theorem reliability_eq (j : ℕ) : reliability four right level j =
    four.real ({x | level x = j} ∩ right) / four.real {x | level x = j} := by
  rw [reliability, measureReal_def, cond_apply (Set.toFinite _ |>.measurableSet), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_inv_mul]

theorem reliability_values : reliability four right level 0 = 0 ∧
    reliability four right level 1 = 1 ∧ reliability four right level 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reliability_eq, level_right 0 ∅ (by intro x; fin_cases x <;> simp [level, right])]; simp
  · rw [reliability_eq, level_right 1 {1} (by intro x; fin_cases x <;> simp [level, right]), level_real 1 {1} (by intro x; fin_cases x <;> simp [level])]
    norm_num
  · rw [reliability_eq, level_right 2 {2} (by intro x; fin_cases x <;> simp [level, right]),
      level_real 2 {2, 3} (by intro x; fin_cases x <;> simp [level]),
      Finset.card_pair (by decide)]
    norm_num

theorem rises_then_falls : RisesThenFalls 2 1 (reliability four right level) := by
  obtain ⟨h0, h1, h2⟩ := reliability_values
  refine ⟨by norm_num, fun j hj => ?_, fun j h1' h2' => ?_, by rw [h1, h2]; norm_num⟩
  · obtain rfl : j = 0 := by omega
    rw [h0, h1]; norm_num
  · obtain rfl : j = 1 := by omega
    rw [h1, h2]; norm_num

theorem level_ne (j : ℕ) (hj : j ≤ 2) : four {x | level x = j} ≠ 0 := by
  have h : ∃ x, level x = j := by
    interval_cases j
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  obtain ⟨x, hx⟩ := h
  intro h0
  have := four_real {x}
  rw [measureReal_def, measure_mono_null (by simpa using hx) h0] at this
  norm_num at this

/-- **One peak, then a fall to `1/2`**, for the score that shows the level. -/
public theorem three_levels : ∃ n, 1 ≤ n ∧
    (∀ N, 1 ≤ N → N < n → bonShare four right (Nat.cast ∘ level) N <
      bonShare four right (Nat.cast ∘ level) (N + 1)) ∧
    (∀ N, n < N → bonShare four right (Nat.cast ∘ level) (N + 1) <
      bonShare four right (Nat.cast ∘ level) N) ∧
    Tendsto (bonShare four right (Nat.cast ∘ level)) atTop (𝓝 (1 / 2)) ∧
    1 / 2 < bonShare four right (Nat.cast ∘ level) n := by
  obtain ⟨n, h1, h0, -, h2, h3, h4, -⟩ := bonShare_exists_peak four (Set.toFinite _ |>.measurableSet)
    (measurable_of_finite level) level_le level_ne (c := Nat.cast)
    (fun _ _ _ _ h => Nat.cast_lt.2 h) rises_then_falls
  rw [reliability_values.2.2] at h3 h4
  exact ⟨n, h1, h0, h2, h3, h4⟩

/-- If everything above the bottom level is right, more samples never hurt. -/
example {N : ℕ} (hN : 1 ≤ N) :
    bonShare four {x | 1 ≤ level x} (Nat.cast ∘ level) N ≤
      bonShare four {x | 1 ≤ level x} (Nat.cast ∘ level) (N + 1) := by
  refine bonShare_le_succ four (Set.toFinite _ |>.measurableSet) (measurable_of_finite level) level_le
    level_ne (fun _ _ _ _ h => Nat.cast_lt.2 h) (fun j hj => ?_) hN
  have h1 : reliability four {x | 1 ≤ level x} level (j + 1) = 1 := by
    have := cond_isProbabilityMeasure (level_ne (j + 1) hj)
    rw [reliability, measureReal_def, (prob_compl_eq_zero_iff (Set.toFinite _ |>.measurableSet)).1,
      ENNReal.toReal_one]
    refine measure_mono_null (t := {x | level x = j + 1}ᶜ) (fun x hx h => hx ?_) ?_
    · change level x = j + 1 at h
      change 1 ≤ level x
      omega
    · rw [cond_apply (Set.toFinite _ |>.measurableSet), inter_compl_self, measure_empty, mul_zero]
  rw [h1]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one]
    have := cond_isProbabilityMeasure (level_ne j hj.le)
    exact prob_le_one)

/-! ## Ties between right and wrong answers -/

/-- The score of the four answers as a real number. The two on top tie, and one of them is wrong. -/
@[expose] public noncomputable def grade (x : Fin 4) : ℝ := level x

theorem four_ne {A : Finset (Fin 4)} (hA : A.card = 2) : four (A : Set (Fin 4)) ≠ 0 := fun h => by
  have := four_real A
  rw [measureReal_def, h, hA] at this; norm_num at this

theorem four_cond {A : Finset (Fin 4)} (hA : A.card = 2) (B : Finset (Fin 4)) :
    (four[|(A : Set (Fin 4))]).real B = ((A ∩ B).card : ℝ) / 2 := by
  rw [measureReal_def, cond_apply A.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← measureReal_def, ← Finset.coe_inter, four_real, four_real, hA]
  push_cast; ring

theorem right_eq : right = (({1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp [right]

theorem right_compl : rightᶜ = (({0, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  ext x; fin_cases x <;> simp [right]

/-- With half credit for the tie the AUC is `5/8`. -/
theorem auc_four : auc four right grade = 5 / 8 := by
  have := cond_isProbabilityMeasure (four_ne (A := {1, 2}) (by decide))
  have := cond_isProbabilityMeasure (four_ne (A := {0, 3}) (by decide))
  have e1 : {p : Fin 4 × Fin 4 | grade p.1 < grade p.2} =
      (({0} : Finset (Fin 4)) : Set (Fin 4)) ×ˢ (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ∪
      (({1} : Finset (Fin 4)) : Set (Fin 4)) ×ˢ (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [grade, level, Fin.ext_iff]
  have e2 : {p : Fin 4 × Fin 4 | grade p.1 = grade p.2} =
      ((({0} : Finset (Fin 4)) : Set (Fin 4)) ×ˢ (({0} : Finset (Fin 4)) : Set (Fin 4)) ∪
      (({1} : Finset (Fin 4)) : Set (Fin 4)) ×ˢ (({1} : Finset (Fin 4)) : Set (Fin 4))) ∪
      (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) ×ˢ (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    ext ⟨x, y⟩; fin_cases x <;> fin_cases y <;> norm_num [grade, level, Fin.ext_iff]
  rw [auc, right_compl, right_eq, e1, e2, measureReal_union ?_ (Set.toFinite _).measurableSet,
    measureReal_union ?_ (Set.toFinite _).measurableSet,
    measureReal_union ?_ (Set.toFinite _).measurableSet]
  · simp only [measureReal_prod_prod, four_cond (A := {0, 3}) (by decide),
      four_cond (A := {1, 2}) (by decide)]
    simp only [show (({0, 3} : Finset (Fin 4)) ∩ {0}).card = 1 by decide,
      show (({1, 2} : Finset (Fin 4)) ∩ {1, 2, 3}).card = 2 by decide,
      show (({0, 3} : Finset (Fin 4)) ∩ {1}).card = 0 by decide,
      show (({1, 2} : Finset (Fin 4)) ∩ {0}).card = 0 by decide,
      show (({1, 2} : Finset (Fin 4)) ∩ {1}).card = 1 by decide,
      show (({0, 3} : Finset (Fin 4)) ∩ {2, 3}).card = 1 by decide,
      show (({1, 2} : Finset (Fin 4)) ∩ {2, 3}).card = 1 by decide]
    norm_num
  all_goals
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_union, mem_prod, mem_insert_iff,
      mem_singleton_iff] at h1 h2
    omega

/-- An AUC always lies between `0` and `1`. Shown upside down, this score has one too. -/
example : auc four right (fun x => -grade x) ∈ Icc (0 : ℝ) 1 :=
  auc_mem_Icc (measurable_of_finite _)
    (by rw [right_eq]; exact four_ne (by decide)) (by rw [right_compl]; exact four_ne (by decide))

/-- **The bounds for a score with ties**, at three draws. The two bounds differ. -/
public theorem tied_bounds : auc four right grade = 5 / 8 ∧
    bonShare four right grade 3 ∈ Icc (success (1 / 2) ((1 - 1 / 2) * (1 - 5 / 8)) 3)
      (bestCase (1 / 2) (5 / 8) 3) ∧
    success (1 / 2) ((1 - 1 / 2) * (1 - 5 / 8)) 3 < bestCase (1 / 2) (5 / 8) 3 := by
  have h0 : four right ≠ 0 := by rw [right_eq]; exact four_ne (by decide)
  have h1 : four rightᶜ ≠ 0 := by rw [right_compl]; exact four_ne (by decide)
  have h2 : four.real right = 1 / 2 := by
    rw [right_eq, four_real, show ({1, 2} : Finset (Fin 4)).card = 2 by decide]; norm_num
  have h := bonShare_mem_Icc four (Set.toFinite _).measurableSet h0 h1 (s := grade)
    (measurable_of_finite _) one_pos
    (fun x y h => by
      unfold grade at h ⊢
      exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.1 h)) (N := 3) (by norm_num)
  rw [auc_four, h2] at h
  exact ⟨auc_four, h, by norm_num [success, bestCase]⟩

/-! ## A tied peak -/

/-- Three equally likely levels. -/
@[expose] public noncomputable def thirds (j : ℕ) : ℝ := j / 3

/-- Reliabilities `0`, `1`, `1/2`. -/
@[expose] public noncomputable def humped (j : ℕ) : ℝ := if j = 0 then 0 else if j = 1 then 1 else 1 / 2

theorem thirds_cdf : IsLevelCDF 2 thirds :=
  ⟨by simp [thirds], by norm_num [thirds], fun j _ => by unfold thirds; push_cast; linarith⟩

example : 0 < thirds 1 ∧ thirds 2 < 1 :=
  ⟨IsLevelCDF.pos thirds_cdf (by norm_num : 0 ≤ 2), IsLevelCDF.lt_one thirds_cdf one_lt_two⟩

/-- **Two and three draws are equally good, and both beat one and four.** -/
public theorem tied_peak : levelAcc 2 humped thirds 1 = 1 / 2 ∧
    levelAcc 2 humped thirds 2 = 11 / 18 ∧ levelAcc 2 humped thirds 3 = 11 / 18 ∧
    levelAcc 2 humped thirds 4 = 95 / 162 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [levelAcc, humped, thirds, Finset.sum_range_succ]

/-- The formula places the peak at the first of the two. -/
example : (∀ N, 1 ≤ N → N < 2 → levelAcc 2 humped thirds N < levelAcc 2 humped thirds (N + 1)) ∧
    ∀ N, 2 ≤ N → levelAcc 2 humped thirds (N + 1) ≤ levelAcc 2 humped thirds N := by
  have h0 : humped 0 = 0 := by simp [humped]
  have h1 : humped 1 = 1 := by simp [humped]
  have h2 : humped 2 = 1 / 2 := by simp [humped]
  have ht : (2 : ℝ) = Real.log ((humped 1 - humped 0) * (1 - thirds 1) /
      ((humped 1 - humped 2) * (1 - thirds 2))) / Real.log (thirds 2 / thirds 1) := by
    have e1 : (humped 1 - humped 0) * (1 - thirds 1) /
        ((humped 1 - humped 2) * (1 - thirds 2)) = 2 ^ 2 := by
      rw [h0, h1, h2]; norm_num [thirds]
    have e2 : thirds 2 / thirds 1 = 2 := by norm_num [thirds]
    rw [e1, e2, Real.log_pow, mul_div_assoc, div_self (Real.log_pos one_lt_two).ne']
    norm_num
  have h := levelAcc_three thirds_cdf (by rw [h0, h1]; norm_num) (by rw [h1, h2]; norm_num) ht
  simpa using h

/-- The mean reliability is the accuracy of one draw. -/
example : ∑ j ∈ Finset.range 3, humped j * (thirds (j + 1) - thirds j) = 1 / 2 := by
  rw [← tied_peak.1, levelAcc_one]

/-! ## The bound on the number of turns -/

/-- Accuracy rises from one draw to two and falls from three to four. -/
theorem humped_turns :
    SignAlternation (fun N => levelAcc 2 humped thirds (N + 1) - levelAcc 2 humped thirds N)
      [1, 3] := by
  obtain ⟨h1, h2, h3, h4⟩ := tied_peak
  refine List.isChain_pair.2 ⟨by norm_num, ?_⟩
  norm_num [h1, h2, h3, h4]

/-- **The bound is attained.** Reliability turns once, and so does accuracy. -/
public theorem turns_attained :
    signChanges 2 (fun j => humped (j + 1) - humped j) = 1 ∧
      SignAlternation (fun N => levelAcc 2 humped thirds (N + 1) - levelAcc 2 humped thirds N)
        [1, 3] := by
  refine ⟨le_antisymm ?_ ?_, humped_turns⟩
  · obtain ⟨l, h, hl, hn⟩ := exists_signAlternation two_pos fun j => humped (j + 1) - humped j
    have h1 : l.Nodup :=
      ((List.IsChain.imp (fun _ _ h => h.1) h : l.IsChain (· < ·)).pairwise).imp fun h => h.ne
    have h2 : l.length ≤ (Finset.range 2).card := by
      rw [← List.toFinset_card_of_nodup h1]
      exact Finset.card_le_card fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi))
    rw [Finset.card_range] at h2
    omega
  · have h := levelAcc_turns_le thirds_cdf (by simp) humped_turns
    simpa using h

/-! ### Two turns -/

/-- Reliabilities `1`, `0`, `1`, `0` from the bottom level to the top. -/
@[expose] public noncomputable def zigzag : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | _ => 0

/-- Half of the answers are at the bottom level and one in a hundred is at the top. -/
@[expose] public noncomputable def shares : ℕ → ℝ
  | 0 => 0
  | 1 => 1 / 2
  | 2 => 9 / 10
  | 3 => 99 / 100
  | _ => 1

theorem shares_cdf : IsLevelCDF 3 shares :=
  ⟨rfl, rfl, fun j hj => by interval_cases j <;> norm_num [shares]⟩

/-- Accuracy falls after one draw, rises after ten and falls after a hundred. -/
theorem zigzag_turns :
    SignAlternation (fun N => levelAcc 3 zigzag shares (N + 1) - levelAcc 3 zigzag shares N)
      [1, 10, 100] := by
  refine List.isChain_cons_cons.2 ⟨⟨by norm_num, ?_⟩, List.isChain_pair.2 ⟨by norm_num, ?_⟩⟩
  · refine mul_neg_of_neg_of_pos ?_ ?_ <;>
      norm_num [levelAcc, Finset.sum_range_succ, zigzag, shares]
  · refine mul_neg_of_pos_of_neg ?_ ?_ <;>
      norm_num [levelAcc, Finset.sum_range_succ, zigzag, shares]

/-- **A top level that is less reliable than a lower one does not give one peak.** Reliability has to
rise to some level and fall from there on. Here it turns twice, and so does accuracy. -/
public theorem no_single_peak : zigzag 3 < zigzag 0 ∧ zigzag 3 < zigzag 2 ∧
    signChanges 3 (fun j => zigzag (j + 1) - zigzag j) = 2 ∧
    ¬ ∃ n, (∀ N, 1 ≤ N → N < n → levelAcc 3 zigzag shares N ≤ levelAcc 3 zigzag shares (N + 1)) ∧
      ∀ N, n ≤ N → levelAcc 3 zigzag shares (N + 1) ≤ levelAcc 3 zigzag shares N := by
  refine ⟨by norm_num [zigzag], by norm_num [zigzag], le_antisymm ?_ ?_, ?_⟩
  · obtain ⟨l, h, hl, hn⟩ := exists_signAlternation three_pos fun j => zigzag (j + 1) - zigzag j
    have h1 : l.Nodup :=
      ((List.IsChain.imp (fun _ _ h => h.1) h : l.IsChain (· < ·)).pairwise).imp fun h => h.ne
    have h2 : l.length ≤ (Finset.range 3).card := by
      rw [← List.toFinset_card_of_nodup h1]
      exact Finset.card_le_card fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi))
    rw [Finset.card_range] at h2
    omega
  · have h := levelAcc_turns_le shares_cdf (by simp) zigzag_turns
    simpa using h
  · rintro ⟨n, h1, h2⟩
    rcases le_or_gt n 10 with h | h
    · refine (h2 10 h).not_gt ?_
      norm_num [levelAcc, Finset.sum_range_succ, zigzag, shares]
    · refine (h1 1 le_rfl (by omega)).not_gt ?_
      norm_num [levelAcc, Finset.sum_range_succ, zigzag, shares]

end AISafetyAtlas.Examples.Goodhart.VerifierQuality
