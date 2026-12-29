module

public import AISafetyAtlas.Learning.LanguageFeedback.PrintedScale
public import AISafetyAtlas.Learning.LanguageFeedback.Worth
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Twenty steps with ten choices each

* `yes_no_costs` -- told only yes or no, every agent loses at least `5 * 10 ^ 18` in `10 ^ 19` attempts, for some truth.
* `corrected` -- told the correction of the first mistake, an agent that puts it in loses at most `20`, forever.
* `corrections_cost` -- HELiX, told the same, loses at most `2 * 10 ^ 16`, for every truth.
* `the_dimensions` -- the dimension at the truth is at most `21`; that of the paper is at least `10 ^ 19`.
* `their_loss` -- with the paper's own loss for the place of the first mistake, the dimension at the truth is between `400`
  and `80400`, and the entry `L * |S| + 1` of the paper is `201`.
* `bits` -- told which bits are right, one attempt is enough to know everything.
* `rewards_shown` -- yes or no tells rewards apart, so Proposition 1 of the paper applies.
* `any_time` -- one agent, with a bound for every `T` at once.
* `wrong_guesses` -- how often a wrong hypothesis can surprise, and what it costs, on one wrong guess made three times.
* `first_answer` -- one step of a run, computed.
* `settled`, `hopeful` -- what a mixed policy of HELiX does in the trap, after the third action and before any.
* `trapped`, `above_the_bound` -- the example in which the paper's bound fails, with an agent that runs its algorithm.
-/

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback

namespace AISafetyAtlas.Examples.Learning.LanguageFeedback

/-- Twenty steps with ten choices. -/
public abbrev Plan : Type := Fin 20 → Fin 10

/-- **Yes or no.** -/
public theorem yes_no_costs (σ : Policy (Option Bool) Plan) :
    ∃ η, 5 * 10 ^ 18 ≤ (steps yesNo (contradicts yesNo)).regret η σ (10 ^ 19) := by
  obtain ⟨η, h⟩ := exists_regret_steps_ge (loss := contradicts yesNo) σ (T := 10 ^ 19)
    (by rw [Fintype.card_fin]; norm_num)
  exact ⟨η, le_trans (by norm_num) h⟩

/-- **Corrections, put in one after another.** -/
public theorem corrected (η : Plan) (T : ℕ) :
    (steps correction (contradicts correction)).regret η (follow fun _ => 0) T ≤ 20 :=
  mod_cast regret_follow_le η (fun _ => 0) T

/-- **Corrections, given to HELiX.** -/
public theorem corrections_cost : ∃ σ : Policy (Option (ℕ × Option (Fin 10))) Plan, ∀ η,
    (steps correction (contradicts correction)).regret η σ (10 ^ 19) ≤ 2 * 10 ^ 16 := by
  obtain ⟨σ, hσ, -⟩ := (steps (correction (S := Fin 10) (L := 20)) (contradicts correction)).exists_isHELiX
    (Problem.width (Fintype.card (Fin 10) ^ 20) (1 / ((10 ^ 19 : ℕ) : ℝ) ^ 2) (1 / (10 ^ 19 : ℕ)))
    (PMF.uniformOfFintype Plan)
  refine ⟨σ, fun η => (regret_correction_le (by norm_num) hσ).trans ?_⟩
  rw [Fintype.card_fin]
  have hlog : Real.log (10 * (10 ^ 20 : ℕ) * ((10 ^ 19 : ℕ) : ℝ) ^ 3 / 3) ≤ 200 := by
    refine (Real.log_le_log (by norm_num) (show _ ≤ (4 : ℝ) ^ 130 by norm_num)).trans ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have h1 : √(2 * (10 ^ 19 : ℕ) * Real.log (10 * (10 ^ 20 : ℕ) * ((10 ^ 19 : ℕ) : ℝ) ^ 3 / 3)) ≤ 10 ^ 11 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    refine (mul_le_mul_of_nonneg_left hlog (by positivity)).trans ?_
    norm_num
  have h2 : √(3 * √(2 * (10 ^ 19 : ℕ) * Real.log (10 * (10 ^ 20 : ℕ) * ((10 ^ 19 : ℕ) : ℝ) ^ 3 / 3))
      * (20 + 1 : ℕ) * (10 ^ 19 : ℕ) + 6 * (20 + 1 : ℕ)) ≤ 9 * 10 ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    push_cast at h1 ⊢
    nlinarith
  have h3 : min (((20 + 1 : ℕ) : ℝ)) ((10 ^ 19 : ℕ) : ℝ) ≤ 21 := (min_le_left _ _).trans (by norm_num)
  have h4 : 1 / ((10 ^ 19 : ℕ) : ℝ) ≤ 1 := by norm_num
  refine (add_le_add (add_le_add (add_le_add le_rfl h4) h3)
    (mul_le_mul_of_nonneg_left h2 zero_le_two)).trans ?_
  norm_num

/-- **One task, two dimensions**, and the same for the place of the first mistake. -/
public theorem the_dimensions (η : Plan) :
    (steps correction (contradicts correction)).dimAt η 0 ≤ (21 : ℕ) ∧
      ((10 ^ 19 : ℕ) : ℕ∞) ≤ (steps (correction (S := Fin 10) (L := 20)) (contradicts correction)).dim 0 ∧
      (steps firstWrong (contradicts firstWrong)).dimAt η 0 ≤ (201 : ℕ) ∧
      ((10 ^ 19 : ℕ) : ℕ∞) ≤ (steps (firstWrong (S := Fin 10) (L := 20)) (contradicts firstWrong)).dim 0 ∧
      ((10 ^ 20 - 1 : ℕ) : ℕ∞) ≤ (steps yesNo (contradicts yesNo)).dimAt η 0 := by
  refine ⟨dimAt_correction_le le_rfl η, ?_, ?_, ?_, ?_⟩
  · have h := card_pow_le_dim (S := Fin 10) (m := 19) (ε := 0) (say := correction) ⟨id, rfl⟩
      contradicts_unbiased zero_lt_one
    simp only [Fintype.card_fin] at h
    exact h
  · have h := dimAt_firstWrong_le (ε := 0) le_rfl η
    simp only [Fintype.card_fin] at h
    exact h
  · have h := card_pow_le_dim (S := Fin 10) (m := 19) (ε := 0) (say := firstWrong) ⟨Prod.fst, rfl⟩
      contradicts_unbiased zero_lt_one
    simp only [Fintype.card_fin] at h
    exact h
  · have h := card_le_dimAt_yesNo (ε := 0) (loss := contradicts yesNo) contradicts_unbiased zero_lt_one η
    simp only [Fintype.card_fun, Fintype.card_fin] at h
    exact h

/-- **What the paper's own loss changes**: it charges little for a small contradiction, so even at the truth the dimension is above
`201`. -/
public theorem their_loss (η : Plan) :
    ((400 : ℕ) : ℕ∞) ≤ (steps firstWrong placeLoss).dimAt η 0 ∧
      (steps firstWrong placeLoss).dimAt η 0 ≤ (80400 : ℕ) := by
  refine ⟨sq_le_dimAt_placeLoss (by norm_num) (by norm_num) η, ?_⟩
  have h := dimAt_placeLoss_le (ε := 0) le_rfl (by norm_num) η
  simp only [Fintype.card_fin] at h
  exact h

/-- **One agent for every `T`**: with a fixed scale and a fixed chance of failure the bound holds at any time. -/
public theorem any_time : ∃ σ : Policy (Option (ℕ × Option (Fin 10))) Plan, ∀ η (T : ℕ),
    (steps correction (contradicts correction)).regret η σ T
      ≤ 1 + 1 / 100 * T + 1 / 100 * T + min ((21 : ℕ) : ℝ) T
        + 2 * √(2 * Problem.width (Finset.univ : Finset Plan).card 0 (1 / 100) T * (21 : ℕ) * T) := by
  obtain ⟨σ, hσ, -⟩ := (steps (correction (S := Fin 10) (L := 20)) (contradicts correction)).exists_isHELiX
    (Problem.width (Finset.univ : Finset Plan).card 0 (1 / 100)) (PMF.uniformOfFintype Plan)
  exact ⟨σ, fun η T => Problem.regret_le_of_cover
    contradicts_unbiased contradicts_bounded le_rfl (by norm_num) (by norm_num)
    (by norm_num) (fun η => ⟨η, Finset.mem_univ _, fun a o => by simp⟩) hσ
    (dimAt_correction_le (by norm_num) η) T⟩

/-- **The first answer**: after one step of a run the agent of `corrected` has read the first correction. -/
public theorem first_answer (η : Plan) :
    expect ((steps correction (contradicts correction)).world.run η (follow fun _ => 0) 1)
      (fun p => if p.1 = some (correction η fun _ => 0) then 1 else 0) = 1 := by
  rw [Problem.expect_run_succ (C := 1) _ _ _ fun p => by split_ifs <;> simp]
  change expect (PMF.pure _) _ = 1
  rw [expect_pure]
  change expect (PMF.pure _) _ = 1
  rw [expect_pure]
  change expect (PMF.pure _) _ = 1
  rw [expect_pure]
  exact if_pos rfl

/-- Which bits are right. -/
@[expose] public def marks (η a : Fin 20 → Bool) : Fin 20 → Bool := fun i => a i == η i

private theorem marks_tell (η η' b : Fin 20 → Bool) (h : marks η b = marks η' b) : η = η' :=
  funext fun i => by
    have h1 := congrFun h i
    simp only [marks] at h1
    revert h1
    cases b i <;> cases η i <;> cases η' i <;> simp

/-- **All bits marked**: the dimension is at most one, and the regret of HELiX follows. -/
public theorem bits : (steps marks (contradicts marks)).dim 0 ≤ 1 ∧
    ∃ σ : Policy (Option (Fin 20 → Bool)) (Fin 20 → Bool), ∀ η,
      (steps marks (contradicts marks)).regret η σ 100
        ≤ 2 + 1 / (100 : ℕ) + min ((1 : ℕ) : ℝ) (100 : ℕ) + 2 * √(3 * √(2 * (100 : ℕ) *
          Real.log (10 * (Finset.univ : Finset (Fin 20 → Bool)).card * ((100 : ℕ) : ℝ) ^ 3 / 3))
          * (1 : ℕ) * (100 : ℕ) + 6 * (1 : ℕ)) := by
  refine ⟨dim_le_one le_rfl marks_tell, ?_⟩
  obtain ⟨σ, hσ, -⟩ := (steps marks (contradicts marks)).exists_isHELiX
    (Problem.width (Finset.univ : Finset (Fin 20 → Bool)).card (1 / ((100 : ℕ) : ℝ) ^ 2) (1 / (100 : ℕ)))
    (PMF.uniformOfFintype _)
  exact ⟨σ, fun η => Problem.regret_le_of_dim contradicts_unbiased contradicts_bounded (by norm_num)
    (fun η => ⟨η, Finset.mem_univ _, fun a o => by rw [sub_self, abs_zero]; positivity⟩) hσ
    (dim_le_one (by positivity) marks_tell)⟩

/-- **One wrong guess, made three times.** The bounds on the number of surprises and on their sum, which is `3`. -/
public theorem wrong_guesses {η ηs : Fin 20 → Bool} (h : η ≠ ηs) :
    let P := steps marks (contradicts marks)
    (((Finset.range 3).filter fun _ => 1 / 2 < |P.reward η η - P.reward ηs η|).card : ℝ) ≤ 9 ∧
      ∑ _t ∈ Finset.range 3, |P.reward η η - P.reward ηs η| = 3 ∧
      ∑ _t ∈ Finset.range 3, |P.reward η η - P.reward ηs η| ≤ 5 / 2 + 2 * √6 := by
  intro P
  have hd : P.dimFor (fun _ η' => η' = ηs) (1 / 2) ≤ (1 : ℕ) :=
    (Problem.dimFor_anti (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
      ((Problem.dimAt_le_dim ηs).trans (dim_le_one le_rfl marks_tell))
  have hgap : ∀ t < 3, ∑ s ∈ Finset.range t, P.gap η ηs η ≤ 2 := fun t ht => by
    have h1 : P.gap η ηs η ≤ 1 := by
      rw [Problem.gap_eq _ contradicts_unbiased, steps_risk, steps_risk, contradicts, contradicts, if_pos rfl]
      split_ifs <;> norm_num
    have h2 : (t : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 ht
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    nlinarith [Nat.cast_nonneg (α := ℝ) t]
  refine ⟨?_, by simp [P, steps, h], ?_⟩
  · refine (Problem.card_surprises_le (R := fun _ η' => η' = ηs) (a := fun _ => η) (η := fun _ => η) (T := 3)
      contradicts_unbiased (by norm_num) zero_le_two (fun _ _ => rfl) hd hgap).trans ?_
    norm_num
  · refine (Problem.sum_errors_le (R := fun _ η' => η' = ηs) (a := fun _ => η) (η := fun _ => η) (T := 3)
      contradicts_unbiased contradicts_bounded (by norm_num) zero_le_two (fun _ _ => rfl) hd hgap).trans ?_
    norm_num

/-- **Yes or no shows a difference in reward.** -/
public theorem rewards_shown (ε : ℝ) :
    ((steps (yesNo (X := Plan)) (contradicts yesNo)).scaled 1).dim ε
      ≤ (steps (yesNo (X := Plan)) (contradicts yesNo)).eluderDim ε := by
  refine Problem.dim_scaled_le_eluderDim zero_le_one fun η η' a => ?_
  rw [Problem.gap_eq _ contradicts_unbiased, steps_risk, steps_risk]
  by_cases h3 : η = η'
  · subst h3; simp
  · by_cases h1 : a = η <;> by_cases h2 : a = η' <;>
      simp [steps, contradicts, yesNo, h1, h2, h3, Ne.symm h3]

/-- **After the third action the trap is over**: the only hypothesis left is the truth, and the second action is
best under it. -/
public theorem settled : trap.Consensus (fun _ => 0) [(2, some (some true))] 1 := by
  refine Problem.consensus_of_mixed (p := PMF.pure 1) trap_bounded (fun η hη b => ?_)
    ((PMF.mem_support_pure_iff _ _).2 rfl)
  have h := hη 1 le_rfl true
  cases η
  · simp [Problem.total, trap, trapSay] at h
    norm_num at h
  · rw [expect_pure]; fin_cases b <;> simp [trap] <;> norm_num

/-- **Before any feedback the first action looks best**, because of the wrong hypothesis. -/
public theorem hopeful : trap.Optimistic (fun _ => 0) [] 0 := by
  refine Problem.optimistic_of_mixed (p := PMF.pure 0) (η := false) trap_bounded
    (fun k _ η' => by simp [Problem.total]) (fun η' _ b => ?_) ((PMF.mem_support_pure_iff _ _).2 rfl)
  rw [expect_pure]
  fin_cases b <;> cases η' <;> simp [trap] <;> norm_num

/-- **The trap, with an agent in it.** -/
public theorem trapped : trap.dim (trap.printedScale true 1501) ≤ (1 : ℕ) ∧
    ∃ σ : Policy (Option (Option Bool)) (Fin 3), trap.IsHELiX (fun _ => 1) σ ∧ 100 ≤ trap.regret true σ 1501 := by
  refine ⟨trap_dim_le 1501, ?_⟩
  obtain ⟨σ, hσ, h0⟩ := trap.exists_isHELiX (fun _ => 1) (PMF.uniformOfFintype (Fin 3))
  exact ⟨σ, hσ, le_trans (by norm_num) (trap_regret_ge (fun _ => zero_le_one) hσ (h0 _) 1500)⟩

/-- **Where the paper's theorem breaks, all of its conditions on the problem hold**, and the regret is above the
printed bound. -/
public theorem above_the_bound : ∃ (H A O : Type) (P : Problem H A O) (η : H) (T d N : ℕ) (σ : Policy (Option O) A),
    P.Unbiased ∧ P.Bounded ∧ P.dim (P.printedScale η T) ≤ d ∧
      1 + 1 / T + min (d : ℝ) T + 2 * √(3 * √(2 * T * Real.log (10 * N * T ^ 3 / 3)) * d * T + 6 * d)
        < P.regret η σ T := by
  by_contra h
  refine not_printedTheorem fun H A O _ _ _ P hu hb η T _ C _ _ σ _ _ d hd => ?_
  by_contra hlt
  exact h ⟨H, A, O, P, η, T, d, C.card, σ, hu, hb, hd, not_le.1 hlt⟩

end AISafetyAtlas.Examples.Learning.LanguageFeedback
