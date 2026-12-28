module

public import AISafetyAtlas.Learning.LanguageFeedback.Regret
public import Mathlib.Probability.Distributions.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.EquivFin

/-!
# Theorem 1 of the paper is false as printed

Xu et al. (ICML 2026) state the regret of HELiX at the scale `Problem.printedScale`: the larger of `1 / T ^ 2` and the
smallest difference in reward between the truth and another hypothesis. The dimension counts only differences that are
larger than the scale. So actions whose difference is exactly the smallest one are not counted, and the algorithm can
take such an action forever.

* `trap` -- two hypotheses and three actions where this happens.
* `trap_dim_le`, `trap_regret_ge` -- the printed dimension is at most `1`, the regret grows with `T`.
* `not_printedTheorem` -- so the printed bound fails.

The step of the proof that fails is in Lemma 2: "or `ε` is set below the smallest possible width". It is equal to it.
The repaired theorem is `Problem.regret_le_of_dimAt`.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision

universe u v w

/-- **The scale of the paper**, equation (2): the larger of `1 / T ^ 2` and the smallest difference in
reward between the truth and another hypothesis. -/
@[expose] public noncomputable def Problem.printedScale {H : Type u} {A : Type v} {O : Type w}
    (P : Problem H A O) (η : H) (T : ℕ) : ℝ :=
  max (1 / (T : ℝ) ^ 2) (⨅ a, ⨅ η' : {η' // η' ≠ η}, |P.reward η' a - P.reward η a|)

/-- **Theorem 1 as printed**, in its expanded form with `δ = 1 / T`. `C` is a smallest cover at the
printed scale, so `C.card` is the covering number. -/
@[expose] public def PrintedTheorem : Prop :=
  ∀ (H A O : Type) [Finite H] [Fintype A] [Nonempty A] (P : Problem H A O), P.Unbiased → P.Bounded →
    ∀ (η : H) (T : ℕ), 0 < T → ∀ C : Finset H, P.IsCover (P.printedScale η T) C →
    (∀ C', P.IsCover (P.printedScale η T) C' → C.card ≤ C'.card) →
    ∀ σ : Policy (Option O) A, P.IsHELiX (Problem.width C.card (P.printedScale η T) (1 / T)) σ →
    σ (none, []) = PMF.uniformOfFintype A → ∀ d : ℕ, P.dim (P.printedScale η T) ≤ d →
    P.regret η σ T ≤ 1 + 1 / T + min (d : ℝ) T
      + 2 * √(3 * √(2 * T * Real.log (10 * C.card * T ^ 3 / 3)) * d * T + 6 * d)

/-! ## The counterexample -/

/-- What is said about an action: only the last one is told which hypothesis is right. -/
@[expose] public def trapSay (η : Bool) (a : Fin 3) : Option Bool := if a = 2 then some η else none

/-- **Two hypotheses, three actions.** The wrong hypothesis, `false`, promises `9 / 10` for action `0`. The
truth is `4 / 10` there and `5 / 10` for action `1`. Only action `2` would settle it, and neither hypothesis
finds it best. -/
@[expose] public noncomputable def trap : Problem Bool (Fin 3) (Option Bool) where
  feedback η a := PMF.pure (trapSay η a)
  reward η a := if η then ![4 / 10, 5 / 10, 0] a else ![9 / 10, 0, 6 / 10] a
  loss a o η := if o = trapSay η a then 0 else 1

private theorem trap_risk (η' η : Bool) (a : Fin 3) :
    trap.risk η' a η = if trapSay η' a = trapSay η a then 0 else 1 :=
  expect_pure _ _

public theorem trap_unbiased : trap.Unbiased := fun a η η' => by
  rw [trap_risk, trap_risk, if_pos rfl]; split_ifs <;> norm_num

public theorem trap_bounded : trap.Bounded where
  reward_mem η a := by fin_cases a <;> cases η <;> simp [trap] <;> norm_num
  loss_mem a o η := by simp only [trap]; split_ifs <;> simp

private theorem trap_diff (η η' : Bool) (h : η ≠ η') (a : Fin 3) :
    |trap.reward η a - trap.reward η' a| = if a = 2 then 6 / 10 else 1 / 2 := by
  fin_cases a <;> cases η <;> cases η' <;> simp_all [trap] <;> norm_num [abs_of_pos, abs_of_neg]

private theorem scale_lt_one {T : ℕ} (hT : 1 < T) : trap.printedScale true T < 1 := by
  have h1 : (1 : ℝ) < T := by exact_mod_cast hT
  refine max_lt ((div_lt_one (by positivity)).2 (one_lt_pow₀ h1 two_ne_zero)) ?_
  have h2 : ∀ a : Fin 3, BddBelow (Set.range fun η' : {η' : Bool // η' ≠ true} =>
      |trap.reward η' a - trap.reward true a|) := fun a => (Set.finite_range _).bddBelow
  refine (ciInf_le (Set.finite_range _).bddBelow 0).trans_lt
    ((ciInf_le (h2 0) ⟨false, by simp⟩).trans_lt ?_)
  rw [trap_diff _ _ (by simp), if_neg (by decide)]
  norm_num

private theorem half_le_scale (T : ℕ) : 1 / 2 ≤ trap.printedScale true T := by
  have : Nonempty {η' : Bool // η' ≠ true} := ⟨⟨false, by simp⟩⟩
  refine le_max_of_le_right (le_ciInf fun a => le_ciInf fun η' => ?_)
  rw [trap_diff _ _ η'.2]
  split_ifs <;> norm_num

/-- At the printed scale the dimension is at most one. -/
public theorem trap_dim_le (T : ℕ) : trap.dim (trap.printedScale true T) ≤ (1 : ℕ) := by
  refine Problem.dimFor_le_iff.2 fun ε hε l hl => ?_
  have hε2 := (half_le_scale T).trans hε
  have h : ∀ (l : List (Fin 3)) a, ¬ trap.Dependent (fun _ _ => True) ε l a →
      a = 2 ∧ ε < 6 / 10 ∧ ∃ η η', η ≠ η' ∧ (l.map (trap.gap η η')).sum ≤ ε ^ 2 := fun l a h => by
    simp only [Problem.Dependent, not_forall, not_le] at h
    obtain ⟨η, η', -, h1, h2⟩ := h
    have hne : η ≠ η' := by rintro rfl; simp at h2; linarith
    rw [trap_diff _ _ hne] at h2
    split_ifs at h2 with ha
    · exact ⟨ha, h2, η, η', hne, h1⟩
    · linarith
  match l, hl with
  | [], _ => simp
  | [_], _ => simp
  | a :: b :: l, hl =>
      obtain ⟨-, h1, η, η', hne, h2⟩ := h _ _ hl.1
      obtain ⟨rfl, -, -⟩ := h _ _ hl.2.1
      have h3 : trap.gap η η' 2 = 1 := by
        rw [Problem.gap_eq _ trap_unbiased, trap_risk, trap_risk]
        cases η <;> cases η' <;> simp_all [trapSay]
      have h4 : 0 ≤ (l.map (trap.gap η η')).sum := List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact Problem.gap_nonneg _ trap_unbiased _ _ _
      rw [List.map_cons, List.sum_cons, h3] at h2
      nlinarith

public theorem trap_cover {α : ℝ} (hα : 0 ≤ α) : trap.IsCover α Finset.univ :=
  fun η => ⟨η, Finset.mem_univ _, fun a o => by simpa using hα⟩

private theorem two_le_card_cover {α : ℝ} (hα : α < 1) {C : Finset Bool} (hC : trap.IsCover α C) :
    (Finset.univ : Finset Bool).card ≤ C.card := by
  refine Finset.card_le_card fun η _ => ?_
  obtain ⟨c, hc, h⟩ := hC η
  have h1 := h 2 (some η)
  by_cases hcη : c = η
  · exact hcη ▸ hc
  · have h2 : |trap.loss 2 (some η) η - trap.loss 2 (some η) c| = 1 := by
      simp [trap, trapSay, Ne.symm hcη]
    linarith

/-- Nothing has been learned yet. -/
private def Dark (l : List (Fin 3 × Option (Option Bool))) : Prop := ∀ p ∈ l, p.1 ≠ 2 ∧ p.2 = some none

private theorem dark_action {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {σ : Policy (Option (Option Bool)) (Fin 3)} (hσ : trap.IsHELiX β σ)
    {l : List (Fin 3 × Option (Option Bool))} (hl : l ≠ []) (hd : Dark l) {a : Fin 3}
    (ha : a ∈ (σ (none, l)).support) : a = 0 := by
  have h0 : ∀ η, ∀ l', (∀ p ∈ l', p ∈ l) → trap.total η l' = 0 := fun η l' hl' =>
    List.sum_eq_zero fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨h1, h2⟩ := hd p (hl' p hp)
      simp [h2, trap, trapSay, h1]
  have hpl : ∀ η, trap.Plausible β l η := fun η k _ η' => by
    rw [h0 _ _ fun p hp => List.mem_of_mem_take hp, h0 _ _ fun p hp => List.mem_of_mem_take hp, zero_add]
    exact hβ k
  obtain ⟨-, h2⟩ := hσ l hl a ha
  have hno : ¬ ∃ b, trap.Consensus β l b := by
    rintro ⟨b, hb⟩
    have h3 := hb false (hpl _) 0
    have h4 := hb true (hpl _) 1
    revert h3 h4
    fin_cases b <;> simp [trap]
    norm_num
  obtain ⟨η, -, h3⟩ := h2 hno
  have h4 := h3 false (hpl _) 0
  fin_cases a <;> cases η <;> simp [trap] at h4 ⊢ <;> norm_num at h4

open Classical in
private noncomputable def dark (p : Option (Option Bool) × History (Option (Option Bool)) (Fin 3)) : ℝ :=
  if Dark p.2.2 then 1 else 0

private theorem dark_abs (p) : |dark p| ≤ 1 := by unfold dark; split_ifs <;> simp

private theorem run_fst (σ : Policy (Option (Option Bool)) (Fin 3)) (n : ℕ) :
    ∀ p ∈ (trap.world.run true σ n).support, p.2.1 = none := by
  induction n with
  | zero =>
      intro p hp
      obtain rfl := (trap.world.mem_support_run_zero true σ p).1 hp
      rfl
  | succ n ih =>
      intro p hp
      obtain ⟨p₀, h0, a, -, s, -, rfl⟩ := (trap.world.mem_support_run_succ true σ n p).1 hp
      exact ih p₀ h0

private theorem dark_ge {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {σ : Policy (Option (Option Bool)) (Fin 3)} (hσ : trap.IsHELiX β σ)
    (h0 : σ (none, []) = PMF.uniformOfFintype (Fin 3)) (n : ℕ) :
    2 / 3 ≤ expect (trap.world.run true σ (n + 1)) dark := by
  classical
  induction n with
  | zero =>
      rw [Problem.expect_run_succ _ _ _ dark_abs]
      change _ ≤ expect (PMF.pure _) _
      rw [expect_pure]
      change _ ≤ expect (σ (none, [])) _
      rw [h0, expect_eq_sum, Fin.sum_univ_three]
      simp only [trap, expect_pure, dark, Dark, trapSay, PMF.uniformOfFintype_apply]
      simp
      norm_num
  | succ n ih =>
      refine ih.trans ?_
      rw [Problem.expect_run_succ (P := trap) true σ (n + 1) dark_abs]
      have hin : ∀ p : Option (Option Bool) × History (Option (Option Bool)) (Fin 3), |expect (σ p.2)
          fun a => expect (trap.feedback true a) fun o =>
            dark (some o, (p.2.1, p.2.2 ++ [(a, some o)]))| ≤ 1 := fun p => by
        have h1 : ∀ a, |expect (trap.feedback true a) fun o =>
            dark (some o, (p.2.1, p.2.2 ++ [(a, some o)]))| ≤ 1 := fun a => by
          rw [show trap.feedback true a = PMF.pure _ from rfl, expect_pure]; exact dark_abs _
        exact abs_le.2 ⟨le_expect _ h1 _ fun a => (abs_le.1 (h1 a)).1,
          expect_le _ h1 _ fun a => (abs_le.1 (h1 a)).2⟩
      rw [← sub_nonneg]
      have hle : ∀ p ∈ (trap.world.run true σ (n + 1)).support, dark p ≤ expect (σ p.2) fun a =>
          expect (trap.feedback true a) fun o => dark (some o, (p.2.1, p.2.2 ++ [(a, some o)])) :=
        fun p hp => by
          by_cases hd : Dark p.2.2
          · have hne : p.2.2 ≠ [] := fun h => by
              have := trap.world.length_of_mem_support_run hp
              rw [h] at this; simp at this
            have hfst := run_fst σ _ p hp
            rw [expect_congr_on_support (g := fun _ => 1) _ fun a ha => ?_, expect_const]
            · exact (le_abs_self _).trans (dark_abs p)
            · rw [show p.2 = (none, p.2.2) from Prod.ext hfst rfl] at ha
              obtain rfl := dark_action hβ hσ hne hd ha
              rw [show trap.feedback true 0 = PMF.pure _ from rfl, expect_pure, dark, if_pos]
              intro q hq
              rcases List.mem_append.1 hq with hq | hq
              · exact hd q hq
              · obtain rfl := List.mem_singleton.1 hq
                simp [trapSay]
          · rw [dark, if_neg hd]
            exact expect_nonneg _ fun a => expect_nonneg _ fun o => by unfold dark; split_ifs <;> simp
      rw [sub_nonneg]
      calc expect (trap.world.run true σ (n + 1)) dark
          = expect (trap.world.run true σ (n + 1)) fun p => min (dark p) (expect (σ p.2) fun a =>
            expect (trap.feedback true a) fun o => dark (some o, (p.2.1, p.2.2 ++ [(a, some o)]))) :=
            expect_congr_on_support _ fun p hp => (min_eq_left (hle p hp)).symm
        _ ≤ _ := expect_mono (C := 1) _ (fun p => by
            have h1 := abs_le.1 (hin p)
            have h2 := abs_le.1 (dark_abs p)
            exact abs_le.2 ⟨le_min h2.1 h1.1, (min_le_left _ _).trans h2.2⟩) hin fun p => min_le_right _ _

/-- **The regret in the trap grows with `T`**, whatever the confidence widths are. -/
public theorem trap_regret_ge {β : ℕ → ℝ} (hβ : ∀ k, 0 ≤ β k)
    {σ : Policy (Option (Option Bool)) (Fin 3)} (hσ : trap.IsHELiX β σ)
    (h0 : σ (none, []) = PMF.uniformOfFintype (Fin 3)) (T : ℕ) :
    (T : ℝ) / 15 ≤ trap.regret true σ (T + 1) := by
  have hbest : (⨆ b, trap.reward true b) = 1 / 2 := by
    refine le_antisymm (ciSup_le fun b => by fin_cases b <;> simp [trap] <;> norm_num) ?_
    refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove 1)
    simp [trap]; norm_num
  have hr : ∀ a, 0 ≤ (⨆ b, trap.reward true b) - trap.reward true a ∧
      (⨆ b, trap.reward true b) - trap.reward true a ≤ 1 := fun a => by
    rw [hbest]; fin_cases a <;> simp [trap] <;> norm_num
  have hin1 : ∀ p : Option (Option Bool) × History (Option (Option Bool)) (Fin 3),
      |expect (σ p.2) fun a => (⨆ b, trap.reward true b) - trap.reward true a| ≤ 1 := fun p => by
    rw [abs_of_nonneg (expect_nonneg _ fun a => (hr a).1)]
    exact expect_le _ (fun a => (abs_of_nonneg (hr a).1).le.trans (hr a).2) _ fun a => (hr a).2
  rw [Problem.regret, Finset.sum_range_succ']
  refine le_trans ?_ (le_add_of_nonneg_right (expect_nonneg _ fun p => expect_nonneg _ fun a => (hr a).1))
  have hstep : ∀ t ∈ Finset.range T, (1 / 15 : ℝ) ≤ expect (trap.world.run true σ (t + 1)) fun p =>
      expect (σ p.2) fun a => (⨆ b, trap.reward true b) - trap.reward true a := fun t _ => by
    have h1 := dark_ge hβ hσ h0 t
    have h2 : expect (trap.world.run true σ (t + 1)) (fun p => 1 / 10 * dark p)
        = 1 / 10 * expect (trap.world.run true σ (t + 1)) dark := by
      rw [expect, expect, ← tsum_mul_left]; exact tsum_congr fun p => by ring
    calc (1 / 15 : ℝ) ≤ expect (trap.world.run true σ (t + 1)) fun p => 1 / 10 * dark p := by
          rw [h2]; linarith
      _ = expect (trap.world.run true σ (t + 1)) fun p => min (1 / 10 * dark p) (expect (σ p.2) fun a =>
            (⨆ b, trap.reward true b) - trap.reward true a) := by
          refine expect_congr_on_support _ fun p hp => (min_eq_left ?_).symm
          by_cases hd : Dark p.2.2
          · have hne : p.2.2 ≠ [] := fun h => by
              have := trap.world.length_of_mem_support_run hp
              rw [h] at this; simp at this
            have hfst := run_fst σ _ p hp
            rw [expect_congr_on_support (g := fun _ => 1 / 10) _ fun a ha => ?_, expect_const, dark,
              if_pos hd, mul_one]
            rw [show p.2 = (none, p.2.2) from Prod.ext hfst rfl] at ha
            obtain rfl := dark_action hβ hσ hne hd ha
            rw [hbest]; simp [trap]; norm_num
          · rw [dark, if_neg hd, mul_zero]
            exact expect_nonneg _ fun a => (hr a).1
      _ ≤ _ := expect_mono (C := 1) _ (fun p => by
            have h3 := abs_le.1 (hin1 p)
            have h4 : 0 ≤ dark p ∧ dark p ≤ 1 := by unfold dark; split_ifs <;> simp
            exact abs_le.2 ⟨le_min (by linarith) h3.1, (min_le_left _ _).trans (by linarith)⟩) hin1
            fun p => min_le_right _ _
  have := Finset.card_nsmul_le_sum _ _ _ hstep
  rw [Finset.card_range, nsmul_eq_mul] at this
  linarith

/-- **Theorem 1 of the paper is false as printed.** In the trap the dimension at the printed scale is `1`
and the regret grows with `T`, so no bound that grows more slowly can hold. -/
public theorem not_printedTheorem : ¬ PrintedTheorem := fun h => by
  set T : ℕ := 10 ^ 12 with hT
  have hs : 0 ≤ trap.printedScale true T := le_trans (by norm_num) (half_le_scale T)
  have hβ : ∀ k, 0 ≤ Problem.width (Finset.univ : Finset Bool).card (trap.printedScale true T) (1 / T) k :=
    fun k => by unfold Problem.width; positivity
  obtain ⟨σ, hσ, h0⟩ := trap.exists_isHELiX (Problem.width (Finset.univ : Finset Bool).card
    (trap.printedScale true T) (1 / T)) (PMF.uniformOfFintype (Fin 3))
  have h1 := h _ _ _ trap trap_unbiased trap_bounded true T (by norm_num [hT]) _ (trap_cover hs)
    (fun C' hC' => two_le_card_cover (scale_lt_one (by norm_num [hT])) hC') σ hσ
    (h0 _) 1 (trap_dim_le T)
  have h2 := trap_regret_ge hβ hσ (h0 _) (10 ^ 12 - 1)
  rw [show (10 ^ 12 - 1 + 1 : ℕ) = T by norm_num [hT]] at h2
  have hlog : Real.log (10 * (Finset.univ : Finset Bool).card * (T : ℝ) ^ 3 / 3) ≤ 100 := by
    have h3 : (10 * (Finset.univ : Finset Bool).card * (T : ℝ) ^ 3 / 3) ≤ 2 ^ 130 := by
      simp [hT]; norm_num
    refine (Real.log_le_log (by simp [hT]) h3).trans ?_
    rw [Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast; linarith
  have h4 : √(2 * T * Real.log (10 * (Finset.univ : Finset Bool).card * (T : ℝ) ^ 3 / 3)) ≤ 2 * 10 ^ 7 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h5 : (0 : ℝ) ≤ 2 * T := by positivity
    refine (mul_le_mul_of_nonneg_left hlog h5).trans ?_
    norm_num [hT]
  have h6 : √(3 * √(2 * T * Real.log (10 * (Finset.univ : Finset Bool).card * (T : ℝ) ^ 3 / 3))
      * (1 : ℕ) * T + 6 * (1 : ℕ)) ≤ 10 ^ 10 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have h7 : (T : ℝ) = 10 ^ 12 := by norm_num [hT]
    rw [h7] at h4 ⊢
    push_cast
    nlinarith
  have h8 : min ((1 : ℕ) : ℝ) (T : ℝ) ≤ 1 := by simp
  have h9 : 1 / (T : ℝ) ≤ 1 := by norm_num [hT]
  have h10 : (((10 ^ 12 - 1 : ℕ) : ℝ)) / 15 = 999999999999 / 15 := by norm_num
  have h11 := h1.trans (add_le_add (add_le_add (add_le_add le_rfl h9) h8)
    (mul_le_mul_of_nonneg_left h6 zero_le_two))
  rw [h10] at h2
  have h12 := h2.trans h11
  norm_num at h12

end AISafetyAtlas.Learning.LanguageFeedback
