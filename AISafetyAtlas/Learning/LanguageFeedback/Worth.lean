module

public import AISafetyAtlas.Learning.LanguageFeedback.Regret
public import AISafetyAtlas.Learning.LanguageFeedback.Steps
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Corrections against yes or no

The task is to find a hidden sequence of `L` steps with `|S|` choices each.

* `regret_follow_le` -- if each attempt is answered with the correction of its first mistake, an agent that puts the
  correction in loses at most `L`, however long it runs.
* `regret_correction_le` -- HELiX, which is not made for this task, loses at most about `T ^ (3 / 4)`, times a factor
  that is polynomial in `L` and in `log |S|`.
* `exists_regret_yesNo_ge`, `exists_regret_steps_ge` -- if it is answered with yes or no, then for **every** agent there
  is a truth that costs it at least `T / 2`, for all `T` below `|S| ^ L`.

So what the feedback says makes the difference between `L` attempts and `|S| ^ L`. No way of using yes or no makes up
for it. That a search with yes or no needs about as many attempts as there are candidates is well known; it is proved
here for every agent of `Decision.Policy`, random or not.

The bound for HELiX needs the dimension at the truth. The paper's dimension is exponential for corrections too, so its
theorem does not give this.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision

universe u v

/-! ## With corrections -/

/-- **With the correction of the first mistake, the regret is bounded in the number of steps `L`**, and the
number of possible steps enters only through its logarithm. -/
public theorem regret_correction_le {S : Type u} [Fintype S] {L : ℕ} {ηs : Fin L → S} {T : ℕ} (hT : 0 < T)
    {σ : Policy (Option (ℕ × Option S)) (Fin L → S)}
    (hσ : (steps correction (contradicts correction)).IsHELiX
      (Problem.width (Fintype.card S ^ L) (1 / (T : ℝ) ^ 2) (1 / T)) σ) :
    (steps correction (contradicts correction)).regret ηs σ T
      ≤ 2 + 1 / T + min ((L + 1 : ℕ) : ℝ) T
        + 2 * √(3 * √(2 * T * Real.log (10 * (Fintype.card S ^ L : ℕ) * T ^ 3 / 3)) * (L + 1 : ℕ) * T
          + 6 * (L + 1 : ℕ)) := by
  classical
  have hc : (Finset.univ : Finset (Fin L → S)).card = Fintype.card S ^ L := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [← hc] at hσ ⊢
  exact Problem.regret_le_of_dimAt contradicts_unbiased contradicts_bounded hT
    (fun η => ⟨η, Finset.mem_univ _, fun a o => by rw [sub_self, abs_zero]; positivity⟩) hσ
    (dimAt_correction_le (by positivity) ηs)

/-- The next attempt: the last one with its correction put in. -/
@[expose] public def nextAttempt {S : Type u} {L : ℕ} (a₀ : Fin L → S) :
    List ((Fin L → S) × Option (ℕ × Option S)) → Fin L → S := fun l =>
  l.getLast?.elim a₀ fun p => p.2.elim p.1 (mend p.1)

/-- **The agent that does what it is told**, from any first attempt. -/
@[expose] public noncomputable def follow {S : Type u} {L : ℕ} (a₀ : Fin L → S) :
    Policy (Option (ℕ × Option S)) (Fin L → S) := fun h => PMF.pure (nextAttempt a₀ h.2)

private theorem steps_best {X : Type u} {O : Type v} {say : X → X → O} {loss : X → O → X → ℝ} (η : X) :
    (⨆ b, (steps say loss).reward η b) = 1 := by
  have : Nonempty X := ⟨η⟩
  refine le_antisymm (ciSup_le fun b => by simp only [steps]; split_ifs <;> simp) ?_
  refine le_trans (le_of_eq ?_) (le_ciSup ⟨1, ?_⟩ η)
  · simp [steps]
  · rintro _ ⟨b, rfl⟩; simp only [steps]; split_ifs <;> simp

/-- After `t` corrections the first `t` steps are right. -/
public theorem le_firstWrong_nextAttempt {S : Type u} {L : ℕ}
    {loss : (Fin L → S) → ℕ × Option S → (Fin L → S) → ℝ} (η a₀ : Fin L → S) (t : ℕ) :
    ∀ p ∈ ((steps correction loss).world.run η (follow a₀) t).support,
      min t L ≤ firstWrong η (nextAttempt a₀ p.2.2) := by
  induction t with
  | zero => simp
  | succ t ih =>
      intro p hp
      obtain ⟨p₀, h0, a, ha, s, hs, rfl⟩ := ((steps correction loss).world.mem_support_run_succ η _ t p).1 hp
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
      have h1 := ih p₀ h0
      have h2 := le_firstWrong_mend η (nextAttempt a₀ p₀.2.2)
      have h3 : ∀ q : (Fin L → S) × Option (ℕ × Option S),
          nextAttempt a₀ (p₀.2.2 ++ [q]) = q.2.elim q.1 (mend q.1) := fun q => by
        simp [nextAttempt]
      have h4 := h2.trans_eq (congrArg (firstWrong η) (h3 (_, some (correction η _))).symm)
      exact le_trans (by omega) h4

/-- **With corrections, `L` failures are the most there can be**, whatever the truth is and however long the
agent goes on. -/
public theorem regret_follow_le {S : Type u} {L : ℕ}
    {loss : (Fin L → S) → ℕ × Option S → (Fin L → S) → ℝ} (η a₀ : Fin L → S) (T : ℕ) :
    (steps correction loss).regret η (follow a₀) T ≤ L := by
  classical
  have hterm : ∀ t, expect ((steps correction loss).world.run η (follow a₀) t) (fun p =>
      expect (follow a₀ p.2) fun a => (⨆ b, (steps correction loss).reward η b)
        - (steps correction loss).reward η a) ≤ if t < L then 1 else 0 := fun t => by
    have h1 : ∀ p : Option (ℕ × Option S) × History (Option (ℕ × Option S)) (Fin L → S),
        (expect (follow a₀ p.2) fun a => (⨆ b, (steps correction loss).reward η b)
          - (steps correction loss).reward η a) = if nextAttempt a₀ p.2.2 = η then 0 else 1 := fun p => by
      rw [follow, expect_pure, steps_best]
      simp only [steps]; split_ifs <;> simp
    simp only [h1]
    split_ifs with ht
    · exact expect_le (C := 1) _ (fun p => by split_ifs <;> simp) _ fun p => by split_ifs <;> simp
    · rw [expect_congr_on_support (g := fun _ => 0) _ fun p hp => ?_, expect_const]
      have h2 := le_firstWrong_nextAttempt (loss := loss) η a₀ t p hp
      rw [min_eq_right (not_lt.1 ht)] at h2
      exact if_pos (firstWrong_eq_iff.1 (le_antisymm (firstWrong_le _ _) h2))
  refine (Finset.sum_le_sum fun t _ => hterm t).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_le_card (t := Finset.range L) fun t ht =>
    Finset.mem_range.2 (Finset.mem_filter.1 ht).2).trans_eq (Finset.card_range L)

/-! ## With yes or no -/

section YesNo

variable {X : Type u} {loss : X → Bool → X → ℝ}

open Classical in
/-- The right attempt has not been made. -/
private noncomputable def missed (η : X) (p : Option Bool × History (Option Bool) X) : ℝ :=
  if ∀ q ∈ p.2.2, q.1 ≠ η then 1 else 0

private theorem missed_mem (η : X) (p) : 0 ≤ missed η p ∧ missed η p ≤ 1 := by
  unfold missed; split_ifs <;> simp

/-- As long as the right attempt is not made, the run is the one with "no" to everything. -/
private theorem expect_missed (η : X) (σ : Policy (Option Bool) X) (n : ℕ)
    {g : Option Bool × History (Option Bool) X → ℝ} {K : ℝ} (hg : ∀ p, |g p| ≤ K) :
    expect ((steps yesNo loss).world.run η σ n) (fun p => missed η p * g p)
      = expect ((steps (fun _ _ => false) loss).world.run η σ n) fun p => missed η p * g p := by
  classical
  have hK : 0 ≤ K := (abs_nonneg _).trans (hg (none, (none, [])))
  have hm : ∀ g : Option Bool × History (Option Bool) X → ℝ, (∀ p, |g p| ≤ K) →
      ∀ p, |missed η p * g p| ≤ K := fun g hg p => by
    rw [abs_mul, abs_of_nonneg (missed_mem η p).1]
    calc _ ≤ 1 * K := mul_le_mul (missed_mem η p).2 (hg p) (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
      rw [Problem.expect_run_succ _ _ _ (hm g hg), Problem.expect_run_succ _ _ _ (hm g hg)]
      let G : Option Bool × History (Option Bool) X → ℝ := fun p => expect (σ p.2) fun a =>
        if a = η then 0 else g (some false, (p.2.1, p.2.2 ++ [(a, some false)]))
      have hin : ∀ p : Option Bool × History (Option Bool) X, ∀ a, |if a = η then 0 else
          g (some false, (p.2.1, p.2.2 ++ [(a, some false)]))| ≤ K := fun p a => by
        split_ifs
        · simpa using hK
        · exact hg _
      have hG : ∀ p, |G p| ≤ K := fun p => abs_le.2
        ⟨le_expect _ (hin p) _ fun a => (abs_le.1 (hin p a)).1,
          expect_le _ (hin p) _ fun a => (abs_le.1 (hin p a)).2⟩
      have hmiss : ∀ (p : Option Bool × History (Option Bool) X) (a : X) (o : Bool),
          missed η (some o, (p.2.1, p.2.2 ++ [(a, some o)])) = missed η p * if a = η then 0 else 1 :=
        fun p a o => by
          unfold missed
          by_cases h1 : ∀ q ∈ p.2.2, q.1 ≠ η <;> by_cases h2 : a = η <;>
            simp_all [List.mem_append, or_imp, forall_and]
      have key : ∀ say : X → X → Bool, (∀ a, a ≠ η → say η a = false) →
          ∀ p, (expect (σ p.2) fun a => expect ((steps say loss).feedback η a) fun o =>
            missed η (some o, (p.2.1, p.2.2 ++ [(a, some o)])) * g (some o, (p.2.1, p.2.2 ++ [(a, some o)])))
          = missed η p * G p := fun say hsay p => by
        simp only [G]
        rw [expect, expect, ← tsum_mul_left]
        refine tsum_congr fun a => ?_
        rw [show (steps say loss).feedback η a = PMF.pure (say η a) from rfl, expect_pure, hmiss]
        by_cases ha : a = η
        · simp [ha]
        · rw [hsay a ha, if_neg ha, if_neg ha]; ring
      rw [funext (key yesNo fun a ha => by simp [yesNo, ha]), funext (key _ fun _ _ => rfl)]
      exact ih hG

private theorem sum_missed_ge [Fintype X] (p : Option Bool × History (Option Bool) X) :
    (Fintype.card X : ℝ) - p.2.2.length ≤ ∑ η, missed η p := by
  classical
  have h1 : ∑ η, missed η p = ((Finset.univ.filter fun η => ∀ q ∈ p.2.2, q.1 ≠ η).card : ℝ) := by
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases h : ∀ q ∈ p.2.2, q.1 ≠ η
    · rw [missed, if_pos h, if_pos h]
    · rw [missed, if_neg h, if_neg h]
  have h2 : (Finset.univ.filter fun η => ¬ ∀ q ∈ p.2.2, q.1 ≠ η).card ≤ p.2.2.length := by
    refine le_trans (Finset.card_le_card (t := (p.2.2.map Prod.fst).toFinset) fun η hη => ?_)
      ((List.toFinset_card_le _).trans (by simp))
    simp only [Finset.mem_filter, not_forall, not_not] at hη
    obtain ⟨-, q, hq, rfl⟩ := hη
    exact List.mem_toFinset.2 (List.mem_map_of_mem hq)
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
    fun η => ∀ q ∈ p.2.2, q.1 ≠ η
  rw [Finset.card_univ] at h3
  rw [h1, sub_le_iff_le_add]
  have h4 : Fintype.card X ≤ (Finset.univ.filter fun η => ∀ q ∈ p.2.2, q.1 ≠ η).card + p.2.2.length := by
    omega
  exact_mod_cast h4

private theorem regret_yesNo_term (η : X) (σ : Policy (Option Bool) X) (t : ℕ) :
    expect ((steps (fun _ _ => false) loss).world.run η σ (t + 1)) (missed η)
      ≤ expect ((steps yesNo loss).world.run η σ t) fun p => expect (σ p.2) fun a =>
        (⨆ b, (steps yesNo loss).reward η b) - (steps yesNo loss).reward η a := by
  classical
  have habs : ∀ p, |missed η p| ≤ 1 := fun p => by
    rw [abs_of_nonneg (missed_mem η p).1]; exact (missed_mem η p).2
  have hbest : (⨆ b, (steps yesNo loss).reward η b) = 1 := steps_best η
  have h1 := expect_missed (loss := loss) η σ (t + 1) (g := fun _ => 1) (K := 1) fun _ => by simp
  simp only [mul_one] at h1
  change expect _ (fun p => missed η p) ≤ _
  rw [← h1, Problem.expect_run_succ _ _ _ habs]
  have hr : ∀ a, 0 ≤ 1 - (steps yesNo loss).reward η a ∧ 1 - (steps yesNo loss).reward η a ≤ 1 :=
    fun a => by simp only [steps]; split_ifs <;> simp
  have hin : ∀ (p : Option Bool × History (Option Bool) X) (a : X),
      expect ((steps yesNo loss).feedback η a) (fun o => missed η (some o, (p.2.1, p.2.2 ++ [(a, some o)])))
        = missed η (some (yesNo η a), (p.2.1, p.2.2 ++ [(a, some (yesNo η a))])) := fun p a =>
    expect_pure _ _
  simp only [hin, hbest]
  have hb1 : ∀ p : Option Bool × History (Option Bool) X, ∀ a,
      |missed η (some (yesNo η a), (p.2.1, p.2.2 ++ [(a, some (yesNo η a))]))| ≤ 1 := fun _ _ => habs _
  have hb2 : ∀ a, |1 - (steps yesNo loss).reward η a| ≤ 1 := fun a =>
    (abs_of_nonneg (hr a).1).le.trans (hr a).2
  refine expect_mono (C := 1) _ (fun p => ?_) (fun p => ?_) fun p => expect_mono _ (hb1 p) hb2 fun a => ?_
  · rw [abs_of_nonneg (expect_nonneg _ fun a => (missed_mem η _).1)]
    exact expect_le _ (hb1 p) _ fun a => (missed_mem η _).2
  · rw [abs_of_nonneg (expect_nonneg _ fun a => (hr a).1)]
    exact expect_le _ hb2 _ fun a => (hr a).2
  · by_cases ha : a = η
    · have : missed η (some (yesNo η a), (p.2.1, p.2.2 ++ [(a, some (yesNo η a))])) = 0 :=
        if_neg fun h => h (a, some (yesNo η a)) (by simp) ha
      rw [this]; exact (hr a).1
    · simp only [steps, if_neg ha, sub_zero]; exact (missed_mem η _).2

/-- **With yes or no, no agent is quick.** For each agent there is a truth for which it loses at least
`T * (1 - (T + 1) / (2 * n))` in `T` attempts, where `n` is the number of possible attempts. -/
public theorem exists_regret_yesNo_ge [Fintype X] [Nonempty X] (σ : Policy (Option Bool) X) (T : ℕ) :
    ∃ η, (T : ℝ) * (1 - (T + 1) / (2 * Fintype.card X)) ≤ (steps yesNo loss).regret η σ T := by
  classical
  obtain ⟨η₀⟩ := ‹Nonempty X›
  have hn : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos_iff.2 ⟨η₀⟩
  have hrun : ∀ η n, (steps (fun _ _ => false) loss).world.run η σ n
      = (steps (fun _ _ => false) loss).world.run η₀ σ n := fun η n =>
    Worlds.Setting.run_congr _ rfl rfl σ n
  have habs : ∀ η p, |missed (X := X) η p| ≤ 1 := fun η p => by
    rw [abs_of_nonneg (missed_mem η p).1]; exact (missed_mem η p).2
  have hterm : ∀ t : ℕ, (Fintype.card X : ℝ) - (t + 1 : ℕ)
      ≤ ∑ η, expect ((steps (fun _ _ => false) loss).world.run η σ (t + 1)) (missed η) := fun t => by
    simp only [hrun]
    rw [← expect_sum _ Finset.univ habs]
    have h1 : ∀ p : Option Bool × History (Option Bool) X, |∑ η, missed η p| ≤ Fintype.card X := fun p => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun η _ => (missed_mem η p).1)]
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun η => missed η p) 1 fun η _ => (missed_mem η p).2
    have h2 := expect_congr_on_support ((steps (fun _ _ => false) loss).world.run η₀ σ (t + 1))
      (f := fun p => ∑ η, missed η p)
      (g := fun p => max ((Fintype.card X : ℝ) - (t + 1 : ℕ)) (∑ η, missed η p)) fun p hp => by
        have h3 := sum_missed_ge p
        rw [Worlds.Setting.length_of_mem_support_run _ hp] at h3
        exact (max_eq_right h3).symm
    rw [h2]
    refine le_expect (C := Fintype.card X + (t + 1 : ℕ)) _ (fun p => ?_) _ fun p => le_max_left _ _
    have h4 := abs_le.1 (h1 p)
    have h5 : (0 : ℝ) ≤ (t + 1 : ℕ) := Nat.cast_nonneg _
    exact abs_le.2 ⟨by linarith [le_max_right ((Fintype.card X : ℝ) - (t + 1 : ℕ)) (∑ η, missed η p)],
      max_le (by linarith) (by linarith)⟩
  have hsum : ∑ _η : X, (T : ℝ) * (1 - (T + 1) / (2 * Fintype.card X))
      ≤ ∑ η, (steps yesNo loss).regret η σ T := by
    have h1 : ∑ t ∈ Finset.range T, ((Fintype.card X : ℝ) - (t + 1 : ℕ))
        = T * Fintype.card X - T * (T + 1) / 2 := by
      clear hterm hrun
      induction T with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    calc _ = ∑ t ∈ Finset.range T, ((Fintype.card X : ℝ) - (t + 1 : ℕ)) := by
          rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
      _ ≤ ∑ t ∈ Finset.range T, ∑ η, expect
            ((steps (fun _ _ => false) loss).world.run η σ (t + 1)) (missed η) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = ∑ η, ∑ t ∈ Finset.range T, expect
            ((steps (fun _ _ => false) loss).world.run η σ (t + 1)) (missed η) := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum fun η _ => Finset.sum_le_sum fun t _ => regret_yesNo_term η σ t
  obtain ⟨η, -, h⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty_iff.2 ⟨η₀⟩) hsum
  exact ⟨η, h⟩

/-- **Fewer attempts than sequences are not enough**: some truth costs at least `T / 2`. -/
public theorem exists_regret_steps_ge {S : Type u} [Fintype S] [Nonempty S] {L : ℕ}
    {loss : (Fin L → S) → Bool → (Fin L → S) → ℝ} (σ : Policy (Option Bool) (Fin L → S)) {T : ℕ}
    (hT : T + 1 ≤ Fintype.card S ^ L) :
    ∃ η, (T : ℝ) / 2 ≤ (steps yesNo loss).regret η σ T := by
  classical
  obtain ⟨η, h⟩ := exists_regret_yesNo_ge (loss := loss) σ T
  refine ⟨η, le_trans ?_ h⟩
  have hc : Fintype.card (Fin L → S) = Fintype.card S ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have h1 : ((T : ℝ) + 1) ≤ Fintype.card (Fin L → S) := by rw [hc]; exact_mod_cast hT
  have h2 : ((T : ℝ) + 1) / (2 * Fintype.card (Fin L → S)) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)])]; linarith
  have h3 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  nlinarith

end YesNo

end AISafetyAtlas.Learning.LanguageFeedback
