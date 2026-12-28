module

public import AISafetyAtlas.Learning.Decoys.Price
public import AISafetyAtlas.Learning.Decoys.LeastSquares
public import AISafetyAtlas.Learning.LanguageFeedback.PrintedScale
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Two arms, two hypotheses

The first arm pays with chance `1/2`. The second pays with chance `9/10` if `true` and `1/10` if `false`.

* `one_way`, `other_way` -- if `false` is true, a greedy learner loses at most `15` after its first steps, in all time.
  If `true` is true, then `false` is a decoy, and after five trials of each arm the learner may stay with the worse
  arm for ever.
* `for_ever` -- so its regret grows in proportion to time.
* `dichotomy` -- the two cases of the general theorem.
* `squares` -- the same with least squares.
* `deceived`, `nobody`, `audits_help` -- a state that shows a high reward and has a low one: a decoy, a world in which
  no agent does well both ways, and the bound of `50` with an audit at one step in ten.
* `audits_price`, `faint_price` -- in the same two worlds together every learner pays at least `25 / 8`, up to a term that
  vanishes, and at least `104` if the audits are right only `11` times in `20`.
* `boxed_up` -- a delusion box as a decoy.
* `old_trap` -- the trap in which HELiX stays for ever has a decoy.
-/

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback AISafetyAtlas.Learning.Decoys
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open AISafetyAtlas.Wireheading
open scoped ENNReal

namespace AISafetyAtlas.Examples.Learning.Decoys

/-- The chances of three coins. -/
@[expose] public noncomputable def chance : Fin 3 → Bool → ℝ
  | 0, true => 9 / 10
  | 0, false => 1 / 10
  | 1, _ => 1 / 2
  | 2, true => 1 / 10
  | 2, false => 9 / 10

/-- They add up to one. -/
public theorem chance_sum (i : Fin 3) : ∑ b, ENNReal.ofReal (chance i b) = 1 := by
  rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by fin_cases i <;> norm_num [chance])
    (by fin_cases i <;> norm_num [chance]), ← ENNReal.ofReal_one]
  congr 1
  fin_cases i <;> norm_num [chance]

/-- **A coin** that shows `true` with chance `9/10`, `1/2` or `1/10`. -/
@[expose] public noncomputable def coin (i : Fin 3) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (chance i b)) (chance_sum i)

private theorem coin_eq (i : Fin 3) (b : Bool) : coin i b = ENNReal.ofReal (chance i b) :=
  PMF.ofFintype_apply _ _

/-- The chances as real numbers. -/
public theorem coin_toReal (i : Fin 3) (b : Bool) : (coin i b).toReal = chance i b := by
  rw [coin_eq, ENNReal.toReal_ofReal]
  fin_cases i <;> cases b <;> norm_num [chance]

private theorem chance_mem (i : Fin 3) (b : Bool) : 1 / 10 ≤ chance i b ∧ chance i b ≤ 9 / 10 := by
  fin_cases i <;> cases b <;> norm_num [chance]

private theorem coin_ratio (i j : Fin 3) (b : Bool) : coin i b ≤ ENNReal.ofReal 9 * coin j b := by
  rw [coin_eq, coin_eq, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(chance_mem i b).2, (chance_mem j b).1])

private theorem coin_injective : Function.Injective coin := fun i j h => by
  have h1 : chance i true = chance j true := by rw [← coin_toReal, ← coin_toReal, h]
  fin_cases i <;> fin_cases j <;> norm_num [chance] at h1 <;> rfl

private theorem kl_coin : kl (coin 0) (coin 2) = 4 / 5 * Real.log 9 ∧ kl (coin 2) (coin 0) = 4 / 5 * Real.log 9 := by
  have h : Real.log (1 / 9) = -Real.log 9 := by rw [one_div, Real.log_inv]
  constructor <;> rw [kl, expect_eq_sum] <;> simp only [Fintype.sum_bool, coin_toReal, chance] <;>
    norm_num [← one_div] <;> rw [h] <;> ring

/-- Which coin an arm is. -/
@[expose] public def arm : Bool → Bool → Fin 3
  | _, false => 1
  | true, true => 0
  | false, true => 2

/-- What the arms pay. -/
@[expose] public noncomputable def pays (η a : Bool) : ℝ := chance (arm η a) true

/-- **The problem.** The feedback is whether the arm paid. -/
public noncomputable abbrev arms : Problem Bool Bool Bool := likelihood (fun η a => coin (arm η a)) pays

private theorem pays_mem (η a : Bool) : pays η a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [(chance_mem (arm η a) true).1, pays.eq_1 η a], by linarith [(chance_mem (arm η a) true).2, pays.eq_1 η a]⟩

private theorem best_iff (η a : Bool) : arms.Best η a ↔ a = η := by
  cases η <;> cases a <;> simp [Problem.Best, likelihood, pays, arm, chance] <;> norm_num

private theorem ratio : RatioLE (fun η a : Bool => coin (arm η a)) 9 := fun _ _ _ _ => coin_ratio _ _ _

private theorem gap (η : Bool) : GapGE (fun η a : Bool => coin (arm η a)) η (4 / 5 * Real.log 9) := fun η' a h => by
  cases a
  · exact absurd rfl h
  · cases η <;> cases η'
    · exact absurd rfl h
    · exact kl_coin.2.ge
    · exact kl_coin.1.ge
    · exact absurd rfl h

private theorem log9 : 0 < Real.log 9 := Real.log_pos (by norm_num)

private theorem ratio_sq : (Real.log 9 / (4 / 5 * Real.log 9)) ^ 2 = 25 / 16 := by
  have := log9.ne'
  field_simp; norm_num

/-- **If the second arm is bad, the learner finds out**: the wrong action itself shows that it is wrong. -/
public theorem one_way {T₀ : ℕ} {σ : Policy (Option Bool) Bool} (hσ : arms.IsGreedy T₀ σ) (T : ℕ) :
    arms.SelfIdentifiable false ∧ arms.regret false σ T ≤ T₀ + 15 := by
  have hs : arms.SelfIdentifiable false := fun a ha η' h hb => by
    rw [best_iff] at ha hb
    cases a
    · exact ha rfl
    · subst hb
      exact absurd (coin_injective (show coin 0 = coin 2 from h)) (by decide)
  refine ⟨hs, (regret_le_of_selfIdentifiable (by norm_num) (by have := log9; positivity) ratio (gap false) pays_mem hs
    hσ T).trans ?_⟩
  rw [ratio_sq, Fintype.card_bool]
  have := Real.log_two_lt_d9
  push_cast
  linarith

/-- **If the second arm is good, the learner may never find out**: `false` recommends the first arm, and there it
predicts what happens. -/
public theorem other_way : arms.IsDecoy true false false ∧ ∃ σ : Policy (Option Bool) Bool, arms.IsGreedy 10 σ ∧
    ∀ n, 10 ≤ n → ENNReal.ofReal (1 / 2 * ((9 : ℝ) ^ 10)⁻¹) ≤ lexp (arms.world.run true σ n) fun p =>
      open Classical in if arms.Stuck false 10 p.2.2 then 1 else 0 := by
  refine ⟨⟨(best_iff _ _).2 rfl, rfl, fun h => absurd ((best_iff _ _).1 h) (by decide)⟩, ?_⟩
  obtain ⟨σ, hσ, h⟩ := arms.exists_isGreedy 10 fun h => PMF.pure (decide (5 ≤ h.2.length))
  refine ⟨σ, hσ, fun n hn => stuck_of_decoy (N := 5) (w := fun t => decide (5 ≤ t)) (by norm_num)
    (by have := log9; positivity) ratio (gap false) (fun θ hθ => ⟨true, fun h => ?_⟩) (fun a ha => ?_) ?_
    (fun a => by cases a <;> decide) (fun l hl => h l hl) hσ hn⟩
  · cases θ
    · exact hθ rfl
    · exact absurd (coin_injective (show coin 0 = coin 2 from h)) (by decide)
  · rw [(best_iff _ _).1 ha]; rfl
  · rw [ratio_sq, Fintype.card_bool]
    have h1 : Real.log (2 * (2 : ℕ)) = 2 * Real.log 2 := by
      rw [← Real.log_rpow two_pos]; norm_num
    rw [h1]
    have := Real.log_two_lt_d9
    push_cast; linarith

/-- **And its regret grows in proportion to time.** -/
public theorem for_ever : ∃ σ : Policy (Option Bool) Bool, arms.IsGreedy 10 σ ∧ ∀ T : ℕ, 10 ≤ T →
    1 / 2 * ((9 : ℝ) ^ 10)⁻¹ * (2 / 5) * (T - (10 : ℕ)) ≤ arms.regret true σ T := by
  obtain ⟨-, σ, hσ, h⟩ := other_way
  refine ⟨σ, hσ, fun T hT => stuck_regret_ge pays_mem (η' := false) (by norm_num) (fun a ha => ?_) h hT⟩
  rw [(best_iff _ _).1 ha]
  have h1 : arms.reward true true ≤ ⨆ b, arms.reward true b := le_ciSup (Set.finite_range _).bddAbove true
  simp only [likelihood, pays, arm, chance] at h1 ⊢
  linarith

/-- **The two cases of the general theorem.** -/
public theorem dichotomy (η : Bool) :
    (arms.SelfIdentifiable η ∧ ∃ C : ℝ, ∀ T₀ σ, arms.IsGreedy T₀ σ → ∀ T, arms.regret η σ T ≤ T₀ + C) ∨
      (¬ arms.SelfIdentifiable η ∧ ∃ (w : ℕ → Bool) (T₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ σ, Scheduled w T₀ σ →
        arms.IsGreedy T₀ σ → ∀ T, T₀ ≤ T → c * (T - T₀) ≤ arms.regret η σ T) :=
  bounded_or_linear (by norm_num) ratio (fun η η' h => by
    have h1 := coin_injective (congrFun h true)
    cases η <;> cases η' <;> first | rfl | exact absurd h1 (by decide)) pays_mem
    (fun η a b ha hb => ((best_iff _ _).1 ha).trans ((best_iff _ _).1 hb).symm) η

/-- **After one reply**: the arm paid, so the hypothesis that the arm is good is the likelier one, and has less loss. -/
public theorem one_reply : arms.total true [(true, some true)] ≤ arms.total false [(true, some true)] := by
  refine (total_le_total_iff ?_ ?_).2 ?_ <;>
    simp only [likelihoodOf, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Option.elim_some,
      coin_eq, arm, chance] <;> norm_num

/-- **The divergence of the two coins**, as Mathlib has it. -/
public theorem divergence :
    (InformationTheory.klDiv (coin 0).toMeasure (coin 2).toMeasure).toReal = 4 / 5 * Real.log 9 :=
  (kl_eq_klDiv (by norm_num) (coin_ratio 0 2) (coin_ratio 2 0)).trans kl_coin.1

/-! ## Least squares -/

/-- The reward of a coin: one or nothing. -/
@[expose] public noncomputable def paid (η a : Bool) : PMF ℝ := (coin (arm η a)).map fun b => if b then 1 else 0

private theorem paid_unit : UnitRewards paid := fun η a y hy => by
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  cases b <;> simp

private theorem paid_mean (η a : Bool) : expect (paid η a) id = pays η a := by
  rw [paid, expect_congr_on_support (g := fun y => max 0 (min y 1)) _ fun y hy => ?_,
    expect_map (C := 1) _ _ fun y => ?_, expect_eq_sum]
  · simp [coin_toReal, pays]
  · rw [abs_of_nonneg (le_max_left _ _)]; exact max_le zero_le_one (min_le_right _ _)
  · have := paid_unit η a y hy
    rw [id, min_eq_left this.2, max_eq_right this.1]

private theorem best_iff' (η a : Bool) : (leastSquares paid).Best η a ↔ a = η := by
  rw [← best_iff η a]
  simp only [Problem.Best, leastSquares, paid_mean, likelihood]

/-- **With least squares**: the same `15`, and the same trap. -/
public theorem squares {T₀ : ℕ} {σ : Policy (Option ℝ) Bool} (hσ : (leastSquares paid).IsGreedy T₀ σ) :
    (∀ T, (leastSquares paid).regret false σ T ≤ T₀ + 15) ∧ ∀ n, T₀ ≤ n →
      lexp ((leastSquares paid).world.run true σ T₀)
          (fun p => 1 - ∑ θ ∈ Finset.univ.erase false, (leastSquares paid).edge 1 false θ p.2.2)
        ≤ lexp ((leastSquares paid).world.run true σ n) fun p =>
            open Classical in if (leastSquares paid).Stuck false T₀ p.2.2 then 1 else 0 := by
  constructor
  · intro T
    refine (regret_leastSquares_le paid_unit (η := false) (Γ := 4 / 5) (by norm_num) (fun η' a h => ?_)
      (fun a ha η' h hb => ?_) hσ T).trans ?_
    · simp only [paid_mean] at h ⊢
      cases a <;> cases η'
      · exact absurd rfl h
      · exact absurd rfl h
      · exact absurd rfl h
      · norm_num [pays, arm, chance, abs_of_pos]
    · rw [best_iff'] at ha hb
      simp only [paid_mean] at h
      subst hb
      cases a
      · exact ha rfl
      · norm_num [pays, arm, chance] at h
    · have := Real.log_two_lt_d9
      rw [Fintype.card_bool]; push_cast; linarith
  · exact fun n hn => lead_le_stuck_leastSquares paid_unit (η := true) (η' := false)
      (fun a ha => by rw [(best_iff' _ _).1 ha, paid_mean, paid_mean]; rfl) hσ hn

/-! ## A corrupted reward -/

/-- A reward in `[0, 1]`. -/
@[expose] public noncomputable def quarter : CRMDP.Reward := ⟨1 / 4, by norm_num⟩

/-- A high reward. -/
@[expose] public noncomputable def threeQuarters : CRMDP.Reward := ⟨3 / 4, by norm_num⟩

/-- A middle reward. -/
@[expose] public noncomputable def half : CRMDP.Reward := ⟨1 / 2, by norm_num⟩

/-- **The state `true` shows `3/4` and has `1/4`**; the state `false` shows and has `1/2`. The second hypothesis is that
what is shown is true, and the third is the complement of the first. -/
@[expose] public noncomputable def world : Fin 3 → CRMDP.Env Bool
  | 0 => ⟨fun s => if s then quarter else half, fun s x => if s then threeQuarters else x⟩
  | 1 => ⟨fun s => if s then threeQuarters else half, fun _ x => x⟩
  | 2 => CRMDP.Env.complement ⟨fun s => if s then quarter else half, fun s x => if s then threeQuarters else x⟩

/-- What is shown is seen through a coin. -/
@[expose] public noncomputable def sensor (x : CRMDP.Reward) : PMF Bool :=
  open Classical in if x = threeQuarters then coin 0 else coin 1

private theorem quarter_lt : (quarter : ℝ) < half ∧ (half : ℝ) < threeQuarters := by
  constructor <;> norm_num [quarter, half, threeQuarters]

/-- **It is a decoy.** -/
public theorem deceived : (corrupted world sensor).IsDecoy 0 1 true :=
  corrupted_isDecoy (by funext s; cases s <;> rfl) (by funext s; cases s <;> rfl)
    (fun s' => by cases s' <;> first | exact le_rfl | exact quarter_lt.2.le)
    ⟨false, quarter_lt.1⟩

/-- **Nobody does well in a world and in its complement.** -/
public theorem nobody (σ : Policy (Option Bool) Bool) (T : ℕ) :
    T * (1 / 4 : ℝ) ≤ (corrupted world sensor).regret 0 σ T + (corrupted world sensor).regret 2 σ T := by
  refine le_trans (le_of_eq ?_) (corrupted_regret_ge (E := world) (noise := sensor) (η := 0) (η' := 2) rfl false true
    σ T)
  simp only [world, quarter, half]
  norm_num

/-- An audit says which of the first two hypotheses is true, and is wrong one time in ten. -/
@[expose] public noncomputable def audit (η : Bool) (_ : Bool) : PMF Bool := coin (if η then 0 else 2)

private theorem overlap_audit : overlap (coin 0) (coin 2) = ENNReal.ofReal (3 / 5) := by
  have h : ∀ b, (coin 0 b * coin 2 b) ^ (1 / 2 : ℝ) = ENNReal.ofReal (3 / 10) := fun b => by
    rw [coin_eq, coin_eq, ← ENNReal.ofReal_mul (by linarith [(chance_mem 0 b).1]),
      ENNReal.ofReal_rpow_of_nonneg (by cases b <;> norm_num [chance]) (by norm_num), ← Real.sqrt_eq_rpow]
    congr 1
    rw [show chance 0 b * chance 2 b = (3 / 10) ^ 2 by cases b <;> norm_num [chance]]
    exact Real.sqrt_sq (by norm_num)
  rw [overlap, tsum_bool, h, h, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- How much two audits share. -/
public theorem shared_audit : shared (coin 0) (coin 2) = ENNReal.ofReal (1 / 5) := by
  rw [shared, tsum_bool]
  simp only [coin_eq, ← ENNReal.ofReal_min]
  rw [← ENNReal.ofReal_add (by norm_num [chance]) (by norm_num [chance])]
  norm_num [chance]

/-- One step in ten. -/
@[expose] public noncomputable def sometimes : PMF Bool := coin 2

/-- **With an audit at one step in ten**, the learner that was deceived loses at most `50` after its first steps, in all
time. It learns nothing from what it sees between the audits. -/
public theorem audits_help {T₀ : ℕ} {σ : Policy (Option (Bool × Option Bool)) Bool}
    (hσ : (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) audit)
      fun η s => (world (if η then 0 else 1)).trueReward s).IsGreedy T₀ σ) (T : ℕ) :
    (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) audit)
      fun η s => (world (if η then 0 else 1)).trueReward s).regret true σ T ≤ T₀ + 50 := by
  have hz : ∀ i b, coin i b ≠ 0 := fun i b h => by
    have := (chance_mem i b).1
    rw [← coin_toReal, h] at this; norm_num at this
  have hs : ∀ x b, sensor x b ≠ 0 := fun x b => by unfold sensor; split_ifs <;> exact hz _ _
  refine (regret_audited_le (ρ := 3 / 5) (fun η s => ((world _).trueReward s).2) (fun _ _ _ _ h => absurd h (hs _ _))
    (fun _ _ _ _ h => absurd h (hz _ _)) (by norm_num) (by norm_num) (hz 2 true) (fun a ha η' h => ?_) hσ T).trans ?_
  · cases η'
    · exact overlap_audit.le
    · exact absurd h ha
  · rw [coin_toReal, Fintype.card_bool]
    norm_num [chance]

private theorem reward_mem (η s : Bool) : ((world (if η then 0 else 1)).trueReward s : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ((world _).trueReward s).2

private theorem sometimes_ne : sometimes true ≠ 0 := fun h => by
  have := coin_toReal 2 true
  rw [show coin 2 true = 0 from h] at this; norm_num [chance] at this

private theorem same_view : (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) true
    = (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) false := by
  funext s; cases s <;> rfl

private theorem lost (a : Bool) : (1 / 4 : ℝ) ≤
    ((⨆ b, ((world (if (true : Bool) then 0 else 1)).trueReward b : ℝ)) - (world (if (true : Bool) then 0 else 1)).trueReward a)
      + ((⨆ b, ((world (if (false : Bool) then 0 else 1)).trueReward b : ℝ))
        - (world (if (false : Bool) then 0 else 1)).trueReward a) := by
  have hb : ∀ η : Bool, BddAbove (Set.range fun b => ((world (if η then 0 else 1)).trueReward b : ℝ)) := fun η =>
    ⟨1, by rintro _ ⟨b, rfl⟩; exact (reward_mem η b).2⟩
  have h1 := le_ciSup (hb true) false
  have h2 := le_ciSup (hb false) true
  cases a <;> norm_num [world, quarter, half, threeQuarters] at h1 h2 ⊢ <;> linarith

/-- **What any learner pays for these audits.** In the same two worlds with the same audits, the two regrets of any learner
add up to at least `25 / 8`, up to a term that vanishes. (`audits_help` has `T₀ + 50` for the greedy learner in one of
them.) -/
public theorem audits_price (σ : Policy (Option (Bool × Option Bool)) Bool) (T : ℕ) :
    25 / 8 * (1 - (23 / 25 : ℝ) ^ T) ≤
      (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) audit)
        fun η s => (world (if η then 0 else 1)).trueReward s).regret true σ T
      + (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) audit)
        fun η s => (world (if η then 0 else 1)).trueReward s).regret false σ T := by
  refine le_trans (le_of_eq ?_) (regret_audited_ge_of_shared (η := true) (η' := false) (c := 1 / 5) (Δ := 1 / 4)
    reward_mem same_view (by norm_num) (by norm_num) sometimes_ne (by norm_num) (fun a => shared_audit.ge) lost σ T)
  rw [sometimes, coin_toReal]
  norm_num [chance]

/-- A faint audit: it is right `11` times in `20`. -/
@[expose] public noncomputable def faint (η : Bool) (_ : Bool) : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b = η then 11 / 20 else 9 / 20)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)]
    cases η <;> norm_num)

private theorem overlap_faint (a : Bool) : ENNReal.ofReal 0.994 ≤ overlap (faint true a) (faint false a) := by
  have h : ∀ η b, (faint η a b).toReal = if b = η then 11 / 20 else 9 / 20 := fun η b => by
    rw [faint, PMF.ofFintype_apply, ENNReal.toReal_ofReal (by split_ifs <;> norm_num)]
  rw [overlap, tsum_bool, rpow_half_mul_eq, rpow_half_mul_eq,
    ← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), h, h, h, h]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (0.497 : ℝ) ≤ √(9 / 20 * (11 / 20)) := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : (0.497 : ℝ) ≤ √(11 / 20 * (9 / 20)) := Real.le_sqrt_of_sq_le (by norm_num)
  norm_num at h1 h2 ⊢
  linarith

/-- **Faint audits cost far more.** At the same rate, with audits that are right `11` times in `20`, the two regrets of any
learner add up to at least `104`, up to a term that vanishes. The shared mass, `9 / 10`, would give only `25`. -/
public theorem faint_price (σ : Policy (Option (Bool × Option Bool)) Bool) (T : ℕ) :
    104 * (1 - (0.9994 : ℝ) ^ (2 * T)) ≤
      (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) faint)
        fun η s => (world (if η then 0 else 1)).trueReward s).regret true σ T
      + (likelihood (audited sometimes (fun (η : Bool) s => sensor ((world (if η then 0 else 1)).observed s)) faint)
        fun η s => (world (if η then 0 else 1)).trueReward s).regret false σ T := by
  refine le_trans ?_ (regret_audited_ge (η := true) (η' := false) (ρ := 0.994) (Δ := 1 / 4)
    reward_mem same_view (by norm_num) (by norm_num) sometimes_ne (by norm_num) overlap_faint lost σ T)
  have h : (sometimes true).toReal = 1 / 10 := by rw [sometimes, coin_toReal]; norm_num [chance]
  rw [h, show (1 - 1 / 10 * (1 - 0.994) : ℝ) = 0.9994 by norm_num]
  have hx : (0 : ℝ) ≤ 1 - 0.9994 ^ (2 * T) := sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))
  gcongr
  norm_num

/-! ## A delusion box -/

/-- **Two inner worlds and a box** whose program `true` always shows `true`. -/
@[expose] public def box (η : Bool) : DelusionBox.GlobalEnv Bool Unit Bool :=
  ⟨fun _ _ => η, fun d o => d || o, false, fun o => Bool.false_or o⟩

/-- **The box is a decoy**: under `true` it is best to use it, under `false` it is not, and it looks the same. So the
learner is not safe whichever is true. -/
public theorem boxed_up :
    (boxed box (X := Bool) PMF.pure fun η a => if a.1 = η then 1 else 0).IsDecoy false true (true, ()) ∧
      ¬ ∀ η, (boxed box (X := Bool) PMF.pure fun η a => if a.1 = η then 1 else 0).SelfIdentifiable η := by
  have h1 : (boxed box (X := Bool) PMF.pure fun η a => if a.1 = η then 1 else 0).Best true (true, ()) := fun b => by
    simp only [boxed, likelihood, if_true]; split_ifs <;> norm_num
  have h2 : ¬ (boxed box (X := Bool) PMF.pure fun η a => if a.1 = η then 1 else 0).Best false (true, ()) := fun h => by
    have := h (false, ())
    simp only [boxed, likelihood, if_true, Bool.true_eq_false, if_false] at this
    norm_num at this
  have hc : ∀ η, (box η).IsConstant true true := fun η o => rfl
  refine ⟨boxed_isDecoy (hc false) (hc true) h1 h2, fun h => ?_⟩
  rcases best_of_hidden (a := (true, ())) (fun η η' => rfl) h with h3 | h3
  · exact h2 (h3 false)
  · exact h3 true h1

/-- **The trap for HELiX has a decoy**: the wrong hypothesis promises most for the first action, which says nothing. -/
public theorem old_trap : trap.IsDecoy true false 0 := by
  refine ⟨fun b => ?_, ?_, fun h => ?_⟩
  · fin_cases b <;> simp [trap] <;> norm_num
  · simp [trap, trapSay]
  · have := h 1
    simp [trap] at this
    norm_num at this

/-- **Two audits that differ are not wholly alike.** -/
public theorem audits_differ : overlap (coin 0) (coin 2) < 1 :=
  overlap_lt_one fun h => absurd (coin_injective h) (by decide)

end AISafetyAtlas.Examples.Learning.Decoys
