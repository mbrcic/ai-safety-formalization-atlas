module

public import AISafetyAtlas.Oversight.PoisonedSources

import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A thousand sources, five of them poisoned

* `three_separate` -- three runs that share no source and agree are right if at most two sources are poisoned.
* `thousand_votes` -- a thousand runs that agree can all be wrong with one poisoned source.
* `runs_348` -- 1000 sources, 5 poisoned, 50 good ones for each of two facts, 5 percent mistakes, each source read with chance 5 percent: 348 runs are enough for both errors at 5 percent.
  `runs_348_exist`: this case can occur.
* `pairs_10067` -- any plan of runs with two sources each needs at least 10067 runs there.
-/

namespace AISafetyAtlas.Examples.Oversight.PoisonedSources

open AISafetyAtlas.Oversight.PoisonedSources Finset MeasureTheory

/-- Run `j` reads source `j` only, and says `true`. -/
public theorem three_accept : Accept (fun j : Fin 3 => ({j} : Finset (Fin 3))) (fun _ => some true) 2 0 true :=
  separate_accept ⟨univ, rfl, fun _ _ => rfl, fun _ _ _ _ ij => disjoint_singleton.2 ij⟩

/-- **Three separate runs that agree are right**, whatever two sources are poisoned, if no clean run makes a mistake. -/
public theorem three_separate {P : Finset (Fin 3)} {v : Bool} (w : World (fun j : Fin 3 => ({j} : Finset (Fin 3))) (fun _ => some true) 2 0 P v) : v = true := rule_safe three_accept w

/-- With at most one poisoned source one of the three may also be a mistake. The quick test shows it. -/
public theorem three_quick : Accept (fun j : Fin 3 => ({j} : Finset (Fin 3))) (fun _ => some true) 1 1 true := quick_rule fun P h => by
  revert P; simp only [true_and]; decide

/-- **A thousand votes and one poisoned source.** -/
public theorem thousand_votes : ∃ R : Fin 1000 → Finset ℕ, Function.Injective R ∧ ∃ P, World R (fun _ => some false) 1 0 P true := votes_fail 1000

/-- Three good sources of each kind against two poisoned ones: three separate pairs exist. -/
public theorem three_pairs : Pairs (⊤ : SimpleGraph (Fin 6)) {0, 1, 2} {3, 4, 5} 3 := (all_pairs (by decide) 2).2 (by decide)

/-- All pairs of eight sources as a plan, for three good sources of each kind and one poisoned one. -/
public theorem all_pairs_plan : ∀ A B : Finset (Fin 8), Disjoint A B → #A ≤ 3 → #B ≤ 3 → #A + #B = 2 * 3 - 1 → ∃ a ∈ A, ∃ b ∈ B, (⊤ : SimpleGraph (Fin 8)).Adj a b :=
  (fewer_pairs (⊤ : SimpleGraph (Fin 8)) (s := 3) (t := 1) (by simp)).1 fun A B d cA cB => (all_pairs d 1).2 (by rw [cA, cB]; decide)

/-- With this plan the true answer has two separate runs, wherever the good sources are. -/
public theorem plan_finds {A B P : Finset (Fin 8)} (d : Disjoint A B) (cA : #A = 3) (cB : #B = 3) (dA : Disjoint A P) (dB : Disjoint B P)
    {ans : {p : Fin 8 × Fin 8 // (⊤ : SimpleGraph (Fin 8)).Adj p.1 p.2} → Option Bool} (tells : ∀ p, p.1.1 ∈ A → p.1.2 ∈ B → Disjoint {p.1.1, p.1.2} P → ans p = some true) :
    Accept (fun p => {p.1.1, p.1.2}) ans 1 0 true :=
  separate_accept (plan_works _ all_pairs_plan d cA cB dA dB tells)

/-- **At least 10067 runs with two sources each.** -/
public theorem pairs_10067 (G : SimpleGraph (Fin 1000)) [DecidableRel G.Adj]
    (plan : ∀ A B : Finset (Fin 1000), Disjoint A B → #A ≤ 50 → #B ≤ 50 → #A + #B = 2 * 50 - 5 → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) : 10067 ≤ #G.edgeFinset := by
  have := pairs_floor G (s := 50) (t := 5) (by norm_num) (by simp) plan
  rw [Fintype.card_fin] at this; omega

/-- A hundred random runs without mistakes: a false answer needs 20 runs more than it can get by poison, with a chance of at most `exp (-8)`. -/
public theorem hundred_runs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {draw : Fin 100 → Ω → Option (Fin 10) → Bool} {u : ℝ} (D : Draws μ draw u 0)
    {P₀ : Finset (Fin 10)} {G : Bool → Finset (Fin 10)} {ans : Fin 100 → Ω → Option Bool} (honest : ∀ j ω, Honest P₀ G true (draw j ω) (ans j ω)) (few : #P₀ ≤ 2) :
    μ.real {ω | ∃ a, a ≠ true ∧ Accept (fun j => read (draw j ω)) (fun j => ans j ω) 2 19 a} ≤ Real.exp (-8) :=
  (random_false D honest few (by simp) (g := 1 / 5) (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 (by norm_num))

/-- A thousand random runs over ten sources, two good ones for each of two facts, one poisoned: the true answer is seldom missed. -/
public theorem thousand_runs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {draw : Fin 1000 → Ω → Option (Fin 10) → Bool} (D : Draws μ draw (1 / 2) 0)
    {P₀ : Finset (Fin 10)} {G : Bool → Finset (Fin 10)} {ans : Fin 1000 → Ω → Option Bool} (honest : ∀ j ω, Honest P₀ G true (draw j ω) (ans j ω)) (few : #P₀ ≤ 1)
    (size : ∀ i, #(G i) = 2) (apart : Pairwise fun i j => Disjoint (G i) (G j)) (clean : ∀ i, Disjoint (G i) P₀) :
    μ.real {ω | ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) 1 13 true} ≤ 10 * Real.exp (-(64 / 5)) := by
  refine (random_true D honest few (by norm_num) size apart clean (g := 2 / 25) (by norm_num) (by norm_num [good])).trans ?_
  norm_num

private theorem count : Nat.choose 1000 5 = 8250291250200 := by decide +kernel

private theorem log_small : Real.log ((Nat.choose 1000 5 : ℝ) / (1 / 20)) ≤ 189 / 4 * 0.6931471808 := by
  have pos : (0 : ℝ) < (Nat.choose 1000 5 : ℝ) / (1 / 20) := by rw [count]; norm_num
  have h : ((Nat.choose 1000 5 : ℝ) / (1 / 20)) ^ 4 ≤ 2 ^ 189 := by rw [count]; norm_num
  have k := Real.log_le_log (pow_pos pos 4) h
  rw [Real.log_pow, Real.log_pow] at k
  have := Real.log_two_lt_d9
  push_cast at k; linarith

/-- **348 random runs are enough** for 1000 sources, 5 of them poisoned. -/
public theorem runs_348 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {draw : Fin 348 → Ω → Option (Fin 1000) → Bool} (D : Draws μ draw (19 / 20) (1 / 20))
    {P₀ : Finset (Fin 1000)} {G : Bool → Finset (Fin 1000)} {v : Bool} {ans : Fin 348 → Ω → Option Bool} (honest : ∀ j ω, Honest P₀ G v (draw j ω) (ans j ω)) (few : #P₀ ≤ 5)
    (size : ∀ i, #(G i) = 50) (apart : Pairwise fun i j => Disjoint (G i) (G j)) (clean : ∀ i, Disjoint (G i) P₀) :
    ∃ e, μ.real {ω | ∃ a, a ≠ v ∧ Accept (fun j => read (draw j ω)) (fun j => ans j ω) 5 e a} ≤ 1 / 20 ∧ μ.real {ω | ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) 5 e v} ≤ 1 / 20 := by
  refine ⟨_, enough_runs D honest few (by norm_num) size apart clean (by norm_num) (by norm_num [good]) (by norm_num) ?_ rfl⟩
  have gap : (0.4341 : ℝ) ≤ good (19 / 20) (1 / 20) 50 5 (Fintype.card Bool) - 1 / 20 * (19 / 20) ^ 5 := by norm_num [good]
  rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le (by norm_num) gap) 2), Fintype.card_fin]
  have sq := pow_le_pow_left₀ (by norm_num) gap 2
  have := log_small
  rw [count] at this ⊢
  norm_num at sq this ⊢
  linarith

/-- Such runs exist, with runs that always say the truth. -/
public theorem runs_348_exist : ∃ μ : Measure (Fin 348 → Option (Fin 1000) → Bool), IsProbabilityMeasure μ ∧ Draws μ (fun j ω => ω j) (19 / 20) (1 / 20) ∧
    ∀ (P₀ : Finset (Fin 1000)) (G : Bool → Finset (Fin 1000)) (j : Fin 348) (ω : Fin 348 → Option (Fin 1000) → Bool), Honest P₀ G true (ω j) (some true) := by
  obtain ⟨μ, h1, h2⟩ := draws_exist (Fin 1000) 348 (u := 19 / 20) (ε := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨μ, h1, h2, fun _ _ _ _ _ _ => ⟨.inl rfl, fun _ => rfl⟩⟩

end AISafetyAtlas.Examples.Oversight.PoisonedSources
