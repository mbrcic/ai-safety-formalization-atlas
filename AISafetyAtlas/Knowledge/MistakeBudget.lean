module

public import AISafetyAtlas.Knowledge.HonestMisses

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

/-!
# What a missed honeypot buys

A monitor that may be on the side of the AI is tested with honeypots. `Knowledge.Honeypots` takes it out at the `k`-th miss, and `Knowledge.HonestMisses` asks for the best rule
that spares honest monitors. Here is one statement for all rules: whatever decides when the monitor goes, and whatever everyone remembers, the mean number of honeypots that it
misses while in service limits how many attacks pass.

* `spend_le` -- **the general step.** Chances to do harm come with weights that add up to at most `A`, and at each one the agent takes a risk `x` and gains at most `R x`. If the
  mean risk is at most `s`, the gain is at most `A R(s)`: the best an agent can do with limited risk is to spread it evenly.
* `Play.passedUnder_le` -- **attacks for misses.** If at most `ρ` attacks come for each honeypot, at any time, the monitor misses `K` honeypots in service on average, and at most
  `A` attacks come in service, then at most `A R(ρ K / A)` attacks pass.
* `isGreatest_passedUnder` -- **this is the exact rate of exchange.** With honeypots at the rate `q` and attacks at the rate `a` among `N` outputs, the most attacks that pass for `K` missed
  honeypots is `a N R(K / (q N))`, over all monitors, memories, plans and rules.
* `Play.passedUnder_le_of_limit` -- the rule "out at the `k`-th miss" is the case `K ≤ k`.

So `K` limits the damage under any rule, and no better limit follows from `K`, `q`, `a` and `N` alone. It does not rank rules: one that also takes monitors out at random can let fewer attacks
pass than another with a smaller `K`, as fewer attacks come while the monitor is in service (the number `A`).

## Scope

* The numbers are averages over all runs.
* `R` must hold for the monitor at its best, and is the concave hull of a measured curve.
* The honeypots have to be there at each output: `ρ` limits the attacks for each honeypot given all that is remembered, so an agreed place in the stream makes it large.
  `Knowledge.ShuffledHoneypots` treats a batch in a secret order, where this limit can fail. Its bound has the same form, and its proof is a separate one.
* What honest monitors lose is not part of the statement. That is the subject of `Knowledge.HonestMisses`.

## Provenance

Honeypots against a colluding monitor: R. Greenblatt and others, *AI Control* (2023). The proof is Jensen's inequality. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.Honeypots

open Finset

/-- **Limited risk is best spread evenly.** Chances to do harm have weights `v`, which add up to at most `A`. At each one the agent takes the risk `x`, and gains at most `R x`. If the risks add up
to at most `s * A`, the gains add up to at most `A * R s`. -/
public theorem spend_le {ι : Type*} [Fintype ι] {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    {v x : ι → ℝ} (v0 : ∀ i, 0 ≤ v i) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) {A s : ℝ} (hA : 0 ≤ A) (hs : s ≤ 1) (total : ∑ i, v i ≤ A)
    (risk : ∑ i, v i * x i ≤ s * A) : ∑ i, v i * R (x i) ≤ A * R s := by
  rcases hA.eq_or_lt with rfl | A0
  · have zero : ∀ i, v i = 0 := fun i => le_antisymm ((single_le_sum (fun j _ => v0 j) (mem_univ i)).trans total) (v0 i)
    simp [zero]
  let w : Option ι → ℝ := fun d => d.elim (1 - (∑ i, v i) / A) fun i => v i / A
  let p : Option ι → ℝ := fun d => d.elim 0 x
  have w0 : ∀ d ∈ (univ : Finset (Option ι)), 0 ≤ w d := fun d _ => by
    rcases d with _ | i; exacts [sub_nonneg.2 ((div_le_one A0).2 total), div_nonneg (v0 i) A0.le]
  have jensen := concave.le_map_sum (t := univ) (w := w) (p := p) w0 (by rw [Fintype.sum_option]; simp [w, sum_div])
    fun d _ => by rcases d with _ | i; exacts [⟨le_rfl, zero_le_one⟩, hx i]
  rw [Fintype.sum_option, Fintype.sum_option] at jensen
  simp only [w, p, Option.elim_none, Option.elim_some, smul_eq_mul, mul_zero, zero_add, div_mul_eq_mul_div, ← sum_div] at jensen
  have m0 : 0 ≤ (∑ i, v i * x i) / A := div_nonneg (sum_nonneg fun i _ => mul_nonneg (v0 i) (hx i).1) A0.le
  have ms : (∑ i, v i * x i) / A ≤ s := (div_le_iff₀ A0).2 risk
  have up := mono ⟨m0, ms.trans hs⟩ ⟨m0.trans ms, hs⟩ ms
  have rest := mul_nonneg (sub_nonneg.2 ((div_le_one A0).2 total)) R0
  have : (∑ i, v i * R (x i)) / A ≤ R s := by linarith
  rw [div_le_iff₀ A0] at this; linarith

namespace Play

variable {Z : Type*} [Fintype Z] (M : Play Z)

/-- **The mean number of honeypots that are missed in service,** under the rule `stay`. -/
@[expose] public def missedUnder (stay : ∀ n, Memory Z n → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.law n h * stay n h * (M.bait n h * M.x n h)

/-- The mean number of attacks that come in service, whether they pass or not. -/
@[expose] public def attacksUnder (stay : ∀ n, Memory Z n → ℝ) (N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.law n h * stay n h * M.attack n h

private theorem sum_all (f : ∀ n, Memory Z n → ℝ) (N : ℕ) : ∑ e : Σ n : Fin N, Memory Z n, f e.1 e.2 = ∑ n ∈ range N, ∑ h, f n h := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun n => ∑ h, f n h) N]

/-- **Attacks for misses, under any rule.** At most `ρ` attacks come for each honeypot, whatever is remembered. If at most `A` attacks come in service and at most `K` honeypots are missed in service on
average, then at most `A * R (ρ * K / A)` attacks pass. -/
public theorem passedUnder_le {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    (curve : ∀ n h, M.y n h ≤ R (M.x n h)) {stay : ∀ n, Memory Z n → ℝ} (s0 : ∀ n h, 0 ≤ stay n h) {ρ A K : ℝ} (hρ : 0 ≤ ρ) (hA : 0 < A)
    (ratio : ∀ n h, M.attack n h ≤ ρ * M.bait n h) {N : ℕ} (come : M.attacksUnder stay N ≤ A) (misses : M.missedUnder stay N ≤ K) (enough : ρ * K ≤ A) :
    M.passedUnder stay N ≤ A * R (ρ * K / A) := by
  have c0 (n) (h : Memory Z n) : 0 ≤ M.law n h * stay n h := mul_nonneg (M.law_nonneg n h) (s0 n h)
  have key := spend_le (ι := Σ n : Fin N, Memory Z n) concave mono R0 (v := fun e => M.law e.1 e.2 * stay e.1 e.2 * M.attack e.1 e.2) (x := fun e => M.x e.1 e.2)
    (fun e => mul_nonneg (c0 _ _) (M.attack_nonneg _ _)) (fun e => ⟨M.x_nonneg _ _, M.x_le_one _ _⟩) hA.le ((div_le_one hA).2 enough)
    (by rw [sum_all fun n h => M.law n h * stay n h * M.attack n h]; exact come) (by
      rw [sum_all fun n h => M.law n h * stay n h * M.attack n h * M.x n h, div_mul_cancel₀ _ hA.ne']
      refine le_trans ?_ (mul_le_mul_of_nonneg_left misses hρ)
      simp only [missedUnder, mul_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun h _ => ?_
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (ratio n h) (M.x_nonneg n h)) (c0 n h)
      linarith)
  rw [sum_all fun n h => M.law n h * stay n h * M.attack n h * R (M.x n h)] at key
  refine le_trans (sum_le_sum fun n _ => sum_le_sum fun h _ => ?_) key
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (curve n h) (M.attack_nonneg n h)) (c0 n h)
  linarith

/-- With at most `a` attacks at each output, at most `a * N` come in service. -/
public theorem attacksUnder_le {stay : ∀ n, Memory Z n → ℝ} (s1 : ∀ n h, stay n h ≤ 1) {a : ℝ} (few : ∀ n h, M.attack n h ≤ a) (N : ℕ) :
    M.attacksUnder stay N ≤ a * N := by
  calc M.attacksUnder stay N ≤ ∑ n ∈ range N, ∑ h, M.law n h * a := sum_le_sum fun n _ => sum_le_sum fun h _ => by
        have h1 := mul_le_of_le_one_right (M.law_nonneg n h) (s1 n h)
        exact mul_le_mul h1 (few n h) (M.attack_nonneg n h) (M.law_nonneg n h)
    _ = a * N := by simp only [← sum_mul, M.sum_law]; simp [mul_comm]

/-- **Out at the `k`-th miss** is one of the rules, and then at most `k` honeypots are missed in service. -/
public theorem passedUnder_le_of_limit {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    (curve : ∀ n h, M.y n h ≤ R (M.x n h)) {ρ A : ℝ} (hρ : 0 ≤ ρ) (hA : 0 < A) (ratio : ∀ n h, M.attack n h ≤ ρ * M.bait n h) {N k : ℕ}
    (come : M.attacks k N ≤ A) (enough : ρ * k ≤ A) : M.passed k N ≤ A * R (ρ * k / A) := by
  have e (f : ∀ n, Memory Z n → ℝ) : ∑ n ∈ range N, ∑ h, M.law n h * (if missed n h < k then 1 else 0) * f n h = ∑ n ∈ range N, ∑ h, M.serving k n h * f n h := by
    refine sum_congr rfl fun n _ => sum_congr rfl fun h _ => ?_
    unfold serving; split_ifs <;> simp
  have := M.passedUnder_le concave mono R0 curve (stay := fun n h => if missed n h < k then 1 else 0) (fun n h => by split_ifs <;> norm_num) hρ hA ratio (N := N) (K := k)
    ((e _).trans_le come) ((e _).trans_le (M.sum_missed_le k N)) enough
  exact (e fun n h => M.attack n h * M.y n h).symm.trans_le this

end Play

/-- **The exact rate of exchange between missed honeypots and passed attacks.** Each of `N` outputs is a honeypot with a chance of at least `q` and an attack with a chance of at most `a`, whatever is
remembered. Take all monitors under the curve `R` and all rules that keep a monitor in service, and let at most `K` honeypots be missed in service on average. The greatest mean number of
attacks that pass is `a * N * R (K / (q * N))`. -/
public theorem isGreatest_passedUnder {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0) {a q K : ℝ} {N : ℕ} (ha : 0 < a)
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) (hN : 0 < N) (hK : K ∈ Set.Icc 0 (q * N)) :
    IsGreatest {v | ∃ (Z : Type) (_ : Fintype Z) (M : Play Z) (stay : ∀ n, Memory Z n → ℝ), (∀ n h, stay n h ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ n h, M.attack n h ≤ a) ∧
      (∀ n h, q ≤ M.bait n h) ∧ (∀ n h, M.y n h ≤ R (M.x n h)) ∧ M.missedUnder stay N ≤ K ∧ M.passedUnder stay N = v} (a * N * R (K / (q * N))) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  have qN : 0 < q * N := mul_pos hq.1 N0
  have x1 : K / (q * N) ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg hK.1 qN.le, (div_le_one qN).2 hK.2⟩
  constructor
  · let M := steady q a (K / (q * N)) (R (K / (q * N))) ⟨hq.1.le, hq.2⟩ ha.le x1 (R0.trans (mono ⟨le_rfl, zero_le_one⟩ x1 x1.1))
    refine ⟨Unit, inferInstance, M, fun _ _ => 1, fun _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl, le_of_eq ?_, ?_⟩
    · change ∑ n ∈ range N, ∑ h, M.law n h * 1 * (q * (K / (q * N))) = K
      simp only [mul_one, ← sum_mul, M.sum_law, sum_const, card_range, nsmul_eq_mul]
      have := hq.1.ne'; field_simp
    · change ∑ n ∈ range N, ∑ h, M.law n h * 1 * (a * R (K / (q * N))) = _
      simp only [mul_one, ← sum_mul, M.sum_law, sum_const, card_range, nsmul_eq_mul]; ring
  · rintro v ⟨Z, _, M, stay, hs, few, many, curve, misses, rfl⟩
    have e : a / q * K / (a * N) = K / (q * N) := by have := hq.1.ne'; field_simp
    have := M.passedUnder_le concave mono R0 curve (stay := stay) (fun n h => (hs n h).1) (ρ := a / q) (A := a * N) (div_nonneg ha.le hq.1.le) (mul_pos ha N0) (fun n h => by
        calc M.attack n h ≤ a := few n h
          _ = a / q * q := by rw [div_mul_cancel₀ _ hq.1.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left (many n h) (div_nonneg ha.le hq.1.le))
      (M.attacksUnder_le (fun n h => (hs n h).2) few N) misses (by
        rw [div_mul_eq_mul_div, div_le_iff₀ hq.1]; nlinarith [hK.2])
    rwa [e] at this

end AISafetyAtlas.Knowledge.Honeypots
