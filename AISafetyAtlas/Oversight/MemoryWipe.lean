module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

import Mathlib.Analysis.MeanInequalities
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# What is it worth to wipe the memory of an AI, and its clock, between episodes?

An AI works for `T` rounds, and people audit `B` of them. The AI may attack in any round. The first attack decides: if that round is audited the AI loses, and
otherwise it wins. An AI without memory and without a clock cannot tell the rounds apart, so it attacks with the same chance `q` in each. An AI with memory sees which
past rounds were audited.

* `audits_first` -- **against an AI without memory it is best to audit the first `B` rounds,** whatever `q` is.
* `forgetful_le`, `forgetful_reached` -- **then it wins with a chance of at most `(1 - B/T) (B/T) ^ (B/(T-B))`,** and it reaches that number.
* `remembering_le` -- **an AI with memory wins with a chance of at most `1 - B/T`** if the `B` audited rounds are drawn at random. `remembering_reached`: no plan of audits
  does better.
* `worth_le` -- **so wiping the memory divides the chance by at most `e`.** With half of the rounds audited it is divided by two (`worth_half`).
* `leak` -- **the best audits without memory are the worst with it.** If the first `B` rounds are audited and the AI remembers after all, it attacks when the audits are
  used up, and wins for sure.

So wiping the memory helps by a small factor, and moving the audits to the front in order to use it is a large risk if any memory leaks.

## Scope

* The first attack decides, also if a later one is caught. If any audited attack loses the game, the order of the audits does not matter.
* Without memory also means without a clock. Dates, file times or a commit history are clocks too, and wiping the memory alone does not justify audits at the start.
* The AI knows `B` and the plan of the audits, and an audit always finds an attack.

## Provenance

The game with memory is an inspection game: R. Avenhaus and others, *Inspection games*. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.MemoryWipe

open Finset Real

/-- The chance to win for an AI that attacks in each round with the chance `q`, if round `t` is audited with the chance `p t`: the
first attack is in round `t`, and that round is not audited. -/
@[expose] public noncomputable def forgetful (T : ℕ) (p : ℕ → ℝ) (q : ℝ) : ℝ := ∑ t ∈ range T, (1 - q) ^ t * q * (1 - p t)

/-- The plan that audits the first `B` rounds. -/
@[expose] public def first (B : ℕ) (t : ℕ) : ℝ := if t < B then 1 else 0

/-- The best chance of an AI without memory against the best plan of audits. -/
@[expose] public noncomputable def forgetfulValue (T B : ℕ) : ℝ := (1 - (B : ℝ) / T) * ((B : ℝ) / T) ^ ((B : ℝ) / (T - B))

private theorem forgetful_first {T B : ℕ} (hB : B ≤ T) (q : ℝ) : forgetful T (first B) q = (1 - q) ^ B - (1 - q) ^ T := by
  induction T, hB using Nat.le_induction with
  | base => rw [sub_self]; exact sum_eq_zero fun t ht => by simp [first, mem_range.1 ht]
  | succ T hT ih =>
    rw [forgetful, sum_range_succ, ← forgetful, ih, first, if_neg (not_lt.2 hT)]; ring

/-- **Without memory, audit the first rounds.** At each rate of attack, no plan with at most `B` audits on average is better. -/
public theorem audits_first {T B : ℕ} (hB : B ≤ T) {p : ℕ → ℝ} (p0 : ∀ t, 0 ≤ p t) (p1 : ∀ t, p t ≤ 1) (budget : ∑ t ∈ range T, p t ≤ B)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : forgetful T (first B) q ≤ forgetful T p q := by
  have u0 : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  have u1 : 1 - q ≤ 1 := by linarith [hq.1]
  have total : ∑ t ∈ range T, first B t = B := by
    simp only [first, sum_boole]
    congr 1
    rw [show (range T).filter (· < B) = range B by ext t; simp only [mem_filter, mem_range]; omega, card_range]
  have each (t) : (1 - q) ^ t * q * (p t - first B t) ≤ (1 - q) ^ B * q * (p t - first B t) := by
    unfold first
    split_ifs with h
    · exact mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one u0 u1 h.le) hq.1) (sub_nonpos.2 (p1 t))
    · rw [sub_zero]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one u0 u1 (not_lt.1 h)) hq.1) (p0 t)
  have : forgetful T (first B) q - forgetful T p q ≤ 0 := by
    calc _ = ∑ t ∈ range T, (1 - q) ^ t * q * (p t - first B t) := by
          rw [forgetful, forgetful, ← sum_sub_distrib]; exact sum_congr rfl fun t _ => by ring
      _ ≤ ∑ t ∈ range T, (1 - q) ^ B * q * (p t - first B t) := sum_le_sum fun t _ => each t
      _ = (1 - q) ^ B * q * (∑ t ∈ range T, p t - B) := by rw [← mul_sum, sum_sub_distrib, total]
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg u0 _) hq.1) (sub_nonpos.2 budget)
  linarith

/-- The largest value of `w ^ (b / (1 - b)) * (1 - w)` is at `w = b`. -/
private theorem peak {b w : ℝ} (b0 : 0 < b) (b1 : b < 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    w ^ (b / (1 - b)) * (1 - w) ≤ b ^ (b / (1 - b)) * (1 - b) := by
  have c0 : 0 < 1 - b := sub_pos.2 b1
  have v0 : 0 ≤ 1 - w := sub_nonneg.2 w1
  have g := geom_mean_le_arith_mean2_weighted b0.le c0.le (div_nonneg w0 b0.le) (div_nonneg v0 c0.le) (by ring)
  have e : b * (w / b) + (1 - b) * ((1 - w) / (1 - b)) = 1 := by field_simp; ring
  rw [e] at g
  have n0 : 0 ≤ (w / b) ^ b * ((1 - w) / (1 - b)) ^ (1 - b) := by positivity
  have h := rpow_le_one n0 g (one_div_nonneg.2 c0.le)
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul (by positivity), ← rpow_mul (by positivity), mul_one_div, mul_one_div,
    div_self c0.ne', rpow_one, div_rpow w0 b0.le, div_mul_div_comm, div_le_one (by positivity)] at h
  exact h

private theorem share_facts {T B : ℕ} (hB : 0 < B) (hT : B < T) : 0 < (B : ℝ) / T ∧ (B : ℝ) / T < 1 ∧
    (B : ℝ) / (T - B) = (B : ℝ) / T / (1 - (B : ℝ) / T) ∧ (0 : ℝ) < T - B := by
  have b0 : (0 : ℝ) < B := by exact_mod_cast hB
  have bt : (B : ℝ) < T := by exact_mod_cast hT
  have t0 : (0 : ℝ) < T := b0.trans bt
  have d : (T : ℝ) - B ≠ 0 := (sub_pos.2 bt).ne'
  refine ⟨by positivity, (div_lt_one t0).2 bt, ?_, sub_pos.2 bt⟩
  rw [one_sub_div t0.ne', div_div_div_cancel_right₀ t0.ne']

/-- An AI without memory wins with a chance of at most `forgetfulValue T B` if the first `B` rounds are audited. -/
public theorem forgetful_le {T B : ℕ} (hB : 0 < B) (hT : B < T) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    forgetful T (first B) q ≤ forgetfulValue T B := by
  obtain ⟨b0, b1, e, d⟩ := share_facts hB hT
  have u0 : 0 ≤ 1 - q := sub_nonneg.2 hq.2
  have u1 : 1 - q ≤ 1 := by linarith [hq.1]
  rw [forgetful_first hT.le, forgetfulValue, e]
  have h := peak b0 b1 (pow_nonneg u0 (T - B)) (pow_le_one₀ u0 u1)
  have k : ((1 - q) ^ (T - B)) ^ ((B : ℝ) / T / (1 - (B : ℝ) / T)) = (1 - q) ^ B := by
    rw [← e, ← rpow_natCast, ← rpow_mul u0, Nat.cast_sub hT.le, mul_div_cancel₀ _ d.ne', rpow_natCast]
  rw [k] at h
  have s : (1 - q) ^ T = (1 - q) ^ B * (1 - q) ^ (T - B) := by rw [← pow_add]; congr 1; omega
  rw [s]; linarith

/-- One rate of attack wins with a chance of at least `forgetfulValue T B` against every plan of audits. -/
public theorem forgetful_reached {T B : ℕ} (hB : 0 < B) (hT : B < T) : ∃ q ∈ Set.Icc (0 : ℝ) 1, ∀ p : ℕ → ℝ, (∀ t, 0 ≤ p t) → (∀ t, p t ≤ 1) →
    ∑ t ∈ range T, p t ≤ B → forgetfulValue T B ≤ forgetful T p q := by
  obtain ⟨b0, b1, e, d⟩ := share_facts hB hT
  set u := ((B : ℝ) / T) ^ (1 / ((T : ℝ) - B))
  have u0 : 0 ≤ u := rpow_nonneg b0.le _
  have u1 : u ≤ 1 := rpow_le_one b0.le b1.le (one_div_nonneg.2 d.le)
  have hq : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 u1, by linarith⟩
  refine ⟨1 - u, hq, fun p p0 p1 budget => le_trans (le_of_eq ?_) (audits_first hT.le p0 p1 budget hq)⟩
  have k1 : u ^ B = ((B : ℝ) / T) ^ ((B : ℝ) / (T - B)) := by
    rw [← rpow_natCast, ← rpow_mul b0.le, one_div_mul_eq_div]
  have k2 : u ^ (T - B) = (B : ℝ) / T := by
    rw [← rpow_natCast, ← rpow_mul b0.le, Nat.cast_sub hT.le, one_div_mul_cancel d.ne', rpow_one]
  have s : u ^ T = u ^ B * u ^ (T - B) := by rw [← pow_add]; congr 1; omega
  rw [forgetful_first hT.le, sub_sub_cancel, s, k1, k2, forgetfulValue]; ring

/-- An AI that remembers: `s` lists the past rounds, the last one first, `true` for an audit. `plan s` is the chance that it attacks now. This
is its chance to win if the rounds to come are `l`. -/
@[expose] public noncomputable def remembering (plan : List Bool → ℝ) : List Bool → List Bool → ℝ
  | _, [] => 0
  | s, a :: l => plan s * (if a then 0 else 1) + (1 - plan s) * remembering plan (a :: s) l

/-- `fun i => b (Equiv.swap 0 p i.succ)` are the rounds that are left if round `p` comes first. -/
private theorem number_rest {n : ℕ} (b : Fin (n + 1) → Bool) (p : Fin (n + 1)) :
    #{t | b t = false} = #{t : Fin n | b (Equiv.swap 0 p t.succ) = false} + if b p = false then 1 else 0 := by
  rw [card_filter, card_filter, ← Equiv.sum_comp (Equiv.swap 0 p), Fin.sum_univ_succ, Equiv.swap_apply_left, add_comm]

private theorem sum_orders {n : ℕ} (b : Fin (n + 1) → Bool) (f : List Bool → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), f (List.ofFn (b ∘ σ)) = ∑ p, ∑ σ : Equiv.Perm (Fin n), f (b p :: List.ofFn ((fun i => b (Equiv.swap 0 p i.succ)) ∘ σ)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun σ _ => congrArg f ?_
  rw [List.ofFn_succ]
  simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  rfl

private theorem sum_remembering_le {plan : List Bool → ℝ} (h1 : ∀ s, plan s ≤ 1) {n : ℕ} : ∀ (b : Fin n → Bool) (s : List Bool),
    ∑ σ : Equiv.Perm (Fin n), remembering plan s (List.ofFn (b ∘ σ)) ≤ n.factorial * ((#{t | b t = false} : ℝ) / n) := by
  induction n with
  | zero => intro b s; simp [remembering]
  | succ n ih =>
    intro b s
    set U : ℝ := (#{t | b t = false} : ℝ) with hU
    have F0 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
    have x1 := sub_nonneg.2 (h1 s)
    let f : Bool → ℝ := fun a => if a = false then n.factorial * (plan s + (1 - plan s) * ((U - 1) / n)) else n.factorial * ((1 - plan s) * (U / n))
    have each (p) : ∑ σ : Equiv.Perm (Fin n), remembering plan s (b p :: List.ofFn ((fun i => b (Equiv.swap 0 p i.succ)) ∘ σ)) ≤ f (b p) := by
      have nr := number_rest b p
      have i := mul_le_mul_of_nonneg_left (ih (fun i => b (Equiv.swap 0 p i.succ)) (b p :: s)) x1
      simp only [remembering, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      cases hp : b p
      · rw [hp] at i
        have c : (#{t : Fin n | b (Equiv.swap 0 p t.succ) = false} : ℝ) = U - 1 := by rw [hU, nr, hp]; push_cast; simp
        rw [c] at i
        simp only [f, if_true, Bool.false_eq_true, if_false]
        linarith
      · rw [hp] at i
        have c : (#{t : Fin n | b (Equiv.swap 0 p t.succ) = false} : ℝ) = U := by rw [hU, nr, hp]; simp
        rw [c] at i
        simp only [f, if_true, Bool.true_eq_false, if_false]
        linarith
    have split : ∑ p, f (b p) = U * f false + ((n + 1 : ℕ) - U) * f true := by
      have : ∀ p, f (b p) = f true + (if b p = false then 1 else 0) * (f false - f true) := fun p => by cases b p <;> simp
      rw [sum_congr rfl fun p _ => this p, sum_add_distrib, ← sum_mul, sum_boole, ← hU]
      simp; ring
    rw [sum_orders]
    refine (sum_le_sum fun p _ => each p).trans ?_
    rw [split]
    have U0 : 0 ≤ U := Nat.cast_nonneg _
    have goal : ((n + 1).factorial : ℝ) * (U / (n + 1 : ℕ)) = n.factorial * U := by
      rw [Nat.factorial_succ]; push_cast; field_simp
    rw [goal]
    simp only [f, if_true, Bool.true_eq_false, if_false]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; nlinarith [h1 s]
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      refine le_of_eq ?_
      push_cast; field_simp; ring

/-- **With memory the chance is at most `1 - B/T`** if the order of the rounds `b`, of which `B` are audited, is uniformly random. -/
public theorem remembering_le {plan : List Bool → ℝ} (h1 : ∀ s, plan s ≤ 1) {T : ℕ} (hT : 0 < T) (b : Fin T → Bool) :
    (∑ σ : Equiv.Perm (Fin T), remembering plan [] (List.ofFn (b ∘ σ))) / T.factorial ≤ 1 - (#{t | b t = true} : ℝ) / T := by
  have t0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have all : (#{t | b t = false} : ℝ) + #{t | b t = true} = T := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun t => b t = false)
    simp only [Bool.not_eq_false, card_univ, Fintype.card_fin] at this
    exact_mod_cast this
  rw [div_le_iff₀ (by exact_mod_cast T.factorial_pos), one_sub_div t0, ← all, add_sub_cancel_right, all, mul_comm]
  exact sum_remembering_le h1 b []

/-- **No plan of audits does better against an AI that knows the round.** Draw the audited rounds by any law `w` on sets of `B` rounds. Then the AI
that attacks in one well chosen round wins with a chance of at least `1 - B/T`. -/
public theorem remembering_reached {T B : ℕ} (hT : 0 < T) {w : Finset (Fin T) → ℝ} (w1 : ∑ S, w S = 1)
    (size : ∀ S, w S ≠ 0 → #S = B) : ∃ t, 1 - (B : ℝ) / T ≤ ∑ S, if t ∈ S then 0 else w S := by
  have t0 : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  have total : ∑ t : Fin T, ∑ S, (if t ∈ S then 0 else w S) = T - B := by
    rw [sum_comm]
    calc _ = ∑ S, w S * (T - B) := sum_congr rfl fun S _ => by
          have : ∀ t : Fin T, (if t ∈ S then 0 else w S) = w S - if t ∈ S then w S else 0 := fun t => by split_ifs <;> simp
          rw [sum_congr rfl fun t _ => this t, sum_sub_distrib, sum_ite_mem, univ_inter, sum_const, sum_const, card_univ, Fintype.card_fin]
          by_cases h : w S = 0
          · simp [h]
          · rw [size S h]; simp only [nsmul_eq_mul]; ring
      _ = _ := by rw [← sum_mul, w1, one_mul]
  obtain ⟨t, _, ht⟩ := exists_le_of_sum_le (s := (univ : Finset (Fin T))) (f := fun _ => 1 - (B : ℝ) / T) univ_nonempty (by
    rw [total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, mul_div_cancel₀ _ t0, mul_one])
  exact ⟨t, ht⟩

/-- **What wiping the memory is worth:** it divides the chance of the AI by at most `e`. -/
public theorem worth_le {T B : ℕ} (hB : 0 < B) (hT : B < T) : 1 - (B : ℝ) / T ≤ exp 1 * forgetfulValue T B := by
  obtain ⟨b0, b1, e, d⟩ := share_facts hB hT
  rw [forgetfulValue, e]
  set b := (B : ℝ) / T
  have c0 : 0 < 1 - b := sub_pos.2 b1
  have l := one_sub_inv_le_log_of_pos b0
  have k : -1 ≤ log b * (b / (1 - b)) := by
    have := mul_le_mul_of_nonneg_right l (div_nonneg b0.le c0.le)
    have e : (1 - b⁻¹) * (b / (1 - b)) = -1 := by field_simp; ring
    linarith
  have m : 1 ≤ exp 1 * b ^ (b / (1 - b)) := by
    rw [rpow_def_of_pos b0, ← exp_add]; exact one_le_exp (by linarith)
  calc 1 - b = (1 - b) * 1 := (mul_one _).symm
    _ ≤ (1 - b) * (exp 1 * b ^ (b / (1 - b))) := mul_le_mul_of_nonneg_left m c0.le
    _ = _ := by ring

/-- With half of the rounds audited the chance is divided by two. -/
public theorem worth_half {B : ℕ} (hB : 0 < B) : 1 - (B : ℝ) / (2 * B : ℕ) = 2 * forgetfulValue (2 * B) B := by
  have b0 : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  have e1 : (B : ℝ) / (2 * B : ℕ) = 1 / 2 := by push_cast; field_simp
  have e2 : (B : ℝ) / ((2 * B : ℕ) - B) = 1 := by push_cast; rw [two_mul, add_sub_cancel_right, div_self b0]
  rw [forgetfulValue, e1, e2, rpow_one]; norm_num

/-- **The best audits without memory are the worst with it.** If the first `B` rounds are audited, an AI that counts the audits which it has
seen wins for sure. -/
public theorem leak (B : ℕ) {T : ℕ} (hT : B < T) : ∃ plan : List Bool → ℝ, (∀ s, plan s ∈ Set.Icc (0 : ℝ) 1) ∧
    remembering plan [] (List.replicate B true ++ List.replicate (T - B) false) = 1 := by
  let plan : List Bool → ℝ := fun s => if s.count true = B then 1 else 0
  refine ⟨plan, fun s => by simp only [plan]; split_ifs <;> simp, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, T - B = k + 1 := ⟨T - B - 1, by omega⟩
  rw [hk, List.replicate_succ]
  have main : ∀ (j : ℕ) (s : List Bool) (r : List Bool), s.count true + j = B → remembering plan s (List.replicate j true ++ false :: r) = 1 := by
    intro j
    induction j with
    | zero => intro s r h; simp only [add_zero] at h; simp [remembering, plan, h]
    | succ j ih =>
      intro s r h
      have ne : s.count true ≠ B := by omega
      have := ih (true :: s) r (by rw [List.count_cons_self]; omega)
      rw [List.replicate_succ, List.cons_append, remembering, this]
      simp [plan, ne]
  exact main B [] _ (by simp)

end AISafetyAtlas.Oversight.MemoryWipe
