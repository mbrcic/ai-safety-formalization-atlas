module

public import AISafetyAtlas.Knowledge
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Tactic

/-!
# How many logs may be missing in an outside audit of an AI system?

An auditor reads the logs of `n` uses of an AI system. A safe system fails in the share `p₀` of the uses, an unsafe one in the share `p₁ > p₀`. Some logs are missing, and the auditor sees
which. An honest lab loses logs at random. A lab with an unsafe system chooses what is missing. What counts is

`d = p₁ - p₀ - m (1 - p₀)`, where `m` is the share of missing logs.

* `invisible_iff` -- **an unsafe lab can look exactly like an honest one if and only if `d ≤ 0`,** that is, if honest labs lose at least the share `(p₁ - p₀) / (1 - p₀)`. Then no number of
  logs helps, as long as nothing is known about the gaps (`same_verdict`).
* `rule_works` -- **below this limit a simple rule works against every way to hide,** also if the lab sees all logs before it chooses: alarm if the share of failures among the logs that are shown
  is above `level`. Both errors are at most `exp (-n d² / (16 p₁))`.
* `unsafe_knowable_iff` -- the same as a statement about `Knowledge.Knowable`: whether the lab is unsafe can be known from the chances of what the logs show if and only if `d > 0`.
* `gaps_tell` -- **the gaps give the lab away:** an unsafe lab that looks exactly like an honest one has the share `p₀ + (p₁ - p₀) / m` of failures among its missing logs, and not `p₀`.
* `needs_many` -- a lab that hides failures only is told apart from an honest one by any rule at most as well as `A² ≤ B C ^ n`, with `C = 1 + d² / ((1 - m) p₀ (1 - p₀))`. Here `A` is the
  chance of a right alarm and `B` of a false one. So the number of logs has to grow like `1 / d²` near the limit.

The limit is set by the difference of the failure rates that the audit has to see, and for rare failures it is small. To tell 1% from 5%, an audit is worthless from about 4.04% missing logs on,
although almost 96% of all logs are there, unless somebody looks into the gaps. An audit contract should name a limit for missing logs well below `p₁ - p₀`, and count a lab above it as
failed. The limit has to be clearly above what honest labs lose on average: with thousands of logs, a lab that loses 1% on average is above 1% about half of the time. If honest labs cannot stay below
it, better logging has to come before more auditing.

A cheap way out is to look into the gaps. For 1% against 5%, an unsafe lab that cannot be seen from its logs has 81% failures among the missing logs if 5% are missing, and 41% if 10% are. So
a second copy of the logs that the lab does not control, for example at the customer or the cloud provider, is worth more than many more logs. A gap that cannot be recovered must then count
against the lab.

## Scope

* A missing log is seen as missing. If uses can be left out without a trace, the auditor does not know `n`, and a limit on the share cannot be checked.
* Logs that are shown are true. If a lab can also change them, less is enough to deceive.
* Uses are independent with the same failure rate, and a log says without error if the use was a failure.
* In `rule_works` the honest lab loses any logs that do not depend on what they say, at most the share `m`. In `invisible_iff` and `needs_many` each log is lost with the chance `m`, so the share is
  `m` only on average. The two bounds are for slightly different labs and do not meet exactly.
* The constant 16 is not the best one, and `needs_many` is far from sharp. For 1% against 5% with 1% missing the two give 2646 and 33 logs.

## Provenance

Worst cases over what is missing are the subject of partial identification (C. Manski); Causalean has Manski bounds in Lean (`Causalean.PO.ID.Partial.Manski`). A test of a
failure rate that holds for every choice of the missing records, if their number is bounded, is Proposition 1 of J. F. R. Mukiza, *Intact but Incomplete* (2026, doi:10.5281/zenodo.25540856);
`rule_works` is a test of this kind for two rates, with explicit errors. The proofs use exponential moments and the inequality of Cauchy and Schwarz. Added here: the share of missing logs from
which on a lab with an unsafe system can look exactly like an honest one that loses logs at random (search record NC-018 in `docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Oversight.MissingLogs

open Finset

/-- What the auditor sees of one use: a failure, a success, or a gap. A failure is hidden with the chance `h₁`, a success with the chance `h₀`. -/
@[expose] public def seen (p h₁ h₀ : ℝ) : Option Bool → ℝ
  | some true => p * (1 - h₁)
  | some false => (1 - p) * (1 - h₀)
  | none => p * h₁ + (1 - p) * h₀

/-- The chance of an alarm, if the rule `φ` gives an alarm with the chance `φ z` for the logs `z`. -/
@[expose] public noncomputable def alarmChance {n : ℕ} (law : Option Bool → ℝ) (φ : (Fin n → Option Bool) → ℝ) : ℝ := ∑ z, (∏ i, law (z i)) * φ z

/-- The chance of the event `E` for `n` uses with the failure rate `p`. -/
@[expose] public noncomputable def pr {n : ℕ} (p : ℝ) (E : (Fin n → Bool) → Prop) : ℝ := ∑ x, @ite ℝ (E x) (Classical.propDecidable _) (∏ i, if x i then p else 1 - p) 0

/-- The limit for the share of failures among the logs that are shown. -/
@[expose] public noncomputable def level (p₀ p₁ m : ℝ) : ℝ := (p₀ + (p₁ - m) / (1 - m)) / 2

/-- **When an unsafe lab is invisible.** -/
public theorem invisible_iff {p₀ p₁ m : ℝ} (p0 : 0 ≤ p₀) (p01 : p₀ < p₁) (p1 : p₁ ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    (∃ h₁ h₀, 0 ≤ h₁ ∧ h₁ ≤ 1 ∧ 0 ≤ h₀ ∧ h₀ ≤ 1 ∧ seen p₁ h₁ h₀ = seen p₀ m m) ↔ p₁ - p₀ ≤ m * (1 - p₀) := by
  have q0 : 0 < p₁ := p0.trans_lt p01
  constructor
  · rintro ⟨h₁, h₀, -, -, a, -, e⟩
    have e1 : (1 - p₁) * (1 - h₀) = (1 - p₀) * (1 - m) := congrFun e (some false)
    nlinarith [mul_nonneg (sub_nonneg.2 p1) a]
  · intro d
    have k0 : 0 ≤ p₀ * (1 - m) := mul_nonneg p0 (by linarith)
    have k1 : 0 ≤ (1 - p₀) * (1 - m) := mul_nonneg (by linarith) (by linarith)
    have k2 : (1 - p₀) * (1 - m) ≤ 1 - p₁ := by linarith
    have e1 : p₁ * (p₀ * (1 - m) / p₁) = p₀ * (1 - m) := mul_div_cancel₀ _ q0.ne'
    have e0 : (1 - p₁) * ((1 - p₀) * (1 - m) / (1 - p₁)) = (1 - p₀) * (1 - m) := by
      by_cases z : 1 - p₁ = 0
      · rw [z] at k2 ⊢; linarith
      · exact mul_div_cancel₀ _ z
    refine ⟨1 - p₀ * (1 - m) / p₁, 1 - (1 - p₀) * (1 - m) / (1 - p₁), sub_nonneg.2 ((div_le_one q0).2 (by nlinarith)), by linarith [div_nonneg k0 q0.le],
      sub_nonneg.2 (div_le_one_of_le₀ k2 (by linarith)), by linarith [div_nonneg k1 (sub_nonneg.2 p1)], funext fun z => ?_⟩
    rcases z with _ | _ | _ <;> simp only [seen] <;> linarith

/-- **What an audit can know.** The lab is honest and loses the share `m` (`none`), or it is unsafe and hides failures with the chance `h.1` and successes with the chance `h.2`. From the
chances of what the auditor sees it is `Knowable` which of the two it is, exactly if the share of missing logs is below the limit. -/
public theorem unsafe_knowable_iff {p₀ p₁ m : ℝ} (p0 : 0 ≤ p₀) (p01 : p₀ < p₁) (p1 : p₁ ≤ 1) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
    Knowledge.Knowable (fun w : Option {h : ℝ × ℝ // (0 ≤ h.1 ∧ h.1 ≤ 1) ∧ 0 ≤ h.2 ∧ h.2 ≤ 1} => w.elim (seen p₀ m m) fun h => seen p₁ h.1.1 h.1.2) (fun w => w.isSome) ↔
      m * (1 - p₀) < p₁ - p₀ := by
  rw [Knowledge.knowable_iff_no_collision, ← not_le, ← invisible_iff p0 p01 p1 m0 m1]
  constructor
  · rintro H ⟨h₁, h₀, a, b, c, d, same⟩
    exact absurd (H (some ⟨(h₁, h₀), ⟨a, b⟩, c, d⟩) none same) (by simp)
  · rintro no (_ | ⟨h, ⟨a, b⟩, c, d⟩) (_ | ⟨h', ⟨a', b'⟩, c', d'⟩) same
    · rfl
    · exact absurd ⟨h'.1, h'.2, a', b', c', d', same.symm⟩ no
    · exact absurd ⟨h.1, h.2, a, b, c, d, same⟩ no
    · rfl

/-- **The gaps give the lab away.** If an unsafe lab looks exactly like an honest one that loses the share `m`, the share of failures among its missing logs is `p₀ + (p₁ - p₀) / m`. -/
public theorem gaps_tell {p₀ p₁ m h₁ h₀ : ℝ} (m0 : 0 < m) (same : seen p₁ h₁ h₀ = seen p₀ m m) : p₁ * h₁ / seen p₁ h₁ h₀ none = p₀ + (p₁ - p₀) / m := by
  have e1 : p₁ * (1 - h₁) = p₀ * (1 - m) := congrFun same (some true)
  have e2 : seen p₁ h₁ h₀ none = m := by rw [same]; simp only [seen]; ring
  rw [e2]; field_simp; linarith

/-- Then each rule gives the same verdict for both labs, for any number of logs. -/
public theorem same_verdict {p₀ p₁ m h₁ h₀ : ℝ} (same : seen p₁ h₁ h₀ = seen p₀ m m) {n : ℕ} (φ : (Fin n → Option Bool) → ℝ) :
    alarmChance (seen p₁ h₁ h₀) φ = alarmChance (seen p₀ m m) φ := by rw [same]

/-- The exponential moment of the number of failures in `S`. -/
private theorem moment {n : ℕ} (p l : ℝ) (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) * Real.exp (l * #{i ∈ S | x i = true}) = (1 + p * (Real.exp l - 1)) ^ #S := by
  have e : ∀ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) * Real.exp (l * #{i ∈ S | x i = true}) =
      ∏ i, ((if x i then p else 1 - p) * if i ∈ S then (if x i then Real.exp l else 1) else 1) := fun x => by
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, ← prod_filter, prod_const, ← Real.exp_nat_mul, mul_comm l]
  rw [sum_congr rfl fun x _ => e x, ← Fintype.piFinset_univ,
    ← prod_univ_sum (fun _ => univ) fun i (b : Bool) => (if b then p else 1 - p) * if i ∈ S then (if b then Real.exp l else 1) else 1]
  have f : ∀ i, ∑ b : Bool, ((if b then p else 1 - p) * if i ∈ S then (if b then Real.exp l else 1) else 1) = if i ∈ S then 1 + p * (Real.exp l - 1) else 1 := fun i => by
    rw [Fintype.sum_bool]
    by_cases h : i ∈ S
    · simp only [h, if_true, Bool.false_eq_true, if_false]; ring
    · simp only [h, if_true, Bool.false_eq_true, if_false]; ring
  rw [prod_congr rfl fun i _ => f i, prod_ite_mem, univ_inter, prod_const]

/-- An event in which the number of failures in `S` is far from its mean is rare. -/
private theorem rare {n : ℕ} {p l r : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (l1 : |l| ≤ 1) (S : Finset (Fin n)) {E : (Fin n → Bool) → Prop}
    (h : ∀ x, E x → r ≤ l * #{i ∈ S | x i = true}) : pr p E ≤ Real.exp (#S * (p * (l + l ^ 2)) - r) := by
  have w0 : ∀ x : Fin n → Bool, 0 ≤ ∏ i, if x i then p else 1 - p := fun x => prod_nonneg fun i _ => by split_ifs <;> linarith
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le l1)).2
  have base : 1 + p * (Real.exp l - 1) ≤ Real.exp (p * (l + l ^ 2)) := by
    have := Real.add_one_le_exp (p * (l + l ^ 2))
    nlinarith [mul_le_mul_of_nonneg_left b p0]
  have base0 : 0 ≤ 1 + p * (Real.exp l - 1) := by nlinarith [mul_nonneg p0 (Real.exp_pos l).le]
  calc pr p E ≤ ∑ x : Fin n → Bool, (∏ i, if x i then p else 1 - p) * Real.exp (l * #{i ∈ S | x i = true}) * Real.exp (-r) := sum_le_sum fun x _ => by
        split_ifs with hx
        · rw [mul_assoc, ← Real.exp_add]
          exact le_mul_of_one_le_right (w0 x) (Real.one_le_exp (by linarith [h x hx]))
        · exact mul_nonneg (mul_nonneg (w0 x) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = (1 + p * (Real.exp l - 1)) ^ #S * Real.exp (-r) := by rw [← sum_mul, moment]
    _ ≤ Real.exp (p * (l + l ^ 2)) ^ #S * Real.exp (-r) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ base0 base _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add, sub_eq_add_neg]

/-- **A rule that works against every way to hide.** `S` are the logs that an honest lab shows, and `shown x` those that an unsafe lab shows if the uses went as in `x`. -/
public theorem rule_works {n : ℕ} {p₀ p₁ m : ℝ} (p0 : 0 ≤ p₀) (p01 : p₀ < p₁) (p1 : p₁ ≤ 1) (m0 : 0 ≤ m) (d0 : m * (1 - p₀) < p₁ - p₀) :
    (∀ S : Finset (Fin n), (1 - m) * n ≤ #S → pr p₀ (fun x => level p₀ p₁ m * #S < #{i ∈ S | x i = true}) ≤ Real.exp (-(n * (p₁ - p₀ - m * (1 - p₀)) ^ 2 / (16 * p₁)))) ∧
    ∀ shown : (Fin n → Bool) → Finset (Fin n), (∀ x, (1 - m) * n ≤ #(shown x)) →
      pr p₁ (fun x => ¬ level p₀ p₁ m * #(shown x) < #{i ∈ shown x | x i = true}) ≤ Real.exp (-(n * (p₁ - p₀ - m * (1 - p₀)) ^ 2 / (16 * p₁))) := by
  have q0 : 0 < p₁ := p0.trans_lt p01
  have m1 : 0 < 1 - m := by
    by_contra hn
    nlinarith
  set d := p₁ - p₀ - m * (1 - p₀) with hd
  have dpos : 0 < d := by linarith
  have c1 : (1 - m) * (level p₀ p₁ m - p₀) = d / 2 := by
    have h : (1 - m) * ((p₁ - m) / (1 - m)) = p₁ - m := mul_div_cancel₀ _ m1.ne'
    rw [level, hd]; linear_combination h / 2
  generalize level p₀ p₁ m = c at c1 ⊢
  have cp : 0 < c - p₀ := by
    by_contra hn
    nlinarith
  have dp : d ≤ p₁ := by nlinarith [mul_nonneg m0 (sub_nonneg.2 (p01.le.trans p1))]
  have c2 : c - p₀ ≤ p₁ := by
    have : (1 - m) * (c - p₀) ≤ (1 - m) * (p₁ / 2) := by rw [c1, hd]; nlinarith [mul_nonneg m0 (sub_nonneg.2 p1), mul_nonneg m0 p0]
    linarith [le_of_mul_le_mul_left this m1]
  have c3 : c ≤ 1 := by
    have : (1 - m) * (c - p₀) ≤ (1 - m) * (1 - p₀) := by rw [c1, hd]; nlinarith
    linarith [le_of_mul_le_mul_left this m1]
  constructor
  · intro S hS
    obtain ⟨t, rfl⟩ : ∃ t, c = p₀ + t := ⟨c - p₀, by ring⟩
    rw [add_sub_cancel_left] at cp c1 c2
    have l1 : |t / (2 * p₁)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    refine (rare (l := t / (2 * p₁)) (r := t / (2 * p₁) * ((p₀ + t) * #S)) p0 (p01.le.trans p1) l1 S fun x hx => mul_le_mul_of_nonneg_left hx.le (by positivity)).trans (Real.exp_le_exp.2 ?_)
    have s0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
    have e : (#S : ℝ) * (p₀ * (t / (2 * p₁) + (t / (2 * p₁)) ^ 2)) - t / (2 * p₁) * ((p₀ + t) * #S) = -(#S * (t ^ 2 / (2 * p₁) - p₀ * (t / (2 * p₁)) ^ 2)) := by
      field_simp; ring
    have k : t ^ 2 / (4 * p₁) ≤ t ^ 2 / (2 * p₁) - p₀ * (t / (2 * p₁)) ^ 2 := by
      have k1 : p₀ * (t / (2 * p₁)) ^ 2 ≤ p₁ * (t / (2 * p₁)) ^ 2 := mul_le_mul_of_nonneg_right p01.le (sq_nonneg _)
      have k2 : p₁ * (t / (2 * p₁)) ^ 2 = t ^ 2 / (4 * p₁) := by field_simp; ring
      have k3 : t ^ 2 / (2 * p₁) = 2 * (t ^ 2 / (4 * p₁)) := by field_simp; ring
      linarith
    have n1 : n * d ^ 2 / (16 * p₁) ≤ #S * (t ^ 2 / (4 * p₁)) := by
      have d2 : d = 2 * ((1 - m) * t) := by linarith
      have a : (n : ℝ) * ((1 - m) * t) ^ 2 ≤ #S * t ^ 2 := by
        have a1 := mul_le_mul_of_nonneg_right hS (sq_nonneg t)
        have a2 : 0 ≤ (n : ℝ) * (1 - m) * t ^ 2 * m := by positivity
        nlinarith
      rw [d2, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right a q0.le]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left k s0]
  · intro shown hs
    have l1 : |-(d / (4 * p₁))| ≤ 1 := by
      rw [abs_neg, abs_of_pos (by positivity), div_le_one (by positivity)]; linarith
    refine (rare (l := -(d / (4 * p₁))) (r := -(d / (4 * p₁)) * (n * (p₁ - d / 2))) q0.le p1 l1 univ fun x hx => ?_).trans (Real.exp_le_exp.2 (le_of_eq ?_))
    · -- the lab can hide at most the share `m`, so there are few failures in all
      have a1 : #{i ∈ (univ : Finset (Fin n)) | x i = true} ≤ #{i ∈ shown x | x i = true} + #(shown x)ᶜ := by
        refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
        by_cases hi' : i ∈ shown x
        · exact mem_union_left _ (mem_filter.2 ⟨hi', (mem_filter.1 hi).2⟩)
        · exact mem_union_right _ (mem_compl.2 hi')
      have a2 : (#(shown x) : ℝ) + #(shown x)ᶜ = n := by exact_mod_cast (card_add_card_compl (shown x)).trans (Fintype.card_fin n)
      have a3 : (#{i ∈ (univ : Finset (Fin n)) | x i = true} : ℝ) ≤ #{i ∈ shown x | x i = true} + #(shown x)ᶜ := by exact_mod_cast a1
      have a4 := mul_le_mul_of_nonneg_left (hs x) (sub_nonneg.2 c3)
      have a5 : (1 - c) * ((1 - m) * n) = n * (1 - p₁ + d / 2) := by
        have : (1 - c) * (1 - m) = 1 - p₁ + d / 2 := by linarith
        rw [← mul_assoc, this, mul_comm]
      refine mul_le_mul_of_nonpos_left ?_ (neg_nonpos.2 (by positivity))
      linarith [not_lt.1 hx]
    · rw [card_univ, Fintype.card_fin]; field_simp; ring

/-- **A floor for every rule.** The unsafe lab hides the share `m` of all logs, all of them failures. -/
public theorem needs_many {n : ℕ} {p₀ p₁ m : ℝ} (p0 : 0 < p₀) (p01 : p₀ < p₁) (p1 : p₁ ≤ 1) (m0 : 0 ≤ m) (d0 : m * (1 - p₀) ≤ p₁ - p₀) {φ : (Fin n → Option Bool) → ℝ}
    (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) :
    alarmChance (seen p₁ (m / p₁) 0) φ ^ 2 ≤ alarmChance (seen p₀ m m) φ * (1 + (p₁ - p₀ - m * (1 - p₀)) ^ 2 / ((1 - m) * (p₀ * (1 - p₀)))) ^ n := by
  have q0 : 0 < p₁ := p0.trans p01
  have q2 : 0 < 1 - p₀ := by linarith
  have m1 : m ≤ 1 := by
    by_contra hn
    nlinarith
  rcases m1.eq_or_lt with rfl | m1
  · -- all logs are missing
    have e1 : p₁ = 1 := by linarith
    have e : seen p₁ (1 / p₁) 0 = seen p₀ 1 1 := by
      funext z; rcases z with _ | _ | _ <;> simp [seen, e1]
    have B1 : alarmChance (seen p₀ 1 1) φ ≤ 1 := by
      calc _ ≤ ∑ z : Fin n → Option Bool, ∏ i, seen p₀ 1 1 (z i) := sum_le_sum fun z _ =>
            mul_le_of_le_one_right (prod_nonneg fun i _ => by rcases z i with _ | _ | _ <;> simp [seen]) (h1 z)
        _ = 1 := by rw [← Fintype.sum_pow]; simp [Fintype.sum_option, seen]
    have B0 : 0 ≤ alarmChance (seen p₀ 1 1) φ := sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun i _ => by rcases z i with _ | _ | _ <;> simp [seen]) (h0 z)
    rw [e]; simp only [sub_self, zero_mul, div_zero, add_zero, one_pow, mul_one]
    nlinarith
  have m2 : 0 < 1 - m := sub_pos.2 m1
  let P := seen p₁ (m / p₁) 0
  let Q := seen p₀ m m
  let R : Option Bool → ℝ
    | some true => (p₁ - m) ^ 2 / (p₀ * (1 - m))
    | some false => (1 - p₁) ^ 2 / ((1 - p₀) * (1 - m))
    | none => m
  have Q0 : ∀ o, 0 ≤ Q o := fun o => by
    rcases o with _ | _ | _
    · change 0 ≤ p₀ * m + (1 - p₀) * m; positivity
    · change 0 ≤ (1 - p₀) * (1 - m); positivity
    · change 0 ≤ p₀ * (1 - m); positivity
  have R0 : ∀ o, 0 ≤ R o := fun o => by rcases o with _ | _ | _ <;> simp only [R] <;> positivity
  have cell : ∀ o, P o ^ 2 = Q o * R o := fun o => by
    rcases o with _ | _ | _ <;> simp only [P, Q, R, seen] <;> field_simp <;> ring
  have total : ∑ z : Fin n → Option Bool, ∏ i, R (z i) = (1 + (p₁ - p₀ - m * (1 - p₀)) ^ 2 / ((1 - m) * (p₀ * (1 - p₀)))) ^ n := by
    rw [← Fintype.sum_pow]
    congr 1
    rw [Fintype.sum_option, Fintype.sum_bool]
    simp only [R]
    field_simp; ring
  calc alarmChance P φ ^ 2 ≤ (∑ z, (∏ i, Q (z i)) * φ z) * ∑ z, (∏ i, R (z i)) * φ z :=
        sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => mul_nonneg (prod_nonneg fun i _ => Q0 _) (h0 z)) (fun z _ => mul_nonneg (prod_nonneg fun i _ => R0 _) (h0 z))
          fun z _ => by
            have : (∏ i, P (z i)) ^ 2 = (∏ i, Q (z i)) * ∏ i, R (z i) := by rw [← prod_pow, ← prod_mul_distrib]; exact prod_congr rfl fun i _ => cell _
            rw [mul_pow, this]; exact le_of_eq (by ring)
    _ ≤ (∑ z, (∏ i, Q (z i)) * φ z) * ∑ z, ∏ i, R (z i) := mul_le_mul_of_nonneg_left
        (sum_le_sum fun z _ => mul_le_of_le_one_right (prod_nonneg fun i _ => R0 _) (h1 z)) (sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun i _ => Q0 _) (h0 z))
    _ = _ := by rw [total]; rfl

end AISafetyAtlas.Oversight.MissingLogs
