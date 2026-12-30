module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-!
# How high must the cap on AI liability be?

A lab saves `c` by a reckless release. A regulator sees a record (did the audit fail, was there a loss) and charges by it, at most `K`. The record `r` has the chance `g r` if the lab is
honest and `b r` if it is reckless. The charges must make recklessness not worth it, and an honest lab must not pay more than its surplus `S` on average, as it would leave otherwise.

* `charges_iff` -- **charges that do both exist, whatever the cap, exactly if some record is at least `1 + c / S` times as likely for a reckless lab.** If there is none, a higher cap does
  not help.
* `with_refund` -- **but a payment to the lab in advance does:** if each lab gets a sum back whatever the record is, for example the expected charges of an honest lab, charges can work for
  every audit that tells the two labs apart at all.
* `liability_iff` -- for an audit and a loss the record to look at is "failed and then a loss". Its ratio is the product of the two ratios, so audit and loss together can work where each
  alone cannot.
* `least_cap`, `charge_order` -- if there are such charges, there is a least cap, and **with it the records are charged in the order of their ratio**: no record is charged at all before each
  record with a higher ratio is charged in full.
* `cap_ge` -- a lower limit for the cap for each price `x` on the surplus.
* `example_cap`, `example_rich` -- an audit with 15 percent false alarms that misses 30 percent, and a loss chance of 1 or 10 percent, `c = 5`: the least cap is 580/21 = 27.6 with a surplus
  of 1 and 10000/1143 = 8.7 with a surplus of 2.

So the question "fines for failed audits or liability after a loss" has no general answer, as the order follows the ratios. A thin surplus of the honest lab can matter more than the choice
of the tool, and a refund removes this limit.

## Scope

* The lab is neutral to risk, can pay up to `K`, and there is one kind of recklessness whose chances are known. For several kinds see `AISafetyAtlas.Oversight.AllShortcuts`.
* The audit and the loss are independent, given what the lab does. Each lab is audited, and the audit costs nothing.
* The lab releases although it failed the audit. If a failed audit stops the release, the record "failed and then a loss" does not occur.
* A refund can draw in labs that only want the payment. This is not in the model.
* The loss to others is not part of the model: nothing is said about how much deterrence is right.

## Provenance

The order of charges is the lemma of Neyman and Pearson. Contracts with bounds on payments are studied by I. Jewitt, O. Kadan and J. Swinkels,
*Moral hazard with bounded payments*, Journal of Economic Theory 143, 2008 (read in the version of 2006). A short search found no statement of `charges_iff`; no novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.FineCap

open Finset

variable {R : Type*} [Fintype R]

/-- The charges `f` stay between 0 and the cap `K`, make recklessness not worth `c`, and cost an honest lab at most `S` on average. -/
@[expose] public def Charges (g b : R → ℝ) (c S K : ℝ) (f : R → ℝ) : Prop :=
  (∀ r, 0 ≤ f r ∧ f r ≤ K) ∧ c ≤ ∑ r, f r * (b r - g r) ∧ ∑ r, f r * g r ≤ S

/-- Some record is charged that is more likely for a reckless lab. -/
private theorem some_charge {g b : R → ℝ} {c S K : ℝ} (c0 : 0 < c) {f : R → ℝ} (hf : Charges g b c S K f) : ∃ r, 0 < f r ∧ g r < b r := by
  by_contra hn
  push Not at hn
  refine absurd (c0.trans_le hf.2.1) (not_lt.2 (sum_nonpos fun r _ => ?_))
  rcases (hf.1 r).1.eq_or_lt with h | h
  · rw [← h, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos h.le (sub_nonpos.2 (hn r h))

/-- **When charges can work at all.** The condition says `b r / g r ≥ 1 + c / S`. -/
public theorem charges_iff {g b : R → ℝ} (g0 : ∀ r, 0 ≤ g r) {c S : ℝ} (c0 : 0 < c) (S0 : 0 ≤ S) :
    (∃ K f, Charges g b c S K f) ↔ ∃ r, g r < b r ∧ c * g r ≤ S * (b r - g r) := by
  classical
  constructor
  · rintro ⟨K, f, hf⟩
    by_contra hn
    push Not at hn
    obtain ⟨s, s0, s1⟩ := some_charge c0 hf
    have nn : ∀ r ∈ (univ : Finset R), 0 ≤ f r * (c * g r - S * (b r - g r)) := fun r _ => by
      refine mul_nonneg (hf.1 r).1 ?_
      rcases lt_or_ge (g r) (b r) with h | h
      · linarith [hn r h]
      · nlinarith [mul_nonneg c0.le (g0 r), mul_nonneg S0 (sub_nonneg.2 h)]
    have pos := sum_pos' nn ⟨s, mem_univ s, mul_pos s0 (by linarith [hn s s1])⟩
    have e : ∑ r, f r * (c * g r - S * (b r - g r)) = c * ∑ r, f r * g r - S * ∑ r, f r * (b r - g r) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    rw [e] at pos
    nlinarith [mul_le_mul_of_nonneg_left hf.2.2 c0.le, mul_le_mul_of_nonneg_left hf.2.1 S0]
  · rintro ⟨r, h1, h2⟩
    have d : 0 < b r - g r := sub_pos.2 h1
    refine ⟨c / (b r - g r), fun s => if s = r then c / (b r - g r) else 0, fun s => ?_, ?_, ?_⟩
    · have : 0 ≤ c / (b r - g r) := by positivity
      dsimp only; split_ifs <;> constructor <;> linarith
    · simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]; rw [div_mul_cancel₀ _ d.ne']
    · simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]; rw [div_mul_eq_mul_div, div_le_iff₀ d]; exact h2

/-- **With a refund charges can always work.** A payment `R` for each lab does not change what recklessness costs, and an honest lab can then pay up to `S + R`. It is
enough that some record is more likely for a reckless lab. -/
public theorem with_refund {g b : R → ℝ} (g0 : ∀ r, 0 ≤ g r) {c S : ℝ} (c0 : 0 < c) (S0 : 0 ≤ S) {r : R} (tells : g r < b r) :
    ∃ refund ≥ 0, ∃ K f, Charges g b c (S + refund) K f := by
  have d : 0 < b r - g r := sub_pos.2 tells
  have p : 0 ≤ c * g r / (b r - g r) := div_nonneg (mul_nonneg c0.le (g0 r)) d.le
  refine ⟨_, p, (charges_iff g0 c0 (add_nonneg S0 p)).2 ⟨r, tells, ?_⟩⟩
  rw [add_mul, div_mul_cancel₀ _ d.ne']
  linarith [mul_nonneg S0 d.le]

/-- If some cap is enough, there is a least one. -/
public theorem least_cap {g b : R → ℝ} {c S : ℝ} (c0 : 0 < c) (some : ∃ K f, Charges g b c S K f) :
    ∃ K f, Charges g b c S K f ∧ ∀ K' f', Charges g b c S K' f' → K ≤ K' := by
  obtain ⟨K₀, f₀, h₀⟩ := some
  have nn : ∀ {K f}, Charges g b c S K f → 0 ≤ K := fun h => by
    obtain ⟨r, r0, -⟩ := some_charge c0 h
    exact r0.le.trans (h.1 r).2
  let A : Set (ℝ × (R → ℝ)) := (Set.Icc 0 K₀ ×ˢ Set.Icc (fun _ => 0) fun _ => K₀) ∩ {z | Charges g b c S z.1 z.2}
  have closed : IsClosed {z : ℝ × (R → ℝ) | Charges g b c S z.1 z.2} := by
    simp only [Charges, Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_iInter fun r => ?_).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
  have cA : IsCompact A := (isCompact_Icc.prod isCompact_Icc).inter_right closed
  have in_A : ∀ {K f}, Charges g b c S K f → K ≤ K₀ → (K, f) ∈ A := fun {K f} h le =>
    ⟨⟨⟨nn h, le⟩, fun r => (h.1 r).1, fun r => (h.1 r).2.trans le⟩, h⟩
  obtain ⟨z, hz, hmin⟩ := cA.exists_isMinOn ⟨_, in_A h₀ le_rfl⟩ continuous_fst.continuousOn
  refine ⟨z.1, z.2, hz.2, fun K' f' h => ?_⟩
  rcases le_total K' K₀ with le | le
  · exact hmin (in_A h le)
  · exact hz.1.1.2.trans le

/-- **The order of the charges at the least cap.** If the record `r` is not charged in full and `s` is charged, then the ratio of `r` is not above that
of `s`. -/
public theorem charge_order {g b : R → ℝ} (g0 : ∀ r, 0 ≤ g r) {c S K : ℝ} (c0 : 0 < c) {f : R → ℝ} (hf : Charges g b c S K f)
    (least : ∀ K' f', Charges g b c S K' f' → K ≤ K') {r s : R} (part : f r < K) (charged : 0 < f s) : b r * g s ≤ b s * g r := by
  classical
  by_contra hn
  push Not at hn
  have rs : r ≠ s := by rintro rfl; exact lt_irrefl _ hn
  have K0 : 0 < K := charged.trans_le (hf.1 s).2
  -- move a little of the charge from `s` to `r`, so that the honest lab pays the same
  obtain ⟨e, e0, e1, e2⟩ : ∃ e > 0, e * g s ≤ K - f r ∧ e * g r ≤ f s := by
    refine ⟨min ((K - f r) / (g s + 1)) (f s / (g r + 1)), lt_min (div_pos (by linarith) (by linarith [g0 s])) (div_pos charged (by linarith [g0 r])), ?_, ?_⟩
    · have := (le_div_iff₀ (by linarith [g0 s] : 0 < g s + 1)).1 (min_le_left ((K - f r) / (g s + 1)) (f s / (g r + 1)))
      have p : 0 ≤ min ((K - f r) / (g s + 1)) (f s / (g r + 1)) := le_min (div_nonneg (by linarith) (by linarith [g0 s])) (div_nonneg charged.le (by linarith [g0 r]))
      linarith
    · have := (le_div_iff₀ (by linarith [g0 r] : 0 < g r + 1)).1 (min_le_right ((K - f r) / (g s + 1)) (f s / (g r + 1)))
      have p : 0 ≤ min ((K - f r) / (g s + 1)) (f s / (g r + 1)) := le_min (div_nonneg (by linarith) (by linarith [g0 s])) (div_nonneg charged.le (by linarith [g0 r]))
      linarith
  let f' : R → ℝ := fun t => f t + (if t = r then e * g s else 0) - if t = s then e * g r else 0
  have total : ∀ w : R → ℝ, ∑ t, f' t * w t = ∑ t, f t * w t + e * (g s * w r - g r * w s) := fun w => by
    simp only [f', sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, if_true]; ring
  have box : ∀ t, 0 ≤ f' t ∧ f' t ≤ K := fun t => by
    have h := hf.1 t
    have n1 := mul_nonneg e0.le (g0 s)
    have n2 := mul_nonneg e0.le (g0 r)
    simp only [f']
    by_cases h1 : t = r
    · rw [if_pos h1, if_neg (h1 ▸ rs)]; rw [h1] at h ⊢; constructor <;> linarith
    · rw [if_neg h1]
      split_ifs with h2
      · rw [h2] at h ⊢; constructor <;> linarith
      · constructor <;> linarith
  have gain : 0 < e * (b r * g s - b s * g r) := mul_pos e0 (sub_pos.2 hn)
  have more : c + e * (b r * g s - b s * g r) ≤ ∑ t, f' t * (b t - g t) := by rw [total]; linarith [hf.2.1]
  have same : ∑ t, f' t * g t ≤ S := by rw [total]; linarith [hf.2.2]
  -- now recklessness is deterred by more than `c`, so all charges can be scaled down
  set d := e * (b r * g s - b s * g r)
  have q0 : 0 ≤ c / (c + d) := by positivity
  have q1 : c / (c + d) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have scale : ∀ w : R → ℝ, ∑ t, c / (c + d) * f' t * w t = c / (c + d) * ∑ t, f' t * w t := fun w => by
    rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
  have pay : 0 ≤ ∑ t, f' t * g t := sum_nonneg fun t _ => mul_nonneg (box t).1 (g0 t)
  have := least (c / (c + d) * K) (fun t => c / (c + d) * f' t) ⟨fun t => ⟨mul_nonneg q0 (box t).1, mul_le_mul_of_nonneg_left (box t).2 q0⟩, by
    rw [scale]
    calc c = c / (c + d) * (c + d) := (div_mul_cancel₀ _ (by linarith)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left more q0, by
    rw [scale]; nlinarith⟩
  nlinarith

/-- A lower limit for the cap, for each price `x` on the surplus of the honest lab. -/
public theorem cap_ge {g b : R → ℝ} {c S K : ℝ} {f : R → ℝ} (hf : Charges g b c S K f) {x : ℝ} (x0 : 0 ≤ x) :
    c - x * S ≤ K * ∑ r, max 0 (b r - (1 + x) * g r) := by
  calc c - x * S ≤ ∑ r, f r * (b r - g r) - x * ∑ r, f r * g r := sub_le_sub hf.2.1 (mul_le_mul_of_nonneg_left hf.2.2 x0)
    _ = ∑ r, f r * (b r - (1 + x) * g r) := by rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun r _ => by ring
    _ ≤ ∑ r, K * max 0 (b r - (1 + x) * g r) := sum_le_sum fun r _ =>
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) (hf.1 r).1).trans (mul_le_mul_of_nonneg_right (hf.1 r).2 (le_max_left 0 _))
    _ = _ := by rw [mul_sum]

/-- The chances of the records (audit failed, loss), if the audit fails with the chance `a` and a loss has the chance `p`. -/
@[expose] public def law (a p : ℝ) (r : Bool × Bool) : ℝ := (if r.1 then a else 1 - a) * if r.2 then p else 1 - p

/-- **An audit and a loss.** The honest lab fails with the chance `a` and has a loss with the chance `p`, the reckless one with `a'` and `q`. Charges can work
exactly if they can with a charge on "failed and then a loss" alone. -/
public theorem liability_iff {a a' p q c S : ℝ} (a0 : 0 < a) (aa : a ≤ a') (a1 : a' < 1) (p0 : 0 < p) (pq : p ≤ q) (q1 : q < 1) (c0 : 0 < c) (S0 : 0 ≤ S) :
    (∃ K f, Charges (law a p) (law a' q) c S K f) ↔ c * (a * p) ≤ S * (a' * q - a * p) := by
  have fac : ∀ {u v : ℝ}, 0 < u → u ≤ v → v < 1 → ∀ i : Bool, 0 < (if i then u else 1 - u) ∧ (if i then v else 1 - v) * u ≤ v * (if i then u else 1 - u) ∧
      0 ≤ (if i then v else 1 - v) := fun u0 uv v1 i => by
    cases i
    · simp only [Bool.false_eq_true, if_false]; refine ⟨?_, ?_, ?_⟩ <;> nlinarith
    · simp only [if_true]; refine ⟨u0, le_rfl, ?_⟩; linarith
  have pos : ∀ r, 0 < law a p r := fun r => mul_pos (fac a0 aa a1 r.1).1 (fac p0 pq q1 r.2).1
  have best : ∀ r, law a' q r * (a * p) ≤ a' * q * law a p r := fun r => by
    obtain ⟨u1, u2, u3⟩ := fac a0 aa a1 r.1
    obtain ⟨v1, v2, v3⟩ := fac p0 pq q1 r.2
    calc _ = ((if r.1 then a' else 1 - a') * a) * ((if r.2 then q else 1 - q) * p) := by rw [law]; ring
      _ ≤ (a' * if r.1 then a else 1 - a) * (q * if r.2 then p else 1 - p) :=
          mul_le_mul u2 v2 (mul_nonneg v3 p0.le) (mul_nonneg (a0.le.trans aa) u1.le)
      _ = _ := by rw [law]; ring
  have ap : 0 < a * p := mul_pos a0 p0
  rw [charges_iff (fun r => (pos r).le) c0 S0]
  constructor
  · rintro ⟨r, -, h⟩
    refine le_of_mul_le_mul_right ?_ (pos r)
    calc _ = a * p * (c * law a p r) := by ring
      _ ≤ a * p * (S * (law a' q r - law a p r)) := mul_le_mul_of_nonneg_left h ap.le
      _ = S * (law a' q r * (a * p) - a * p * law a p r) := by ring
      _ ≤ S * (a' * q * law a p r - a * p * law a p r) := mul_le_mul_of_nonneg_left (sub_le_sub_right (best r) _) S0
      _ = _ := by ring
  · intro h
    have : 0 < a' * q - a * p := by
      by_contra hn
      nlinarith [mul_pos c0 ap, mul_nonneg S0 (neg_nonneg.2 (not_lt.1 hn))]
    exact ⟨(true, true), by simp only [law, if_true]; linarith, by simp only [law, if_true]; exact h⟩

/-- The example with a surplus of 1. -/
public theorem example_cap : (∃ f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 (580 / 21) f) ∧
    ∀ K f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 1 K f → 580 / 21 ≤ K := by
  refine ⟨⟨fun r => if r.1 then (if r.2 then 580 / 21 else 1220 / 189) else 0, fun r => ?_, ?_, ?_⟩, fun K f h => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false]; norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false]; norm_num
  · have := cap_ge h (x := 107 / 33) (by norm_num)
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false] at this
    norm_num at this
    linarith

/-- The same example with a surplus of 2. -/
public theorem example_rich : (∃ f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 2 (10000 / 1143) f) ∧
    ∀ K f, Charges (law (15 / 100) (1 / 100)) (law (70 / 100) (10 / 100)) 5 2 K f → 10000 / 1143 ≤ K := by
  refine ⟨⟨fun r => if r.1 then 10000 / 1143 else if r.2 then 10000 / 1143 else 0, fun r => ?_, ?_, ?_⟩, fun K f h => ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false]; norm_num
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false]; norm_num
  · have := cap_ge h (x := 0) le_rfl
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, law, if_true, Bool.false_eq_true, if_false] at this
    norm_num at this
    linarith

end AISafetyAtlas.Oversight.FineCap
