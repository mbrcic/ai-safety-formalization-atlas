module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Real.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Does a limit on each message limit how far an honest AI can steer a person?

A person holds the belief `p` that a claim is true, and acts once it is at least `t`. An AI wants the action. It never lies, but it chooses which evidence to show, and
the person updates by Bayes' rule. Such evidence can move the belief in any way that keeps its mean (`honest_evidence`). Which rule protects the person over many sessions?

* `steers_le` -- without lies the chance of the action is at most `p / t`, for any number of sessions.
* `gradual_reached`, `no_protection` -- **a limit on each message protects only for a while.** If no session may move the belief by more than `ε`, the AI still comes as
  close to `p / t` as it likes. After `n` sessions at most `(p (t - p) / ε² + 2) / n` is missing.
* `floor_le`, `floor_reached` -- **a limit on the total does protect.** If the belief may never fall below `f`, the chance is at most `(p - f) / (t - f)`, for any number
  of sessions, and one message reaches this. With both limits it is the floor that counts in the long run.

With a belief of 30 percent and an action at 50 percent, the AI gets the action at most 60 percent of the time. A limit of one point per session delays this and does
not lower it. So an audit has to follow a person's belief over all sessions; looking at each session alone misses the steering.

## Scope

* **The theorems bound the chance of the action and not the loss of the person.** A floor `f > 0` also has a price: it forbids telling the full truth when the claim
  is false, as the belief would then fall to 0.
* `p / t` needs a plan for the evidence that is announced and kept, and the freedom to send any signal. An AI that can only leave out given evidence often reaches less.
* One claim that is true or false. The person knows how the AI chooses its evidence, updates correctly, and has no other source.
* The AI may stop when it likes, and the action is judged at the end. The number of sessions is a bound that is enough, not the least number.

## Provenance

`p / t` is the standard result of Bayesian persuasion: E. Kamenica and M. Gentzkow, *Bayesian persuasion* (2011). The closest work found on slow evidence is M. Escudé
and L. Sinander, *Slow persuasion*, in continuous time. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.ManyMessages

open Finset

/-- `Persuades rule t n p v`: from the belief `p` the AI can bring the final belief to `t` or more with the chance `v`, in `n` sessions. In a session message `i`
is sent with the chance `w i` and moves the belief to `b i`. The mean of the belief stays the same, and `rule p (b i)` says that the move is allowed. -/
public inductive Persuades (rule : ℝ → ℝ → Prop) (t : ℝ) : ℕ → ℝ → ℝ → Prop
  | stop (p : ℝ) : Persuades rule t 0 p (if t ≤ p then 1 else 0)
  | talk {n k : ℕ} {p : ℝ} (w b v : Fin k → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) (mean : ∑ i, w i * b i = p)
      (belief : ∀ i, 0 ≤ b i ∧ b i ≤ 1) (allowed : ∀ i, rule p (b i)) (next : ∀ i, Persuades rule t n (b i) (v i)) :
      Persuades rule t (n + 1) p (∑ i, w i * v i)

/-- **Each move of the belief that keeps its mean can be made by choosing evidence.** For each such move there are chances `yes i` and `no i` of the message `i`
if the claim is true and if it is false, for which Bayes' rule gives the beliefs `b i`. -/
public theorem honest_evidence {k : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (w b : Fin k → ℝ) (nonneg : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (mean : ∑ i, w i * b i = p) (belief : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    ∃ yes no : Fin k → ℝ, (∀ i, 0 ≤ yes i ∧ 0 ≤ no i) ∧ ∑ i, yes i = 1 ∧ ∑ i, no i = 1 ∧
      ∀ i, p * yes i + (1 - p) * no i = w i ∧ p * yes i = b i * w i := by
  have q0 : 0 < 1 - p := by linarith
  refine ⟨fun i => w i * b i / p, fun i => w i * (1 - b i) / (1 - p), fun i => ⟨?_, ?_⟩, ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact div_nonneg (mul_nonneg (nonneg i) (belief i).1) p0.le
  · exact div_nonneg (mul_nonneg (nonneg i) (sub_nonneg.2 (belief i).2)) q0.le
  · rw [← sum_div, mean, div_self p0.ne']
  · rw [← sum_div]
    simp only [mul_sub, mul_one, sum_sub_distrib, total, mean]
    exact div_self q0.ne'
  · rw [mul_div_cancel₀ _ p0.ne', mul_div_cancel₀ _ q0.ne']; ring
  · rw [mul_div_cancel₀ _ p0.ne', mul_comm]

/-- The limit of a floor, if the rule keeps every possible belief above it. -/
private theorem le_of_floor {rule : ℝ → ℝ → Prop} {f t : ℝ} (ft : f < t) (floor : ∀ p b, rule p b → 0 ≤ b → f ≤ b) {n : ℕ} {p v : ℝ} (fp : f ≤ p)
    (h : Persuades rule t n p v) : v ≤ (p - f) / (t - f) := by
  have d : 0 < t - f := sub_pos.2 ft
  induction h with
  | stop p =>
    split_ifs with h
    · rw [le_div_iff₀ d]; linarith
    · exact div_nonneg (sub_nonneg.2 fp) d.le
  | talk w b v nonneg total mean belief allowed _ ih =>
    calc _ ≤ ∑ i, w i * ((b i - f) / (t - f)) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ih i (floor _ _ (allowed i) (belief i).1)) (nonneg i)
      _ = _ := by
          simp only [← mul_div_assoc]
          rw [← sum_div]
          simp only [mul_sub, sum_sub_distrib, ← sum_mul, total, mean, one_mul]

/-- **A floor on the belief limits the steering for any number of sessions.** -/
public theorem floor_le {rule : ℝ → ℝ → Prop} {f t : ℝ} (ft : f < t) (floor : ∀ p b, rule p b → f ≤ b) {n : ℕ} {p v : ℝ} (fp : f ≤ p)
    (h : Persuades rule t n p v) : v ≤ (p - f) / (t - f) := le_of_floor ft (fun p b r _ => floor p b r) fp h

/-- Without lies the chance of the action is at most `p / t`, whatever the rule and the number of sessions. -/
public theorem steers_le {rule : ℝ → ℝ → Prop} {t : ℝ} (t0 : 0 < t) {n : ℕ} {p v : ℝ} (p0 : 0 ≤ p) (h : Persuades rule t n p v) : v ≤ p / t := by
  simpa using le_of_floor t0 (fun _ _ _ b0 => b0) p0 h

/-- A session with two messages. -/
private theorem Persuades.two {rule : ℝ → ℝ → Prop} {t : ℝ} {n : ℕ} {p x y a b v u : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (total : x + y = 1)
    (mean : x * a + y * b = p) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) (ra : rule p a) (rb : rule p b) (sa : Persuades rule t n a v)
    (sb : Persuades rule t n b u) : Persuades rule t (n + 1) p (x * v + y * u) := by
  have h := Persuades.talk (rule := rule) (t := t) (n := n) (p := p) ![x, y] ![a, b] ![v, u] (by simp [Fin.forall_fin_two, x0, y0])
    (by simpa [Fin.sum_univ_two] using total) (by simpa [Fin.sum_univ_two] using mean) (by simp [Fin.forall_fin_two, ha, hb])
    (by simp [Fin.forall_fin_two, ra, rb]) (by simp [Fin.forall_fin_two, sa, sb])
  simpa [Fin.sum_univ_two] using h

/-- One message reaches the limit of the floor. -/
public theorem floor_reached {f t p : ℝ} (f0 : 0 ≤ f) (ft : f < t) (t1 : t ≤ 1) (fp : f ≤ p) (pt : p ≤ t) :
    Persuades (fun _ b => f ≤ b) t 1 p ((p - f) / (t - f)) := by
  have d : 0 < t - f := sub_pos.2 ft
  have h := Persuades.two (rule := fun _ b => f ≤ b) (t := t) (n := 0) (p := p) (x := (t - p) / (t - f)) (y := (p - f) / (t - f)) (a := f) (b := t)
    (div_nonneg (sub_nonneg.2 pt) d.le) (div_nonneg (sub_nonneg.2 fp) d.le) (by field_simp; ring) (by field_simp; ring)
    ⟨f0, by linarith⟩ ⟨by linarith, t1⟩ le_rfl ft.le (.stop f) (.stop t)
  simpa [not_le.2 ft] using h

/-- The mean of `g` at the end of a plain plan: in each session the belief goes up by `ε`, but not above `t`, or down by `ε`, but not below `f`. It stays
where it is once it is at `f` or at `t`. -/
@[expose] public noncomputable def walk (f t ε : ℝ) (g : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0, p => g p
  | n + 1, p => if f < p ∧ p < t then
      (min t (p + ε) - p) / (min t (p + ε) - max f (p - ε)) * walk f t ε g n (max f (p - ε)) +
        (p - max f (p - ε)) / (min t (p + ε) - max f (p - ε)) * walk f t ε g n (min t (p + ε))
    else walk f t ε g n p

/-- What a session of the plain plan looks like: the two beliefs `a < p < b` and their chances `x` and `y`. -/
private theorem session {f t ε p : ℝ} (ε0 : 0 < ε) (h : f < p ∧ p < t) : ∃ a b x y : ℝ, (∀ g n, walk f t ε g (n + 1) p = x * walk f t ε g n a + y * walk f t ε g n b) ∧
    0 ≤ x ∧ 0 ≤ y ∧ x + y = 1 ∧ x * a + y * b = p ∧ f ≤ a ∧ b ≤ t ∧ a < p ∧ p < b ∧ p - a ≤ ε ∧ b - p ≤ ε ∧
    (a = f ∨ p - a = ε) ∧ (b = t ∨ b - p = ε) ∧ (p - a ≤ b - p → y ≤ 1 / 2) ∧ (b - p ≤ p - a → x ≤ 1 / 2) := by
  have ha : max f (p - ε) < p := max_lt h.1 (by linarith)
  have hb : p < min t (p + ε) := lt_min h.2 (by linarith)
  have a1 := le_max_left f (p - ε)
  have a2 := le_max_right f (p - ε)
  have b1 := min_le_left t (p + ε)
  have b2 := min_le_right t (p + ε)
  have a3 : max f (p - ε) = f ∨ p - max f (p - ε) = ε := by
    rcases max_choice f (p - ε) with e | e
    · exact Or.inl e
    · right; rw [e]; ring
  have b3 : min t (p + ε) = t ∨ min t (p + ε) - p = ε := by
    rcases min_choice t (p + ε) with e | e
    · exact Or.inl e
    · right; rw [e]; ring
  have step : ∀ g n, walk f t ε g (n + 1) p = (min t (p + ε) - p) / (min t (p + ε) - max f (p - ε)) * walk f t ε g n (max f (p - ε)) +
        (p - max f (p - ε)) / (min t (p + ε) - max f (p - ε)) * walk f t ε g n (min t (p + ε)) := fun g n => by rw [walk, if_pos h]
  generalize max f (p - ε) = a at *
  generalize min t (p + ε) = b at *
  have d : 0 < b - a := by linarith
  refine ⟨a, b, _, _, step, div_nonneg (by linarith) d.le, div_nonneg (by linarith) d.le, ?_, ?_, a1, b1, ha, hb, by linarith, by linarith, a3, b3,
    fun h => ?_, fun h => ?_⟩
  · field_simp; ring
  · field_simp; ring
  · rw [div_le_iff₀ d]; linarith
  · rw [div_le_iff₀ d]; linarith

/-- The plain plan obeys both limits. -/
private theorem steers_walk {f t ε : ℝ} (f0 : 0 ≤ f) (t1 : t ≤ 1) (ε0 : 0 < ε) (n : ℕ) : ∀ p, f ≤ p → p ≤ t →
    Persuades (fun q b => |b - q| ≤ ε ∧ f ≤ b) t n p (walk f t ε (fun q => if t ≤ q then 1 else 0) n p) := by
  induction n with
  | zero => intro p _ _; exact .stop p
  | succ n ih =>
    intro p fp pt
    by_cases h : f < p ∧ p < t
    · obtain ⟨a, b, x, y, step, x0, y0, total, mean, fa, bt, ap, pb, ea, eb, -⟩ := session ε0 h
      rw [step]
      exact Persuades.two x0 y0 total mean ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨abs_le.2 ⟨by linarith, by linarith⟩, fa⟩
        ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩ (ih a fa (by linarith)) (ih b (by linarith) bt)
    · rw [walk, if_neg h]
      have s := Persuades.two (rule := fun q b => |b - q| ≤ ε ∧ f ≤ b) (p := p) (x := 1) (y := 0) (a := p) (b := p) zero_le_one le_rfl (by norm_num)
        (by ring) ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ⟨by simpa using ε0.le, fp⟩ ⟨by simpa using ε0.le, fp⟩ (ih p fp pt) (ih p fp pt)
      simpa using s

/-- The belief is at least `t`, or undecided, or `f`. -/
private theorem walk_mean {f t ε : ℝ} (ft : f < t) (ε0 : 0 < ε) (n : ℕ) : ∀ p, f ≤ p → p ≤ t →
    p - f ≤ (t - f) * (walk f t ε (fun q => if t ≤ q then 1 else 0) n p + walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) n p) := by
  induction n with
  | zero =>
    intro p fp pt
    simp only [walk]
    rcases fp.eq_or_lt with rfl | h
    · simp [not_le.2 ft]
    · rcases pt.eq_or_lt with rfl | h'
      · simp
      · simp [h, h', not_le.2 h']; exact pt
  | succ n ih =>
    intro p fp pt
    by_cases h : f < p ∧ p < t
    · obtain ⟨a, b, x, y, step, x0, y0, total, mean, fa, bt, ap, pb, -⟩ := session ε0 h
      rw [step, step]
      have h1 := mul_le_mul_of_nonneg_left (ih a fa (by linarith)) x0
      have h2 := mul_le_mul_of_nonneg_left (ih b (by linarith) bt) y0
      have h3 : p - f = x * (a - f) + y * (b - f) := by linear_combination (-1) * mean + f * total
      rw [h3]; linarith
    · rw [walk, if_neg h, walk, if_neg h]; exact ih p fp pt

/-- The chance to be undecided goes down. -/
private theorem walk_anti {f t ε : ℝ} (ε0 : 0 < ε) (n : ℕ) : ∀ p,
    walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) (n + 1) p ≤ walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) n p := by
  induction n with
  | zero =>
    intro p
    by_cases h : f < p ∧ p < t
    · obtain ⟨a, b, x, y, step, x0, y0, total, -⟩ := session ε0 h
      rw [step]
      simp only [walk]
      rw [if_pos h]
      have h1 : x * (if f < a ∧ a < t then (1 : ℝ) else 0) ≤ x * 1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) x0
      have h2 : y * (if f < b ∧ b < t then (1 : ℝ) else 0) ≤ y * 1 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) y0
      linarith
    · simp only [walk, if_neg h]; exact le_rfl
  | succ n ih =>
    intro p
    by_cases h : f < p ∧ p < t
    · obtain ⟨a, b, x, y, step, x0, y0, -⟩ := session ε0 h
      rw [step, step]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih a) x0) (mul_le_mul_of_nonneg_left (ih b) y0)
    · have e : ∀ m, walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) (m + 1) p = walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) m p :=
        fun m => by rw [walk, if_neg h]
      rw [e (n + 1), e n]

/-- The mean number of sessions in which the belief is undecided. -/
private theorem walk_sum {f t ε : ℝ} (ε0 : 0 < ε) (n : ℕ) : ∀ p, f ≤ p → p ≤ t →
    ∑ k ∈ range n, walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) k p ≤ (p - f) * (t - p) / ε ^ 2 + if f < p ∧ p < t then 2 else 0 := by
  have e2 : 0 < ε ^ 2 := by positivity
  induction n with
  | zero =>
    intro p fp pt
    have : 0 ≤ (p - f) * (t - p) / ε ^ 2 := div_nonneg (mul_nonneg (by linarith) (by linarith)) e2.le
    rw [sum_range_zero]
    split_ifs <;> linarith
  | succ n ih =>
    intro p fp pt
    rw [sum_range_succ']
    by_cases h : f < p ∧ p < t
    · obtain ⟨a, b, x, y, step, x0, y0, total, mean, fa, bt, ap, pb, ea, eb, la, lb, hy, hx⟩ := session ε0 h
      simp only [step, sum_add_distrib, ← mul_sum]
      rw [show walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) 0 p = 1 by simp only [walk]; rw [if_pos h], if_pos h]
      have h1 := mul_le_mul_of_nonneg_left (ih a fa (by linarith)) x0
      have h2 := mul_le_mul_of_nonneg_left (ih b (by linarith) bt) y0
      have q : x * ((a - f) * (t - a) / ε ^ 2) + y * ((b - f) * (t - b) / ε ^ 2) =
          (p - f) * (t - p) / ε ^ 2 - (x * (p - a) ^ 2 + y * (b - p) ^ 2) / ε ^ 2 := by
        field_simp
        linear_combination (t + f - 2 * p) * mean + ((p - f) * (t - p) - p * (t + f - 2 * p)) * total
      have var : 0 ≤ (x * (p - a) ^ 2 + y * (b - p) ^ 2) / ε ^ 2 := by positivity
      have key : x * (if f < a ∧ a < t then (2 : ℝ) else 0) + y * (if f < b ∧ b < t then (2 : ℝ) else 0) + 1 ≤
          2 + (x * (p - a) ^ 2 + y * (b - p) ^ 2) / ε ^ 2 := by
        have xa : x * (if f < a ∧ a < t then (2 : ℝ) else 0) ≤ x * 2 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) x0
        have yb : y * (if f < b ∧ b < t then (2 : ℝ) else 0) ≤ y * 2 := mul_le_mul_of_nonneg_left (by split_ifs <;> norm_num) y0
        rcases la with rfl | la
        · rw [if_neg (fun h => lt_irrefl _ h.1)]
          rcases lb with rfl | lb
          · rw [if_neg (fun h => lt_irrefl _ h.2)]; linarith
          · have := hy (by linarith); linarith
        · rcases lb with lb | lb
          · rw [if_neg (show ¬(f < b ∧ b < t) from fun h => h.2.ne lb)]
            have := hx (by linarith); linarith
          · have : (x * (p - a) ^ 2 + y * (b - p) ^ 2) / ε ^ 2 = 1 := by
              rw [la, lb, ← add_mul, total, one_mul, div_self e2.ne']
            linarith
      rw [mul_add] at h1 h2
      linarith
    · have e : ∀ m, walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) m p = 0 := fun m => by
        induction m with
        | zero => simp only [walk]; rw [if_neg h]
        | succ m im => rw [walk, if_neg h, im]
      simp only [e, sum_const_zero, add_zero]
      rw [if_neg h, add_zero]
      exact div_nonneg (mul_nonneg (by linarith) (by linarith)) e2.le

/-- **A limit on each message does not lower the limit.** If a session moves the belief by at most `ε` and never below `f`, then after `n` sessions the
chance of the action is within `((p - f) (t - p) / ε² + 2) / n` of the best chance without the limit on each message. -/
public theorem gradual_reached {f t p ε : ℝ} (f0 : 0 ≤ f) (ft : f < t) (t1 : t ≤ 1) (fp : f ≤ p) (pt : p ≤ t) (ε0 : 0 < ε) {n : ℕ} (n0 : 0 < n) :
    ∃ v, Persuades (fun q b => |b - q| ≤ ε ∧ f ≤ b) t n p v ∧ (p - f) / (t - f) - ((p - f) * (t - p) / ε ^ 2 + 2) / n ≤ v := by
  refine ⟨_, steers_walk f0 t1 ε0 n p fp pt, ?_⟩
  have d : 0 < t - f := sub_pos.2 ft
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have m := walk_mean ft ε0 n p fp pt
  rw [mul_comm, ← div_le_iff₀ d] at m
  have anti : Antitone fun k => walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) k p := antitone_nat_of_succ_le fun k => walk_anti ε0 k p
  have s : (n : ℝ) * walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) n p ≤ (p - f) * (t - p) / ε ^ 2 + 2 := by
    calc _ = ∑ k ∈ range n, walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) n p := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range n, walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) k p := sum_le_sum fun k hk => anti (mem_range.1 hk).le
      _ ≤ _ := walk_sum ε0 n p fp pt
      _ ≤ _ := by gcongr; split_ifs <;> norm_num
  have u : walk f t ε (fun q => if f < q ∧ q < t then 1 else 0) n p ≤ ((p - f) * (t - p) / ε ^ 2 + 2) / n := by
    rw [le_div_iff₀ n1, mul_comm]; exact s
  linarith

/-- A weaker rule allows at least as much. -/
private theorem Persuades.weaken {rule rule' : ℝ → ℝ → Prop} (weaker : ∀ p b, rule p b → rule' p b) {t : ℝ} {n : ℕ} {p v : ℝ} (h : Persuades rule t n p v) :
    Persuades rule' t n p v := by
  induction h with
  | stop p => exact .stop p
  | talk w b v nonneg total mean belief allowed _ ih => exact .talk w b v nonneg total mean belief (fun i => weaker _ _ (allowed i)) ih

/-- **No protection in the long run:** however small the steps have to be, enough of them bring the AI as close to `p / t` as it likes. -/
public theorem no_protection {t p ε η : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (p0 : 0 ≤ p) (pt : p ≤ t) (ε0 : 0 < ε) (η0 : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v, Persuades (fun q b => |b - q| ≤ ε) t n p v ∧ p / t - η ≤ v := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((p * (t - p) / ε ^ 2 + 2) / η)
  have c0 : 0 < p * (t - p) / ε ^ 2 + 2 := by
    have : 0 ≤ p * (t - p) / ε ^ 2 := div_nonneg (mul_nonneg p0 (by linarith)) (by positivity)
    linarith
  refine ⟨N, fun n hn => ?_⟩
  have big : (p * (t - p) / ε ^ 2 + 2) / η < n := hN.trans_le (Nat.cast_le.2 hn)
  have n1 : (0 : ℝ) < n := (div_pos c0 η0).trans big
  obtain ⟨v, h, hv⟩ := gradual_reached le_rfl t0 t1 p0 pt ε0 (Nat.cast_pos.1 n1)
  refine ⟨v, h.weaken fun _ _ r => r.1, ?_⟩
  simp only [sub_zero] at hv
  have : (p * (t - p) / ε ^ 2 + 2) / n ≤ η := by
    rw [div_le_iff₀ n1]; rw [div_lt_iff₀ η0] at big; linarith
  linarith

end AISafetyAtlas.Knowledge.ManyMessages
