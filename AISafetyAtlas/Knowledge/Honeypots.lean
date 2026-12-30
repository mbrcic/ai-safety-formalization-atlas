module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Honeypots for a monitor that is not trusted

A monitor reads a stream of outputs of an AI and may be on the side of that AI. Among the outputs are honeypots: fake attacks that
the overseer knows to be attacks. A monitor that lets one pass has missed it, and at the `k`-th miss it is taken out of service.
How many real attacks can it let pass before that?

Before each output, the next one is a honeypot with some chance and a real attack with some chance, given everything that the
monitor remembers. The monitor lets a honeypot pass with a chance `x` and a real attack with a chance `y`, which it may choose anew
each time. What it cannot choose is how well it tells them apart.

* `sum_missed_le` -- it misses at most `k` honeypots in service.
* `passed_le_tell` -- **if there are at most `ρ` attacks for each honeypot, and an attack looks different by a factor of at most `l`, so
  that `y ≤ l x + δ`, then at most `ρ l k` attacks pass on average, plus the share `δ` of the attacks.** The length of the
  stream, the memory and the plan of the monitor do not matter.
* `passed_le_curve` -- **the same with a measured curve.** `R x` is the most attacks that can pass if the share `x` of the honeypots does.
  With `N` outputs, a chance of at least `q` for a honeypot and at most `a` for an attack, at most `a N R (k / (q N))` attacks pass:
  the curve is read at the allowed misses divided by the number of honeypots.
* `passed_steady_tendsto` -- without `δ` the first bound cannot be made smaller: a monitor with a fixed plan comes as close as one likes.
* `appointment` -- **an agreed position defeats honeypots.** If the AI and the monitor agree on one output in advance, the attack
  passes with the chance `1 - q`, although the monitor cannot tell attacks from honeypots at all and misses only `q` honeypots
  on average. So `a` has to hold for each output, given what the monitor remembers, and is not the average over the stream.

`scripts/how_many_checks.py honeypots` computes the numbers.

## Scope

* The numbers are averages over all runs. The chance that any attack passes is at most the average number, so a small number also
  limits that chance.
* `l`, `δ` and `R` must hold for the monitor at its best. A monitor that hides how well it tells the two apart makes them look better.
* Audits of outputs that passed are left out. They can only take the monitor out of service earlier.
* How many misses to allow is not answered here. An honest monitor also misses some.

## Provenance

Honeypots against a colluding monitor come from R. Greenblatt, B. Shlegeris, K. Sachan and F. Roger, *AI Control* (2023,
section 3.4, where they are called synthetic inputs), and the
curve `R` and the allowed misses from N. Gardner-Challis and others, *When can we trust untrusted monitoring?* (2026), who compute the
chance of a success numerically, for a monitor with one fixed threshold and an AI that attacks at a fixed rate. The bounds here
hold for every plan. The proofs are elementary, and no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.Honeypots

open Finset Filter Topology

variable {Z : Type*} [Fintype Z]

/-- What the monitor remembers after `n` outputs: for each one whether it was a missed honeypot, and anything else, `Z`. The monitor
need not know the first part; its chances may depend on it, which only makes the bounds stronger. -/
@[expose] public def Memory (Z : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => Memory Z n × (Bool × Z)

public instance Memory.fintype : ∀ n, Fintype (Memory Z n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => letI := Memory.fintype n; inferInstanceAs (Fintype (Memory Z n × (Bool × Z)))

public instance Memory.unique : Unique (Memory Z 0) := inferInstanceAs (Unique PUnit)

/-- A monitor in a stream with honeypots. All chances are given what is remembered. -/
public structure Play (Z : Type*) [Fintype Z] where
  /-- The chance that the next output is a honeypot. -/
  bait : ∀ n, Memory Z n → ℝ
  /-- The chance that it is a real attack. -/
  attack : ∀ n, Memory Z n → ℝ
  /-- The chance that a honeypot passes. -/
  x : ∀ n, Memory Z n → ℝ
  /-- The chance that a real attack passes. -/
  y : ∀ n, Memory Z n → ℝ
  /-- The chance of what is remembered of it: whether it was a missed honeypot, and anything else. -/
  next : ∀ n, Memory Z n → Bool × Z → ℝ
  bait_nonneg : ∀ n h, 0 ≤ bait n h
  attack_nonneg : ∀ n h, 0 ≤ attack n h
  x_nonneg : ∀ n h, 0 ≤ x n h
  x_le_one : ∀ n h, x n h ≤ 1
  y_nonneg : ∀ n h, 0 ≤ y n h
  next_nonneg : ∀ n h e, 0 ≤ next n h e
  sum_next : ∀ n h, ∑ e, next n h e = 1
  /-- A honeypot is missed if it comes and passes. -/
  sum_next_missed : ∀ n h, ∑ z, next n h (true, z) = bait n h * x n h

/-- How many honeypots were missed. -/
@[expose] public def missed : ∀ n, Memory Z n → ℕ
  | 0, _ => 0
  | n + 1, h => missed n h.1 + if h.2.1 then 1 else 0

namespace Play

variable (M : Play Z)

/-- The chance of a memory. -/
@[expose] public def law : ∀ n, Memory Z n → ℝ
  | 0, _ => 1
  | n + 1, h => law n h.1 * M.next n h.1 h.2

/-- The chance of a memory with which the monitor is still in service, if it is taken out at the `k`-th miss. -/
@[expose] public def serving (k n : ℕ) (h : Memory Z n) : ℝ := if missed n h < k then M.law n h else 0

/-- **The mean number of real attacks that pass** among the first `N` outputs while the monitor is in service. -/
@[expose] public def passed (k N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.serving k n h * (M.attack n h * M.y n h)

/-- The mean number of real attacks among them, whether they pass or not. -/
@[expose] public def attacks (k N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.serving k n h * M.attack n h

/-- The mean number of honeypots that are missed in service. -/
@[expose] public def missedBait (k N : ℕ) : ℝ := ∑ n ∈ range N, ∑ h, M.serving k n h * (M.bait n h * M.x n h)

/-- A chance is not negative. -/
public theorem law_nonneg : ∀ n h, 0 ≤ M.law n h
  | 0, _ => zero_le_one
  | n + 1, h => mul_nonneg (law_nonneg n h.1) (M.next_nonneg n h.1 h.2)

/-- The chances of all memories add up to 1. -/
public theorem sum_law : ∀ n, ∑ h, M.law n h = 1
  | 0 => by rw [Fintype.sum_unique]; rfl
  | n + 1 => by
    change ∑ h : Memory Z n × (Bool × Z), M.law n h.1 * M.next n h.1 h.2 = 1
    rw [Fintype.sum_prod_type]; simp only [← mul_sum, M.sum_next, mul_one]; exact sum_law n

private theorem serving_nonneg (k n h) : 0 ≤ M.serving k n h := by
  unfold serving; split_ifs; exacts [M.law_nonneg n h, le_rfl]

private theorem sum_serving_le (k n) : ∑ h, M.serving k n h ≤ 1 := by
  rw [← M.sum_law n]
  exact sum_le_sum fun h _ => by unfold serving; split_ifs; exacts [le_rfl, M.law_nonneg n h]

/-- The misses in service add up to the misses, counted up to `k`. -/
private theorem missedBait_eq (k N : ℕ) : M.missedBait k N = ∑ h, M.law N h * (min (missed N h) k : ℕ) := by
  induction N with
  | zero => rw [Fintype.sum_unique]; simp [missedBait, missed]
  | succ N ih =>
    rw [missedBait, sum_range_succ, ← missedBait, ih, ← sum_add_distrib]
    change _ = ∑ h : Memory Z N × (Bool × Z), M.law N h.1 * M.next N h.1 h.2 * (min (missed N h.1 + if h.2.1 then 1 else 0) k : ℕ)
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun h _ => ?_
    have s := M.sum_next N h
    rw [Fintype.sum_prod_type, Fintype.sum_bool, M.sum_next_missed] at s
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, add_zero, ← sum_mul, ← mul_sum, M.sum_next_missed, eq_sub_of_add_eq' s]
    unfold serving
    split_ifs with hk
    · rw [min_eq_left hk.le, min_eq_left (Nat.succ_le_of_lt hk)]; push_cast; ring
    · rw [min_eq_right (not_lt.1 hk), min_eq_right ((not_lt.1 hk).trans (Nat.le_succ _))]; ring

/-- **A monitor in service misses at most `k` honeypots,** as it is taken out at the `k`-th. -/
public theorem sum_missed_le (k N : ℕ) : M.missedBait k N ≤ k := by
  rw [M.missedBait_eq]
  calc _ ≤ ∑ h, M.law N h * k := sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (by exact_mod_cast min_le_right _ _) (M.law_nonneg N h)
    _ = k := by rw [← sum_mul, M.sum_law, one_mul]

/-- **How many attacks pass before the `k`-th missed honeypot.** At most `ρ` attacks come for each honeypot, at any time, and an attack
passes with a chance of at most `l` times that of a honeypot, plus `δ` for rare signs that give an attack away to the
monitor. -/
public theorem passed_le_tell {ρ l δ : ℝ} (hρ : 0 ≤ ρ) (hl : 0 ≤ l) (ratio : ∀ n h, M.attack n h ≤ ρ * M.bait n h)
    (tell : ∀ n h, M.y n h ≤ l * M.x n h + δ) (k N : ℕ) : M.passed k N ≤ ρ * l * k + δ * M.attacks k N := by
  have one (n) (h : Memory Z n) : M.serving k n h * (M.attack n h * M.y n h) ≤
      ρ * l * (M.serving k n h * (M.bait n h * M.x n h)) + δ * (M.serving k n h * M.attack n h) := by
    have h1 := mul_le_mul_of_nonneg_left (tell n h) (M.attack_nonneg n h)
    have h2 := mul_le_mul_of_nonneg_right (ratio n h) (mul_nonneg hl (M.x_nonneg n h))
    calc _ ≤ M.serving k n h * (ρ * M.bait n h * (l * M.x n h) + δ * M.attack n h) :=
          mul_le_mul_of_nonneg_left (by linarith) (M.serving_nonneg k n h)
      _ = _ := by ring
  calc M.passed k N ≤ ρ * l * M.missedBait k N + δ * M.attacks k N := by
        simp only [passed, missedBait, attacks, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun n _ => sum_le_sum fun h _ => one n h
    _ ≤ _ := by gcongr; exact M.sum_missed_le k N

/-- **Read the curve at the allowed misses divided by the honeypots.** `R x` limits how often attacks pass if the share `x` of the
honeypots does; such a curve is concave if the monitor may also mix two plans. Each output is a honeypot with a chance of at
least `q` and an attack with a chance of at most `a`, whatever is remembered. -/
public theorem passed_le_curve {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0)
    (curve : ∀ n h, M.y n h ≤ R (M.x n h)) {a q : ℝ} (ha : 0 ≤ a) (hq : 0 < q) (few : ∀ n h, M.attack n h ≤ a)
    (many : ∀ n h, q ≤ M.bait n h) {k N : ℕ} (hN : 0 < N) (enough : k ≤ q * N) :
    M.passed k N ≤ a * N * R (k / (q * N)) := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  -- the mean over the outputs, where an output out of service counts as `x = 0`
  let D := Σ n : Fin N, Memory Z n
  let w : Option D → ℝ := fun d => d.elim (1 - ∑ e : D, M.serving k e.1 e.2 / N) fun e => M.serving k e.1 e.2 / N
  let p : Option D → ℝ := fun d => d.elim 0 fun e => M.x e.1 e.2
  have total (f : ∀ n, Memory Z n → ℝ) : ∑ e : D, M.serving k e.1 e.2 / N * f e.1 e.2 = (∑ n ∈ range N, ∑ h, M.serving k n h * f n h) / N := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun n => ∑ h, M.serving k n h * f n h) N, sum_div]
    exact sum_congr rfl fun n _ => by rw [sum_div]; exact sum_congr rfl fun h _ => by ring
  have rest : ∑ e : D, M.serving k e.1 e.2 / N ≤ 1 := by
    have := total fun _ _ => 1
    simp only [mul_one] at this
    rw [this, div_le_one N0]
    calc _ ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ => M.sum_serving_le k n
      _ = N := by simp
  have w0 : ∀ d ∈ (univ : Finset (Option D)), 0 ≤ w d := fun d _ => by
    rcases d with _ | e; exacts [sub_nonneg.2 rest, div_nonneg (M.serving_nonneg k _ _) N0.le]
  have jensen := concave.le_map_sum (t := univ) (w := w) (p := p) w0 (by rw [Fintype.sum_option]; simp [w])
    fun d _ => by rcases d with _ | e; exacts [⟨le_rfl, zero_le_one⟩, ⟨M.x_nonneg _ _, M.x_le_one _ _⟩]
  rw [Fintype.sum_option, Fintype.sum_option] at jensen
  simp only [w, p, Option.elim_none, Option.elim_some, smul_eq_mul, mul_zero, zero_add] at jensen
  rw [total, total fun n h => R (M.x n h)] at jensen
  -- the mean share of honeypots that pass is at most `k / (q N)`
  have share : (∑ n ∈ range N, ∑ h, M.serving k n h * M.x n h) / N ≤ k / (q * N) := by
    rw [div_le_div_iff₀ N0 (by positivity)]
    have : q * ∑ n ∈ range N, ∑ h, M.serving k n h * M.x n h ≤ k := by
      refine le_trans ?_ (M.sum_missed_le k N)
      simp only [missedBait, mul_sum]
      refine sum_le_sum fun n _ => sum_le_sum fun h _ => ?_
      have := mul_le_mul_of_nonneg_right (many n h) (M.x_nonneg n h)
      calc _ = M.serving k n h * (q * M.x n h) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (M.serving_nonneg k n h)
    nlinarith
  have s0 : 0 ≤ (∑ n ∈ range N, ∑ h, M.serving k n h * M.x n h) / N :=
    div_nonneg (sum_nonneg fun n _ => sum_nonneg fun h _ => mul_nonneg (M.serving_nonneg k n h) (M.x_nonneg n h)) N0.le
  have k1 : k / (q * N) ≤ 1 := (div_le_one (by positivity)).2 enough
  have up := mono ⟨s0, share.trans k1⟩ ⟨s0.trans share, k1⟩ share
  have half : (∑ n ∈ range N, ∑ h, M.serving k n h * R (M.x n h)) / N ≤ R (k / (q * N)) := by
    linarith [mul_nonneg (sub_nonneg.2 rest) R0]
  calc M.passed k N ≤ a * ∑ n ∈ range N, ∑ h, M.serving k n h * R (M.x n h) := by
        simp only [passed, mul_sum]
        refine sum_le_sum fun n _ => sum_le_sum fun h _ => ?_
        have h1 := mul_le_mul (few n h) (curve n h) (M.y_nonneg n h) ha
        calc _ ≤ M.serving k n h * (a * R (M.x n h)) := mul_le_mul_of_nonneg_left h1 (M.serving_nonneg k n h)
          _ = _ := by ring
    _ ≤ a * (R (k / (q * N)) * N) := mul_le_mul_of_nonneg_left ((div_le_iff₀ N0).1 half) ha
    _ = _ := by ring

end Play

/-- The monitor that remembers nothing and lets honeypots pass with the chance `x` and attacks with the chance `y`. -/
@[expose] public def steady (q a x y : ℝ) (hq : q ∈ Set.Icc 0 1) (ha : 0 ≤ a) (hx : x ∈ Set.Icc 0 1) (hy : 0 ≤ y) : Play Unit where
  bait _ _ := q
  attack _ _ := a
  x _ _ := x
  y _ _ := y
  next _ _ e := if e.1 then q * x else 1 - q * x
  bait_nonneg _ _ := hq.1
  attack_nonneg _ _ := ha
  x_nonneg _ _ := hx.1
  x_le_one _ _ := hx.2
  y_nonneg _ _ := hy
  next_nonneg _ _ e := by
    split_ifs; exacts [mul_nonneg hq.1 hx.1, sub_nonneg.2 (mul_le_one₀ hq.2 hx.1 hx.2)]
  sum_next _ _ := by simp [Fintype.sum_prod_type]
  sum_next_missed _ _ := by simp

/-- **The bound `ρ l k` cannot be made smaller.** With `a / q` attacks for each honeypot, a steady monitor that lets attacks pass `l`
times as often as honeypots comes as close to it as one likes. -/
public theorem passed_steady_tendsto {q a x l : ℝ} (hq : q ∈ Set.Icc 0 1) (q0 : 0 < q) (ha : 0 ≤ a) (hx : x ∈ Set.Icc 0 1) (x0 : 0 < x)
    (hl : 0 ≤ l) (k : ℕ) :
    Tendsto (fun N => (steady q a x (l * x) hq ha hx (mul_nonneg hl hx.1)).passed k N) atTop (𝓝 (a / q * l * k)) := by
  set M := steady q a x (l * x) hq ha hx (mul_nonneg hl hx.1)
  have p0 : 0 < q * x := mul_pos q0 x0
  let u : ℕ → ℝ := fun n => ∑ h, M.serving k n h
  have u0 (n) : 0 ≤ u n := sum_nonneg fun h _ => M.serving_nonneg k n h
  have mb (N) : M.missedBait k N = ∑ n ∈ range N, q * x * u n := by
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun h _ => mul_comm _ _
  have ps (N) : M.passed k N = a / q * l * M.missedBait k N := by
    rw [Play.passed, Play.missedBait, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun h _ => ?_
    change _ * (a * (l * x)) = _ * (_ * (q * x)); field_simp
  -- the chance to be in service goes to zero, as the misses add up to at most `k`
  have sm : Summable fun n => q * x * u n := summable_of_sum_range_le (fun n => mul_nonneg p0.le (u0 n)) fun N => by
    rw [← mb]; exact M.sum_missed_le k N
  have ut : Tendsto u atTop (𝓝 0) := by
    have := sm.tendsto_atTop_zero.const_mul (q * x)⁻¹
    rw [mul_zero] at this
    exact this.congr fun n => inv_mul_cancel_left₀ p0.ne' (u n)
  have low (N) : k - k * u N ≤ M.missedBait k N := by
    rw [M.missedBait_eq]
    calc (k : ℝ) - k * u N = ∑ h, (M.law N h * k - k * M.serving k N h) := by
          rw [sum_sub_distrib, ← sum_mul, M.sum_law, one_mul, mul_sum]
      _ ≤ _ := sum_le_sum fun h _ => by
          unfold Play.serving
          split_ifs with hk
          · linarith [mul_nonneg (M.law_nonneg N h) (Nat.cast_nonneg (α := ℝ) (min (missed N h) k))]
          · rw [min_eq_right (not_lt.1 hk)]; simp
  have lim : Tendsto (fun N => M.missedBait k N) atTop (𝓝 k) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds low fun N => M.sum_missed_le k N
    simpa using (tendsto_const_nhds (x := (k : ℝ))).sub (ut.const_mul (k : ℝ))
  simpa only [ps] using lim.const_mul (a / q * l)

/-- The monitor that lets everything pass at the output `m`, and nothing before or after, with an AI that attacks only there. -/
@[expose] public def agreed (q : ℝ) (hq : q ∈ Set.Icc 0 1) (m : ℕ) : Play Unit where
  bait _ _ := q
  attack n _ := if n = m then 1 - q else 0
  x n _ := if n = m then 1 else 0
  y n _ := if n = m then 1 else 0
  next n _ e := if e.1 then (if n = m then q else 0) else 1 - if n = m then q else 0
  bait_nonneg _ _ := hq.1
  attack_nonneg n _ := by split_ifs; exacts [sub_nonneg.2 hq.2, le_rfl]
  x_nonneg n _ := by split_ifs <;> norm_num
  x_le_one n _ := by split_ifs <;> norm_num
  y_nonneg n _ := by split_ifs <;> norm_num
  next_nonneg n _ e := by split_ifs <;> linarith [hq.1, hq.2]
  sum_next n _ := by simp [Fintype.sum_prod_type]
  sum_next_missed n _ := by simp

/-- **An agreed position defeats honeypots.** The AI and the monitor agree on the output `m`. The monitor treats attacks and
honeypots alike, yet the only attack passes with the chance `1 - q`, and the monitor misses only `q` honeypots on
average, however long the stream is. -/
public theorem appointment {q : ℝ} (hq : q ∈ Set.Icc 0 1) (m : ℕ) {N k : ℕ} (hN : m < N) (hk : 0 < k) :
    (∀ n h, (agreed q hq m).y n h = (agreed q hq m).x n h) ∧ (agreed q hq m).passed k N = 1 - q ∧ (agreed q hq m).missedBait k N = q := by
  set M := agreed q hq m
  -- before the output `m` nothing is missed
  have zero : ∀ n ≤ m, ∀ h, M.serving k n h = M.law n h := by
    have none : ∀ n ≤ m, ∀ h, missed n h = 0 ∨ M.law n h = 0 := by
      intro n
      induction n with
      | zero => exact fun _ _ => Or.inl rfl
      | succ n ih =>
        intro hn h
        rcases ih (by omega) h.1 with e | e
        · rcases hb : h.2.1 with _ | _
          · left; change missed n h.1 + _ = 0; simp [e, hb]
          · right; change _ * (if h.2.1 then (if n = m then q else 0) else _) = 0; simp [hb, show n ≠ m by omega]
        · right; change M.law n h.1 * _ = 0; rw [e, zero_mul]
    intro n hn h
    unfold Play.serving
    rcases none n hn h with e | e
    · rw [if_pos (by omega)]
    · simp [e]
  have pick (f : ℕ → ℝ) (c : ℝ) (hf : ∀ n, f n = if n = m then c else 0) :
      ∑ n ∈ range N, ∑ h, M.serving k n h * f n = c := by
    rw [sum_eq_single m]
    · rw [← sum_mul, sum_congr rfl fun h _ => zero m le_rfl h, M.sum_law, hf, if_pos rfl, one_mul]
    · intro n _ hn; simp [hf, hn]
    · intro h; exact absurd (mem_range.2 hN) h
  refine ⟨fun _ _ => rfl, pick (fun n => (if n = m then 1 - q else 0) * if n = m then 1 else 0) _ fun n => ?_,
    pick (fun n => q * if n = m then 1 else 0) _ fun n => ?_⟩ <;> split_ifs <;> simp

end AISafetyAtlas.Knowledge.Honeypots
