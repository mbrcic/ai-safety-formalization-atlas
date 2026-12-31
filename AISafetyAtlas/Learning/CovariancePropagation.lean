module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Tactic

/-!
# Mean and covariance propagation on arithmetic circuits

An arithmetic circuit is a list of wires, each an input, a constant, or the sum or product of two earlier wires. Mean propagation estimates the mean
of every wire as if all wires were independent; covariance propagation also keeps the covariance of every pair, as if the wires were jointly Gaussian.
Sparse covariance propagation keeps only the covariances of the pairs an argument `π` names, and counts the others as `0`.

* `value` -- the value of every wire on given inputs.
* `mean_add` -- **mean propagation is exact at a sum gate** whose inputs have exact estimates, for any law of the inputs; so it is exact on a circuit with
  no product gate when the inputs have mean `0` (`means_exact`).
* `state`, `estimate` -- sparse covariance propagation with the argument `π`; with no pairs it is mean propagation (`estimate_empty`).
* `estimate_congr`, `estimate_eq_full` -- **it reaches covariance propagation**: once `π` holds every pair of wires it gives the estimate of covariance
  propagation, and two arguments that agree on the pairs of wires give the same estimate.
* `run_eq`, `run_time_le` -- **its time**: a program that spends one step on each wire and one on each covariance it keeps computes it in at most
  `|C| + |π|` steps, in the cost model of `Cslib.Algorithms.Lean.TimeM`. With several arguments `π` is their union.

## Provenance

P. Christiano, E. Neyman and M. Xu, *Formalizing the presumption of independence*, arXiv 2211.06738 (2022), Appendix D.1 to D.4, pp. 44–47, read as
images. Positions count from `0`, and an input wire reads the input its label names. The updates are print's.
-/

namespace AISafetyAtlas.Learning.CovariancePropagation

open MeasureTheory Finset

/-- A wire of an arithmetic circuit: an input with its label, a constant, or the sum or product of two earlier wires, by position. -/
public inductive Wire
  | input (i : ℕ)
  | const (c : ℝ)
  | add (a b : ℕ)
  | mul (a b : ℕ)

/-- The wire at position `k`, with a constant `0` past the end. -/
@[expose] public def Wire.at (C : List Wire) (k : ℕ) : Wire := C.getD k (.const 0)

/-- The value of one wire, given the inputs and the values of the earlier wires. -/
@[expose] public def Wire.eval (z : ℕ → ℝ) (x : ℕ → ℝ) : Wire → ℝ
  | .input i => z i
  | .const c => c
  | .add a b => x a + x b
  | .mul a b => x a * x b

/-- The values of the first `k` wires of `C` on the inputs `z`. -/
@[expose] public def value (C : List Wire) (z : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => 0
  | k + 1 => Function.update (value C z k) k ((Wire.at C k).eval z (value C z k))

/-- The output of the circuit: its last wire. -/
@[expose] public def output (C : List Wire) (z : ℕ → ℝ) : ℝ := value C z C.length (C.length - 1)

/-! ## Mean propagation -/

/-- The estimate of mean propagation for one wire, from those of the earlier wires: inputs have mean `0`. -/
@[expose] public def Wire.mean (μ : ℕ → ℝ) : Wire → ℝ
  | .input _ => 0
  | .const c => c
  | .add a b => μ a + μ b
  | .mul a b => μ a * μ b

/-- The estimates of mean propagation for the first `k` wires. -/
@[expose] public def means (C : List Wire) : ℕ → ℕ → ℝ
  | 0 => 0
  | k + 1 => Function.update (means C k) k ((Wire.at C k).mean (means C k))

/-! ## Covariance propagation -/

/-- The covariance of two wires, stored once for each pair, at the smaller position first. -/
@[expose] public def cov (σ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := σ (min i j) (max i j)

/-- The estimate of covariance propagation for the mean of a new wire: at a product gate the covariance of its inputs is added. -/
@[expose] public def Wire.meanC (μ : ℕ → ℝ) (σ : ℕ → ℕ → ℝ) : Wire → ℝ
  | .input _ => 0
  | .const c => c
  | .add a b => μ a + μ b
  | .mul a b => μ a * μ b + cov σ a b

/-- The estimate of the covariance of an earlier wire `j` with the new wire `k`, and for `j = k` its variance, as if the wires were jointly
Gaussian (print's updates). -/
@[expose] public def Wire.covC (μ : ℕ → ℝ) (σ : ℕ → ℕ → ℝ) (k : ℕ) : Wire → ℕ → ℝ
  | .input _ => fun j => if j = k then 1 else 0
  | .const _ => fun _ => 0
  | .add a b => fun j => if j = k then cov σ a a + 2 * cov σ a b + cov σ b b else cov σ j a + cov σ j b
  | .mul a b => fun j => if j = k then
      cov σ a b ^ 2 + 2 * cov σ a b * μ a * μ b + cov σ a a * cov σ b b + cov σ a a * μ b ^ 2 + cov σ b b * μ a ^ 2
    else cov σ j a * μ b + cov σ j b * μ a

/-- The positions `j ≤ k` whose covariance with wire `k` the argument `π` keeps. -/
@[expose] public def kept (π : Finset (ℕ × ℕ)) (k : ℕ) : Finset ℕ := ((π.filter fun p => p.2 = k).image Prod.fst).filter (· ≤ k)

/-- One step of sparse covariance propagation: the mean of wire `k`, and its covariances with the earlier wires that `π` keeps; the others stay `0`. -/
@[expose] public def step (π : Finset (ℕ × ℕ)) (k : ℕ) (w : Wire) (s : (ℕ → ℝ) × (ℕ → ℕ → ℝ)) : (ℕ → ℝ) × (ℕ → ℕ → ℝ) :=
  (Function.update s.1 k (w.meanC s.1 s.2), fun i l => if l = k then (if i ∈ kept π k then w.covC s.1 s.2 k i else 0) else s.2 i l)

/-- **Sparse covariance propagation**: the means and kept covariances after the first `k` wires. -/
@[expose] public def state (π : Finset (ℕ × ℕ)) (C : List Wire) : ℕ → (ℕ → ℝ) × (ℕ → ℕ → ℝ)
  | 0 => (0, 0)
  | k + 1 => step π k (Wire.at C k) (state π C k)

/-- The estimate of the output by sparse covariance propagation with the argument `π`. -/
@[expose] public def estimate (π : Finset (ℕ × ℕ)) (C : List Wire) : ℝ := (state π C C.length).1 (C.length - 1)

/-- The pairs `j ≤ k` of wires of a circuit with `m` wires. -/
@[expose] public def allPairs (m : ℕ) : Finset (ℕ × ℕ) := (range m ×ˢ range m).filter fun p => p.1 ≤ p.2

/-- **Covariance propagation**: sparse covariance propagation that keeps every pair. -/
@[expose] public def fullEstimate (C : List Wire) : ℝ := estimate (allPairs C.length) C

/-! ## Sparse propagation reaches covariance propagation -/

/-- The estimate depends on the argument only through the covariances it keeps among the wires. -/
public theorem state_congr {π π' : Finset (ℕ × ℕ)} (C : List Wire) {n : ℕ} (h : ∀ k < n, kept π k = kept π' k) : state π C n = state π' C n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [state, step, ih fun k hk => h k (by omega), h n (by omega)]

/-- **Two arguments that keep the same pairs of wires give the same estimate.** -/
public theorem estimate_congr {π π' : Finset (ℕ × ℕ)} (C : List Wire) (h : ∀ k < C.length, kept π k = kept π' k) : estimate π C = estimate π' C := by
  rw [estimate, estimate, state_congr C h]

/-- **Sparse covariance propagation reaches covariance propagation**: once the argument keeps every pair `j ≤ k` of wires, its estimate is that of
covariance propagation. With several arguments `π` is their union. -/
public theorem estimate_eq_full {π : Finset (ℕ × ℕ)} (C : List Wire) (h : ∀ k < C.length, ∀ j ≤ k, (j, k) ∈ π) : estimate π C = fullEstimate C := by
  refine estimate_congr C fun k hk => ?_
  ext j
  simp only [kept, allPairs, mem_filter, mem_image, mem_product, mem_range, Prod.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨-, hj⟩; exact ⟨⟨⟨by omega, hk⟩, hj⟩, hj⟩
  · rintro ⟨-, hj⟩; exact ⟨h k hk j hj, hj⟩

/-- **With no pairs it is mean propagation**: no covariance is kept, and every mean is that of mean propagation. -/
public theorem state_empty (C : List Wire) (n : ℕ) : state ∅ C n = (means C n, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [state, step, ih, means, kept, filter_empty, image_empty, notMem_empty, if_false]
    refine Prod.ext ?_ (funext fun i => funext fun l => by simp)
    congr 1
    cases Wire.at C n <;> simp [Wire.meanC, Wire.mean, cov] <;> rfl

public theorem estimate_empty (C : List Wire) : estimate ∅ C = means C C.length (C.length - 1) := by
  rw [estimate, state_empty]

/-! ## Mean propagation is exact at sum gates -/

/-- A wire keeps its value once computed. -/
public theorem value_stable (C : List Wire) (z : ℕ → ℝ) {k n : ℕ} (h : k < n) : value C z n k = value C z (k + 1) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [value, Function.update_of_ne (by omega), ih h]
    · rfl

private theorem means_stable (C : List Wire) {k n : ℕ} (h : k < n) : means C n k = means C (k + 1) k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [means, Function.update_of_ne (by omega), ih h]
    · rfl

/-- **Mean propagation is exact at a sum gate** (D.2): for any law of the inputs, if the estimates for the two inputs of a sum gate are their means, so
is the estimate for the gate, by linearity. -/
public theorem mean_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℕ → ℝ} {C : List Wire} {k a b : ℕ} (hw : Wire.at C k = .add a b)
    (ha : a < k) (hb : b < k) (ia : Integrable (fun ω => value C (Z ω) (a + 1) a) μ) (ib : Integrable (fun ω => value C (Z ω) (b + 1) b) μ)
    (ea : ∫ ω, value C (Z ω) (a + 1) a ∂μ = means C (a + 1) a) (eb : ∫ ω, value C (Z ω) (b + 1) b ∂μ = means C (b + 1) b) :
    ∫ ω, value C (Z ω) (k + 1) k ∂μ = means C (k + 1) k := by
  simp only [value, means, Function.update_self, hw, Wire.eval, Wire.mean]
  simp_rw [value_stable C _ ha, value_stable C _ hb]
  rw [integral_add ia ib, ea, eb, means_stable C ha, means_stable C hb]

/-- **Mean propagation is exact on a circuit without product gates** when the inputs are integrable with mean `0`, for any law of the inputs. -/
public theorem means_exact {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ} {C : List Wire}
    (hi : ∀ i, Integrable (fun ω => Z ω i) μ) (hm : ∀ i, ∫ ω, Z ω i ∂μ = 0) (hmul : ∀ k a b, Wire.at C k ≠ .mul a b)
    (hord : ∀ k a b, Wire.at C k = .add a b → a < k ∧ b < k) (k : ℕ) :
    Integrable (fun ω => value C (Z ω) (k + 1) k) μ ∧ ∫ ω, value C (Z ω) (k + 1) k ∂μ = means C (k + 1) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases hw : Wire.at C k with
    | input i => simp only [value, means, Function.update_self, hw, Wire.eval, Wire.mean]; exact ⟨hi i, hm i⟩
    | const c => simp only [value, means, Function.update_self, hw, Wire.eval, Wire.mean]; exact ⟨integrable_const c, by simp⟩
    | add a b =>
      obtain ⟨ha, hb⟩ := hord k a b hw
      obtain ⟨ia, ea⟩ := ih a ha
      obtain ⟨ib, eb⟩ := ih b hb
      refine ⟨?_, mean_add hw ha hb ia ib ea eb⟩
      simp only [value, Function.update_self, hw, Wire.eval]
      simp_rw [value_stable C _ ha, value_stable C _ hb]
      exact ia.add ib
    | mul a b => exact absurd hw (hmul k a b)

/-! ## The time of sparse covariance propagation -/

open Cslib.Algorithms.Lean

/-- Compute the kept covariances of a new wire, one step for each. -/
@[expose] public def colRun (f : ℕ → ℝ) : List ℕ → TimeM ℕ (ℕ → ℝ)
  | [] => pure 0
  | j :: js => do
    let c ← colRun f js
    TimeM.tick 1
    pure (Function.update c j (f j))

private theorem colRun_eq (f : ℕ → ℝ) (l : List ℕ) : (colRun f l).ret = (fun i => if i ∈ l then f i else 0) ∧ (colRun f l).time = l.length := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons j js ih =>
    simp only [colRun, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure, ih.1, ih.2, List.length_cons]
    refine ⟨funext fun i => ?_, by ring⟩
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi]

/-- **Sparse covariance propagation as a program**: one step for each wire, and one for each covariance the argument keeps. -/
@[expose] public noncomputable def run (π : Finset (ℕ × ℕ)) (C : List Wire) : ℕ → TimeM ℕ ((ℕ → ℝ) × (ℕ → ℕ → ℝ))
  | 0 => pure (0, 0)
  | k + 1 => do
    let s ← run π C k
    TimeM.tick 1
    let col ← colRun (fun j => (Wire.at C k).covC s.1 s.2 k j) (kept π k).toList
    pure (Function.update s.1 k ((Wire.at C k).meanC s.1 s.2), fun i l => if l = k then col i else s.2 i l)

/-- The program computes sparse covariance propagation, in one step for each wire and one for each covariance kept. -/
public theorem run_eq (π : Finset (ℕ × ℕ)) (C : List Wire) (n : ℕ) :
    (run π C n).ret = state π C n ∧ (run π C n).time = n + ∑ k ∈ range n, #(kept π k) := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨hr, ht⟩ := ih
    have hc := colRun_eq (fun j => (Wire.at C n).covC (run π C n).ret.1 (run π C n).ret.2 n j) (kept π n).toList
    simp only [run, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick, TimeM.ret_pure, TimeM.time_pure, hc.1, hc.2, Finset.length_toList,
      Finset.mem_toList, sum_range_succ]
    rw [hr, ht]
    exact ⟨rfl, by ring⟩

private theorem sum_kept_le (π : Finset (ℕ × ℕ)) (n : ℕ) : ∑ k ∈ range n, #(kept π k) ≤ #π := by
  calc ∑ k ∈ range n, #(kept π k) ≤ ∑ k ∈ range n, #((π.filter fun p => p.2 < n).filter fun p => p.2 = k) := by
        refine sum_le_sum fun k hk => (card_filter_le _ _).trans (card_image_le.trans (card_le_card fun p hp => ?_))
        simp only [mem_filter] at hp ⊢
        exact ⟨⟨hp.1, hp.2 ▸ mem_range.1 hk⟩, hp.2⟩
    _ = #(π.filter fun p => p.2 < n) := (card_eq_sum_card_fiberwise fun p hp => mem_range.2 (mem_filter.1 hp).2).symm
    _ ≤ #π := card_filter_le _ _

/-- **The time of sparse covariance propagation** (D.4): at most `|C| + |π|` steps, one for each wire and one for each covariance kept. -/
public theorem run_time_le (π : Finset (ℕ × ℕ)) (C : List Wire) :
    (run π C C.length).ret = state π C C.length ∧ (run π C C.length).time ≤ C.length + #π := by
  obtain ⟨hr, ht⟩ := run_eq π C C.length
  exact ⟨hr, ht ▸ Nat.add_le_add_left (sum_kept_le π _) _⟩

end AISafetyAtlas.Learning.CovariancePropagation
