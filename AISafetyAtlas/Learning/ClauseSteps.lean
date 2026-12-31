module

public import AISafetyAtlas.Learning.ErrorOverAllBudgets
public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Tactic

/-!
# The steps of the estimator for clauses

The estimator of `AISafetyAtlas.Learning.ErrorOverAllBudgets` multiplies factors one at a time and keeps the coefficients at a few labels after each.
For a clause, a factor that looks at `k` bits, each multiplication can be done in about `m k` steps if `m` labels are kept, so `L` clauses take about
`m k L` steps. Here this is a program whose steps are counted.

* `parityCoefficient_clause` -- the parities of a clause: `1` at the empty parity, less `2 ^ (-k)` times a sign at each parity inside the `k` bits.
* `estimate_ret` -- **the program computes the estimator**: its output is `coefficients` for the clauses and the kept labels.
* `estimate_time`, `estimate_time_le` -- **it takes at most `2 m (k + 4)` steps for each clause**, so at most `10 m k L` for `L` clauses of at most `k ≥ 1` bits.
* `estimateFormula`, `estimateFormula_ret`, `estimateFormula_time_le` -- the same if some clauses are met by every input, as when a bit occurs together with its negation.
* `table_sizes` -- the tables have at most `m` entries that are not `0`.

## The cost model

That of `Cslib.Algorithms.Lean.TimeM`: a program counts its own steps. Coefficients are kept in a table, and reading or writing an entry is one step, as
is an arithmetic operation. A label is a set of bits, and clearing or reading one of its bits is one step. Each kept coefficient then costs `k + 4`
steps, twice for each clause: once when it is gathered and once when it is written.

## Provenance

A. Basu and others, *Outperforming Monte Carlo in the average case using mechanistic estimators* (Alignment Research Center, 2026), Lemma 5.2 and
its proof: the clause is written as `1 - 2 ^ (-k) ∏ (1 - ε x)`, the kept coefficients are gathered by the label outside the clause, and each new
coefficient reads one gathered sum. The steps are those of print. Print counts kept coefficients for a clause of exactly `k` bits; here the clauses
may have at most `k` bits, and the kept sets are any sets of at most `m` labels.
-/

namespace AISafetyAtlas.Learning.ClauseSteps

open AISafetyAtlas.Learning.ErrorOverAllBudgets AISafetyAtlas.Learning.StepwiseSimplification Cslib.Algorithms.Lean Finset

variable {n : ℕ}

/-- The sign of the parity `A` at `x`, as in `parityCoefficient`. -/
@[expose] public def chi (A x : Fin n → ZMod 2) : ℝ := ∏ j, if A j = 1 ∧ x j = 1 then -1 else 1

/-- The label `S` with the bits of `V` cleared. -/
@[expose] public def outside (V : Finset (Fin n)) (S : Fin n → ZMod 2) : Fin n → ZMod 2 := fun j => if j ∈ V then 0 else S j

/-- The bits of `s` in `V`, and `0` elsewhere. -/
@[expose] public def inside (V : Finset (Fin n)) (s : Fin n → ZMod 2) : Fin n → ZMod 2 := fun j => if j ∈ V then s j else 0

private theorem two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem sum_zmod_two (g : ZMod 2 → ℝ) : ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two g

private theorem mean_prod (φ : Fin n → ZMod 2 → ℝ) : mean (fun x : Fin n → ZMod 2 => ∏ j, φ j (x j)) = ∏ j, (φ j 0 + φ j 1) / 2 := by
  rw [mean, ← Fintype.prod_sum, prod_div_distrib]
  simp [sum_zmod_two, ZMod.card]

private theorem chi_sub (T S x : Fin n → ZMod 2) : chi (T - S) x = chi T x * chi S x := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  rcases two_cases (T j) with ha | ha <;> rcases two_cases (S j) with hb | hb <;> rcases two_cases (x j) with hc | hc <;>
    simp (config := { decide := true }) [ha, hb, hc]

private theorem outside_sub (V : Finset (Fin n)) (T S : Fin n → ZMod 2) : outside V (T - S) = outside V T - outside V S := by
  funext j; simp only [outside, Pi.sub_apply]; split_ifs <;> simp

private theorem mean_chi (A : Fin n → ZMod 2) : mean (fun x : Fin n → ZMod 2 => ∏ j, (if A j = 1 ∧ x j = 1 then (-1 : ℝ) else 1)) = if A = 0 then 1 else 0 := by
  have e (j : Fin n) : ((if A j = 1 ∧ (0 : ZMod 2) = 1 then (-1 : ℝ) else 1) + if A j = 1 ∧ (1 : ZMod 2) = 1 then -1 else 1) / 2 = if A j = 0 then 1 else 0 := by
    rcases two_cases (A j) with ha | ha <;> simp (config := { decide := true }) [ha]
  rw [mean_prod (fun j a => if A j = 1 ∧ a = 1 then (-1 : ℝ) else 1), prod_congr rfl fun j _ => e j, prod_boole]
  simp only [mem_univ, true_imp_iff, funext_iff, Pi.zero_apply]

/-- **The parities of a clause** that fails exactly where the bits of `V` agree with `s`: `1` at the empty parity, less `2 ^ (-#V)` times the sign of
`s` at each parity that looks only at bits of `V`. This is the step `c = 1 - 2 ^ (-k) ∏ (1 - ε x)` of print. -/
public theorem parityCoefficient_clause (V : Finset (Fin n)) (s A : Fin n → ZMod 2) :
    parityCoefficient (fun x => if ∀ j ∈ V, x j = s j then (0 : ℝ) else 1) A =
      (if A = 0 then 1 else 0) - (1 / 2) ^ #V * if outside V A = 0 then chi A (inside V s) else 0 := by
  have one : (fun x : Fin n → ZMod 2 => (if ∀ j ∈ V, x j = s j then (0 : ℝ) else 1) * ∏ j, if A j = 1 ∧ x j = 1 then -1 else 1) =
      fun x => (∏ j, (if A j = 1 ∧ x j = 1 then (-1 : ℝ) else 1)) - ∏ j, (if j ∈ V then (if x j = s j then (1 : ℝ) else 0) else 1) * (if A j = 1 ∧ x j = 1 then -1 else 1) := by
    funext x
    rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_boole]
    split_ifs <;> ring
  have m1 := mean_chi A
  have m2 : mean (fun x : Fin n → ZMod 2 => ∏ j, (if j ∈ V then (if x j = s j then (1 : ℝ) else 0) else 1) * (if A j = 1 ∧ x j = 1 then -1 else 1)) =
      (1 / 2) ^ #V * if outside V A = 0 then chi A (inside V s) else 0 := by
    rw [mean_prod (fun j a => (if j ∈ V then (if a = s j then (1 : ℝ) else 0) else 1) * (if A j = 1 ∧ a = 1 then -1 else 1))]
    have hout : (outside V A = 0) ↔ ∀ j, j ∈ V ∨ A j = 0 := by
      simp only [outside, funext_iff, Pi.zero_apply]
      refine forall_congr' fun j => ?_
      split_ifs with h <;> simp [h]
    have c : chi A (inside V s) = ∏ j, (if j ∈ V then (if A j = 1 ∧ s j = 1 then (-1 : ℝ) else 1) else 1) := by
      refine prod_congr rfl fun j _ => ?_
      simp only [inside]; split_ifs <;> simp_all
    have half : (1 / 2 : ℝ) ^ #V = ∏ j, (if j ∈ V then (1 / 2 : ℝ) else 1) := by rw [prod_ite_mem, univ_inter, prod_const]
    have rhs : (1 / 2 : ℝ) ^ #V * (if outside V A = 0 then chi A (inside V s) else 0) =
        ∏ j, ((if j ∈ V then 1 / 2 else 1) * (if j ∈ V then (if A j = 1 ∧ s j = 1 then -1 else 1) else 1) * (if j ∈ V ∨ A j = 0 then 1 else 0)) := by
      by_cases h : outside V A = 0
      · rw [if_pos h, prod_mul_distrib, prod_mul_distrib, ← half, ← c, prod_eq_one fun j _ => if_pos ((hout.1 h) j), mul_one]
      · rw [if_neg h, mul_zero]
        obtain ⟨j, hj⟩ := not_forall.1 (mt hout.2 h)
        exact (prod_eq_zero (mem_univ j) (by rw [if_neg hj, mul_zero])).symm
    rw [rhs]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ V <;> rcases two_cases (A j) with ha | ha <;> rcases two_cases (s j) with hb | hb <;>
      simp (config := { decide := true }) [hj, ha, hb]
    all_goals norm_num
  rw [parityCoefficient, one]
  simp only [mean, sum_sub_distrib, sub_div] at m1 m2 ⊢
  rw [m1, m2]

/-! ## The program -/

/-- Gather the kept coefficients `g` at the labels of the list by their label outside `V`, each with the sign of `s` at it. One entry costs `#V + 4` steps:
`#V` for the label outside and the sign, and four for reading, multiplying, adding and writing. -/
@[expose] public noncomputable def gather (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ) :
    List (Fin n → ZMod 2) → TimeM ℕ ((Fin n → ZMod 2) → ℝ)
  | [] => pure 0
  | S :: l => do
      let H ← gather V s g l
      TimeM.tick (#V + 4)
      pure (Function.update H (outside V S) (H (outside V S) + chi S (inside V s) * g S))

/-- Write the new coefficients at the labels of the list, each from one gathered sum; `0` at the other labels. One entry costs `#V + 4` steps. -/
@[expose] public noncomputable def scatter (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g H : (Fin n → ZMod 2) → ℝ) :
    List (Fin n → ZMod 2) → TimeM ℕ ((Fin n → ZMod 2) → ℝ)
  | [] => pure 0
  | T :: l => do
      let f ← scatter V s g H l
      TimeM.tick (#V + 4)
      pure (Function.update f T (g T - (1 / 2) ^ #V * chi T (inside V s) * H (outside V T)))

/-- **The estimator as a program.** Clause `i` looks at the bits `V i` and fails where they agree with `s i`; after clause `i` the labels `C i` are kept.
Start with the constant `1`, at the label `0`. -/
@[expose] public noncomputable def estimate (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (C : ℕ → Finset (Fin n → ZMod 2)) :
    ℕ → TimeM ℕ ((Fin n → ZMod 2) → ℝ)
  | 0 => pure fun S => if S = 0 then 1 else 0
  | i + 1 => do
      let g ← estimate V s C i
      let H ← gather (V i) (s i) g (if i = 0 then {0} else C (i - 1)).toList
      scatter (V i) (s i) g H (C i).toList

private theorem gather_ret (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ) (l : List (Fin n → ZMod 2)) (R : Fin n → ZMod 2) :
    (gather V s g l).ret R = (l.map fun S => if outside V S = R then chi S (inside V s) * g S else 0).sum := by
  induction l with
  | nil => rfl
  | cons S l ih =>
    simp only [gather, TimeM.ret_bind, TimeM.ret_pure, List.map_cons, List.sum_cons]
    rw [Function.update_apply]
    by_cases h : outside V S = R
    · rw [if_pos h.symm, if_pos h, h, ih]; ring
    · rw [if_neg (Ne.symm h), if_neg h, ih, zero_add]

private theorem gather_time (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ) (l : List (Fin n → ZMod 2)) :
    (gather V s g l).time = l.length * (#V + 4) := by
  induction l with
  | nil => simp [gather]
  | cons S l ih => simp only [gather, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]; ring

private theorem scatter_ret (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g H : (Fin n → ZMod 2) → ℝ) (l : List (Fin n → ZMod 2)) (T : Fin n → ZMod 2) :
    (scatter V s g H l).ret T = if T ∈ l then g T - (1 / 2) ^ #V * chi T (inside V s) * H (outside V T) else 0 := by
  induction l with
  | nil => simp [scatter]
  | cons S l ih =>
    simp only [scatter, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons]
    rw [Function.update_apply]
    split_ifs with h h' h' <;> simp_all

private theorem scatter_time (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g H : (Fin n → ZMod 2) → ℝ) (l : List (Fin n → ZMod 2)) :
    (scatter V s g H l).time = l.length * (#V + 4) := by
  induction l with
  | nil => simp [scatter]
  | cons S l ih => simp only [scatter, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih, List.length_cons]; ring

/-- The coefficients of the clauses. -/
private noncomputable abbrev clauseCoef (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (i : ℕ) : (Fin n → ZMod 2) → ℝ :=
  parityCoefficient fun x => if ∀ j ∈ V i, x j = s i j then (0 : ℝ) else 1

/-- One step of `coefficients` for a clause, from coefficients kept at the labels of `P`. -/
private theorem step_eq (V : Finset (Fin n)) (s : Fin n → ZMod 2) (g : (Fin n → ZMod 2) → ℝ) (P : Finset (Fin n → ZMod 2)) (hg : ∀ S ∉ P, g S = 0)
    (T : Fin n → ZMod 2) :
    ∑ S, parityCoefficient (fun x => if ∀ j ∈ V, x j = s j then (0 : ℝ) else 1) (T - S) * g S =
      g T - (1 / 2) ^ #V * chi T (inside V s) * ∑ S ∈ P, if outside V S = outside V T then chi S (inside V s) * g S else 0 := by
  simp only [parityCoefficient_clause, outside_sub, chi_sub, sub_eq_zero, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ,
    if_true]
  congr 1
  rw [mul_sum, sum_subset (M := ℝ) (subset_univ P)]
  · refine sum_congr rfl fun S _ => ?_
    by_cases h : outside V S = outside V T
    · simp only [h, if_true]
      ring
    · simp only [h, if_false, Ne.symm h, mul_zero, zero_mul]
  · intro S _ hS
    simp [hg S hS]

private theorem estimate_support (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (C : ℕ → Finset (Fin n → ZMod 2)) (i : ℕ) :
    ∀ S ∉ (if i = 0 then {0} else C (i - 1)), coefficients (clauseCoef V s) C i S = 0 := by
  intro S hS
  cases i with
  | zero => simp_all [coefficients]
  | succ i => simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hS; simp [coefficients, hS]

/-- **The program computes the estimator**: after `i` clauses its table is that of `coefficients` for the clauses and the kept labels. -/
public theorem estimate_ret (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (C : ℕ → Finset (Fin n → ZMod 2)) (i : ℕ) :
    (estimate V s C i).ret = coefficients (fun i => parityCoefficient fun x => if ∀ j ∈ V i, x j = s i j then (0 : ℝ) else 1) C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext T
    simp only [estimate, TimeM.ret_bind, scatter_ret, gather_ret, ih, mem_toList, sum_map_toList]
    rw [coefficients]
    by_cases h : T ∈ C i
    · rw [if_pos h, if_pos h, step_eq (V i) (s i) _ _ (estimate_support V s C i)]
    · rw [if_neg h, if_neg h]

/-- The number of steps: `#(V i) + 4` for each label kept before and after clause `i`. -/
public theorem estimate_time (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (C : ℕ → Finset (Fin n → ZMod 2)) (i : ℕ) :
    (estimate V s C (i + 1)).time = (estimate V s C i).time + (#(if i = 0 then {0} else C (i - 1)) + #(C i)) * (#(V i) + 4) := by
  simp only [estimate, TimeM.time_bind, gather_time, scatter_time, length_toList]
  ring

/-- **At most `10 m k L` steps** for `L` clauses of at most `k ≥ 1` bits each, if at most `m ≥ 1` labels are kept after each. -/
public theorem estimate_time_le (V : ℕ → Finset (Fin n)) (s : ℕ → Fin n → ZMod 2) (C : ℕ → Finset (Fin n → ZMod 2)) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (L : ℕ) (hV : ∀ i < L, #(V i) ≤ k) (hC : ∀ i < L, #(C i) ≤ m) : (estimate V s C L).time ≤ 10 * m * k * L := by
  have key : (estimate V s C L).time ≤ 2 * m * (k + 4) * L := by
    induction L with
    | zero => simp [estimate]
    | succ L ih =>
      rw [estimate_time]
      have hp : #(if L = 0 then {0} else C (L - 1)) ≤ m := by
        split_ifs with h
        · simpa using hm
        · exact hC _ (by omega)
      have h1 := ih (fun i hi => hV i (by omega)) (fun i hi => hC i (by omega))
      have h2 : (#(if L = 0 then {0} else C (L - 1)) + #(C L)) * (#(V L) + 4) ≤ (m + m) * (k + 4) :=
        Nat.mul_le_mul (Nat.add_le_add hp (hC L (by omega))) (by have := hV L (by omega); omega)
      nlinarith
  refine key.trans ?_
  have : 2 * (k + 4) ≤ 10 * k := by omega
  calc 2 * m * (k + 4) * L = m * (2 * (k + 4)) * L := by ring
    _ ≤ m * (10 * k) * L := by gcongr
    _ = 10 * m * k * L := by ring

/-! ### Clauses with repeated bits

If the literals of a clause are drawn with replacement, a bit may occur together with its negation. Such a clause is met by every input. -/

/-- The value of a clause: `some (V, s)` fails exactly where the bits of `V` agree with `s`, and `none` never fails. -/
@[expose] public def clauseValue (c : Option (Finset (Fin n) × (Fin n → ZMod 2))) (x : Fin n → ZMod 2) : ℝ :=
  c.elim 1 fun p => if ∀ j ∈ p.1, x j = p.2 j then 0 else 1

/-- The program for clauses of which some may never fail. For these the coefficients at the kept labels are copied. -/
@[expose] public noncomputable def estimateFormula (c : ℕ → Option (Finset (Fin n) × (Fin n → ZMod 2))) (C : ℕ → Finset (Fin n → ZMod 2)) :
    ℕ → TimeM ℕ ((Fin n → ZMod 2) → ℝ)
  | 0 => pure fun S => if S = 0 then 1 else 0
  | i + 1 => do
      let g ← estimateFormula c C i
      (c i).elim (scatter ∅ 0 g 0 (C i).toList) fun p => do
        let H ← gather p.1 p.2 g (if i = 0 then {0} else C (i - 1)).toList
        scatter p.1 p.2 g H (C i).toList

/-- **The program computes the estimator** for such clauses too. -/
public theorem estimateFormula_ret (c : ℕ → Option (Finset (Fin n) × (Fin n → ZMod 2))) (C : ℕ → Finset (Fin n → ZMod 2)) (i : ℕ) :
    (estimateFormula c C i).ret = coefficients (fun i => parityCoefficient (clauseValue (c i))) C i := by
  have support (i : ℕ) : ∀ S ∉ (if i = 0 then {0} else C (i - 1)), coefficients (fun i => parityCoefficient (clauseValue (c i))) C i S = 0 := by
    intro S hS
    cases i with
    | zero => simp_all [coefficients]
    | succ i => simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at hS; simp [coefficients, hS]
  induction i with
  | zero => rfl
  | succ i ih =>
    funext T
    rw [estimateFormula, coefficients]
    rcases hc : c i with - | ⟨V, s⟩
    · have one (A : Fin n → ZMod 2) : parityCoefficient (clauseValue none) A = if A = 0 then 1 else 0 := by
        rw [← mean_chi A, parityCoefficient]; simp [clauseValue]
      simp only [TimeM.ret_bind, Option.elim, scatter_ret, ih, mem_toList, one, sub_eq_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true, Pi.zero_apply, mul_zero, sub_zero]
    · simp only [TimeM.ret_bind, Option.elim, scatter_ret, gather_ret, ih, mem_toList, sum_map_toList]
      by_cases h : T ∈ C i
      · rw [if_pos h, if_pos h]; exact (step_eq V s _ _ (support i) T).symm
      · rw [if_neg h, if_neg h]

/-- **Small tables.** The gathered sums have at most one entry that is not `0` for each label in the list. After each clause the table of coefficients has entries only at the kept labels, so at most `m` of them if `m` labels are kept. -/
public theorem table_sizes (c : ℕ → Option (Finset (Fin n) × (Fin n → ZMod 2))) (C : ℕ → Finset (Fin n → ZMod 2)) :
    (∀ V s g (l : List (Fin n → ZMod 2)), #{R | (gather V s g l).ret R ≠ 0} ≤ l.length) ∧ ∀ i, #{T | (estimateFormula c C (i + 1)).ret T ≠ 0} ≤ #(C i) := by
  refine ⟨fun V s g l => ?_, fun i => card_le_card fun T hT => ?_⟩
  · refine (card_le_card fun R hR => ?_).trans ((List.toFinset_card_le (l.map (outside V))).trans_eq (List.length_map _))
    by_contra no
    refine (mem_filter.1 hR).2 ?_
    rw [gather_ret]
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hy
    exact if_neg fun e => no (List.mem_toFinset.2 (List.mem_map.2 ⟨S, hS, e⟩))
  · by_contra no
    exact (mem_filter.1 hT).2 (by rw [estimateFormula_ret, coefficients, if_neg no])

/-- **At most `10 m k L` steps** for `L` such clauses of at most `k ≥ 1` bits each, if at most `m ≥ 1` labels are kept after each. -/
public theorem estimateFormula_time_le (c : ℕ → Option (Finset (Fin n) × (Fin n → ZMod 2))) (C : ℕ → Finset (Fin n → ZMod 2)) {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (L : ℕ) (hc : ∀ i < L, ∀ p ∈ c i, #p.1 ≤ k) (hC : ∀ i < L, #(C i) ≤ m) : (estimateFormula c C L).time ≤ 10 * m * k * L := by
  induction L with
  | zero => simp [estimateFormula]
  | succ L ih =>
    have h1 := ih (fun i hi => hc i (by omega)) (fun i hi => hC i (by omega))
    have hp : #(if L = 0 then {0} else C (L - 1)) ≤ m := by
      split_ifs with h
      · simpa using hm
      · exact hC _ (by omega)
    have h2 := hC L (by omega)
    rw [estimateFormula, TimeM.time_bind]
    have step : ((c L).elim (scatter ∅ 0 (estimateFormula c C L).ret 0 (C L).toList) fun p => do
        let H ← gather p.1 p.2 (estimateFormula c C L).ret (if L = 0 then {0} else C (L - 1)).toList
        scatter p.1 p.2 (estimateFormula c C L).ret H (C L).toList).time ≤ 10 * m * k := by
      rcases e : c L with - | ⟨V, s⟩
      · simp only [Option.elim, scatter_time, length_toList, card_empty]; nlinarith
      · have hV : #V ≤ k := hc L (by omega) (V, s) (by rw [e]; rfl)
        simp only [Option.elim, TimeM.time_bind, gather_time, scatter_time, length_toList]
        calc _ ≤ m * (k + 4) + m * (k + 4) := by gcongr
          _ ≤ 10 * m * k := by nlinarith
    calc _ ≤ 10 * m * k * L + 10 * m * k := Nat.add_le_add h1 step
      _ = _ := by ring

end AISafetyAtlas.Learning.ClauseSteps
