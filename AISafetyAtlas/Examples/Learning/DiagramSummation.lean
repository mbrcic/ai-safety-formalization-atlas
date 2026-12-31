module

public import AISafetyAtlas.Learning.DiagramSummation

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Examples: the diagram summation formula

* `diagrams_one_two` -- by direct enumeration, the connected diagrams on `k = (1, 2)` are the three that join the element of the first
  block to the second block: all three elements together, and the element of the first block with either element of the second.
* `mixed_one_two` -- one of them is `[≤ 2]`-mixed.
* `diagrams_zero_two` -- with `k = (0, 2)` no diagram is connected, so a constant term contributes nothing to a cumulant of two
  variables.
* `diagrams_empty`, `diagrams_one` -- with one block, the empty diagram on `k = 0` is connected, and so is the single part on `k = 1`.
* `bernoulli_third_cumulant`, `bernoulli_square`, `bernoulli_square_direct` -- **a law that is not Gaussian, `r = 2` and a polynomial of
  degree 2**: `Z` is `1` with chance `1/3` and `0` otherwise, and the formula gives `κ(Z, Z²) = κ₃ + 2 κ₂ κ₁ = 2/27 + 2 · 2/9 · 1/3`,
  where the third cumulant `2/27` is not `0`. The covariance computed directly is the same `2/9`.
* `bernoulli_constant_term`, `bernoulli_constant_term_direct` -- **the degenerate case `r = 1` with a constant term**: for `φ = X + 3`
  the formula gives `κ(φ(Z)) = 3 · 1 + 1 · κ₁`, the empty diagram carrying the constant term; `bernoulli_constant_term_deriv` is
  print's form with derivatives, summing to `10/3`.
-/

namespace AISafetyAtlas.Examples.Learning.DiagramSummation

open Finset AISafetyAtlas.Learning.JointCumulants AISafetyAtlas.Learning.DiagramSummation

/-! ## Which diagrams are connected -/

/-- The exponents `k = (1, 2)`. -/
@[expose] public def k₁₂ : Fin 2 → ℕ := ![1, 2]

open Classical in
/-- **The connected diagrams on `k = (1, 2)`, by enumeration.** -/
public theorem diagrams_one_two :
    (partitionsOf (univ.biUnion (diagramBlock k₁₂))).filter (IsConnected (diagramBlock k₁₂) univ) =
      {{{(0, 1), (1, 1), (1, 2)}}, {{(0, 1), (1, 1)}, {(1, 2)}}, {{(0, 1), (1, 2)}, {(1, 1)}}} := by
  have h : (partitionsOf (univ.biUnion (diagramBlock k₁₂))).filter (IsCutConnected (diagramBlock k₁₂) univ) =
      {{{(0, 1), (1, 1), (1, 2)}}, {{(0, 1), (1, 1)}, {(1, 2)}}, {{(0, 1), (1, 2)}, {(1, 1)}}} := by
    decide
  rw [← h]
  exact filter_congr fun Q hQ => isConnected_iff_isCutConnected (diagramBlock_disjoint k₁₂) hQ

/-- **The connected `[≤ 2]`-mixed diagrams on `k = (1, 2)`, by enumeration.** Only the single part of three elements is left: the other two connected
diagrams have a part with one element. -/
public theorem mixed_one_two :
    (partitionsOf (univ.biUnion (diagramBlock k₁₂))).filter (fun Q => IsCutConnected (diagramBlock k₁₂) univ Q ∧ IsMixed (diagramBlock k₁₂) univ 2 Q) =
      {{{(0, 1), (1, 1), (1, 2)}}} := by
  decide

open Classical in
/-- **A block with `k_v = 0` among two: no diagram is connected.** -/
public theorem diagrams_zero_two :
    (partitionsOf (univ.biUnion (diagramBlock (![0, 2] : Fin 2 → ℕ)))).filter
      (IsConnected (diagramBlock (![0, 2] : Fin 2 → ℕ)) univ) = ∅ := by
  have h : (partitionsOf (univ.biUnion (diagramBlock (![0, 2] : Fin 2 → ℕ)))).filter
      (IsCutConnected (diagramBlock (![0, 2] : Fin 2 → ℕ)) univ) = ∅ := by
    decide
  rw [← h]
  exact filter_congr fun Q hQ => isConnected_iff_isCutConnected (diagramBlock_disjoint _) hQ

open Classical in
/-- **One block with `k = 0`: the empty diagram is connected.** -/
public theorem diagrams_empty :
    (partitionsOf (univ.biUnion (diagramBlock (![0] : Fin 1 → ℕ)))).filter
      (IsConnected (diagramBlock (![0] : Fin 1 → ℕ)) univ) = {∅} := by
  have h : (partitionsOf (univ.biUnion (diagramBlock (![0] : Fin 1 → ℕ)))).filter
      (IsCutConnected (diagramBlock (![0] : Fin 1 → ℕ)) univ) = {∅} := by
    decide
  rw [← h]
  exact filter_congr fun Q hQ => isConnected_iff_isCutConnected (diagramBlock_disjoint _) hQ

open Classical in
/-- One block with `k = 1`: the single part. -/
public theorem diagrams_one :
    (partitionsOf (univ.biUnion (diagramBlock (![1] : Fin 1 → ℕ)))).filter
      (IsConnected (diagramBlock (![1] : Fin 1 → ℕ)) univ) = {{{(0, 1)}}} := by
  have h : (partitionsOf (univ.biUnion (diagramBlock (![1] : Fin 1 → ℕ)))).filter
      (IsCutConnected (diagramBlock (![1] : Fin 1 → ℕ)) univ) = {{{(0, 1)}}} := by
    decide
  rw [← h]
  exact filter_congr fun Q hQ => isConnected_iff_isCutConnected (diagramBlock_disjoint _) hQ

/-! ## Cumulants of a moment function that is constant -/

section Constant

variable {P : Type*} [DecidableEq P] {m : Finset P → ℝ} {q : ℝ}

private theorem powerset_singleton (x : P) : ({x} : Finset P).powerset = {∅, {x}} := by
  ext s
  simp [subset_singleton_iff]

private theorem cum_one (h0 : m ∅ = 1) (hq : ∀ B : Finset P, B.Nonempty → m B = q) (a : P) : cumulant m {a} = q := by
  have := moment_eq_sum_powerset m h0 (mem_singleton_self a)
  rw [erase_singleton, powerset_empty, sum_singleton, insert_empty, sdiff_self, bot_eq_empty, h0, mul_one,
    hq _ (singleton_nonempty a)] at this
  exact this.symm

private theorem cum_two (h0 : m ∅ = 1) (hq : ∀ B : Finset P, B.Nonempty → m B = q) {a b : P} (hab : a ≠ b) :
    cumulant m {a, b} = q - q ^ 2 := by
  have := moment_eq_sum_powerset m h0 (mem_insert_self a {b})
  rw [erase_insert (by simpa using hab), powerset_singleton, sum_pair (singleton_ne_empty b).symm] at this
  simp only [insert_empty, sdiff_empty, sdiff_self, bot_eq_empty, h0, mul_one] at this
  rw [hq _ (insert_nonempty a {b}), hq _ (singleton_nonempty b), cum_one h0 hq] at this
  linarith

private theorem cum_three (h0 : m ∅ = 1) (hq : ∀ B : Finset P, B.Nonempty → m B = q) {a b c : P} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : cumulant m {a, b, c} = q - 3 * q ^ 2 + 2 * q ^ 3 := by
  have := moment_eq_sum_powerset m h0 (mem_insert_self a {b, c})
  have hb' : b ∉ ({c} : Finset P) := by simpa using hbc
  rw [erase_insert (by simp [hab, hac]), sum_powerset_insert hb', powerset_singleton, sum_pair (singleton_ne_empty c).symm,
    sum_pair (singleton_ne_empty c).symm] at this
  have e1 : insert b {c} \ {c} = ({b} : Finset P) := by
    rw [insert_sdiff_of_notMem _ hb', sdiff_self, bot_eq_empty, insert_empty]
  have e2 : insert b {c} \ {b} = ({c} : Finset P) := by
    rw [insert_sdiff_of_mem _ (mem_singleton_self b), sdiff_eq_self_of_disjoint (disjoint_singleton.2 hbc.symm)]
  simp only [sdiff_empty, e1, sdiff_self, bot_eq_empty, h0, mul_one, insert_empty] at this
  rw [e2] at this
  rw [hq _ (insert_nonempty a _), hq _ (insert_nonempty b {c}), hq _ (singleton_nonempty b), hq _ (singleton_nonempty c),
    cum_one h0 hq, cum_two h0 hq hac, cum_two h0 hq hab] at this
  linarith

end Constant

/-! ## A law that is not Gaussian -/

open MeasureTheory ProbabilityTheory Polynomial

/-- Three equally likely outcomes. -/
@[expose] public noncomputable def three : Measure (Fin 3) := (3 : ENNReal)⁻¹ • Measure.count

public instance : IsProbabilityMeasure three := ⟨by
  simp only [three, Measure.smul_apply, Measure.count_univ, smul_eq_mul, Fintype.card_fin, ENat.card_eq_coe_fintype_card]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- `Z` is `1` with chance `1/3` and `0` otherwise. -/
@[expose] public def bernoulli (_ : Unit) (ω : Fin 3) : ℝ := if ω = 0 then 1 else 0

private theorem integral_three (f : Fin 3 → ℝ) : ∫ ω, f ω ∂three = (f 0 + f 1 + f 2) / 3 := by
  rw [integral_fintype .of_finite]
  simp [three, Measure.real, Fin.sum_univ_three]
  ring

private theorem bernoulli_pow (ω : Fin 3) {n : ℕ} (hn : n ≠ 0) : bernoulli () ω ^ n = bernoulli () ω := by
  unfold bernoulli; split_ifs <;> simp [hn]

/-- Every moment of copies of `Z` is `1/3`. -/
private theorem moment_bernoulli {P : Type*} [DecidableEq P] (B : Finset P) (hB : B.Nonempty) :
    moment three (fun (_ : P) ω => bernoulli () ω) B = 1 / 3 := by
  simp only [AISafetyAtlas.Learning.JointCumulants.moment, prod_const, integral_three]
  have : ∀ ω, bernoulli () ω ^ #B = bernoulli () ω := fun ω => bernoulli_pow ω (card_ne_zero.2 hB)
  rw [this 0, this 1, this 2]
  norm_num [bernoulli, Fin.ext_iff]

private theorem h0b {P : Type*} [DecidableEq P] : moment three (fun (_ : P) ω => bernoulli () ω) ∅ = 1 := moment_empty _

/-- **The third cumulant of `Z` is `2/27`, not `0`**, so the law is not Gaussian. -/
public theorem bernoulli_third_cumulant :
    jointCumulant three (fun (_ : Fin 2 × ℕ) ω => bernoulli () ω) {(0, 1), (1, 1), (1, 2)} = 2 / 27 := by
  rw [jointCumulant, cum_three h0b moment_bernoulli (by decide) (by decide) (by decide)]
  norm_num

/-- The two polynomials: `X` and `X²`. -/
@[expose] public noncomputable def squarePair : Fin 2 → ℝ[X] := ![X, X ^ 2]

private theorem natDegree_squarePair (v : Fin 2) : (squarePair v).natDegree = k₁₂ v := by
  fin_cases v <;> simp [squarePair, k₁₂]

/-- **Theorem S.2.1 at `r = 2`, a non-Gaussian law and a polynomial of degree 2.** The formula gives
`κ(Z, Z²) = κ₃ + κ₂ κ₁ + κ₂ κ₁ = 2/27 + 2/9 · 1/3 + 2/9 · 1/3 = 2/9`. -/
public theorem bernoulli_square :
    jointCumulant three (fun v ω => (squarePair v).eval (bernoulli ((fun _ => ()) v) ω)) univ =
      2 / 27 + 2 / 9 * (1 / 3) + 2 / 9 * (1 / 3) := by
  rw [AISafetyAtlas.Learning.DiagramSummation.jointCumulant_eval bernoulli (fun _ => ()) squarePair
    (fun _ _ => Integrable.of_finite)]
  have hk : k₁₂ ∈ Fintype.piFinset fun v => range ((squarePair v).natDegree + 1) :=
    Fintype.mem_piFinset.2 fun v => by rw [natDegree_squarePair]; exact self_mem_range_succ _
  rw [sum_eq_single_of_mem k₁₂ hk fun k _ hne => ?_]
  · have hc : ∏ v, (squarePair v).coeff (k₁₂ v) = 1 := by
      simp [Fin.prod_univ_two, squarePair, k₁₂, coeff_X, coeff_X_pow]
    rw [hc, one_mul, diagrams_one_two]
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    rw [prod_singleton, prod_insert (by decide), prod_singleton, prod_insert (by decide), prod_singleton]
    simp only [jointCumulant]
    rw [cum_three h0b moment_bernoulli (by decide) (by decide) (by decide), cum_two h0b moment_bernoulli (by decide),
      cum_two h0b moment_bernoulli (by decide), cum_one h0b moment_bernoulli, cum_one h0b moment_bernoulli]
    norm_num
  · have : ¬ (k 0 = 1 ∧ k 1 = 2) := fun h => hne (funext fun v => by fin_cases v <;> simp [k₁₂, h.1, h.2])
    have hc : ∏ v, (squarePair v).coeff (k v) = 0 := by
      rw [Fin.prod_univ_two]
      simp only [squarePair, Matrix.cons_val_zero, Matrix.cons_val_one, coeff_X, coeff_X_pow]
      by_cases h1 : k 0 = 1
      · have h2 : k 1 ≠ 2 := fun h2 => this ⟨h1, h2⟩
        simp [h2]
      · simp [Ne.symm h1]
    rw [hc, zero_mul]

/-- **The same covariance, computed directly**: `κ(Z, Z²) = E[Z³] − E[Z] E[Z²] = 1/3 − 1/9 = 2/9`. -/
public theorem bernoulli_square_direct :
    jointCumulant three (fun v ω => (squarePair v).eval (bernoulli ((fun _ => ()) v) ω)) univ = 2 / 9 := by
  have hmem (v : Fin 2) : MemLp (fun ω => (squarePair v).eval (bernoulli ((fun _ => ()) v) ω)) 2 three :=
    MemLp.of_bound (measurable_of_finite _).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      fin_cases v <;> fin_cases ω <;> simp [squarePair, bernoulli])
  rw [show (univ : Finset (Fin 2)) = {0, 1} from rfl, jointCumulant_pair (by decide) ((hmem 0).integrable one_le_two) ((hmem 1).integrable one_le_two) ((hmem 0).integrable_mul (hmem 1)),
    covariance_eq_sub (hmem 0) (hmem 1)]
  simp only [Pi.mul_apply, integral_three, squarePair, bernoulli]
  norm_num [Fin.ext_iff]

/-- The polynomial `X + 3`. -/
@[expose] public noncomputable def plusThree : Fin 1 → ℝ[X] := fun _ => X + C 3

/-- **Theorem S.2.1 at `r = 1` with a constant term.** The empty diagram on `k = 0` carries the constant term:
`κ(Z + 3) = 3 · 1 + 1 · κ₁(Z)`. -/
public theorem bernoulli_constant_term :
    jointCumulant three (fun v ω => (plusThree v).eval (bernoulli ((fun _ => ()) v) ω)) univ = 3 * 1 + 1 * (1 / 3) := by
  rw [AISafetyAtlas.Learning.DiagramSummation.jointCumulant_eval bernoulli (fun _ => ()) plusThree
    (fun _ _ => Integrable.of_finite)]
  have hp : (Fintype.piFinset fun v : Fin 1 => range ((plusThree v).natDegree + 1)) = {![0], ![1]} := by
    simp only [plusThree, natDegree_X_add_C]
    decide
  rw [hp, sum_pair (by decide), diagrams_empty, diagrams_one]
  simp only [sum_singleton, prod_empty, prod_singleton, Fin.prod_univ_one, plusThree, Matrix.cons_val_fin_one]
  rw [jointCumulant, cum_one h0b moment_bernoulli]
  simp [coeff_X, coeff_C]

/-- The same directly: `E[Z + 3] = 1/3 + 3`. -/
public theorem bernoulli_constant_term_direct :
    jointCumulant three (fun v ω => (plusThree v).eval (bernoulli ((fun _ => ()) v) ω)) univ = 10 / 3 := by
  rw [show (univ : Finset (Fin 1)) = {0} from rfl, jointCumulant_singleton, integral_three]
  simp [plusThree, bernoulli]
  norm_num

open Classical in
/-- **Print's form with derivatives** at `r = 1`, `φ = X + 3`: the series over all of `ℕ` sums to `E[Z + 3] = 10/3`. -/
public theorem bernoulli_constant_term_deriv :
    (∑' k : Fin 1 → ℕ, (∏ v, 1 / ((k v).factorial : ℝ) * (derivative^[k v] (plusThree v)).eval 0) *
      ∑ Q ∈ (partitionsOf (univ.biUnion (diagramBlock k))).filter (IsConnected (diagramBlock k) univ),
        ∏ B ∈ Q, jointCumulant three (fun a ω => bernoulli ((fun _ => ()) a.1) ω) B) = 10 / 3 :=
  (AISafetyAtlas.Learning.DiagramSummation.jointCumulant_eval_deriv bernoulli (fun _ => ()) plusThree
    (fun _ _ => Integrable.of_finite)).symm.trans bernoulli_constant_term_direct

end AISafetyAtlas.Examples.Learning.DiagramSummation
