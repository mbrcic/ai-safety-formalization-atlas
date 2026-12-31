module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Estimating a circuit by assuming that all nodes are independent

Section 6.2 of Christiano, Neyman and Xu, *Formalizing the presumption of independence* (2022). Each input of a boolean circuit is `1` with
chance `1/2`, and each gate is treated as if its two inputs were independent: an AND gate gets the product of their chances, an OR gate
`1 - (1 - p)(1 - q)` (`chance_and`, `chance_or`), and any other gate `op` the chance that `op` gives `1` on two independent bits with these
chances (`chance`). The rule is exact for a gate whose inputs are independent (`chance_eq_of_indepFun`). On the circuit of print's Figure 1 the
estimate is `30/64`, while the true chance is `2/8` (`figure_estimate` in the examples).

**Scope.** Print names AND and OR and says "similarly for other functions"; here every gate with two inputs, on circuits of any size.
-/

namespace AISafetyAtlas.Learning.IndependentGates

open MeasureTheory ProbabilityTheory

/-- The chance that `op` gives `1` on two independent bits that are `1` with chances `p` and `q`. -/
@[expose] public def chance (op : Bool → Bool → Bool) (p q : ℝ) : ℝ :=
  ∑ u : Bool, ∑ v : Bool, if op u v then (if u then p else 1 - p) * (if v then q else 1 - q) else 0

public theorem chance_and (p q : ℝ) : chance (· && ·) p q = p * q := by simp [chance]

public theorem chance_or (p q : ℝ) : chance (· || ·) p q = 1 - (1 - p) * (1 - q) := by simp [chance]; ring

public theorem chance_xor (p q : ℝ) : chance (· != ·) p q = p * (1 - q) + (1 - p) * q := by simp [chance]

/-- **The rule is exact for independent inputs.** If the two inputs of a gate are independent, the chance that the gate gives `1` is `chance` of
their chances. -/
public theorem chance_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → Bool} (hX : Measurable X)
    (hY : Measurable Y) (h : IndepFun X Y μ) (op : Bool → Bool → Bool) :
    μ.real {ω | op (X ω) (Y ω)} = chance op (μ.real {ω | X ω}) (μ.real {ω | Y ω}) := by
  have mset (Z : Ω → Bool) (hZ : Measurable Z) (u : Bool) : MeasurableSet {ω | Z ω = u} := hZ (measurableSet_singleton u)
  have one (Z : Ω → Bool) (hZ : Measurable Z) (u : Bool) : μ.real {ω | Z ω = u} = if u then μ.real {ω | Z ω} else 1 - μ.real {ω | Z ω} := by
    cases u
    · have : {ω | Z ω = false} = {ω | Z ω = true}ᶜ := by ext ω; simp
      simp only [this, measureReal_compl (mset Z hZ true), probReal_univ, Bool.false_eq_true, if_false]
    · simp only [if_true]
  have e : {ω | op (X ω) (Y ω)} = ⋃ q ∈ (Finset.univ.filter fun q : Bool × Bool => op q.1 q.2), {ω | X ω = q.1} ∩ {ω | Y ω = q.2} := by
    ext ω; simp
  rw [e, measureReal_biUnion_finset (fun q _ q' _ hq => ?_) (fun q _ => (mset X hX q.1).inter (mset Y hY q.2)), Finset.sum_filter,
    Fintype.sum_prod_type, chance]
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : op u v
    · have m := h.measure_inter_preimage_eq_mul {u} {v} (measurableSet_singleton _) (measurableSet_singleton _)
      simp only [Set.preimage, Set.mem_singleton_iff] at m
      simp only [huv, if_true, measureReal_def, m, ENNReal.toReal_mul]
      rw [← measureReal_def, ← measureReal_def, one X hX u, one Y hY v]
      rfl
    · simp only [huv, Bool.false_eq_true, if_false]
  · refine Set.disjoint_left.2 fun ω h1 h2 => hq (Prod.ext ?_ ?_)
    · exact h1.1.symm.trans h2.1
    · exact h1.2.symm.trans h2.2

/-- **A node of a boolean circuit** (section 6.1): an input, labelled with the number of an input bit, or a gate with an operation on two bits and
the positions of two nodes, which come earlier. Positions and labels count from `0`. -/
public inductive Node where
  | input (i : ℕ)
  | gate (op : Bool → Bool → Bool) (a b : ℕ)

/-- The values of the nodes, in order, on the input bits `z`. The output of the circuit is the last. -/
@[expose] public def run (z : List Bool) (ns : List Node) : List Bool :=
  ns.foldl (fun vs nd => vs ++ [match nd with
    | .input i => z.getD i false
    | .gate op a b => op (vs.getD a false) (vs.getD b false)]) []

/-- **The estimate that assumes all nodes are independent** (section 6.2): each input node has chance `1/2`, and each gate the `chance` of the
estimates of its two inputs. The estimate of the circuit is the last. -/
@[expose] public noncomputable def estimate (ns : List Node) : List ℝ :=
  ns.foldl (fun ps nd => ps ++ [match nd with
    | .input _ => 1 / 2
    | .gate op a b => chance op (ps.getD a 0) (ps.getD b 0)]) []

/-- `P(C)`: the chance that the output of the circuit is `1` for `n` uniformly random input bits. -/
@[expose] public noncomputable def trueChance (n : ℕ) (ns : List Node) : ℝ :=
  ((Finset.univ.filter fun z : Fin n → Bool => (run (List.ofFn z) ns).getLast? = some true).card : ℝ) / 2 ^ n

end AISafetyAtlas.Learning.IndependentGates
