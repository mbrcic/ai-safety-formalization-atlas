module

public import AISafetyAtlas.Learning.IndependentGates

/-!
# The circuit of Figure 1, and two independent bits

Section 6.2 of Christiano, Neyman and Xu (2022). The circuit of Figure 1 has inputs `z₁, z₂, z₃`, the gates `OR(z₁, z₂)`, `XOR(z₁, z₃)`,
`OR(z₂, z₃)`, then two AND gates that share the XOR, and a final XOR. Assuming all nodes independent gives `30/64`; the true chance is `2/8`,
since the two AND gates are correlated. For two independent bits of any laws the rule is exact.
-/

namespace AISafetyAtlas.Examples.Learning.IndependentGates

open MeasureTheory ProbabilityTheory AISafetyAtlas.Learning.IndependentGates

/-- The circuit of Figure 1. Nodes `0, 1, 2` are the inputs `z₁, z₂, z₃`. -/
@[expose] public def figure : List Node :=
  [.input 0, .input 1, .input 2, .gate (· || ·) 0 1, .gate (· != ·) 0 2, .gate (· || ·) 1 2, .gate (· && ·) 3 4, .gate (· && ·) 4 5,
    .gate (· != ·) 6 7]

/-- **Figure 1**: on the input `(1, 1, 0)` the circuit gives `0`. -/
public theorem figure_run : (run [true, true, false] figure).getLast? = some false := by decide

/-- **Figure 2.** The estimates of the nodes are `1/2, 1/2, 1/2, 3/4, 1/2, 3/4, 3/8, 3/8, 30/64`, while the circuit gives `1` for two of the
eight inputs, `(1, 0, 0)` and `(0, 0, 1)`. -/
public theorem figure_estimate :
    estimate figure = [1 / 2, 1 / 2, 1 / 2, 3 / 4, 1 / 2, 3 / 4, 3 / 8, 3 / 8, 30 / 64] ∧ trueChance 3 figure = 2 / 8 := by
  constructor
  · simp [estimate, figure, chance]
    norm_num
  · have : (Finset.univ.filter fun z : Fin 3 → Bool => (run (List.ofFn z) figure).getLast? = some true).card = 2 := by decide
    simp only [trueChance, this]
    norm_num

/-- **Print's rules at the nodes of Figure 2**: an OR of two inputs, an AND of an OR with the XOR, and the final XOR of the two AND gates. -/
public theorem figure_rules : chance (· || ·) (1 / 2) (1 / 2) = 3 / 4 ∧ chance (· && ·) (3 / 4) (1 / 2) = 3 / 8 ∧ chance (· != ·) (3 / 8) (3 / 8) = 30 / 64 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [AISafetyAtlas.Learning.IndependentGates.chance_or]; norm_num
  · rw [AISafetyAtlas.Learning.IndependentGates.chance_and]; norm_num
  · rw [AISafetyAtlas.Learning.IndependentGates.chance_xor]; norm_num

/-- **Two independent bits of any laws.** For the coordinates of a product of two laws on the bits, the chance that any gate gives `1` is
`chance` of the chances of the two bits. -/
public theorem product_of_bits (ν ν' : Measure Bool) [IsProbabilityMeasure ν] [IsProbabilityMeasure ν'] (op : Bool → Bool → Bool) :
    (ν.prod ν').real {ω | op ω.1 ω.2} = chance op (ν.real {true}) (ν'.real {true}) := by
  have h : IndepFun Prod.fst Prod.snd (ν.prod ν') := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
    simp
  rw [chance_eq_of_indepFun measurable_fst measurable_snd h op]
  congr 1
  · rw [measureReal_def, measureReal_def, show {ω : Bool × Bool | ω.1 = true} = {true} ×ˢ Set.univ by ext; simp, Measure.prod_prod, measure_univ]; simp
  · rw [measureReal_def, measureReal_def, show {ω : Bool × Bool | ω.2 = true} = Set.univ ×ˢ {true} by ext; simp, Measure.prod_prod, measure_univ]; simp

end AISafetyAtlas.Examples.Learning.IndependentGates
