module

public import AISafetyAtlas.Sovereignty.OrbitRationalities
public import AISafetyAtlas.Examples.Sovereignty.EUDetermined
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Seven kinds of choice among three outcomes

Print's own example for proposition A.11 (table 2 and the text after definition
A.7): three outcomes, the choice set `{e₀, e₁, e₂}`, and the sets `A = {e₀}` and
`B = {e₁, e₂}`. `B` contains two copies of `A`, so for each of the seven rules at
least twice as many utilities favour `B`, in every orbit.

At the utility `(10, 5, 0)`, the first column of print's table 2, `A` is favoured. So
the count of utilities that favour `A` is not zero, for single utilities
(`favours_firstOutcome`) and for distributions (`favours_firstOutcome_distribution`).
-/

namespace AISafetyAtlas.Examples.Sovereignty

open AISafetyAtlas.Sovereignty
open MeasureTheory
open scoped Pointwise

/-- The lottery that gives outcome `i` for sure. -/
@[expose] public noncomputable def sureOutcome (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- Expected utility: the dot product. -/
@[expose] public noncomputable def dotUtility (x u : Fin 3 → ℝ) : ℝ := ∑ i, x i * u i

/-- The expected utility of a sure outcome is the utility of the outcome. -/
public theorem dotUtility_outcome (i : Fin 3) (u : Fin 3 → ℝ) :
    dotUtility (sureOutcome i) u = u i := by
  simp [dotUtility, sureOutcome, Pi.single_apply]

/-- Permuting outcomes in the lottery and in the utility changes nothing. -/
public theorem dotUtility_smul (g : Equiv.Perm (Fin 3)) (x u : Fin 3 → ℝ) :
    dotUtility (g • x) (g • u) = dotUtility x u :=
  Equiv.sum_comp g.symm fun i => x i * u i

/-- Expected utility is measurable in the utility. -/
public theorem measurable_dotUtility (x : Fin 3 → ℝ) :
    Measurable (dotUtility x) :=
  Finset.measurable_fun_sum _ fun i _ =>
    (measurable_pi_apply (X := fun _ : Fin 3 => ℝ) i).const_mul (x i)

/-- Permuting the coordinates is measurable. -/
public instance measurableConstSMul_perm :
    MeasurableConstSMul (Equiv.Perm (Fin 3)) (Fin 3 → ℝ) where
  measurable_const_smul g := measurable_pi_lambda _ fun i => measurable_pi_apply (g.symm i)

/-- A permutation moves sure outcomes to sure outcomes. -/
public theorem smul_outcome (g : Equiv.Perm (Fin 3)) (i : Fin 3) :
    g • sureOutcome i = sureOutcome (g i) := by
  funext j
  show (Pi.single i 1 : Fin 3 → ℝ) (g.symm j) = (Pi.single (g i) 1 : Fin 3 → ℝ) j
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

/-- The sure outcomes in `S`. -/
@[expose] public noncomputable def outcomes (S : Finset (Fin 3)) : Finset (Fin 3 → ℝ) :=
  S.image sureOutcome

/-- A permutation moves a set of outcomes to the set of moved outcomes. -/
public theorem smul_outcomes (g : Equiv.Perm (Fin 3)) (S : Finset (Fin 3)) :
    g • outcomes S = outcomes (S.image g) := by
  rw [outcomes, outcomes, Finset.smul_finset_def, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun i _ => smul_outcome g i

/-- Print's two involutions: swap outcome `0` with `1`, and swap it with `2`. -/
@[expose] public def twoSwaps : Fin 2 → Equiv.Perm (Fin 3) :=
  ![Equiv.swap 0 1, Equiv.swap 0 2]

/-- The two copies of `{0}` inside `{1, 2}`. -/
@[expose] public def twoCopies : Fin 2 → Finset (Fin 3) := ![{1}, {2}]

/-- The two swaps fix the choice set. -/
public theorem twoSwaps_fix (i : Fin 2) :
    twoSwaps i • outcomes Finset.univ = outcomes Finset.univ := by
  rw [smul_outcomes, Finset.image_univ_equiv]

/-- **`{e₁, e₂}` contains two copies of `{e₀}`**, print's example after definition A.7. -/
public theorem outcomes_supersetCopies :
    SupersetCopies (Equiv.Perm (Fin 3)) 2 (outcomes {1, 2}) (outcomes {0})
      (fun i => outcomes (twoCopies i)) twoSwaps := by
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact Equiv.swap_mul_self _ _
  · rw [smul_outcomes]
    exact Finset.image_subset_image (by revert i; decide)
  · exact Finset.image_subset_image (by revert i; decide)
  · rw [smul_outcomes]
    have h : (twoCopies j).image (twoSwaps i) = twoCopies j := by
      revert i j
      decide
    rw [h]

theorem outcomes_subset (S : Finset (Fin 3)) : outcomes S ⊆ outcomes Finset.univ :=
  Finset.image_subset_image (Finset.subset_univ S)

/-! ## The seven items -/

/-- Item 1: the best outcome. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {1, 2})) :=
  isOptimalChoice_mostOrbit_distribution (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 2: a random one of the best outcomes. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (fracOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (fracOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {1, 2})) :=
  fracOptimalChoice_mostOrbit_distribution (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 3: the worst outcome. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (antiOptChoice dotUtility (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (antiOptChoice dotUtility (outcomes Finset.univ)) (outcomes {1, 2})) :=
  antiOptChoice_mostOrbit_distribution (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 4: Boltzmann choice at temperature `1`, as in print's table 2c. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (boltzmannChoice dotUtility 1 (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (boltzmannChoice dotUtility 1 (outcomes Finset.univ)) (outcomes {1, 2})) :=
  boltzmannChoice_mostOrbit_distribution 1 (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 5: the best of two draws. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (bestOfChoice dotUtility 2 (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (bestOfChoice dotUtility 2 (outcomes Finset.univ)) (outcomes {1, 2})) :=
  bestOfChoice_mostOrbit_distribution 2 (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 6: satisficing at threshold `3`, as in print's table 2d. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (satisficeChoice dotUtility 3 (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (satisficeChoice dotUtility 3 (outcomes Finset.univ)) (outcomes {1, 2})) :=
  satisficeChoice_mostOrbit_distribution 3 (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix outcomes_supersetCopies (outcomes_subset _)
    (outcomes_subset _)

/-- Item 7: quantilizing with uniform weights and `q = 1/2`, for single utilities. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (Fin 3 → ℝ))
    (quantilizeChoice dotUtility (fun _ => 1 / 3) (1 / 2) (outcomes Finset.univ)
      (outcomes {0}))
    (quantilizeChoice dotUtility (fun _ => 1 / 3) (1 / 2) (outcomes Finset.univ)
      (outcomes {1, 2})) :=
  quantilizeChoice_mostOrbit (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix (fun _ _ => by norm_num) (fun _ _ _ => rfl)
    (by norm_num) outcomes_supersetCopies (outcomes_subset _) (outcomes_subset _)

/-- And for distributions over utilities. -/
example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (quantilizeChoice dotUtility (fun _ => 1 / 3) (1 / 2)
      (outcomes Finset.univ)) (outcomes {0}))
    (meanChoice (quantilizeChoice dotUtility (fun _ => 1 / 3) (1 / 2)
      (outcomes Finset.univ)) (outcomes {1, 2})) :=
  quantilizeChoice_mostOrbit_distribution (fun i => dotUtility_smul (twoSwaps i))
    measurable_dotUtility twoSwaps_fix (fun _ _ => by norm_num) (fun _ _ _ => rfl)
    (by norm_num) outcomes_supersetCopies (outcomes_subset _) (outcomes_subset _)

/-! ## The counts are not zero -/

/-- The utility in the first column of print's table 2. -/
@[expose] public noncomputable def firstColumn : Fin 3 → ℝ := ![10, 5, 0]

theorem optimal_first :
    isOptimalChoice dotUtility (outcomes Finset.univ) (outcomes {0}) firstColumn = 1 := by
  rw [isOptimalChoice, if_pos]
  refine ⟨sureOutcome 0, Finset.mem_image_of_mem _ (Finset.mem_singleton_self 0), fun c hc => ?_⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hc
  rw [dotUtility_outcome, dotUtility_outcome]
  fin_cases i <;> norm_num [firstColumn]

theorem optimal_others :
    isOptimalChoice dotUtility (outcomes Finset.univ) (outcomes {1, 2}) firstColumn = 0 := by
  rw [isOptimalChoice, if_neg]
  rintro ⟨x, hx, h⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  have h0 := h (sureOutcome 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
  rw [dotUtility_outcome, dotUtility_outcome] at h0
  fin_cases i
  · simp at hi
  · norm_num [firstColumn] at h0
  · norm_num [firstColumn] at h0

/-- **Some utility favours `{e₀}`**, so the theorem's count is not `2 · 0 ≤ _`. -/
public theorem favours_firstOutcome :
    firstColumn ∈ orbitAgainst (Equiv.Perm (Fin 3)) Set.univ
      (isOptimalChoice dotUtility (outcomes Finset.univ) (outcomes {0}))
      (isOptimalChoice dotUtility (outcomes Finset.univ) (outcomes {1, 2})) firstColumn := by
  refine ⟨⟨MulAction.mem_orbit_self _, Set.mem_univ _⟩, ?_⟩
  rw [optimal_first, optimal_others]
  exact zero_lt_one

/-- The distribution that is certain of a utility. -/
@[expose] public noncomputable def certain (u : Fin 3 → ℝ) : ProbabilityMeasure (Fin 3 → ℝ) :=
  ⟨Measure.dirac u, inferInstance⟩

/-- **Some distribution favours `{e₀}`.** -/
public theorem favours_firstOutcome_distribution :
    certain firstColumn ∈ orbitAgainst (Equiv.Perm (Fin 3)) Set.univ
      (meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {0}))
      (meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ)) (outcomes {1, 2}))
      (certain firstColumn) := by
  refine ⟨⟨MulAction.mem_orbit_self _, Set.mem_univ _⟩, ?_⟩
  have hmean : ∀ X, meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ)) X
      (certain firstColumn)
        = isOptimalChoice dotUtility (outcomes Finset.univ) X firstColumn :=
    fun X => integral_dirac _ firstColumn
  rw [hmean, hmean, optimal_first, optimal_others]
  exact zero_lt_one

/-- **Moving a certain utility gives the moved utility for certain.** -/
example (g : Equiv.Perm (Fin 3)) (u : Fin 3 → ℝ) :
    ((g • certain u : ProbabilityMeasure (Fin 3 → ℝ)) : Measure (Fin 3 → ℝ))
      = Measure.dirac (g • u) := by
  rw [coe_smul_probabilityMeasure]
  exact Measure.map_dirac' (measurable_const_smul g) u

/-! ## The definitions as printed -/

/-- `IsOptimal` with print's two maxima. -/
example (u : Fin 3 → ℝ) :
    isOptimalChoice dotUtility (outcomes {0, 1}) (outcomes {0}) u
      = if (outcomes {0, 1}).sup' ⟨sureOutcome 0, by simp [outcomes]⟩ (fun c => dotUtility c u)
          ≤ (outcomes {0}).sup' ⟨sureOutcome 0, by simp [outcomes]⟩ (fun x => dotUtility x u)
        then 1 else 0 :=
  isOptimalChoice_eq_sup' _ _ _ u

/-- The worst outcome for `u` is the best one for `-u`. -/
example (X : Finset (Fin 3 → ℝ)) (u : Fin 3 → ℝ) :
    antiOptChoice dotUtility (outcomes Finset.univ) X u
      = isOptimalChoice (fun x u => -dotUtility x u) (outcomes Finset.univ) X u :=
  antiOptChoice_eq _ _ _ _

theorem outcome_injective : Function.Injective sureOutcome := fun i j h => by
  by_contra hij
  have := congrFun h i
  simp [sureOutcome, hij] at this

/-- **At `q = 1` the quantile threshold is `-∞`**: every real number qualifies. A real
infimum would not give this. -/
public theorem quantileThreshold_one (u : Fin 3 → ℝ) :
    quantileThreshold dotUtility (fun _ => 1 / 3) 1 (outcomes Finset.univ) u = ⊥ := by
  refine EReal.eq_bot_iff_forall_lt _ |>.2 fun M => ?_
  refine (quantileThreshold_lt_iff (fun _ _ => by norm_num) M).2 ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => by norm_num).trans ?_
  rw [outcomes, Finset.sum_const, Finset.card_image_of_injective _ outcome_injective]
  norm_num

/-- **So at `q = 1` a quantilizer draws from the base distribution**: it chooses from
`{e₁, e₂}` with probability `2/3`, whatever the utility. -/
public theorem quantilizeChoice_one (u : Fin 3 → ℝ) :
    quantilizeChoice dotUtility (fun _ => 1 / 3) 1 (outcomes Finset.univ)
      (outcomes {1, 2}) u = 2 / 3 := by
  have habove : aboveThreshold dotUtility (fun _ => 1 / 3) 1 (outcomes Finset.univ) u
      = outcomes Finset.univ :=
    Finset.filter_true_of_mem fun x _ => by
      rw [quantileThreshold_one]
      exact EReal.bot_lt_coe _
  have hat : atThreshold dotUtility (fun _ => 1 / 3) 1 (outcomes Finset.univ) u = ∅ :=
    Finset.filter_false_of_mem fun x _ => by
      rw [quantileThreshold_one]
      exact EReal.coe_ne_bot _
  rw [quantilizeChoice, habove, hat, Finset.sum_congr rfl (g := fun _ => (1 / 3 : ℝ))]
  · rw [outcomes, Finset.sum_const, Finset.card_image_of_injective _ outcome_injective,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide]
    norm_num
  · intro x hx
    rw [if_pos (outcomes_subset _ hx)]
    simp

/-- **At `q = 1/2` and the utility `(10, 5, 0)` the threshold is `5`**: the one better
outcome has weight `1/3`, and with the outcome at `5` the weight is `2/3`. -/
public theorem quantileThreshold_half :
    quantileThreshold dotUtility (fun _ => 1 / 3) (1 / 2) (outcomes Finset.univ)
      firstColumn = ((5 : ℝ) : EReal) := by
  have hsum : ∀ r : Fin 3 → Prop, ∀ s : (Fin 3 → ℝ) → Prop, ∀ [DecidablePred r]
      [DecidablePred s], (∀ i, s (sureOutcome i) ↔ r i) →
      ∑ _x ∈ (outcomes Finset.univ).filter s, (1 / 3 : ℝ)
        = ((Finset.univ.filter r).card : ℝ) * (1 / 3) := by
    intro r s _ _ h
    rw [outcomes, Finset.filter_image, Finset.sum_const,
      Finset.card_image_of_injective _ outcome_injective, nsmul_eq_mul]
    simp only [h]
  refine le_antisymm ?_ (not_lt.1 ?_)
  · rw [quantileThreshold_le_iff (fun _ _ => by norm_num) (by norm_num),
      hsum (fun i => i = 0) _ fun i => ?_]
    · rw [show (Finset.univ.filter fun i : Fin 3 => i = 0).card = 1 by decide]
      norm_num
    · rw [dotUtility_outcome]
      fin_cases i <;> norm_num [firstColumn]
  · rw [quantileThreshold_lt_iff (fun _ _ => by norm_num),
      hsum (fun i => i ≠ 2) _ fun i => ?_]
    · rw [show (Finset.univ.filter fun i : Fin 3 => i ≠ 2).card = 2 by decide]
      norm_num
    · rw [dotUtility_outcome]
      fin_cases i <;> (norm_num [firstColumn]; decide)

/-- Quantilizing is measurable for weights that no permutation preserves, here `0` for
`e₀` and `1` for the others. -/
example : Measurable (quantilizeChoice dotUtility (fun x => if x = sureOutcome 0 then 0 else 1)
    (1 / 2) (outcomes Finset.univ) (outcomes {1, 2})) :=
  (quantilizeChoice_measurable_and_bounded measurable_dotUtility
    (fun x _ => by split_ifs <;> norm_num) (by norm_num) _).1

/-- What is above the threshold has weight at most `q`. -/
example (u : Fin 3 → ℝ) :
    ∑ x ∈ aboveThreshold dotUtility (fun _ => 1 / 3) (1 / 2) (outcomes Finset.univ) u,
      (fun _ => 1 / 3 : (Fin 3 → ℝ) → ℝ) x ≤ 1 / 2 :=
  sum_aboveThreshold_le (fun _ _ => by norm_num) (by norm_num)

/-! ## A further rule, and lemma B.5 -/

/-- **An eighth rule: at random, whatever the utility.** The four checks of
`SymmetricChoice` are enough for both forms of the result. -/
public theorem card_symmetric :
    SymmetricChoice (outcomes Finset.univ) twoSwaps
      (fun X (_ : Fin 3 → ℝ) => (X.card : ℝ) / 3) where
  invariant i X _ u := by rw [Finset.card_smul_finset]
  mono X Y hXY _ u :=
    div_le_div_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card hXY)) (by norm_num)
  measurable X _ := measurable_const
  bounded X _ := ⟨_, fun _ => le_rfl⟩

example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (Fin 3 → ℝ))
    (fun _ => ((outcomes {0}).card : ℝ) / 3) (fun _ => ((outcomes {1, 2}).card : ℝ) / 3) :=
  SymmetricChoice.mostOrbit card_symmetric twoSwaps_fix outcomes_supersetCopies
    (outcomes_subset _) (outcomes_subset _)

example : MostOrbit (Equiv.Perm (Fin 3)) 2 (Set.univ : Set (ProbabilityMeasure (Fin 3 → ℝ)))
    (meanChoice (fun X (_ : Fin 3 → ℝ) => (X.card : ℝ) / 3) (outcomes {0}))
    (meanChoice (fun X (_ : Fin 3 → ℝ) => (X.card : ℝ) / 3) (outcomes {1, 2})) :=
  SymmetricChoice.mostOrbit_distribution card_symmetric twoSwaps_fix
    outcomes_supersetCopies (outcomes_subset _) (outcomes_subset _)

/-- The rule that asks whether outcome `0` is at least as good as outcome `1` only
compares options, so it is measurable. -/
example : Measurable fun u : Fin 3 → ℝ =>
    if dotUtility (sureOutcome 1) u ≤ dotUtility (sureOutcome 0) u then (1 : ℝ) else 0 :=
  (measurable_and_bounded_of_order measurable_dotUtility (outcomes Finset.univ) _
    fun u u' h => by
      simp only [h (sureOutcome 1) (Finset.mem_image_of_mem _ (Finset.mem_univ 1)) (sureOutcome 0)
        (Finset.mem_image_of_mem _ (Finset.mem_univ 0))]).1

/-- **Lemma B.5 for an invariant function**: the mean chance that `X` has the best
outcome is unchanged when `X` and the distribution are permuted together. -/
public theorem isOptimalChoice_mean_invariant :
    InvariantUnderJointPerm {X | X ⊆ outcomes Finset.univ} Set.univ twoSwaps
      (meanChoice (isOptimalChoice dotUtility (outcomes Finset.univ))) := by
  have h := isOptimalChoice_symmetric (φ := twoSwaps)
    (fun i => dotUtility_smul (twoSwaps i)) measurable_dotUtility twoSwaps_fix
  refine InvariantUnderJointPerm.meanChoice (fun i X hX u _ => h.invariant i X hX u)
    (fun i X hX => ?_) h.measurable
  rw [← twoSwaps_fix i]
  exact Finset.smul_finset_subset_smul_finset hX

/-- **Lemma B.5 for an increasing function that is not invariant**: the rule that gives
`0` to the set `{e₀}` and `1` to every other set. -/
example : IncreasingUnderJointPerm {X | X ⊆ outcomes Finset.univ} Set.univ
    (fun _ : Fin 1 => (1 : Equiv.Perm (Fin 3)))
    (meanChoice fun X (_ : Fin 3 → ℝ) => if X = outcomes {0} then (0 : ℝ) else 1) :=
  IncreasingUnderJointPerm.meanChoice (fun i X _ u _ => by rw [one_smul])
    (fun i X hX => by rwa [one_smul]) (fun _ _ => measurable_const)
    fun _ _ => ⟨_, fun _ => le_rfl⟩

end AISafetyAtlas.Examples.Sovereignty
