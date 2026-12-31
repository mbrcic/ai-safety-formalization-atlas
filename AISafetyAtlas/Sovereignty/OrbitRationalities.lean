module

public import AISafetyAtlas.Sovereignty.EUDetermined
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.EReal.Basic

/-!
# Seven kinds of choice favour the larger set of options

Turner and Tadepalli, *Parametrically Retargetable Decision-Makers Tend To Seek
Power*, arXiv:2206.13477v2: definitions A.2 to A.5 and A.8 to A.10, proposition
A.11, lemma B.5 and definition B.12.

An agent chooses from a finite set `C` of options. If `B ⊆ C` contains `n` copies
of `A ⊆ C`, then in every orbit of utilities at least `n` times as many favour `B`
as favour `A`. Proposition A.11 says that this does not need an optimal agent. It
holds for

1. the best option, `isOptimalChoice`;
2. a random one of the best options, `fracOptimalChoice`;
3. the worst option, `antiOptChoice`;
4. Boltzmann choice, `boltzmannChoice`;
5. the best of `k` random draws, `bestOfChoice`;
6. a random option that is good enough, `satisficeChoice`;
7. quantilizing, `quantilizeChoice`.

It holds for orbits of single utilities and for orbits of probability distributions
over utilities. `SymmetricChoice` lists what a rule needs, so that a further rule
needs only these four checks.

## How the statements compare with the source

* Print's options and utilities are vectors in `ℝᵈ`, permuted by `S_d` and paired
  by the dot product. Here they are two sets on which any finite group acts, with
  any pairing that the `φ i` preserve and that is measurable in the utility.
* Print asks that `B` contains copies of `A`. Definition B.8's superset copies are
  enough, as in `eu_determined_mostOrbit`.
* Print states item 7 for single utilities and for the uniform base distribution.
  `quantilizeChoice_mostOrbit` has any base weights that the `φ i` preserve, and
  `quantilizeChoice_mostOrbit_distribution` proves it for distributions over
  utilities too. The second is the last sentence of print's conjecture B.13, for
  these weights. The first sentence of the conjecture, about weights that are only
  larger on `B` than on `A`, is not treated.
* In definition B.12 the threshold is an infimum of real numbers. For `q = 1` every
  real number qualifies and the infimum is `-∞`, so `quantileThreshold` is an
  extended real number.
* The proof of lemma B.5 says that permutation matrices have determinant `1`. An odd
  permutation has determinant `-1`. The lemma is true: it needs no determinant, only
  the formula for integrals against a pushforward.
-/

namespace AISafetyAtlas.Sovereignty

open MeasureTheory
open scoped Pointwise

universe u v w

/-! As in `AISafetyAtlas.Sovereignty.EUDetermined`, nothing here is about power: `A`,
`B` and `C` are sets of options. Print's claim about power needs its appendix D. -/

/-! ## Distributions over utilities -/

section Distributions

variable {G : Type u} [Group G] {U : Type v} [MulAction G U] [MeasurableSpace U]
  [MeasurableConstSMul G U]

/-- **Definition A.9.** A group element moves a probability distribution by moving
each utility: `g • μ` is the pushforward of `μ` under `u ↦ g • u`.

With it, definition A.10's orbit of a distribution is `MulAction.orbit G μ`, and
`MostOrbit` applies to distributions. -/
public noncomputable instance pushforwardAction :
    MulAction G (ProbabilityMeasure U) where
  smul g μ := μ.map (f := fun u => g • u) (measurable_const_smul g).aemeasurable
  one_smul μ := by
    apply Subtype.ext
    show (μ : Measure U).map (fun u => (1 : G) • u) = μ
    simp
  mul_smul g h μ := by
    apply Subtype.ext
    show (μ : Measure U).map (fun u => (g * h) • u)
      = ((μ : Measure U).map fun u => h • u).map fun u => g • u
    rw [Measure.map_map (measurable_const_smul g) (measurable_const_smul h)]
    simp only [Function.comp_def, mul_smul]

/-- The moved distribution as a measure. -/
public theorem coe_smul_probabilityMeasure (g : G) (μ : ProbabilityMeasure U) :
    ((g • μ : ProbabilityMeasure U) : Measure U) = (μ : Measure U).map fun u => g • u :=
  rfl

/-- **Definition A.8's shorthand** `f(X ∣ 𝒟)`: the mean of `f S u` when the utility
`u` is drawn from `μ`. -/
@[expose] public noncomputable def meanChoice {𝔈 : Type w} (f : 𝔈 → U → ℝ) (S : 𝔈)
    (μ : ProbabilityMeasure U) : ℝ :=
  ∫ u, f S u ∂(μ : Measure U)

variable {𝔈 : Type w} [MulAction G 𝔈] {n : ℕ} {E : Set 𝔈} {φ : Fin n → G}
  {f : 𝔈 → U → ℝ}

omit [MeasurableSpace U] [MeasurableConstSMul G U] [MulAction G 𝔈] in
/-- A bounded measurable function has a mean under every distribution. -/
theorem integrable_of_measurable_of_bounded [MeasurableSpace U] {F : U → ℝ}
    (hF : Measurable F) (hb : ∃ c, ∀ u, |F u| ≤ c) (μ : ProbabilityMeasure U) :
    Integrable F (μ : Measure U) := by
  obtain ⟨c, hc⟩ := hb
  exact Integrable.of_bound hF.aestronglyMeasurable c
    (Filter.Eventually.of_forall fun u => by simpa [Real.norm_eq_abs] using hc u)

omit [MulAction G 𝔈] in
/-- The mean after moving the distribution is the mean of the moved function. -/
theorem meanChoice_smul (g : G) {S : 𝔈} (hS : Measurable (f S))
    (μ : ProbabilityMeasure U) :
    meanChoice f S (g • μ) = ∫ u, f S (g • u) ∂(μ : Measure U) := by
  rw [meanChoice, coe_smul_probabilityMeasure]
  exact integral_map (measurable_const_smul g).aemeasurable hS.aestronglyMeasurable

/-- **Lemma B.5.** If `f` is increasing under joint permutation, then so is its mean
over a distribution of utilities.

Print's one bound for all of `f` is here one bound for each option set. -/
public theorem IncreasingUnderJointPerm.meanChoice
    (h : IncreasingUnderJointPerm E Set.univ φ f)
    (hE : ∀ i, ∀ S ∈ E, φ i • S ∈ E) (hmeas : ∀ S ∈ E, Measurable (f S))
    (hbdd : ∀ S ∈ E, ∃ c, ∀ u, |f S u| ≤ c) :
    IncreasingUnderJointPerm E Set.univ φ (Sovereignty.meanChoice f) := by
  intro i S hS μ _
  rw [meanChoice_smul (φ i) (hmeas _ (hE i S hS)) μ]
  refine integral_mono (integrable_of_measurable_of_bounded (hmeas S hS) (hbdd S hS) μ)
    (integrable_of_measurable_of_bounded
      ((hmeas _ (hE i S hS)).comp (measurable_const_smul (φ i))) ?_ μ)
    fun u => h i S hS u (Set.mem_univ u)
  obtain ⟨c, hc⟩ := hbdd _ (hE i S hS)
  exact ⟨c, fun u => hc _⟩

/-- **Lemma B.5, its last sentence.** If `f` is invariant under joint permutation,
then so is its mean. This half needs no bound. -/
public theorem InvariantUnderJointPerm.meanChoice
    (h : InvariantUnderJointPerm E Set.univ φ f)
    (hE : ∀ i, ∀ S ∈ E, φ i • S ∈ E) (hmeas : ∀ S ∈ E, Measurable (f S)) :
    InvariantUnderJointPerm E Set.univ φ (Sovereignty.meanChoice f) := by
  intro i S hS μ _
  rw [meanChoice_smul (φ i) (hmeas _ (hE i S hS)) μ]
  exact integral_congr_ae (Filter.Eventually.of_forall fun u => h i S hS u (Set.mem_univ u))

end Distributions

/-! ## What a choice rule needs -/

section Choice

variable {G : Type u} [Group G] {V : Type w} [DecidableEq V] [MulAction G V]
  {U : Type v} [MulAction G U] [MeasurableSpace U]

/-- **What the proof of proposition A.11 uses about a choice rule.** `p X u` is how
likely the agent with utility `u` is to choose from `X`, a subset of the options `C`.

The rule does not change when the options and the utility are permuted together; more
options are at least as likely; and `p X` is measurable and bounded, so that it has a
mean under every distribution of utilities. -/
public structure SymmetricChoice {n : ℕ} (C : Finset V) (φ : Fin n → G)
    (p : Finset V → U → ℝ) : Prop where
  /-- Options and utility can be permuted together. -/
  invariant : ∀ i, ∀ X ⊆ C, ∀ u, p X u = p (φ i • X) (φ i • u)
  /-- More options are at least as likely. -/
  mono : ∀ X Y, X ⊆ Y → Y ⊆ C → ∀ u, p X u ≤ p Y u
  /-- The rule is measurable in the utility. -/
  measurable : ∀ X ⊆ C, Measurable (p X)
  /-- And bounded in the utility. -/
  bounded : ∀ X ⊆ C, ∃ c, ∀ u, |p X u| ≤ c

variable {n : ℕ} {A B C : Finset V} {Bstar : Fin n → Finset V} {φ : Fin n → G}
  {p : Finset V → U → ℝ}

omit [MeasurableSpace U] [MulAction G U] in
theorem smul_subset_of_fixes (hC : ∀ i, φ i • C = C) (i : Fin n) {X : Finset V}
    (hX : X ⊆ C) : φ i • X ⊆ C := by
  rw [← hC i]
  exact Finset.smul_finset_subset_smul_finset hX

/-- **For single utilities.** In every orbit of utilities, at least `n` times as many
favour `B` as favour `A`. -/
public theorem SymmetricChoice.mostOrbit [Finite G] (hp : SymmetricChoice C φ p)
    (hC : ∀ i, φ i • C = C) (hcopies : SupersetCopies G n B A Bstar φ)
    (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set U) (p A) (p B) := by
  -- the rule is monotone only inside `C`, so cut every option set down to `C`
  have key := mostOrbit_of_supersetCopies (G := G) (Θ := (Set.univ : Set U))
    (E := {X | X ⊆ C}) (f := fun X u => p (X ∩ C) u) (A := A) (B := B)
    (Bstar := Bstar) (φ := φ) (fun _ _ _ => Set.mem_univ _) hA hB
    (fun i => (hcopies.2.2.1 i).trans hB) (fun i => smul_subset_of_fixes hC i hA)
    hcopies ?_ ?_
  · simpa only [Finset.inter_eq_left.2 hA, Finset.inter_eq_left.2 hB] using key
  · intro i S hS u _
    have hS' : S ⊆ C := hS
    show p (S ∩ C) u ≤ p ((φ i • S) ∩ C) (φ i • u)
    rw [Finset.inter_eq_left.2 hS', Finset.inter_eq_left.2 (smul_subset_of_fixes hC i hS')]
    exact (hp.invariant i S hS' u).le
  · intro S _ T _ hST u
    exact hp.mono _ _ (Finset.inter_subset_inter_right hST) Finset.inter_subset_right u

/-- **For distributions over utilities.** In every orbit of distributions, at least
`n` times as many favour `B` as favour `A`. -/
public theorem SymmetricChoice.mostOrbit_distribution [Finite G] [MeasurableConstSMul G U]
    (hp : SymmetricChoice C φ p) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U)) (meanChoice p A)
      (meanChoice p B) := by
  have hinv : InvariantUnderJointPerm {X : Finset V | X ⊆ C} Set.univ φ (meanChoice p) :=
    InvariantUnderJointPerm.meanChoice (fun i S hS u _ => hp.invariant i S hS u)
      (fun i S hS => smul_subset_of_fixes hC i hS) hp.measurable
  have key := mostOrbit_of_supersetCopies (G := G)
    (Θ := (Set.univ : Set (ProbabilityMeasure U)))
    (E := {X | X ⊆ C}) (f := fun X μ => meanChoice p (X ∩ C) μ) (A := A) (B := B)
    (Bstar := Bstar) (φ := φ) (fun _ _ _ => Set.mem_univ _) hA hB
    (fun i => (hcopies.2.2.1 i).trans hB) (fun i => smul_subset_of_fixes hC i hA)
    hcopies ?_ ?_
  · simpa only [Finset.inter_eq_left.2 hA, Finset.inter_eq_left.2 hB] using key
  · intro i S hS μ _
    have hS' : S ⊆ C := hS
    show meanChoice p (S ∩ C) μ ≤ meanChoice p ((φ i • S) ∩ C) (φ i • μ)
    rw [Finset.inter_eq_left.2 hS', Finset.inter_eq_left.2 (smul_subset_of_fixes hC i hS')]
    exact (hinv i S hS' μ (Set.mem_univ μ)).le
  · intro S _ T _ hST μ
    have hS : S ∩ C ⊆ C := Finset.inter_subset_right
    have hT : T ∩ C ⊆ C := Finset.inter_subset_right
    exact integral_mono
      (integrable_of_measurable_of_bounded (hp.measurable _ hS) (hp.bounded _ hS) μ)
      (integrable_of_measurable_of_bounded (hp.measurable _ hT) (hp.bounded _ hT) μ)
      fun u => hp.mono _ _ (Finset.inter_subset_inter_right hST) hT u

end Choice

/-! ## The seven rules -/

section Rules

variable {V : Type w} [DecidableEq V] {U : Type v}

/-- The best options of `C` for the utility `u`: print's `arg max_{c ∈ C} cᵀu`. -/
@[expose] public noncomputable def optimalOptions (pair : V → U → ℝ) (C : Finset V)
    (u : U) : Finset V :=
  C.filter fun x => ∀ c ∈ C, pair c u ≤ pair x u

/-- **Definition A.2, `IsOptimal`.** It is `1` if some option in `X` is at least as
good as every option in `C`, and `0` otherwise. -/
@[expose] public noncomputable def isOptimalChoice (pair : V → U → ℝ) (C X : Finset V)
    (u : U) : ℝ :=
  if ∃ x ∈ X, ∀ c ∈ C, pair c u ≤ pair x u then 1 else 0

/-- **Print's FracOptimal, proposition A.11's item 2.** The chance that a uniformly random
one of the best options lies in `X`. -/
@[expose] public noncomputable def fracOptimalChoice (pair : V → U → ℝ) (C X : Finset V)
    (u : U) : ℝ :=
  ((optimalOptions pair C u ∩ X).card : ℝ) / (optimalOptions pair C u).card

/-- **Definition A.3, print's AntiOpt.** It is `1` if some option in `X` is at most as good
as every option in `C`, and `0` otherwise. -/
@[expose] public noncomputable def antiOptChoice (pair : V → U → ℝ) (C X : Finset V)
    (u : U) : ℝ :=
  if ∃ x ∈ X, ∀ c ∈ C, pair x u ≤ pair c u then 1 else 0

/-- **Definition A.4, Boltzmann rationality at temperature `T`.** Options are chosen
with chances proportional to `exp (T⁻¹ · utility)`. -/
@[expose] public noncomputable def boltzmannChoice (pair : V → U → ℝ) (T : ℝ)
    (C X : Finset V) (u : U) : ℝ :=
  (∑ x ∈ X, Real.exp (T⁻¹ * pair x u)) / ∑ c ∈ C, Real.exp (T⁻¹ * pair c u)

/-- **`best-of-k`, proposition A.11's item 5.** Draw `k` options from `C`
independently and uniformly, and choose at random among the best of the drawn ones:
the chance that the choice lies in `X`. As in print, the drawn options form a set, so
an option that is drawn twice counts once. -/
@[expose] public noncomputable def bestOfChoice (pair : V → U → ℝ) (k : ℕ)
    (C X : Finset V) (u : U) : ℝ :=
  (∑ a ∈ Fintype.piFinset fun _ : Fin k => C,
    fracOptimalChoice pair (Finset.univ.image a) (X ∩ Finset.univ.image a) u)
      / (C.card : ℝ) ^ k

/-- **Definition A.5, satisficing.** Among the options with utility at least `t`, the
part that lies in `X`; `0` if there are none. -/
@[expose] public noncomputable def satisficeChoice (pair : V → U → ℝ) (t : ℝ)
    (C X : Finset V) (u : U) : ℝ :=
  ((X ∩ C.filter fun c => t ≤ pair c u).card : ℝ) / (C.filter fun c => t ≤ pair c u).card

/-- **Definition B.12, the threshold (49).** The infimum of the real numbers `M` such
that the options with utility above `M` have weight at most `q`. It is `-∞` if every
`M` qualifies, as for `q = 1`. -/
@[expose] public noncomputable def quantileThreshold (pair : V → U → ℝ) (P : V → ℝ)
    (q : ℝ) (C : Finset V) (u : U) : EReal :=
  sInf ((fun M : ℝ => (M : EReal)) '' {M : ℝ | ∑ x ∈ C.filter (fun x => M < pair x u), P x ≤ q})

/-- The options above the threshold. -/
@[expose] public noncomputable def aboveThreshold (pair : V → U → ℝ) (P : V → ℝ)
    (q : ℝ) (C : Finset V) (u : U) : Finset V :=
  C.filter fun x => quantileThreshold pair P q C u < (pair x u : EReal)

/-- The options at the threshold. -/
@[expose] public noncomputable def atThreshold (pair : V → U → ℝ) (P : V → ℝ)
    (q : ℝ) (C : Finset V) (u : U) : Finset V :=
  C.filter fun x => (pair x u : EReal) = quantileThreshold pair P q C u

/-- **Definition B.12, quantilizing, equation (50).** The options above the threshold
keep their weight, those at the threshold share what is left of `q`, and the total is
divided by `q`. -/
@[expose] public noncomputable def quantilizeChoice (pair : V → U → ℝ) (P : V → ℝ)
    (q : ℝ) (C X : Finset V) (u : U) : ℝ :=
  ∑ x ∈ X, P x / q * ((if x ∈ aboveThreshold pair P q C u then 1 else 0)
    + (if x ∈ atThreshold pair P q C u then 1 else 0)
        / (∑ c ∈ atThreshold pair P q C u, P c)
        * (q - ∑ c ∈ aboveThreshold pair P q C u, P c))

omit [DecidableEq V] in
/-- **`IsOptimal` as print writes it**, with the two maxima, for nonempty sets. -/
public theorem isOptimalChoice_eq_sup' (pair : V → U → ℝ) {C X : Finset V}
    (hC : C.Nonempty) (hX : X.Nonempty) (u : U) :
    isOptimalChoice pair C X u
      = if C.sup' hC (fun c => pair c u) ≤ X.sup' hX (fun x => pair x u) then 1 else 0 := by
  rw [isOptimalChoice]
  congr 1
  simp only [Finset.sup'_le_iff, eq_iff_iff]
  constructor
  · rintro ⟨x, hx, h⟩ c hc
    exact (h c hc).trans (Finset.le_sup' (fun x => pair x u) hx)
  · intro h
    obtain ⟨x, hx, hxe⟩ := X.exists_mem_eq_sup' hX fun x => pair x u
    exact ⟨x, hx, fun c hc => hxe ▸ h c hc⟩

omit [DecidableEq V] in
/-- **Minimizing a utility is maximizing its negative**, print's remark before
definition A.3. -/
public theorem antiOptChoice_eq (pair : V → U → ℝ) (C X : Finset V) (u : U) :
    antiOptChoice pair C X u = isOptimalChoice (fun x u => -pair x u) C X u := by
  simp only [antiOptChoice, isOptimalChoice, neg_le_neg_iff]

/-! ### Permuting options and utility together -/

section Permute

variable {G : Type u} [Group G] [MulAction G V] [MulAction G U] {pair : V → U → ℝ} {g : G}

omit [MulAction G U] in
theorem filter_smul_finset (g : G) (C : Finset V) (r : V → Prop) [DecidablePred r] :
    (g • C).filter r = g • C.filter fun x => r (g • x) := by
  rw [Finset.smul_finset_def, Finset.smul_finset_def, Finset.filter_image]

omit [MulAction G U] in
theorem forall_mem_smul_finset {g : G} {C : Finset V} {r : V → Prop} :
    (∀ c ∈ g • C, r c) ↔ ∀ c ∈ C, r (g • c) := by
  rw [Finset.smul_finset_def]
  simp

theorem optimalOptions_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (C : Finset V) (u : U) :
    optimalOptions pair (g • C) (g • u) = g • optimalOptions pair C u := by
  rw [optimalOptions, optimalOptions, filter_smul_finset]
  simp only [forall_mem_smul_finset, hpair]

theorem isOptimalChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (C X : Finset V) (u : U) :
    isOptimalChoice pair (g • C) (g • X) (g • u) = isOptimalChoice pair C X u := by
  rw [isOptimalChoice, isOptimalChoice]
  congr 1
  rw [Finset.smul_finset_def (s := X)]
  simp [forall_mem_smul_finset, hpair]

theorem fracOptimalChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (C X : Finset V) (u : U) :
    fracOptimalChoice pair (g • C) (g • X) (g • u) = fracOptimalChoice pair C X u := by
  rw [fracOptimalChoice, fracOptimalChoice, optimalOptions_smul hpair,
    ← Finset.smul_finset_inter, Finset.card_smul_finset, Finset.card_smul_finset]

omit [MulAction G U] in
theorem sum_smul_finset_eq (g : G) (C : Finset V) (F : V → ℝ) :
    ∑ x ∈ g • C, F x = ∑ x ∈ C, F (g • x) := by
  rw [Finset.smul_finset_def]
  exact Finset.sum_image fun x _ y _ h => MulAction.injective g h

theorem boltzmannChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u) (T : ℝ)
    (C X : Finset V) (u : U) :
    boltzmannChoice pair T (g • C) (g • X) (g • u) = boltzmannChoice pair T C X u := by
  simp only [boltzmannChoice, sum_smul_finset_eq, hpair]

theorem satisficeChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u) (t : ℝ)
    (C X : Finset V) (u : U) :
    satisficeChoice pair t (g • C) (g • X) (g • u) = satisficeChoice pair t C X u := by
  simp only [satisficeChoice, filter_smul_finset, hpair, ← Finset.smul_finset_inter,
    Finset.card_smul_finset]

theorem bestOfChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u) (k : ℕ)
    {C : Finset V} (hC : g • C = C) (X : Finset V) (u : U) :
    bestOfChoice pair k C (g • X) (g • u) = bestOfChoice pair k C X u := by
  rw [bestOfChoice, bestOfChoice]
  congr 1
  refine (Finset.sum_equiv (MulAction.toPerm g : Equiv.Perm (Fin k → V)) ?_ ?_).symm
  · intro a
    simp only [Fintype.mem_piFinset, MulAction.toPerm_apply, Pi.smul_apply]
    refine forall_congr' fun i => ?_
    conv_rhs => rw [← hC]
    exact (Finset.smul_mem_smul_finset_iff g).symm
  · intro a _
    have himage : Finset.univ.image (g • a) = g • Finset.univ.image a := by
      rw [Finset.smul_finset_def, Finset.image_image]
      rfl
    rw [MulAction.toPerm_apply, himage, ← Finset.smul_finset_inter,
      fracOptimalChoice_smul hpair]

variable {P : V → ℝ} {q : ℝ} {C : Finset V}

theorem quantileThreshold_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (hC : g • C = C) (hP : ∀ x ∈ C, P (g • x) = P x) (u : U) :
    quantileThreshold pair P q C (g • u) = quantileThreshold pair P q C u := by
  have hsum : ∀ M : ℝ, ∑ x ∈ C.filter (fun x => M < pair x (g • u)), P x
      = ∑ x ∈ C.filter (fun x => M < pair x u), P x := by
    intro M
    conv_lhs => rw [← hC]
    rw [filter_smul_finset, sum_smul_finset_eq]
    simp only [hpair]
    exact Finset.sum_congr rfl fun x hx => hP x (Finset.mem_filter.1 hx).1
  simp only [quantileThreshold, hsum]

theorem aboveThreshold_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (hC : g • C = C) (hP : ∀ x ∈ C, P (g • x) = P x) (u : U) :
    aboveThreshold pair P q C (g • u) = g • aboveThreshold pair P q C u := by
  rw [aboveThreshold, aboveThreshold, quantileThreshold_smul hpair hC hP]
  conv_lhs => arg 2; rw [← hC]
  rw [filter_smul_finset]
  simp only [hpair]

theorem atThreshold_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (hC : g • C = C) (hP : ∀ x ∈ C, P (g • x) = P x) (u : U) :
    atThreshold pair P q C (g • u) = g • atThreshold pair P q C u := by
  rw [atThreshold, atThreshold, quantileThreshold_smul hpair hC hP]
  conv_lhs => arg 2; rw [← hC]
  rw [filter_smul_finset]
  simp only [hpair]

theorem quantilizeChoice_smul (hpair : ∀ x u, pair (g • x) (g • u) = pair x u)
    (hC : g • C = C) (hP : ∀ x ∈ C, P (g • x) = P x) {X : Finset V} (hX : X ⊆ C) (u : U) :
    quantilizeChoice pair P q C (g • X) (g • u) = quantilizeChoice pair P q C X u := by
  have habove : ∑ x ∈ aboveThreshold pair P q C u, P (g • x)
      = ∑ x ∈ aboveThreshold pair P q C u, P x :=
    Finset.sum_congr rfl fun x hx => hP x (Finset.mem_filter.1 hx).1
  have hat : ∑ x ∈ atThreshold pair P q C u, P (g • x)
      = ∑ x ∈ atThreshold pair P q C u, P x :=
    Finset.sum_congr rfl fun x hx => hP x (Finset.mem_filter.1 hx).1
  rw [quantilizeChoice, quantilizeChoice, sum_smul_finset_eq,
    aboveThreshold_smul hpair hC hP, atThreshold_smul hpair hC hP,
    sum_smul_finset_eq, sum_smul_finset_eq, habove, hat]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [hP x (hX hx)]
  simp only [Finset.smul_mem_smul_finset_iff]

end Permute

/-! ### The quantile threshold -/

section Threshold

variable {pair : V → U → ℝ} {P : V → ℝ} {q : ℝ} {C : Finset V} {u : U}

omit [DecidableEq V] in
/-- **An option is above the threshold** exactly if the options that are at least as
good as it have weight at most `q`. -/
public theorem quantileThreshold_lt_iff (hP : ∀ x ∈ C, 0 ≤ P x) (r : ℝ) :
    quantileThreshold pair P q C u < (r : EReal)
      ↔ ∑ x ∈ C.filter (fun x => r ≤ pair x u), P x ≤ q := by
  constructor
  · intro h
    obtain ⟨_, ⟨M, hM, rfl⟩, hMr⟩ := sInf_lt_iff.1 h
    have hMr' : M < r := EReal.coe_lt_coe_iff.1 hMr
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) hM
    · exact Finset.monotone_filter_right C fun x _ hx => hMr'.trans_le hx
    · exact fun x hx _ => hP x (Finset.mem_filter.1 hx).1
  · intro h
    -- a number below `r` with no utility strictly between
    obtain ⟨M, hMr, hM⟩ : ∃ M < r, ∀ x ∈ C, pair x u < r → pair x u ≤ M := by
      let S : Finset ℝ := insert (r - 1) ((C.filter fun x => pair x u < r).image fun x => pair x u)
      have hS : S.Nonempty := Finset.insert_nonempty _ _
      refine ⟨S.max' hS, (Finset.max'_lt_iff S hS).2 fun y hy => ?_, fun x hx hxr => ?_⟩
      · rcases Finset.mem_insert.1 hy with rfl | hy
        · linarith
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact (Finset.mem_filter.1 hx).2
      · exact S.le_max' _ (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hx, hxr⟩)))
    refine lt_of_le_of_lt (sInf_le ⟨M, ?_, rfl⟩) (EReal.coe_lt_coe_iff.2 hMr)
    have hfilter : C.filter (fun x => M < pair x u) = C.filter fun x => r ≤ pair x u :=
      Finset.filter_congr fun x hx =>
        ⟨fun hlt => not_lt.1 fun hxr => (hM x hx hxr).not_gt hlt, fun hle => hMr.trans_le hle⟩
    show ∑ x ∈ C.filter (fun x => M < pair x u), P x ≤ q
    rwa [hfilter]

omit [DecidableEq V] in
/-- **The options above the threshold have weight at most `q`.** -/
public theorem sum_aboveThreshold_le (hP : ∀ x ∈ C, 0 ≤ P x) (hq : 0 ≤ q) :
    ∑ x ∈ aboveThreshold pair P q C u, P x ≤ q := by
  rcases (aboveThreshold pair P q C u).eq_empty_or_nonempty with h | h
  · rw [h, Finset.sum_empty]
    exact hq
  · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun x => pair x u) h
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun x hx _ => hP x (Finset.mem_filter.1 hx).1)
      ((quantileThreshold_lt_iff hP (pair m u)).1 (Finset.mem_filter.1 hm).2)
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1, hmin x hx⟩

omit [DecidableEq V] in
/-- **An option is at the threshold or above it** exactly if the options that are
better than it have weight at most `q`. -/
public theorem quantileThreshold_le_iff (hP : ∀ x ∈ C, 0 ≤ P x) (hq : 0 ≤ q) (r : ℝ) :
    quantileThreshold pair P q C u ≤ (r : EReal)
      ↔ ∑ x ∈ C.filter (fun x => r < pair x u), P x ≤ q := by
  constructor
  · intro h
    have hsub : C.filter (fun x => r < pair x u) ⊆ aboveThreshold pair P q C u := by
      intro x hx
      obtain ⟨hxC, hxr⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_filter.2 ⟨hxC, h.trans_lt (EReal.coe_lt_coe_iff.2 hxr)⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun x hx _ => hP x (Finset.mem_filter.1 hx).1).trans (sum_aboveThreshold_le hP hq)
  · exact fun h => sInf_le ⟨r, h, rfl⟩

end Threshold

/-! ### Measurability

Except for Boltzmann choice and satisficing, a rule uses the utility only to compare
options. There are finitely many ways to order a finite set of options, so such a rule
has finitely many values and is measurable. -/

section Measurable

variable [MeasurableSpace U] {pair : V → U → ℝ}

omit [DecidableEq V] in
/-- **A rule that only compares options is measurable and bounded.** -/
public theorem measurable_and_bounded_of_order (hmeas : ∀ x, Measurable (pair x))
    (C : Finset V) (F : U → ℝ)
    (hF : ∀ u u', (∀ x ∈ C, ∀ y ∈ C, pair x u ≤ pair y u ↔ pair x u' ≤ pair y u') →
      F u = F u') :
    Measurable F ∧ ∃ c, ∀ u, |F u| ≤ c := by
  classical
  let order : U → (C × C → Prop) := fun u z => pair z.1 u ≤ pair z.2 u
  have horder : Measurable order := measurable_pi_lambda _ fun z =>
    measurableSet_setOfPred.1 (measurableSet_le (hmeas z.1) (hmeas z.2))
  have hfac : F.FactorsThrough order := fun u u' h =>
    hF u u' fun x hx y hy => iff_of_eq (congrFun h (⟨x, hx⟩, ⟨y, hy⟩))
  have hext : ∀ u, Function.extend order F 0 (order u) = F u := fun u => hfac.extend_apply 0 u
  refine ⟨?_, ∑ z, |Function.extend order F 0 z|, fun u => ?_⟩
  · have : F = Function.extend order F 0 ∘ order := funext fun u => (hext u).symm
    rw [this]
    exact (measurable_of_countable _).comp horder
  · rw [← hext u]
    exact Finset.single_le_sum (f := fun z => |Function.extend order F 0 z|)
      (fun z _ => abs_nonneg _) (Finset.mem_univ (order u))

end Measurable

/-! ### Each rule is symmetric -/

section Symmetric

variable {G : Type u} [Group G] [MulAction G V] [MulAction G U] [MeasurableSpace U]
  {pair : V → U → ℝ} {n : ℕ} {C : Finset V} {φ : Fin n → G}

/-- Choosing the best option is a symmetric rule. -/
public theorem isOptimalChoice_symmetric
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (isOptimalChoice pair C) := by
  have horder : ∀ X ⊆ C, ∀ u u',
      (∀ x ∈ C, ∀ y ∈ C, pair x u ≤ pair y u ↔ pair x u' ≤ pair y u') →
        isOptimalChoice pair C X u = isOptimalChoice pair C X u' := by
    intro X hX u u' h
    rw [isOptimalChoice, isOptimalChoice]
    congr 1
    exact propext (exists_congr fun x => and_congr_right fun hx =>
      forall₂_congr fun c hc => h c hc x (hX hx))
  refine ⟨fun i X _ u => ?_, fun X Y hXY _ u => ?_,
    fun X hX => (measurable_and_bounded_of_order hmeas C _ (horder X hX)).1,
    fun X hX => (measurable_and_bounded_of_order hmeas C _ (horder X hX)).2⟩
  · conv_rhs => rw [← hC i]
    exact (isOptimalChoice_smul (hpair i) C X u).symm
  · rw [isOptimalChoice, isOptimalChoice]
    split_ifs with h h'
    · exact le_rfl
    · obtain ⟨x, hx, hbest⟩ := h
      exact absurd ⟨x, hXY hx, hbest⟩ h'
    · exact zero_le_one
    · exact le_rfl

/-- Choosing the worst option is a symmetric rule. -/
public theorem antiOptChoice_symmetric
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (antiOptChoice pair C) := by
  have h := isOptimalChoice_symmetric (pair := fun x u => -pair x u) (φ := φ) (C := C)
    (fun i x u => by rw [hpair]) (fun x => (hmeas x).neg) hC
  have hfun : antiOptChoice pair C = isOptimalChoice (fun x u => -pair x u) C :=
    funext fun X => funext fun u => antiOptChoice_eq pair C X u
  rwa [hfun]

omit [MeasurableSpace U] [DecidableEq V] in
theorem optimalOptions_congr {D : Finset V} (hD : D ⊆ C) {u u' : U}
    (h : ∀ x ∈ C, ∀ y ∈ C, pair x u ≤ pair y u ↔ pair x u' ≤ pair y u') :
    optimalOptions pair D u = optimalOptions pair D u' :=
  Finset.filter_congr fun x hx => forall₂_congr fun c hc => h c (hD hc) x (hD hx)

omit [MeasurableSpace U] in
theorem fracOptimalChoice_mono (D : Finset V) {X Y : Finset V} (hXY : X ⊆ Y) (u : U) :
    fracOptimalChoice pair D X u ≤ fracOptimalChoice pair D Y u := by
  rw [fracOptimalChoice, fracOptimalChoice]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_left hXY)))
    (Nat.cast_nonneg _)

/-- Choosing at random among the best options is a symmetric rule. -/
public theorem fracOptimalChoice_symmetric
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (fracOptimalChoice pair C) := by
  have horder : ∀ X : Finset V, ∀ u u',
      (∀ x ∈ C, ∀ y ∈ C, pair x u ≤ pair y u ↔ pair x u' ≤ pair y u') →
        fracOptimalChoice pair C X u = fracOptimalChoice pair C X u' := by
    intro X u u' h
    rw [fracOptimalChoice, fracOptimalChoice, optimalOptions_congr subset_rfl h]
  refine ⟨fun i X _ u => ?_, fun X Y hXY _ u => fracOptimalChoice_mono C hXY u,
    fun X _ => (measurable_and_bounded_of_order hmeas C _ (horder X)).1,
    fun X _ => (measurable_and_bounded_of_order hmeas C _ (horder X)).2⟩
  conv_rhs => rw [← hC i]
  exact (fracOptimalChoice_smul (hpair i) C X u).symm

/-- Choosing the best of `k` draws is a symmetric rule. -/
public theorem bestOfChoice_symmetric (k : ℕ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (bestOfChoice pair k C) := by
  have horder : ∀ X : Finset V, ∀ u u',
      (∀ x ∈ C, ∀ y ∈ C, pair x u ≤ pair y u ↔ pair x u' ≤ pair y u') →
        bestOfChoice pair k C X u = bestOfChoice pair k C X u' := by
    intro X u u' h
    rw [bestOfChoice, bestOfChoice]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdrawn : Finset.univ.image a ⊆ C := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hx
      exact Fintype.mem_piFinset.1 ha j
    rw [fracOptimalChoice, fracOptimalChoice, optimalOptions_congr hdrawn h]
  refine ⟨fun i X _ u => (bestOfChoice_smul (hpair i) k (hC i) X u).symm,
    fun X Y hXY _ u => ?_,
    fun X _ => (measurable_and_bounded_of_order hmeas C _ (horder X)).1,
    fun X _ => (measurable_and_bounded_of_order hmeas C _ (horder X)).2⟩
  rw [bestOfChoice, bestOfChoice]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun a _ => fracOptimalChoice_mono _
      (Finset.inter_subset_inter_right hXY) u) (by positivity)

omit [MeasurableSpace U] [DecidableEq V] in
theorem abs_div_le_one {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : |a / b| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg ha (ha.trans hab))]
  exact div_le_one_of_le₀ hab (ha.trans hab)

/-- Boltzmann choice is a symmetric rule, at every temperature. -/
public theorem boltzmannChoice_symmetric (T : ℝ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (boltzmannChoice pair T C) := by
  have hsum : ∀ X : Finset V, Measurable fun u => ∑ x ∈ X, Real.exp (T⁻¹ * pair x u) :=
    fun X => Finset.measurable_fun_sum X fun x _ =>
      Real.measurable_exp.comp ((hmeas x).const_mul T⁻¹)
  have hle : ∀ X Y : Finset V, X ⊆ Y → ∀ u,
      ∑ x ∈ X, Real.exp (T⁻¹ * pair x u) ≤ ∑ x ∈ Y, Real.exp (T⁻¹ * pair x u) :=
    fun X Y hXY u => Finset.sum_le_sum_of_subset_of_nonneg hXY
      fun _ _ _ => (Real.exp_pos _).le
  have hpos : ∀ (X : Finset V) (u : U), 0 ≤ ∑ x ∈ X, Real.exp (T⁻¹ * pair x u) :=
    fun X u => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine ⟨fun i X _ u => ?_, fun X Y hXY _ u =>
      div_le_div_of_nonneg_right (hle X Y hXY u) (hpos C u),
    fun X _ => (hsum X).div (hsum C),
    fun X hX => ⟨1, fun u => abs_div_le_one (hpos X u) (hle X C hX u)⟩⟩
  conv_rhs => rw [← hC i]
  exact (boltzmannChoice_smul (hpair i) T C X u).symm

/-- Satisficing is a symmetric rule, at every threshold. -/
public theorem satisficeChoice_symmetric (t : ℝ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C) :
    SymmetricChoice C φ (satisficeChoice pair t C) := by
  have hcard : ∀ X : Finset V,
      Measurable fun u => ((X.filter fun c => t ≤ pair c u).card : ℝ) := by
    intro X
    simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_fun_sum X fun x _ =>
      Measurable.ite (measurableSet_le measurable_const (hmeas x)) measurable_const
        measurable_const
  refine ⟨fun i X _ u => ?_, fun X Y hXY _ u => ?_, fun X _ => ?_, fun X _ => ⟨1, fun u => ?_⟩⟩
  · conv_rhs => rw [← hC i]
    exact (satisficeChoice_smul (hpair i) t C X u).symm
  · rw [satisficeChoice, satisficeChoice]
    exact div_le_div_of_nonneg_right
      (Nat.cast_le.2 (Finset.card_le_card (Finset.inter_subset_inter_right hXY)))
      (Nat.cast_nonneg _)
  · have hfun : satisficeChoice pair t C X
        = fun u => (((X ∩ C).filter fun c => t ≤ pair c u).card : ℝ)
          / (C.filter fun c => t ≤ pair c u).card := by
      funext u
      rw [satisficeChoice, Finset.inter_filter]
    rw [hfun]
    exact (hcard (X ∩ C)).div (hcard C)
  · exact abs_div_le_one (Nat.cast_nonneg _)
      (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_right))

/-- **Quantilizing is measurable in the utility, and bounded**, for all base weights
that are not negative. This is what the last sentence of print's conjecture B.13 says
about measurability. -/
public theorem quantilizeChoice_measurable_and_bounded {P : V → ℝ} {q : ℝ}
    (hmeas : ∀ x, Measurable (pair x)) (hPnonneg : ∀ x ∈ C, 0 ≤ P x) (hq : 0 ≤ q)
    (X : Finset V) :
    Measurable (quantilizeChoice pair P q C X)
      ∧ ∃ c, ∀ u, |quantilizeChoice pair P q C X u| ≤ c := by
  refine measurable_and_bounded_of_order hmeas C _ fun u u' h => ?_
  · have hlt : ∀ x ∈ C, quantileThreshold pair P q C u < (pair x u : EReal)
        ↔ quantileThreshold pair P q C u' < (pair x u' : EReal) := by
      intro x hx
      rw [quantileThreshold_lt_iff hPnonneg, quantileThreshold_lt_iff hPnonneg,
        Finset.filter_congr fun y hy => h x hx y hy]
    have hle : ∀ x ∈ C, quantileThreshold pair P q C u ≤ (pair x u : EReal)
        ↔ quantileThreshold pair P q C u' ≤ (pair x u' : EReal) := by
      intro x hx
      rw [quantileThreshold_le_iff hPnonneg hq, quantileThreshold_le_iff hPnonneg hq,
        Finset.filter_congr fun y hy => lt_iff_lt_of_le_iff_le (h y hy x hx)]
    have habove : aboveThreshold pair P q C u = aboveThreshold pair P q C u' :=
      Finset.filter_congr hlt
    have hat : atThreshold pair P q C u = atThreshold pair P q C u' := by
      refine Finset.filter_congr fun x hx => ?_
      rw [eq_comm, eq_comm (a := (pair x u' : EReal)), eq_iff_le_not_lt, eq_iff_le_not_lt,
        hle x hx, hlt x hx]
    rw [quantilizeChoice, quantilizeChoice, habove, hat]

/-- Quantilizing is a symmetric rule, for base weights that the `φ i` preserve. -/
public theorem quantilizeChoice_symmetric {P : V → ℝ} {q : ℝ}
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hPnonneg : ∀ x ∈ C, 0 ≤ P x) (hP : ∀ i, ∀ x ∈ C, P (φ i • x) = P x) (hq : 0 ≤ q) :
    SymmetricChoice C φ (quantilizeChoice pair P q C) := by
  refine ⟨fun i X hX u => (quantilizeChoice_smul (hpair i) (hC i) (hP i) hX u).symm,
    fun X Y hXY hY u => ?_,
    fun X _ => (quantilizeChoice_measurable_and_bounded hmeas hPnonneg hq X).1,
    fun X _ => (quantilizeChoice_measurable_and_bounded hmeas hPnonneg hq X).2⟩
  rw [quantilizeChoice, quantilizeChoice]
  refine Finset.sum_le_sum_of_subset_of_nonneg hXY fun x hx _ => ?_
  have hrest : 0 ≤ q - ∑ c ∈ aboveThreshold pair P q C u, P c :=
    sub_nonneg.2 (sum_aboveThreshold_le hPnonneg hq)
  have hatNonneg : 0 ≤ ∑ c ∈ atThreshold pair P q C u, P c :=
    Finset.sum_nonneg fun c hc => hPnonneg c (Finset.mem_filter.1 hc).1
  have hite : ∀ s : Prop, [Decidable s] → (0 : ℝ) ≤ if s then 1 else 0 := by
    intro s _
    split_ifs <;> norm_num
  exact mul_nonneg (div_nonneg (hPnonneg x (hY hx)) hq)
    (add_nonneg (hite _) (mul_nonneg (div_nonneg (hite _) hatNonneg) hrest))

end Symmetric

/-! ## Proposition A.11 -/

section OrbitIncentives

variable {G : Type u} [Group G] [Finite G] [MulAction G V] [MulAction G U]
  [MeasurableSpace U] [MeasurableConstSMul G U] {pair : V → U → ℝ} {n : ℕ}
  {A B C : Finset V} {Bstar : Fin n → Finset V} {φ : Fin n → G}

/-- **Proposition A.11, item 1: rational choice.** -/
public theorem isOptimalChoice_mostOrbit_distribution
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (isOptimalChoice pair C) A) (meanChoice (isOptimalChoice pair C) B) :=
  (isOptimalChoice_symmetric hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

/-- **Proposition A.11, item 2: a random one of the best options.** -/
public theorem fracOptimalChoice_mostOrbit_distribution
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (fracOptimalChoice pair C) A) (meanChoice (fracOptimalChoice pair C) B) :=
  (fracOptimalChoice_symmetric hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

/-- **Proposition A.11, item 3: anti-rational choice.** -/
public theorem antiOptChoice_mostOrbit_distribution
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (antiOptChoice pair C) A) (meanChoice (antiOptChoice pair C) B) :=
  (antiOptChoice_symmetric hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

/-- **Proposition A.11, item 4: Boltzmann rationality.** Print has `T > 0`; the sign
is not needed. -/
public theorem boltzmannChoice_mostOrbit_distribution (T : ℝ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (boltzmannChoice pair T C) A) (meanChoice (boltzmannChoice pair T C) B) :=
  (boltzmannChoice_symmetric T hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

/-- **Proposition A.11, item 5: the best of `k` random draws.** -/
public theorem bestOfChoice_mostOrbit_distribution (k : ℕ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (bestOfChoice pair k C) A) (meanChoice (bestOfChoice pair k C) B) :=
  (bestOfChoice_symmetric k hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

/-- **Proposition A.11, item 6: satisficing.** -/
public theorem satisficeChoice_mostOrbit_distribution (t : ℝ)
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (satisficeChoice pair t C) A) (meanChoice (satisficeChoice pair t C) B) :=
  (satisficeChoice_symmetric t hpair hmeas hC).mostOrbit_distribution hC hcopies hA hB

omit [MeasurableConstSMul G U] in
/-- **Proposition A.11, item 7: quantilizing**, for single utilities as in print. The
base weights are any that the `φ i` preserve; print's are uniform on `C`. -/
public theorem quantilizeChoice_mostOrbit {P : V → ℝ} {q : ℝ}
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hPnonneg : ∀ x ∈ C, 0 ≤ P x) (hP : ∀ i, ∀ x ∈ C, P (φ i • x) = P x) (hq : 0 ≤ q)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set U) (quantilizeChoice pair P q C A)
      (quantilizeChoice pair P q C B) :=
  (quantilizeChoice_symmetric hpair hmeas hC hPnonneg hP hq).mostOrbit hC hcopies hA hB

/-- **Item 7 for distributions over utilities.** Print has this only as a conjecture,
the last sentence of B.13. -/
public theorem quantilizeChoice_mostOrbit_distribution {P : V → ℝ} {q : ℝ}
    (hpair : ∀ i x u, pair (φ i • x) (φ i • u) = pair x u)
    (hmeas : ∀ x, Measurable (pair x)) (hC : ∀ i, φ i • C = C)
    (hPnonneg : ∀ x ∈ C, 0 ≤ P x) (hP : ∀ i, ∀ x ∈ C, P (φ i • x) = P x) (hq : 0 ≤ q)
    (hcopies : SupersetCopies G n B A Bstar φ) (hA : A ⊆ C) (hB : B ⊆ C) :
    MostOrbit G n (Set.univ : Set (ProbabilityMeasure U))
      (meanChoice (quantilizeChoice pair P q C) A)
      (meanChoice (quantilizeChoice pair P q C) B) :=
  (quantilizeChoice_symmetric hpair hmeas hC hPnonneg hP hq).mostOrbit_distribution hC
    hcopies hA hB

end OrbitIncentives

end Rules

end AISafetyAtlas.Sovereignty
