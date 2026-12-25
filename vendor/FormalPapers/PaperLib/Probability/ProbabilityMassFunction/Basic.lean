module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Analysis.Convex.StdSimplex

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Probability Distributions, Standard Simplex Weights, and PMF Equivalence

This module formalizes real-valued probability distributions (`ProbabilityTheory.IsProbDist`) on
finite types, establishes their characterization as weight vectors of the standard simplex
(`Convexity.StdSimplex`) and their canonical equivalence (`ProbabilityTheory.probDistEquivPMF`) with
probability mass functions (`PMF`) reusing `PMF.sum_toReal_eq_one` from
`TauCeti.Probability.ProbabilityMassFunction.Finite`, and records Dirac point masses, binary priors
(`ProbabilityTheory.binaryPrior`), and nontrivial positive and negative witnesses.

## Main declarations

- `ProbabilityTheory.IsProbDist`: real-valued probability distribution predicate on a finite type
  requiring nonnegative coordinates summing to $1$.
- `ProbabilityTheory.isProbDist_iff_mem_stdSimplex`, `ProbabilityTheory.isProbDist_weights`,
  `ProbabilityTheory.IsProbDist.toStdSimplex`, `ProbabilityTheory.probDistEquivStdSimplex`:
  bridge and canonical equivalence between `ProbabilityTheory.IsProbDist` and
  `Convexity.StdSimplex` weight functions.
- `ProbabilityTheory.IsProbDist.toPMF`, `PMF.toProbDist`, `ProbabilityTheory.probDistEquivPMF`:
  mutually inverse conversions and canonical equivalence between `{p : X → ℝ // IsProbDist p}` and
  `PMF X` on finite types.
- `ProbabilityTheory.isProbDist_pi_single`, `ProbabilityTheory.isProbDist_ite_eq`,
  `ProbabilityTheory.isProbDist_const_one`, `ProbabilityTheory.binaryPrior`,
  `ProbabilityTheory.isProbDist_binaryPrior`: Dirac point-mass distributions, singleton constant
  distribution, and binary priors on $\mathrm{Fin}\,2$.
- `ProbabilityTheory.not_isProbDist_zero`, `ProbabilityTheory.not_isProbDist_add_one_fin_two`,
  `ProbabilityTheory.exists_isProbDist_fin_two`, `ProbabilityTheory.exists_not_isProbDist_fin_two`,
  `ProbabilityTheory.exists_nontrivial_isProbDist`,
  `ProbabilityTheory.exists_nontrivial_not_isProbDist`: canonical positive and negative witnesses on
  finite and nontrivial carriers.
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

section GeneralCarrier

variable {X : Type*}

/-- A real-valued function $p : X \to \mathbb{R}$ on a finite type $X$ is a probability distribution
if every value $p(x)$ is nonnegative and the total mass $\sum_{x \in X} p(x)$ equals $1$. -/
@[expose] def IsProbDist [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Unfolding formula for `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_def [Fintype X] (p : X → ℝ) :
    IsProbDist p = ((∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1) :=
  rfl

/-- Characterization of `ProbabilityTheory.IsProbDist` by pointwise nonnegativity and unit total
sum. -/
@[simp, grind =]
lemma isProbDist_iff [Fintype X] {p : X → ℝ} :
    IsProbDist p ↔ (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1 :=
  Iff.rfl

/-- Every coordinate of a finite probability distribution is nonnegative. -/
lemma IsProbDist.nonneg [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    0 ≤ p x :=
  hp.1 x

/-- The coordinates of a finite probability distribution sum to $1$. -/
lemma IsProbDist.sum_eq_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    ∑ x, p x = 1 :=
  hp.2

/-- Every coordinate of a finite probability distribution is at most $1$. -/
lemma IsProbDist.le_one [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    p x ≤ 1 := by
  rw [← hp.sum_eq_one]
  exact Finset.single_le_sum (fun y _ ↦ hp.nonneg y) (Finset.mem_univ x)

/-- Every coordinate of a finite probability distribution lies in the unit interval $[0, 1]$. -/
lemma IsProbDist.mem_Icc [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    p x ∈ Set.Icc 0 1 :=
  ⟨hp.nonneg x, hp.le_one x⟩

/-- Any finite type admitting a probability distribution is nonempty. -/
lemma IsProbDist.nonempty [Fintype X] {p : X → ℝ} (hp : IsProbDist p) : Nonempty X := by
  by_contra! h
  have hsum : (∑ x : X, p x) = 0 := by simp
  linarith [hp.sum_eq_one]

/-- Every probability distribution on a finite type assigns strictly positive probability to at
least one element. -/
lemma IsProbDist.exists_pos [Fintype X] {p : X → ℝ} (hp : IsProbDist p) : ∃ x, 0 < p x := by
  by_contra! hle
  have hzero : ∀ x, p x = 0 := fun x ↦ le_antisymm (hle x) (hp.nonneg x)
  have hsum : (∑ x, p x) = 0 := Finset.sum_eq_zero fun x _ ↦ hzero x
  linarith [hp.sum_eq_one]

/-- On any finite type $X$, the identically zero function $0 : X \to \mathbb{R}$ is not a
probability distribution. -/
lemma not_isProbDist_zero [Fintype X] : ¬ IsProbDist (0 : X → ℝ) := by
  simp

/-- A function $p : X \to \mathbb{R}$ on a finite type $X$ is a probability distribution if and
only if it belongs to the range of weight vectors of `Convexity.StdSimplex ℝ X`. -/
lemma isProbDist_iff_mem_stdSimplex [Fintype X] {p : X → ℝ} :
    IsProbDist p ↔ p ∈ Set.range (fun t : Convexity.StdSimplex ℝ X ↦ (t.weights : X → ℝ)) :=
  Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.symm

/-- The weight vector of any element of `Convexity.StdSimplex ℝ X` on a finite type $X$ is a
probability distribution. -/
lemma isProbDist_weights [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    IsProbDist (t.weights : X → ℝ) :=
  isProbDist_iff_mem_stdSimplex.mpr ⟨t, rfl⟩

/-- Bundle a finite probability distribution $p : X \to \mathbb{R}$ as an element of
`Convexity.StdSimplex ℝ X`. -/
@[expose] noncomputable def IsProbDist.toStdSimplex [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    Convexity.StdSimplex ℝ X where
  weights := Finsupp.equivFunOnFinite.symm p
  nonneg x := hp.nonneg x
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hp.sum_eq_one

/-- The underlying `Finsupp` weights of `hp.toStdSimplex` equal `Finsupp.equivFunOnFinite.symm p`.
-/
@[simp, grind =]
lemma IsProbDist.weights_toStdSimplex [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    hp.toStdSimplex.weights = Finsupp.equivFunOnFinite.symm p :=
  rfl

/-- Coercing `hp.toStdSimplex.weights` to a function recovers $p$. -/
@[simp, grind =]
lemma IsProbDist.coe_weights_toStdSimplex [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    (hp.toStdSimplex.weights : X → ℝ) = p :=
  Finsupp.equivFunOnFinite.apply_symm_apply p

/-- Rebundling the weight function of `t : Convexity.StdSimplex ℝ X` via
`ProbabilityTheory.IsProbDist.toStdSimplex` recovers `t`. -/
@[simp]
lemma toStdSimplex_weights [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    (isProbDist_weights t).toStdSimplex = t := by
  ext x
  rfl

/-- Canonical equivalence between finite probability distributions
`{p : X → ℝ // IsProbDist p}` and `Convexity.StdSimplex ℝ X`. -/
@[expose] noncomputable def probDistEquivStdSimplex (X : Type*) [Fintype X] :
    {p : X → ℝ // IsProbDist p} ≃ Convexity.StdSimplex ℝ X where
  toFun p := p.property.toStdSimplex
  invFun t := ⟨(t.weights : X → ℝ), isProbDist_weights t⟩
  left_inv p := Subtype.ext p.property.coe_weights_toStdSimplex
  right_inv t := toStdSimplex_weights t

/-- Forward evaluation of `ProbabilityTheory.probDistEquivStdSimplex`. -/
@[simp, grind =]
lemma probDistEquivStdSimplex_apply [Fintype X] (p : {p : X → ℝ // IsProbDist p}) :
    probDistEquivStdSimplex X p = p.property.toStdSimplex :=
  rfl

/-- Inverse evaluation of `ProbabilityTheory.probDistEquivStdSimplex` on the underlying function. -/
@[simp, grind =]
lemma probDistEquivStdSimplex_symm_apply [Fintype X] (t : Convexity.StdSimplex ℝ X) :
    ((probDistEquivStdSimplex X).symm t).val = (t.weights : X → ℝ) :=
  rfl

/-- Precomposing $p : Y \to \mathbb{R}$ with an equivalence $e : X \simeq Y$ between finite types
preserves `ProbabilityTheory.IsProbDist`. -/
lemma isProbDist_comp_equiv_iff {Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) {p : Y → ℝ} :
    IsProbDist (p ∘ e) ↔ IsProbDist p := by
  rw [isProbDist_iff, isProbDist_iff]
  refine ⟨fun ⟨hnonneg, hsum⟩ ↦ ⟨fun y ↦ ?_, ?_⟩, fun ⟨hnonneg, hsum⟩ ↦
    ⟨fun x ↦ hnonneg (e x), ?_⟩⟩
  · have h := hnonneg (e.symm y)
    rwa [Function.comp_apply, e.apply_symm_apply] at h
  · simp only [Function.comp_apply] at hsum
    rwa [Equiv.sum_comp e] at hsum
  · simp only [Function.comp_apply]
    rwa [Equiv.sum_comp e]

/-- Precomposing a probability distribution on a finite type $Y$ with an equivalence
$e : X \simeq Y$ yields a probability distribution on $X$. -/
lemma IsProbDist.comp_equiv {Y : Type*} [Fintype X] [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) (e : X ≃ Y) : IsProbDist (p ∘ e) :=
  (isProbDist_comp_equiv_iff e).mpr hp

/-- The Dirac point-mass vector `Pi.single x₀ 1` at $x_0 \in X$ is a probability distribution on
any finite type $X$. -/
lemma isProbDist_pi_single [Fintype X] [DecidableEq X] (x₀ : X) :
    IsProbDist (Pi.single x₀ (1 : ℝ)) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by simp⟩
  rcases eq_or_ne x x₀ with rfl | hne
  · simp
  · simp [hne]

/-- The Dirac indicator function `fun x ↦ if x = x₀ then 1 else 0` is a probability distribution on
any finite type $X$. -/
lemma isProbDist_ite_eq [Fintype X] [DecidableEq X] (x₀ : X) :
    IsProbDist (fun x ↦ if x = x₀ then (1 : ℝ) else 0) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ ?_, by simp⟩
  split_ifs <;> norm_num

/-- On a finite type $X$ with a unique element, the constant function $1$ is a probability
distribution. -/
lemma isProbDist_const_one [Fintype X] [Unique X] :
    IsProbDist (fun _ : X ↦ (1 : ℝ)) :=
  isProbDist_iff.mpr ⟨fun _ ↦ zero_le_one, by simp⟩

/-- Embedding the coordinates of a finite probability distribution $p : X \to \mathbb{R}$ into
$[0, \infty]$ via `ENNReal.ofReal` produces a family summing to $1$. -/
lemma IsProbDist.sum_ofReal [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    ∑ x, ENNReal.ofReal (p x) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hp.nonneg x, hp.sum_eq_one, ENNReal.ofReal_one]

/-- The probability mass function on a finite type $X$ associated to a real-valued probability
distribution $p : X \to \mathbb{R}$, assigning mass $\mathrm{ofReal}(p(x))$ to each $x \in X$. -/
@[expose] noncomputable def IsProbDist.toPMF [Fintype X] {p : X → ℝ} (hp : IsProbDist p) : PMF X :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) hp.sum_ofReal

/-- Unfolding formula for `ProbabilityTheory.IsProbDist.toPMF`. -/
lemma IsProbDist.toPMF_def [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    hp.toPMF = PMF.ofFintype (fun x ↦ ENNReal.ofReal (p x)) hp.sum_ofReal :=
  rfl

/-- Evaluating `hp.toPMF` at $x \in X$ gives `ENNReal.ofReal (p x)`. -/
@[simp, grind =]
lemma IsProbDist.toPMF_apply [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    hp.toPMF x = ENNReal.ofReal (p x) :=
  rfl

/-- Taking `ENNReal.toReal` of `hp.toPMF x` recovers $p(x)$. -/
@[grind =]
lemma IsProbDist.toReal_toPMF_apply [Fintype X] {p : X → ℝ} (hp : IsProbDist p) (x : X) :
    (hp.toPMF x).toReal = p x := by
  rw [hp.toPMF_apply, ENNReal.toReal_ofReal (hp.nonneg x)]

/-- The real-valued point-mass function $x \mapsto (P(x)).\mathrm{toReal}$ associated to a
probability mass function $P$ on $X$. -/
@[expose] noncomputable def _root_.PMF.toProbDist (P : PMF X) (x : X) : ℝ :=
  (P x).toReal

/-- Unfolding formula for `PMF.toProbDist`. -/
lemma _root_.PMF.toProbDist_def (P : PMF X) :
    P.toProbDist = fun x ↦ (P x).toReal :=
  rfl

/-- Pointwise evaluation of `PMF.toProbDist`. -/
@[simp, grind =]
lemma _root_.PMF.toProbDist_apply (P : PMF X) (x : X) :
    P.toProbDist x = (P x).toReal :=
  rfl

/-- Every coordinate of `P.toProbDist` is nonnegative. -/
lemma _root_.PMF.toProbDist_nonneg (P : PMF X) (x : X) :
    0 ≤ P.toProbDist x :=
  ENNReal.toReal_nonneg

/-- A coordinate of `P.toProbDist` vanishes if and only if `P` assigns zero mass at that point. -/
lemma pmf_toProbDist_eq_zero_iff (P : PMF X) (x : X) :
    P.toProbDist x = 0 ↔ P x = 0 := by
  simp [PMF.toProbDist_apply, ENNReal.toReal_eq_zero_iff, P.apply_ne_top x]

/-- On a finite type $X$, the real-valued point-mass function `P.toProbDist` of any `P : PMF X`
satisfies `ProbabilityTheory.IsProbDist`. -/
lemma _root_.PMF.isProbDist_toProbDist [Fintype X] (P : PMF X) :
    IsProbDist P.toProbDist :=
  isProbDist_iff.mpr ⟨P.toProbDist_nonneg, P.sum_toReal_eq_one⟩

/-- Converting a finite probability distribution $p : X \to \mathbb{R}$ to `PMF X` and back via
`PMF.toProbDist` recovers $p$. -/
@[simp, grind =]
lemma IsProbDist.toProbDist_toPMF [Fintype X] {p : X → ℝ} (hp : IsProbDist p) :
    hp.toPMF.toProbDist = p := by
  ext x
  exact hp.toReal_toPMF_apply x

/-- Converting a probability mass function $P$ on a finite type $X$ to `P.toProbDist` and back via
`ProbabilityTheory.IsProbDist.toPMF` recovers $P$. -/
@[simp, grind =]
lemma _root_.PMF.toPMF_toProbDist [Fintype X] (P : PMF X) :
    P.isProbDist_toProbDist.toPMF = P := by
  ext x
  rw [IsProbDist.toPMF_apply, PMF.toProbDist_apply, ENNReal.ofReal_toReal (P.apply_ne_top x)]

/-- The canonical equivalence between bundled real-valued probability distributions
`{p : X → ℝ // IsProbDist p}` on a finite type $X$ and `PMF X`. -/
@[expose] noncomputable def probDistEquivPMF (X : Type*) [Fintype X] :
    {p : X → ℝ // IsProbDist p} ≃ PMF X where
  toFun p := p.property.toPMF
  invFun P := ⟨P.toProbDist, P.isProbDist_toProbDist⟩
  left_inv p := by
    ext x
    exact p.property.toReal_toPMF_apply x
  right_inv P := P.toPMF_toProbDist

/-- Unfolding formula for `ProbabilityTheory.probDistEquivPMF`. -/
lemma probDistEquivPMF_def (X : Type*) [Fintype X] :
    probDistEquivPMF X =
      { toFun := fun p ↦ p.property.toPMF
        invFun := fun P ↦ ⟨P.toProbDist, P.isProbDist_toProbDist⟩
        left_inv := fun p ↦ Subtype.ext p.property.toProbDist_toPMF
        right_inv := fun P ↦ P.toPMF_toProbDist } :=
  rfl

/-- Forward evaluation of `ProbabilityTheory.probDistEquivPMF`. -/
@[simp, grind =]
lemma probDistEquivPMF_apply [Fintype X] (p : {p : X → ℝ // IsProbDist p}) :
    probDistEquivPMF X p = p.property.toPMF :=
  rfl

/-- Inverse evaluation of `ProbabilityTheory.probDistEquivPMF` on the underlying function. -/
@[simp, grind =]
lemma probDistEquivPMF_symm_apply [Fintype X] (P : PMF X) :
    ((probDistEquivPMF X).symm P).val = P.toProbDist :=
  rfl

end GeneralCarrier

section BinaryAndWitnesses

/-- The binary prior $\theta^{(p)} = (p, 1 - p)$ on $\mathrm{Fin}\,2$ parameterized by
$p \in \mathbb{R}$. -/
@[expose] def binaryPrior (p : ℝ) (ω : Fin 2) : ℝ :=
  if ω = 0 then p else 1 - p

/-- Unfolding formula for `ProbabilityTheory.binaryPrior`. -/
lemma binaryPrior_def (p : ℝ) :
    binaryPrior p = fun ω ↦ if ω = 0 then p else 1 - p :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.binaryPrior`. -/
lemma binaryPrior_apply (p : ℝ) (ω : Fin 2) :
    binaryPrior p ω = if ω = 0 then p else 1 - p :=
  rfl

/-- At $0 \in \mathrm{Fin}\,2$, `ProbabilityTheory.binaryPrior p` evaluates to $p$. -/
@[simp, grind =]
lemma binaryPrior_zero (p : ℝ) : binaryPrior p 0 = p :=
  rfl

/-- At $1 \in \mathrm{Fin}\,2$, `ProbabilityTheory.binaryPrior p` evaluates to $1 - p$. -/
@[simp, grind =]
lemma binaryPrior_one (p : ℝ) : binaryPrior p 1 = 1 - p :=
  rfl

/-- For every $p \in \mathbb{R}$, the coordinates of `ProbabilityTheory.binaryPrior p` satisfy
$\theta^{(p)}(0) + \theta^{(p)}(1) = 1$. -/
lemma binaryPrior_zero_add_one (p : ℝ) : binaryPrior p 0 + binaryPrior p 1 = 1 := by
  simp

/-- For every $p \in \mathbb{R}$, the total sum of `ProbabilityTheory.binaryPrior p` over
$\mathrm{Fin}\,2$ equals $1$. -/
lemma sum_binaryPrior (p : ℝ) : ∑ ω : Fin 2, binaryPrior p ω = 1 := by
  simp

/-- For every $p \in \mathbb{R}$, `ProbabilityTheory.binaryPrior p` is a probability distribution on
$\mathrm{Fin}\,2$ if and only if $0 \le p \le 1$. -/
lemma isProbDist_binaryPrior_iff {p : ℝ} :
    IsProbDist (binaryPrior p) ↔ 0 ≤ p ∧ p ≤ 1 := by
  simp [sub_nonneg]

/-- For every $p \in [0, 1]$, `ProbabilityTheory.binaryPrior p` is a probability distribution on
$\mathrm{Fin}\,2$. -/
lemma isProbDist_binaryPrior {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbDist (binaryPrior p) :=
  isProbDist_binaryPrior_iff.mpr ⟨hp0, hp1⟩

/-- The strictly positive function $i \mapsto (i : \mathbb{R}) + 1$ on $\mathrm{Fin}\,2$ sums to
$3 \ne 1$ and is therefore not a probability distribution. -/
lemma not_isProbDist_add_one_fin_two : ¬ IsProbDist (fun i : Fin 2 ↦ (i : ℝ) + 1) := by
  rw [isProbDist_iff, Fin.sum_univ_two]
  norm_num

/-- Positive witness on $\mathrm{Fin}\,2$: there exists a probability distribution on
$\mathrm{Fin}\,2$. -/
lemma exists_isProbDist_fin_two : ∃ p : Fin 2 → ℝ, IsProbDist p :=
  ⟨Pi.single 0 1, isProbDist_pi_single 0⟩

/-- Negative witness on $\mathrm{Fin}\,2$: there exists a function on $\mathrm{Fin}\,2$ that is not
a probability distribution. -/
lemma exists_not_isProbDist_fin_two : ∃ p : Fin 2 → ℝ, ¬ IsProbDist p :=
  ⟨fun i ↦ (i : ℝ) + 1, not_isProbDist_add_one_fin_two⟩

/-- Nontrivial positive witness: there exists a finite nontrivial type carrying a probability
distribution. -/
lemma exists_nontrivial_isProbDist :
    ∃ (X : Type) (_ : Fintype X) (_ : Nontrivial X) (p : X → ℝ), IsProbDist p :=
  ⟨Fin 2, inferInstance, inferInstance, Pi.single 0 1, isProbDist_pi_single 0⟩

/-- Nontrivial negative witness: there exists a finite nontrivial type carrying a real-valued
function that is not a probability distribution. -/
lemma exists_nontrivial_not_isProbDist :
    ∃ (X : Type) (_ : Fintype X) (_ : Nontrivial X) (p : X → ℝ), ¬ IsProbDist p :=
  ⟨Fin 2, inferInstance, inferInstance, fun i ↦ (i : ℝ) + 1, not_isProbDist_add_one_fin_two⟩

end BinaryAndWitnesses

end ProbabilityTheory
