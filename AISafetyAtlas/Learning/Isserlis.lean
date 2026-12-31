module

public import AISafetyAtlas.Learning.AccurateEstimates
public import ELU.Literature.Isserlis.Theorem

import ELU.Probability.Moments.AllMoments

/-!
# Isserlis' theorem, as a sum over pairings

The mean of a product of jointly Gaussian variables with mean zero is a sum, over the ways to split the factors into pairs, of the
products of the covariances of the pairs. The theorem is taken from `ELU.isserlis`, which sums by choosing the partner of the first
unpaired factor. This file proves that this recursive sum is the sum over pairings, the form in which print states the theorem.

* `pairingSum_eq_sum_pairingsOn` -- the recursive sum of `ELU.pairingSum` over a finite set is the sum over its pairings, for any
  symmetric weights.
* `integral_prod_eq_sum_pairings` -- **Isserlis' theorem.** For a Gaussian vector `X` with mean zero and any positions `f`, the mean
  of `∏ k, X (f k)` is the sum over the pairings of the positions of the products of covariances. Theorem 4.2 of Christiano, Hilton,
  Lincoln, Neyman and Xu (2024).
* `integral_prod_eq_sum_pairings_moments` -- the same with the means `E[Z_i Z_j]` in place of covariances, as Theorem 5.4 of Basu and
  others (2026) writes it.
* `integral_prod_eq_hafnian` -- the mean is the hafnian of the covariance matrix (Remark 4.3 of the 2024 paper).
* `integral_prod_eq_sum_powerset` -- **with any means.** The mean of the product is a sum over the sets of factors that are paired:
  the pairing sum of their covariances, times the means of the other factors.
* `integral_mul_eq`, `integral_mul_mul_eq`, `covariance_mul_eq`, `variance_mul_eq` -- covariance propagation, Appendix D.3 of
  Christiano, Neyman and Xu (2022): for jointly Gaussian `x_i, x_j, x_ℓ` the mean `μ_i μ_j + σ_ij` of `x_i x_j`, its covariance
  `σ_iℓ μ_j + μ_i σ_jℓ` with `x_ℓ`, and its variance `σ_ij² + 2 σ_ij μ_i μ_j + σ_ii σ_jj + σ_ii μ_j² + σ_jj μ_i²`.
* `pairingSum_insert_of_lt` -- the recursion of the pairing sum, for evaluating it on small sets.

## Scope

* The vector takes values in `I → ℝ` with `I` finite, and the factors are positions `f : Fin n → I`, so a variable may occur more than
  once. Print takes distinct variables `Z₁, …, Zₙ`, the case `f = id`. The covariance may be singular.
* For odd `n` there is no pairing, and the mean is `0`.
* Print in Appendix D.3 takes three variables. Here `i`, `j`, `ℓ` are any coordinates of a Gaussian vector, equal or not.
-/

open MeasureTheory ProbabilityTheory Finset

namespace AISafetyAtlas.Learning.Isserlis

variable {J : Type*}

open scoped Classical in
/-- The pairings of a finite set: sets of two-element sets inside it such that each element lies in exactly one. -/
@[expose] public noncomputable def pairingsOn (s : Finset J) : Finset (Finset (Sym2 J)) :=
  s.sym2.powerset.filter fun p => (∀ e ∈ p, ¬ e.IsDiag) ∧ ∀ i ∈ s, ∃! e, e ∈ p ∧ i ∈ e

private theorem mem_pairingsOn {s : Finset J} {p : Finset (Sym2 J)} :
    p ∈ pairingsOn s ↔ (∀ e ∈ p, ∀ a ∈ e, a ∈ s) ∧ (∀ e ∈ p, ¬ e.IsDiag) ∧ ∀ i ∈ s, ∃! e, e ∈ p ∧ i ∈ e := by
  simp only [pairingsOn, mem_filter, mem_powerset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e he => mem_sym2_iff.mp (h1 he), h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun e he => mem_sym2_iff.mpr (h1 e he), h2, h3⟩

private theorem pairingsOn_empty : pairingsOn (∅ : Finset J) = {∅} := by
  ext p
  rw [mem_pairingsOn, mem_singleton]
  constructor
  · rintro ⟨h1, -, -⟩
    refine eq_empty_of_forall_notMem fun e he => ?_
    induction e using Sym2.ind with
    | _ a b => exact notMem_empty a (h1 _ he a (Sym2.mem_mk_left a b))
  · rintro rfl
    simp

/-- A pairing of `s` is the pair of `i` with some partner `j`, added to a pairing of what is left. -/
private theorem pairingsOn_eq_biUnion [DecidableEq J] {s : Finset J} {i : J} (hi : i ∈ s) :
    pairingsOn s = (s.erase i).biUnion fun j =>
      (pairingsOn ((s.erase i).erase j)).image (insert s(i, j)) := by
  ext p
  simp only [mem_biUnion, mem_image]
  constructor
  · intro hp
    obtain ⟨h1, h2, h3⟩ := mem_pairingsOn.mp hp
    obtain ⟨e, ⟨he, hie⟩, huniq⟩ := h3 i hi
    set j := Sym2.Mem.other hie
    have hej : s(i, j) = e := Sym2.other_spec hie
    have hji : j ≠ i := by
      intro h
      apply h2 e he
      rw [← hej, h]
      exact Sym2.mk_isDiag_iff.mpr rfl
    have hjs : j ∈ s := h1 e he j (hej ▸ Sym2.mem_mk_right i j)
    have hjuniq : ∀ e' ∈ p, j ∈ e' → e' = e := fun e' he' hje' =>
      ((h3 j hjs).unique ⟨he', hje'⟩ ⟨he, hej ▸ Sym2.mem_mk_right i j⟩)
    refine ⟨j, mem_erase.mpr ⟨hji, hjs⟩, p.erase e, ?_, ?_⟩
    · refine mem_pairingsOn.mpr ⟨fun e' he' a ha => ?_, fun e' he' => h2 e' (mem_of_mem_erase he'), fun k hk => ?_⟩
      · obtain ⟨hne, he'p⟩ := mem_erase.mp he'
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, h1 e' he'p a ha⟩⟩
        · rintro rfl
          exact hne (hjuniq e' he'p ha)
        · rintro rfl
          exact hne (huniq e' ⟨he'p, ha⟩)
      · obtain ⟨hkj, hk'⟩ := mem_erase.mp hk
        obtain ⟨hki, hks⟩ := mem_erase.mp hk'
        obtain ⟨e', ⟨he'p, hke'⟩, hu⟩ := h3 k hks
        have hne : e' ≠ e := by
          rintro rfl
          rw [← hej, Sym2.mem_iff] at hke'
          rcases hke' with h | h
          · exact hki h
          · exact hkj h
        exact ⟨e', ⟨mem_erase.mpr ⟨hne, he'p⟩, hke'⟩, fun e'' ⟨he'', hke''⟩ => hu e'' ⟨mem_of_mem_erase he'', hke''⟩⟩
    · rw [hej, insert_erase he]
  · rintro ⟨j, hj, q, hq, rfl⟩
    obtain ⟨hji, hjs⟩ := mem_erase.mp hj
    obtain ⟨q1, q2, q3⟩ := mem_pairingsOn.mp hq
    have hnot : ∀ e ∈ q, i ∉ e ∧ j ∉ e := fun e he => by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact (mem_erase.mp (mem_erase.mp (q1 e he i h)).2).1 rfl
      · exact (mem_erase.mp (q1 e he j h)).1 rfl
    refine mem_pairingsOn.mpr ⟨fun e he a ha => ?_, fun e he => ?_, fun k hk => ?_⟩
    · rcases mem_insert.mp he with rfl | he
      · rcases Sym2.mem_iff.mp ha with rfl | rfl
        · exact hi
        · exact hjs
      · exact mem_of_mem_erase (mem_of_mem_erase (q1 e he a ha))
    · rcases mem_insert.mp he with rfl | he
      · rw [Sym2.mk_isDiag_iff]
        exact fun h => hji h.symm
      · exact q2 e he
    · by_cases hkij : k = i ∨ k = j
      · refine ⟨s(i, j), ⟨mem_insert_self _ _, Sym2.mem_iff.mpr hkij⟩, fun e ⟨he, hke⟩ => ?_⟩
        rcases mem_insert.mp he with rfl | he
        · rfl
        · rcases hkij with h | h
          · exact absurd (h ▸ hke) (hnot e he).1
          · exact absurd (h ▸ hke) (hnot e he).2
      · push Not at hkij
        have hk' : k ∈ (s.erase i).erase j := mem_erase.mpr ⟨hkij.2, mem_erase.mpr ⟨hkij.1, hk⟩⟩
        obtain ⟨e, ⟨he, hke⟩, hu⟩ := q3 k hk'
        refine ⟨e, ⟨mem_insert_of_mem he, hke⟩, fun e' ⟨he', hke'⟩ => ?_⟩
        rcases mem_insert.mp he' with rfl | he'
        · rcases Sym2.mem_iff.mp hke' with h | h
          · exact absurd h hkij.1
          · exact absurd h hkij.2
        · exact hu e' ⟨he', hke'⟩

/-- Summing a product over the pairings of `s` by the partner of `i`. -/
private theorem sum_pairingsOn [DecidableEq J] {s : Finset J} {i : J} (hi : i ∈ s) (w : Sym2 J → ℝ) :
    ∑ p ∈ pairingsOn s, ∏ e ∈ p, w e =
      ∑ j ∈ s.erase i, w s(i, j) * ∑ q ∈ pairingsOn ((s.erase i).erase j), ∏ e ∈ q, w e := by
  rw [pairingsOn_eq_biUnion hi, sum_biUnion]
  · refine sum_congr rfl fun j hj => ?_
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun q hq => ?_
      rw [prod_insert]
      intro hmem
      have := (mem_pairingsOn.mp hq).1 _ hmem i (Sym2.mem_mk_left i j)
      exact (mem_erase.mp (mem_erase.mp this).2).1 rfl
    · intro q hq q' hq' h
      have hn : ∀ r ∈ pairingsOn ((s.erase i).erase j), s(i, j) ∉ r := fun r hr hmem =>
        (mem_erase.mp (mem_erase.mp ((mem_pairingsOn.mp hr).1 _ hmem i (Sym2.mem_mk_left i j))).2).1 rfl
      have := congrArg (fun r => r.erase s(i, j)) h
      simpa [erase_insert (hn q hq), erase_insert (hn q' hq')] using this
  · intro j _ j' _ hjj'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
    obtain ⟨q', hq', hqq'⟩ := mem_image.mp hp'
    have hin : s(i, j) ∈ insert s(i, j') q' := hqq' ▸ mem_insert_self _ _
    rcases mem_insert.mp hin with h | h
    · exact hjj' (Sym2.congr_right.mp h)
    · exact (mem_erase.mp (mem_erase.mp ((mem_pairingsOn.mp hq').1 _ h i (Sym2.mem_mk_left i j))).2).1 rfl

/-- The recursive sum `ELU.pairingSum`, which pairs the least element first, is the sum over all pairings. -/
public theorem pairingSum_eq_sum_pairingsOn [LinearOrder J] (A : J → J → ℝ) (hA : ∀ a b, A a b = A b a) (s : Finset J) :
    ELU.pairingSum A s = ∑ p ∈ pairingsOn s, ∏ e ∈ p, Sym2.lift ⟨A, hA⟩ e := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [ELU.pairingSum]
    split
    · rename_i hs
      rw [sum_pairingsOn (min'_mem s hs)]
      dsimp only
      refine sum_congr rfl fun j hj => ?_
      rw [Sym2.lift_mk, ih _ (ssubset_iff_exists_subset_erase.mpr ⟨s.min' hs, min'_mem s hs, erase_subset j _⟩)]
    · rename_i hs
      rw [not_nonempty_iff_eq_empty.mp hs, pairingsOn_empty]
      simp

public theorem pairings_eq_pairingsOn (n : ℕ) : AccurateEstimates.pairings n = pairingsOn (univ : Finset (Fin n)) := by
  ext p
  rw [AccurateEstimates.mem_pairings, mem_pairingsOn]
  simp

variable {Ω I : Type*} [MeasurableSpace Ω] [Finite I] {μ : Measure Ω} {X : Ω → I → ℝ}

/-- The covariances of the factors at two positions, as a function of the unordered pair. -/
@[expose] public noncomputable def pairCov (μ : Measure Ω) (X : Ω → I → ℝ) {n : ℕ} (f : Fin n → I) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun a b => cov[fun ω => X ω (f a), fun ω => X ω (f b); μ], fun _ _ => covariance_comm _ _⟩

/-- **Isserlis' theorem.** The mean of a product of coordinates of a Gaussian vector with mean zero is the sum over the pairings of the
positions of the products of the covariances. -/
public theorem integral_prod_eq_sum_pairings (h : HasGaussianLaw X μ) (hm : ∀ i, ∫ ω, X ω i ∂μ = 0) {n : ℕ} (f : Fin n → I) :
    ∫ ω, ∏ k, X ω (f k) ∂μ = ∑ p ∈ AccurateEstimates.pairings n, ∏ e ∈ p, pairCov μ X f e := by
  rw [ELU.isserlis Ω I (Fin n) h hm univ f, pairings_eq_pairingsOn, pairCov, pairingSum_eq_sum_pairingsOn]

/-- Isserlis' theorem with the means of products of two factors, which are the covariances when the means are zero. -/
public theorem integral_prod_eq_sum_pairings_moments (h : HasGaussianLaw X μ) (hm : ∀ i, ∫ ω, X ω i ∂μ = 0) {n : ℕ} (f : Fin n → I) :
    ∫ ω, ∏ k, X ω (f k) ∂μ = ∑ p ∈ AccurateEstimates.pairings n, ∏ e ∈ p,
      Sym2.lift ⟨fun a b => ∫ ω, X ω (f a) * X ω (f b) ∂μ, fun a b => by simp_rw [mul_comm]⟩ e := by
  rw [integral_prod_eq_sum_pairings h hm f]
  have := h.isProbabilityMeasure
  refine sum_congr rfl fun p _ => prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [pairCov, Sym2.lift_mk]
    rw [covariance_eq_sub ((h.eval (f a)).memLp_two) ((h.eval (f b)).memLp_two), hm, hm]
    simp

/-- The hafnian of a symmetric matrix: the sum over the pairings of the indices of the products of its entries. -/
@[expose] public noncomputable def hafnian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm) : ℝ :=
  ∑ p ∈ AccurateEstimates.pairings n, ∏ e ∈ p, Sym2.lift ⟨fun a b => A a b, fun a b => (hA.apply a b).symm⟩ e

/-- The covariance matrix of the factors at the positions `f`. -/
@[expose] public noncomputable def covMatrix (μ : Measure Ω) (X : Ω → I → ℝ) {n : ℕ} (f : Fin n → I) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => cov[fun ω => X ω (f a), fun ω => X ω (f b); μ]

omit [Finite I] in
public theorem covMatrix_isSymm {n : ℕ} (f : Fin n → I) : (covMatrix μ X f).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => covariance_comm _ _

/-- Remark 4.3 of the 2024 paper: the mean of the product is the hafnian of the covariance matrix. -/
public theorem integral_prod_eq_hafnian (h : HasGaussianLaw X μ) (hm : ∀ i, ∫ ω, X ω i ∂μ = 0) {n : ℕ} (f : Fin n → I) :
    ∫ ω, ∏ k, X ω (f k) ∂μ = hafnian (covMatrix μ X f) (covMatrix_isSymm f) := by
  rw [integral_prod_eq_sum_pairings h hm f, hafnian]
  rfl

public theorem pairingSum_empty [LinearOrder J] (A : J → J → ℝ) : ELU.pairingSum A ∅ = 1 := by
  rw [ELU.pairingSum, dif_neg (by simp)]

/-- The recursion of `ELU.pairingSum` when the new element is below all the others: it is paired with each of them in turn. -/
public theorem pairingSum_insert_of_lt [LinearOrder J] (A : J → J → ℝ) {a : J} {s : Finset J} (ha : ∀ b ∈ s, a < b) :
    ELU.pairingSum A (insert a s) = ∑ j ∈ s, A a j * ELU.pairingSum A (s.erase j) := by
  have has : a ∉ s := fun h => lt_irrefl a (ha a h)
  have hmin : (insert a s).min' (insert_nonempty a s) = a :=
    le_antisymm (min'_le _ _ (mem_insert_self a s)) (le_min' _ _ _ fun b hb => by
      rcases mem_insert.mp hb with rfl | hb
      · exact le_rfl
      · exact (ha b hb).le)
  rw [ELU.pairingSum, dif_pos (insert_nonempty a s)]
  simp only [hmin, erase_insert has]

public theorem pairingSum_singleton [LinearOrder J] (A : J → J → ℝ) (a : J) : ELU.pairingSum A {a} = 0 := by
  rw [← insert_empty, pairingSum_insert_of_lt A (by simp), sum_empty]

/-- **Isserlis' theorem with means.** For a Gaussian vector with any means, the mean of a product of coordinates is a sum over the
sets `t` of factors that are paired: the pairing sum of the covariances on `t`, times the means of the factors outside `t`. -/
public theorem integral_prod_eq_sum_powerset [LinearOrder J] (h : HasGaussianLaw X μ) (s : Finset J) (f : J → I) :
    ∫ ω, ∏ j ∈ s, X ω (f j) ∂μ = ∑ t ∈ s.powerset,
      ELU.pairingSum (fun j k => cov[fun ω => X ω (f j), fun ω => X ω (f k); μ]) t * ∏ j ∈ s \ t, ∫ ω, X ω (f j) ∂μ := by
  have := h.isProbabilityMeasure
  have := Fintype.ofFinite I
  have hint : ∀ i, Integrable (fun ω => X ω i) μ := fun i => (h.eval i).integrable
  set m : I → ℝ := fun i => ∫ ω, X ω i ∂μ with hm
  set Y : Ω → I → ℝ := fun ω => X ω - m with hYdef
  have hY : HasGaussianLaw Y μ := by
    have := h.isGaussian_map
    constructor
    rw [hYdef, show (fun ω => X ω - m) = (fun x => x - m) ∘ X from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) h.aemeasurable]
    infer_instance
  have hYm : ∀ i, ∫ ω, Y ω i ∂μ = 0 := fun i => by
    simp only [hYdef, Pi.sub_apply]
    rw [integral_sub (hint i) (integrable_const _)]
    simp [hm]
  have hcov : ∀ a b, cov[fun ω => Y ω a, fun ω => Y ω b; μ] = cov[fun ω => X ω a, fun ω => X ω b; μ] := fun a b => by
    simp only [hYdef, Pi.sub_apply]
    rw [covariance_sub_const_left (hint a), covariance_sub_const_right (hint b)]
  have hprod : ∀ ω, ∏ j ∈ s, X ω (f j) = ∑ t ∈ s.powerset, (∏ j ∈ t, Y ω (f j)) * ∏ j ∈ s \ t, m (f j) := fun ω => by
    rw [← prod_add]
    simp [hYdef]
  simp_rw [hprod]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun t _ => ?_
    rw [integral_mul_const, ELU.isserlis Ω I J hY hYm t f]
    simp_rw [hcov, hm]
  · intro t _
    exact ((ELU.allMoments_prod t fun j => ELU.allMoments_gaussian (hY.eval (f j))).integrable).mul_const _

private theorem sum_two (A : Fin 2 → Fin 2 → ℝ) (c : Fin 2 → ℝ) :
    ∑ t ∈ (univ : Finset (Fin 2)).powerset, ELU.pairingSum A t * ∏ j ∈ univ \ t, c j = c 0 * c 1 + A 0 1 := by
  simp only [sdiff_eq_filter, prod_filter, Fin.prod_univ_two]
  rw [show (univ : Finset (Fin 2)) = insert 0 (insert 1 ∅) from rfl]
  simp only [sum_powerset_insert, mem_insert, notMem_empty, Fin.reduceEq, or_self, not_false_eq_true, powerset_empty,
    sum_singleton]
  simp (disch := decide) [pairingSum_insert_of_lt, pairingSum_empty, pairingSum_singleton]

private theorem sum_three (A : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    ∑ t ∈ (univ : Finset (Fin 3)).powerset, ELU.pairingSum A t * ∏ j ∈ univ \ t, c j =
      c 0 * c 1 * c 2 + A 0 1 * c 2 + A 0 2 * c 1 + A 1 2 * c 0 := by
  simp only [sdiff_eq_filter, prod_filter, Fin.prod_univ_three]
  rw [show (univ : Finset (Fin 3)) = insert 0 (insert 1 (insert 2 ∅)) from rfl]
  simp only [sum_powerset_insert, mem_insert, notMem_empty, Fin.reduceEq, or_self, not_false_eq_true, powerset_empty,
    sum_singleton]
  simp (disch := decide) [pairingSum_insert_of_lt, pairingSum_empty, pairingSum_singleton, erase_insert_of_ne]
  ring

private theorem sum_four (A : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ) :
    ∑ t ∈ (univ : Finset (Fin 4)).powerset, ELU.pairingSum A t * ∏ j ∈ univ \ t, c j =
      c 0 * c 1 * c 2 * c 3 + A 0 1 * c 2 * c 3 + A 0 2 * c 1 * c 3 + A 0 3 * c 1 * c 2 + A 1 2 * c 0 * c 3 +
        A 1 3 * c 0 * c 2 + A 2 3 * c 0 * c 1 + A 0 1 * A 2 3 + A 0 2 * A 1 3 + A 0 3 * A 1 2 := by
  simp only [sdiff_eq_filter, prod_filter, Fin.prod_univ_four]
  rw [show (univ : Finset (Fin 4)) = insert 0 (insert 1 (insert 2 (insert 3 ∅))) from rfl]
  simp only [sum_powerset_insert, mem_insert, notMem_empty, Fin.reduceEq, or_self, not_false_eq_true, powerset_empty,
    sum_singleton]
  simp (disch := decide) [pairingSum_insert_of_lt, pairingSum_empty, pairingSum_singleton, erase_insert_of_ne]
  ring

section Propagation

variable (h : HasGaussianLaw X μ) (i j l : I)

include h

/-- The mean of a product of two jointly Gaussian numbers: `μ_k = μ_i μ_j + σ_ij` in Appendix D.3 of Christiano, Neyman and Xu
(2022). -/
public theorem integral_mul_eq : ∫ ω, X ω i * X ω j ∂μ = (∫ ω, X ω i ∂μ) * (∫ ω, X ω j ∂μ) + cov[fun ω => X ω i, fun ω => X ω j; μ] := by
  have := integral_prod_eq_sum_powerset h (univ : Finset (Fin 2)) ![i, j]
  rw [sum_two] at this
  simpa [Fin.prod_univ_two] using this

/-- The mean of a product of three jointly Gaussian numbers. -/
public theorem integral_mul_mul_eq : ∫ ω, X ω i * X ω j * X ω l ∂μ =
    (∫ ω, X ω i ∂μ) * (∫ ω, X ω j ∂μ) * (∫ ω, X ω l ∂μ) + cov[fun ω => X ω i, fun ω => X ω j; μ] * (∫ ω, X ω l ∂μ) + cov[fun ω => X ω i, fun ω => X ω l; μ] * (∫ ω, X ω j ∂μ) + cov[fun ω => X ω j, fun ω => X ω l; μ] * (∫ ω, X ω i ∂μ) := by
  have := integral_prod_eq_sum_powerset h (univ : Finset (Fin 3)) ![i, j, l]
  rw [sum_three] at this
  simpa [Fin.prod_univ_three] using this

omit [Finite I] in
private theorem allMoments_eval (k : I) : ELU.AllMoments μ (fun ω => X ω k) :=
  ELU.allMoments_gaussian (h.eval k)

/-- **Covariance propagation**, Appendix D.3 of Christiano, Neyman and Xu (2022): for jointly Gaussian `x_i, x_j, x_ℓ` the covariance
of `x_i x_j` with `x_ℓ` is `σ_iℓ μ_j + μ_i σ_jℓ`. -/
public theorem covariance_mul_eq : cov[fun ω => X ω i * X ω j, fun ω => X ω l; μ] = cov[fun ω => X ω i, fun ω => X ω l; μ] * (∫ ω, X ω j ∂μ) + (∫ ω, X ω i ∂μ) * cov[fun ω => X ω j, fun ω => X ω l; μ] := by
  have := h.isProbabilityMeasure
  have hij := (allMoments_eval h i).mul (allMoments_eval h j)
  rw [covariance_eq_sub (hij 2 (by simp)) (allMoments_eval h l 2 (by simp))]
  simp only [Pi.mul_apply]
  rw [integral_mul_mul_eq h, integral_mul_eq h]
  ring

/-- **Covariance propagation**, Appendix D.3 of Christiano, Neyman and Xu (2022): for jointly Gaussian `x_i, x_j` the variance of
`x_i x_j` is `σ_ij² + 2 σ_ij μ_i μ_j + σ_ii σ_jj + σ_ii μ_j² + σ_jj μ_i²`. -/
public theorem variance_mul_eq : Var[fun ω => X ω i * X ω j; μ] =
    cov[fun ω => X ω i, fun ω => X ω j; μ] ^ 2 + 2 * cov[fun ω => X ω i, fun ω => X ω j; μ] * (∫ ω, X ω i ∂μ) * (∫ ω, X ω j ∂μ) + cov[fun ω => X ω i, fun ω => X ω i; μ] * cov[fun ω => X ω j, fun ω => X ω j; μ] + cov[fun ω => X ω i, fun ω => X ω i; μ] * (∫ ω, X ω j ∂μ) ^ 2 + cov[fun ω => X ω j, fun ω => X ω j; μ] * (∫ ω, X ω i ∂μ) ^ 2 := by
  have := h.isProbabilityMeasure
  have hij := (allMoments_eval h i).mul (allMoments_eval h j)
  rw [← covariance_self (hij.integrable.aemeasurable), covariance_eq_sub (hij 2 (by simp)) (hij 2 (by simp))]
  have h4 := integral_prod_eq_sum_powerset h (univ : Finset (Fin 4)) ![i, j, i, j]
  rw [sum_four] at h4
  simp only [Fin.prod_univ_four] at h4
  simp only [Pi.mul_apply, integral_mul_eq h]
  have hc : cov[fun ω => X ω j, fun ω => X ω i; μ] = cov[fun ω => X ω i, fun ω => X ω j; μ] := covariance_comm _ _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hc] at h4
  rw [show (fun ω => X ω i * X ω j * (X ω i * X ω j)) = fun ω => X ω i * X ω j * X ω i * X ω j by ext; ring, h4]
  ring

end Propagation

end AISafetyAtlas.Learning.Isserlis
