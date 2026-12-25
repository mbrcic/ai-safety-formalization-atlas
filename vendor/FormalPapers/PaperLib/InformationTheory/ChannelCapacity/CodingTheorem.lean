module

public import PaperLib.InformationTheory.ChannelCapacity.Converse

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Shannon's achievability theorem for discrete memoryless channels

Excerpt of PaperLib.InformationTheory.ChannelCapacity.CodingTheorem: every rate below
`InformationTheory.infoCapacity` is achievable, by random coding, a Chebyshev bound on the
information density, and expurgation. The benchmark for the binary symmetric channel is left
out.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology

open Filter Set

namespace InformationTheory

/-! ### Information density, likelihood-ratio threshold set, and Chebyshev concentration -/

section InfoDensityAndChebyshev

variable {X Y : Type*}

/-- Single-letter base-$2$ information density $\log_2(W(y \mid x) / (p W)(y))$ on `X × Y`. -/
def channelInfoDensity (p : PMF X) (W : DiscreteChannel X Y)
    (z : X × Y) : ℝ := Real.logb 2 ((W z.1 z.2).toReal / (channelOutputPMF p W z.2).toReal)

lemma channelInfoDensity_def (p : PMF X) (W : DiscreteChannel X Y)
    (z : X × Y) : channelInfoDensity p W z =
      Real.logb 2 ((W z.1 z.2).toReal / (channelOutputPMF p W z.2).toReal) := rfl

/-- Single-letter variance $V(p, W) = \mathbb{E}_{p \ltimes W}[(\iota_{p,W} - I(p, W))^2]$. -/
def channelInfoVariance [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ z : X × Y, (channelJointPMF p W z).toReal *
    (channelInfoDensity p W z - channelMutualInfo p W) ^ 2

lemma channelInfoVariance_def [Fintype X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) :
    channelInfoVariance p W = ∑ z : X × Y, (channelJointPMF p W z).toReal *
      (channelInfoDensity p W z - channelMutualInfo p W) ^ 2 := rfl

/-- $n$-letter block information density $\sum_{i=0}^{n-1} \iota_{p,W}(x_i, y_i)$. -/
def blockInfoDensity (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y)
    (x : Fin n → X) (y : Fin n → Y) : ℝ := ∑ i : Fin n, channelInfoDensity p W (x i, y i)

lemma blockInfoDensity_def (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    blockInfoDensity n p W x y = ∑ i : Fin n, channelInfoDensity p W (x i, y i) := rfl

/-- Likelihood-ratio threshold typical set `{(x, y) | 2 ^ τ * (p W)^⊗n(y) < W^n(y | x)}`. -/
def channelThresholdSet (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y) (τ : ℝ) :
    Set ((Fin n → X) × (Fin n → Y)) :=
  {z | (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal <
    (dmcExtend n W z.1 z.2).toReal}

@[simp, grind =] theorem mem_channelThresholdSet_iff {n : ℕ} {p : PMF X} {W : DiscreteChannel X Y}
    {τ : ℝ} {z : (Fin n → X) × (Fin n → Y)} : z ∈ channelThresholdSet n p W τ ↔
      (2 : ℝ) ^ τ * (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal <
        (dmcExtend n W z.1 z.2).toReal := Iff.rfl

/-- Single-letter expectation of `channelInfoDensity p W` equals `channelMutualInfo p W`. -/
theorem sum_channelJointPMF_mul_channelInfoDensity [Fintype X] [Fintype Y] (p : PMF X)
    (W : DiscreteChannel X Y) :
    (∑ z : X × Y, (channelJointPMF p W z).toReal * channelInfoDensity p W z) =
      channelMutualInfo p W := by
  rw [Fintype.sum_prod_type, channelMutualInfo_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    rw [channelJointPMF_apply, ENNReal.toReal_mul, channelInfoDensity_def]

/-- Product-law factorization `(p^⊗n ⋉ W^n)(x, y) = (p ⋉ W)^⊗n(fun i ↦ (x i, y i))`. -/
theorem channelJointPMF_pi_dmcExtend_apply (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y)
    (x : Fin n → X) (y : Fin n → Y) :
    channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) (x, y) =
      PMF.pi (fun _ : Fin n ↦ channelJointPMF p W) (fun i ↦ (x i, y i)) := by
  rw [channelJointPMF_apply, dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (channelJointPMF_apply p W (x i) (y i)).symm

/-- Output law of `PMF.pi (fun _ : Fin n ↦ p)` across `dmcExtend n W` is `(p W)^⊗n`. -/
theorem channelOutputPMF_pi_dmcExtend [Finite X] (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y) :
    channelOutputPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) =
      PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) := by
  let _ : Fintype X := Fintype.ofFinite X
  ext y; rw [channelOutputPMF_apply_fintype, PMF.pi_apply]
  have hprod : ∀ x : Fin n → X,
      PMF.pi (fun _ : Fin n ↦ p) x * dmcExtend n W x y = ∏ i : Fin n, (p (x i) * W (x i) (y i)) :=
    fun x ↦ by rw [PMF.pi_apply, dmcExtend_apply, PMF.pi_apply, Finset.prod_mul_distrib]
  simp_rw [hprod, channelOutputPMF_apply_fintype]
  exact (Fintype.prod_sum fun (i : Fin n) (x_i : X) ↦ p x_i * W x_i (y i)).symm

private def prodPiEquiv (n : ℕ) (X Y : Type*) : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
  { toFun := fun z i ↦ (z.1 i, z.2 i), invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι) (a : α)
    (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
      invFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.val = rest k := by simp [eqv, k.property]
  change (μ (eqv (a, rest) k.val)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) (g : α → ℝ) (i : Fin n) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi (fun _ : Fin n ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum, (PMF.pi (fun _ : {k : Fin n // k ≠ i} ↦ μ)).sum_toReal_eq_one,
    mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : Fin M // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : Fin M // j ≠ m} → α,
      (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun _ : {j // j ≠ m} ↦ μ) (eqv2 (b, rest2))).toReal * G a (eqv2 (b, rest2) j₀) =
          ((μ b).toReal * G a b) * (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal μ j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum, (PMF.pi (fun _ : {k // k ≠ j₀} ↦ μ)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n,
      (∑ w : Fin n → α, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul n μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Block variance identity: `Var(blockInfoDensity n p W) = n * V(p, W)`. -/
theorem sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq [Fintype X] [Fintype Y] (n : ℕ)
    (p : PMF X) (W : DiscreteChannel X Y) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal *
        (blockInfoDensity n p W z.1 z.2 - (n : ℝ) * channelMutualInfo p W) ^ 2) =
      (n : ℝ) * channelInfoVariance p W := by
  let g : X × Y → ℝ := fun z ↦ channelInfoDensity p W z - channelMutualInfo p W
  have hg_mean : ∑ z : X × Y, (channelJointPMF p W z).toReal * g z = 0 := by
    dsimp [g]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_channelJointPMF_mul_channelInfoDensity, (channelJointPMF p W).sum_toReal_eq_one, one_mul,
      sub_self]
  rw [← (prodPiEquiv n X Y).symm.sum_comp]
  have hcongr : ∀ w : Fin n → X × Y,
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
          ((prodPiEquiv n X Y).symm w)).toReal *
        (blockInfoDensity n p W ((prodPiEquiv n X Y).symm w).1 ((prodPiEquiv n X Y).symm w).2 -
          (n : ℝ) * channelMutualInfo p W) ^ 2 =
      (PMF.pi (fun _ : Fin n ↦ channelJointPMF p W) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 :=
    fun w ↦ by
      dsimp only [prodPiEquiv, g]; rw [channelJointPMF_pi_dmcExtend_apply, blockInfoDensity_def]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; rfl
  simp_rw [hcongr]; rw [sum_pi_centered_sq n (channelJointPMF p W) hg_mean, channelInfoVariance_def]

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- **Chebyshev tail bound on the likelihood-ratio threshold typical set**: for `1 ≤ n` and
`0 < δ`, the missed-detection probability under `channelJointPMF (p^⊗n) (dmcExtend n W)` at
threshold `n * (I(p, W) - δ)` is at most `V(p, W) / (n * δ^2)`. -/
theorem channelThresholdSet_compl_prob_le_chebyshev [Fintype X] [Fintype Y] {n : ℕ} (hn : 1 ≤ n)
    (p : PMF X) (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W ((n : ℝ) * (channelMutualInfo p W - δ)))ᶜ.indicator
        (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) ≤
      channelInfoVariance p W / ((n : ℝ) * δ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (channelMutualInfo p W - δ)
  set J : PMF ((Fin n → X) × (Fin n → Y)) :=
    channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hpoint : ∀ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W τ)ᶜ.indicator (fun z ↦ (J z).toReal) z * ((n : ℝ) * δ) ^ 2 ≤
        (J z).toReal * (blockInfoDensity n p W z.1 z.2 - (n : ℝ) * channelMutualInfo p W) ^ 2 :=
    fun ⟨x, y⟩ ↦ by
      by_cases hmem : (x, y) ∈ (channelThresholdSet n p W τ)ᶜ
      · rw [Set.indicator_of_mem hmem]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (x, y))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin n, (p (x j)).toReal) *
              (∏ j : Fin n, (W (x j) (y j)).toReal) := by
            simpa [J, channelJointPMF_apply, PMF.pi_apply, dmcExtend_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hq_pos : ∀ i : Fin n, 0 < (channelOutputPMF p W (y i)).toReal := fun i ↦ by
            rw [toReal_channelOutputPMF_apply]
            exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
              (Finset.single_le_sum (f := fun x' : X ↦ (p x').toReal * (W x' (y i)).toReal)
                (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                (Finset.mem_univ (x i)))
          have hqn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal := by
            rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hwn_pos : 0 < (dmcExtend n W x y).toReal := by
            rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hw_pos i
          have hratio_le : (dmcExtend n W x y).toReal /
              (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal ≤ (2 : ℝ) ^ τ :=
            (div_le_iff₀ hqn_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
          have hbid_eq : blockInfoDensity n p W x y =
              Real.logb 2 ((dmcExtend n W x y).toReal /
                (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) y).toReal) := by
            rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
              blockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
          have hbid_le : blockInfoDensity n p W x y ≤ τ := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_le_log (div_pos hwn_pos hqn_pos) hratio_le
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (div_le_iff₀ hlog2).mpr (by linarith)
          have hdiff : (n : ℝ) * δ ≤
              -(blockInfoDensity n p W x y - (n : ℝ) * channelMutualInfo p W) := by
            dsimp [τ] at hbid_le; linarith
          exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
            hJ_pos.le
      · rw [Set.indicator_of_notMem hmem, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans_eq
    (sum_channelJointPMF_pi_mul_blockInfoDensity_sub_sq n p W)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

end InfoDensityAndChebyshev

/-! ### False-alarm likelihood bound and Feinstein–Shannon random-coding theorem -/

section RandomCoding

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- **Change-of-measure false-alarm bound**: under the independent product law
`p^⊗n × (p W)^⊗n`, `channelThresholdSet n p W τ` has probability at most `2 ^ (-τ)`. -/
theorem channelThresholdSet_prod_prob_le (n : ℕ) (p : PMF X) (W : DiscreteChannel X Y) (τ : ℝ) :
    (∑ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W τ).indicator
        (fun z ↦ (PMF.pi (fun _ : Fin n ↦ p) z.1).toReal *
          (PMF.pi (fun _ : Fin n ↦ channelOutputPMF p W) z.2).toReal) z) ≤
      (2 : ℝ) ^ (-τ) := by
  set pₙ := PMF.pi fun _ : Fin n ↦ p
  set qₙ := PMF.pi fun _ : Fin n ↦ channelOutputPMF p W
  set Jₙ := channelJointPMF pₙ (dmcExtend n W)
  have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ (-τ) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ)
  have hpoint : ∀ z : (Fin n → X) × (Fin n → Y),
      (channelThresholdSet n p W τ).indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z ≤
        (2 : ℝ) ^ (-τ) * (Jₙ z).toReal := fun ⟨x, y⟩ ↦ by
    by_cases hmem : (x, y) ∈ channelThresholdSet n p W τ
    · rw [Set.indicator_of_mem hmem]
      have hlt : (2 : ℝ) ^ τ * (qₙ y).toReal < (dmcExtend n W x y).toReal := hmem
      have hmul := mul_le_mul_of_nonneg_left hlt.le h2nn
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel,
        Real.rpow_zero, one_mul] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (ENNReal.toReal_nonneg (a := pₙ x))
      dsimp only; rw [channelJointPMF_apply, ENNReal.toReal_mul]; linarith
    · rw [Set.indicator_of_notMem hmem]; exact mul_nonneg h2nn ENNReal.toReal_nonneg
  calc ∑ z : (Fin n → X) × (Fin n → Y),
        (channelThresholdSet n p W τ).indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z
      ≤ ∑ z : (Fin n → X) × (Fin n → Y), (2 : ℝ) ^ (-τ) * (Jₙ z).toReal :=
        Finset.sum_le_sum fun z _ ↦ hpoint z
    _ = (2 : ℝ) ^ (-τ) := by rw [← Finset.mul_sum, Jₙ.sum_toReal_eq_one, mul_one]

private def thresholdBlockCode {n M : ℕ} (hM : 0 < M) (p : PMF X) (W : DiscreteChannel X Y)
    (τ : ℝ) (c : Fin M → (Fin n → X)) : ChannelBlockCode X Y n M where
  encoder := c
  decoder y := by
    classical
    exact if h : ∃ m : Fin M, (c m, y) ∈ channelThresholdSet n p W τ ∧
        ∀ m' : Fin M, (c m', y) ∈ channelThresholdSet n p W τ → m' = m
      then h.choose else ⟨0, hM⟩

private lemma exists_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α) {f : α → ℝ}
    {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) : ∃ a : α, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ mul_le_mul_of_nonneg_left (hall a).le ENNReal.toReal_nonneg)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

/-- **Feinstein–Shannon non-asymptotic random-coding bound**: for any input distribution `p`,
blocklength `n`, positive message count `1 ≤ M`, and threshold `τ`, there exists a deterministic
`(n, M)` block code `C` whose average block error satisfies
`avgBlockError W C ≤ P((X^n, Y^n) ∉ A_τ) + M * 2 ^ (-τ)`. -/
theorem exists_blockCode_avgBlockError_le_of_threshold (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (p : PMF X)
    (W : DiscreteChannel X Y) (τ : ℝ) :
    ∃ C : ChannelBlockCode X Y n M,
      avgBlockError W C ≤
        (∑ z : (Fin n → X) × (Fin n → Y),
          (channelThresholdSet n p W τ)ᶜ.indicator
            (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) +
          (M : ℝ) * (2 : ℝ) ^ (-τ) := by
  classical
  have hM_pos : 0 < M := hM
  set pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ p
  set qₙ : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ channelOutputPMF p W
  set codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ pₙ
  set A := channelThresholdSet n p W τ
  let oneFn : ((Fin n → X) × (Fin n → Y)) → ℝ := fun _ ↦ 1
  set Pmiss : ℝ := ∑ z : (Fin n → X) × (Fin n → Y),
    Aᶜ.indicator (fun z ↦ (channelJointPMF pₙ (dmcExtend n W) z).toReal) z
  set C_c := thresholdBlockCode hM_pos p W τ
  have hdec_union : ∀ c m y, (if (C_c c).decoder y ≠ m then (1 : ℝ) else 0) ≤
      Aᶜ.indicator oneFn (c m, y) + ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
    fun c m y ↦ by
      split_ifs with herr
      · by_cases hcmy : (c m, y) ∈ A
        · have hex_other : ∃ m' ∈ Finset.univ.erase m, (c m', y) ∈ A := by
            by_contra hno; push Not at hno
            have huniq : ∃ k : Fin M, (c k, y) ∈ A ∧ ∀ m' : Fin M, (c m', y) ∈ A → m' = k :=
              ⟨m, hcmy, fun m' hm' ↦ by
                by_contra hne; exact hno m' (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ m'⟩) hm'⟩
            have hdec : (C_c c).decoder y = huniq.choose := dif_pos huniq
            exact herr (hdec.trans (huniq.choose_spec.2 m hcmy).symm)
          obtain ⟨m₁, hm₁_mem, hm₁_A⟩ := hex_other
          have h1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y) :=
            (show (1 : ℝ) = A.indicator oneFn (c m₁, y) by simp [oneFn, hm₁_A]).trans_le <|
              Finset.single_le_sum (f := fun m' : Fin M ↦ A.indicator oneFn (c m', y))
                (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hm₁_mem
          linarith [Set.indicator_nonneg (s := Aᶜ) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m, y)]
        · have h1 : Aᶜ.indicator oneFn (c m, y) = 1 := Set.indicator_of_mem hcmy oneFn
          linarith [Finset.sum_nonneg (s := Finset.univ.erase m) fun m' _ ↦
            Set.indicator_nonneg (s := A) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m', y)]
      · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hcode_exp : ∀ m, (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m) ≤
      Pmiss + (M : ℝ) * (2 : ℝ) ^ (-τ) := fun m ↦ by
    have hpt : ∀ c, codeWordError W (C_c c) m ≤
        (∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m) z.2).toReal) (c m, y)) +
          ∑ m' ∈ Finset.univ.erase m, ∑ y,
            A.indicator (fun _ ↦ (dmcExtend n W (c m) y).toReal) (c m', y) := fun c ↦ by
      rw [codeWordError_def, show (C_c c).encoder m = c m from rfl]
      calc (∑ y, if (C_c c).decoder y ≠ m then (dmcExtend n W (c m) y).toReal else 0)
          ≤ ∑ y, (dmcExtend n W (c m) y).toReal * (Aᶜ.indicator oneFn (c m, y) +
              ∑ m' ∈ Finset.univ.erase m, A.indicator oneFn (c m', y)) :=
            Finset.sum_le_sum fun y _ ↦ by
              have hmul := mul_le_mul_of_nonneg_left (hdec_union c m y)
                (ENNReal.toReal_nonneg (a := dmcExtend n W (c m) y))
              split_ifs at hmul ⊢ <;> linarith
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun y _ ↦ by by_cases h : (c m, y) ∈ Aᶜ <;> simp [oneFn, h]
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m' _ ↦
                Finset.sum_congr rfl fun y _ ↦ by by_cases h : (c m', y) ∈ A <;> simp [oneFn, h]
    have hexp_le : (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m) ≤
        (∑ c, (codePMF c).toReal *
          ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m) z.2).toReal) (c m, y)) +
        ∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
          ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m) y).toReal) (c m', y) :=
      (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg).trans_eq
        (by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm])
    have hterm1 : (∑ c, (codePMF c).toReal *
        ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m) z.2).toReal) (c m, y)) = Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl, sum_pi_eval_mul M pₙ
        (fun x ↦ ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W x z.2).toReal) (x, y)) m]
      dsimp [Pmiss]; rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases h : (x, y) ∈ Aᶜ <;> simp [h, channelJointPMF_apply, ENNReal.toReal_mul]
    have hterm2 : ∀ m' ∈ Finset.univ.erase m, (∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m) y).toReal) (c m', y)) ≤ (2 : ℝ) ^ (-τ) :=
      fun m' hm' ↦ by
        rw [show codePMF = PMF.pi (fun _ : Fin M ↦ pₙ) from rfl,
          sum_pi_pair_mul pₙ (Finset.mem_erase.mp hm').1 (fun xm xm' ↦
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y)), Finset.sum_comm]
        have hpair_eq : (∑ xm', ∑ xm, (pₙ xm).toReal * (pₙ xm').toReal *
              ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y)) =
            ∑ z, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun xm' _ ↦ ?_
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hA : (xm', y) ∈ A
          · simp only [hA, Set.indicator_of_mem]
            have hq_y : ∑ xm, (pₙ xm).toReal * (dmcExtend n W xm y).toReal = (qₙ y).toReal := by
              rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
            rw [← hq_y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          · simp [hA]
        rw [hpair_eq]; exact channelThresholdSet_prod_prob_le n p W τ
    have hsum2 : (∑ m' ∈ Finset.univ.erase m, ∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m) y).toReal) (c m', y)) ≤
        (M : ℝ) * (2 : ℝ) ^ (-τ) :=
      (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans <|
        (by simp : _ ≤ ((Finset.univ.erase m).card : ℝ) * (2 : ℝ) ^ (-τ)).trans <|
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast
              (Finset.card_le_univ (Finset.univ.erase m)).trans_eq (Fintype.card_fin M))
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-τ))
    linarith
  have havg_exp : (∑ c, (codePMF c).toReal * avgBlockError W (C_c c)) ≤
      Pmiss + (M : ℝ) * (2 : ℝ) ^ (-τ) := by
    have hc : ∀ c, (codePMF c).toReal * avgBlockError W (C_c c) =
        (∑ m, (codePMF c).toReal * codeWordError W (C_c c) m) / (M : ℝ) := fun c ↦ by
      rw [avgBlockError_def, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]; rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    refine (Finset.sum_le_sum fun m _ ↦ hcode_exp m).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨c₀, hc₀⟩ := exists_le_of_pmf_expectation_le codePMF havg_exp
  exact ⟨C_c c₀, hc₀⟩

/-- Rate-threshold specialization of the Feinstein–Shannon random-coding bound at `τ = n * γ`. -/
theorem exists_blockCode_avgBlockError_le_rate_threshold (n : ℕ) {M : ℕ} (hM : 1 ≤ M) (p : PMF X)
    (W : DiscreteChannel X Y) (γ : ℝ) :
    ∃ C : ChannelBlockCode X Y n M,
      avgBlockError W C ≤
        (∑ z : (Fin n → X) × (Fin n → Y),
          (channelThresholdSet n p W ((n : ℝ) * γ))ᶜ.indicator
            (fun z ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ p) (dmcExtend n W) z).toReal) z) +
          (M : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) := by
  simpa [neg_mul] using exists_blockCode_avgBlockError_le_of_threshold n hM p W ((n : ℝ) * γ)

end RandomCoding

/-! ### Markov half-codebook expurgation -/

section Expurgation

variable {X Y : Type*} [Fintype Y]

/-- **Markov codebook expurgation lemma**: from any `(n, 2 * M)` block code `C` (`1 ≤ M`),
discarding the worst half of messages yields an `(n, M)` block code `C'` satisfying
`maxBlockError W C' ≤ 2 * avgBlockError W C`. -/
theorem exists_expurgated_code_maxBlockError_le (W : DiscreteChannel X Y) (n : ℕ) {M : ℕ}
    (hM : 1 ≤ M) (C : ChannelBlockCode X Y n (2 * M)) :
    ∃ C' : ChannelBlockCode X Y n M, maxBlockError W C' ≤ 2 * avgBlockError W C := by
  classical
  have hM_pos : 0 < M := hM; have h2M_pos : 0 < 2 * M := by omega
  let G : Finset (Fin (2 * M)) :=
    Finset.univ.filter fun m ↦ codeWordError W C m ≤ 2 * avgBlockError W C
  have hG_card : M ≤ G.card := by
    by_contra hlt; push Not at hlt
    let B : Finset (Fin (2 * M)) :=
      Finset.univ.filter fun m ↦ ¬ codeWordError W C m ≤ 2 * avgBlockError W C
    have hpart : G.card + B.card = 2 * M := by
      simpa [G, B, Fintype.card_fin] using Finset.card_filter_add_card_filter_not
        (p := fun m : Fin (2 * M) ↦ codeWordError W C m ≤ 2 * avgBlockError W C) (s := Finset.univ)
    have hB_gt : M < B.card := by omega
    have hsum_gt : (B.card : ℝ) * (2 * avgBlockError W C) < ∑ m ∈ B, codeWordError W C m := by
      rw [show (B.card : ℝ) * (2 * avgBlockError W C) = ∑ _m ∈ B, 2 * avgBlockError W C by simp]
      exact Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) fun m hm ↦
        not_le.mp (Finset.mem_filter.mp hm).2
    have hsum_le : (∑ m ∈ B, codeWordError W C m) ≤ (2 * M : ℝ) * avgBlockError W C :=
      (Finset.sum_le_univ_sum_of_nonneg fun m ↦ codeWordError_nonneg W C m).trans_eq <| by
        rw [avgBlockError_def, Nat.cast_mul, Nat.cast_ofNat,
          mul_div_cancel₀ _ (by positivity : (2 * (M : ℝ)) ≠ 0)]
    nlinarith [avgBlockError_nonneg W C h2M_pos, (show (M : ℝ) ≤ B.card by exact_mod_cast hB_gt.le)]
  obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hG_card
  let e : Fin M ≃ ↥S := (S.equivFinOfCardEq hScard).symm
  let ι : Fin M → Fin (2 * M) := fun k ↦ (e k).val
  have hι_inj : Function.Injective ι := fun k₁ k₂ h ↦ e.injective (Subtype.ext h)
  let C' : ChannelBlockCode X Y n M :=
    { encoder := fun k ↦ C.encoder (ι k)
      decoder := fun y ↦ if h : ∃ k : Fin M, ι k = C.decoder y then h.choose else ⟨0, hM_pos⟩ }
  refine ⟨C', (maxBlockError_le_iff W C' hM_pos).mpr fun k ↦ ?_⟩
  refine (?_ : codeWordError W C' k ≤ codeWordError W C (ι k)).trans
    ((Finset.mem_filter.mp (hSG (e k).property)).2)
  rw [codeWordError_def, codeWordError_def]; refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · rfl
  · exfalso; have hex : ∃ k' : Fin M, ι k' = C.decoder y := ⟨k, (not_not.mp h2).symm⟩
    exact h1 ((dif_pos hex).trans (hι_inj (hex.choose_spec.trans (not_not.mp h2))))
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

end Expurgation

/-! ### Shannon's noisy-channel coding theorem, least upper bounds, and BSC capacity -/

section ShannonCodingTheorem

variable {X Y : Type*}

/-- **Shannon's noisy-channel coding theorem (direct part, maximum error)**: on any discrete
channel `W` with nonempty finite input alphabet `X`, every rate `0 ≤ R < infoCapacity W` is
achievable under maximum block error. -/
theorem isAchievableMaxRate_of_lt_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < infoCapacity W) :
    IsAchievableMaxRate W R := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp_opt⟩ := optimalInputSet_nonempty W
  rw [mem_optimalInputSet_iff] at hp_opt
  have hRp : R < channelMutualInfo p W := hp_opt ▸ hR
  set δ : ℝ := (channelMutualInfo p W - R) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set γ : ℝ := channelMutualInfo p W - δ
  have hγ_eq : γ = R + δ := by dsimp [γ, δ]; ring
  let M : ℕ → ℕ := fun n ↦ max 1 ⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊
  have hM_ge1 : ∀ n, 1 ≤ M n := fun n ↦ le_max_left 1 _
  have hM_rate : ∀ n, 1 ≤ n → R ≤ Real.logb 2 (M n) / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) * R) ≤ (M n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
    have hlogb_le : (n : ℝ) * R ≤ Real.logb 2 (M n) := by
      rw [Real.logb]; exact (le_div_iff₀ hlog2).mpr hlog_le
    exact (le_div_iff₀ hn_pos).mpr (by linarith)
  have hM_upper : ∀ n, (2 * M n : ℝ) ≤ 4 * (2 : ℝ) ^ ((n : ℝ) * R) := fun n ↦ by
    have hpow_ge1 : 1 ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
      Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR0)
    have hceil_lt : (⌈(2 : ℝ) ^ ((n : ℝ) * R)⌉₊ : ℝ) < (2 : ℝ) ^ ((n : ℝ) * R) + 1 :=
      Nat.ceil_lt_add_one (by linarith)
    have hMn_le : (M n : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * R) := by
      dsimp [M]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
    linarith
  have hex_code : ∀ n : ℕ, ∃ C' : ChannelBlockCode X Y n (M n),
      1 ≤ n → maxBlockError W C' ≤
        2 * (channelInfoVariance p W / ((n : ℝ) * δ ^ 2) + 4 * ((2 : ℝ) ^ (-δ)) ^ n) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | _
    · exact ⟨{ encoder := fun _ _ ↦ x₀, decoder := fun _ ↦ ⟨0, hM_ge1 0⟩ }, fun h ↦ by omega⟩
    · obtain ⟨C₀, hC₀⟩ :=
        exists_blockCode_avgBlockError_le_rate_threshold n (by linarith [hM_ge1 n] : 1 ≤ 2 * M n)
          p W γ
      obtain ⟨C', hC'⟩ := exists_expurgated_code_maxBlockError_le W n (hM_ge1 n) C₀
      refine ⟨C', fun hn1 ↦ ?_⟩
      have hcheb := channelThresholdSet_compl_prob_le_chebyshev hn1 p W hδ
      have hexp_term : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤
          4 * ((2 : ℝ) ^ (-δ)) ^ n := by
        have h1 : ((2 * M n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤
            (4 * (2 : ℝ) ^ ((n : ℝ) * R)) * (2 : ℝ) ^ (-(n : ℝ) * γ) := by
          push_cast
          exact mul_le_mul_of_nonneg_right (hM_upper n)
            (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ) * γ))
        refine h1.trans_eq ?_
        rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hγ_eq,
          show (n : ℝ) * R + -(n : ℝ) * (R + δ) = (-δ) * (n : ℝ) by ring,
          Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      dsimp [γ] at hC₀; linarith
  choose C hC using hex_code
  refine ⟨hR0, M, C, fun n hn ↦ ⟨hM_ge1 n, hM_rate n hn⟩, ?_⟩
  have hpow_lt1 : (2 : ℝ) ^ (-δ) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hδ)
  have ht1 : Filter.Tendsto (fun n : ℕ ↦ channelInfoVariance p W / ((n : ℝ) * δ ^ 2))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (channelInfoVariance p W / δ ^ 2) * (1 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := channelInfoVariance p W / δ ^ 2)).mul
        tendsto_one_div_atTop_nhds_zero_nat
    exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
  have ht2 : Filter.Tendsto (fun n : ℕ ↦ 4 * ((2 : ℝ) ^ (-δ)) ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-δ)) hpow_lt1)
  have htend_rhs : Filter.Tendsto
      (fun n : ℕ ↦ 2 * (channelInfoVariance p W / ((n : ℝ) * δ ^ 2) + 4 * ((2 : ℝ) ^ (-δ)) ^ n))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul (ht1.add ht2)
  refine squeeze_zero' ?_ ?_ htend_rhs
  · filter_upwards [eventually_ge_atTop 1] with n _; exact maxBlockError_nonneg W (C n) (hM_ge1 n)
  · filter_upwards [eventually_ge_atTop 1] with n hn; exact hC n hn

/-- **Shannon's noisy-channel coding theorem (direct part, average error)**. -/
theorem isAchievableAvgRate_of_lt_infoCapacity [Fintype X] [Nonempty X] [Fintype Y]
    {W : DiscreteChannel X Y} {R : ℝ} (hR0 : 0 ≤ R) (hR : R < infoCapacity W) :
    IsAchievableAvgRate W R := (isAchievableMaxRate_of_lt_infoCapacity hR0 hR).isAchievableAvgRate

end ShannonCodingTheorem

end InformationTheory

end
