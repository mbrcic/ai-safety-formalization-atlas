/-
Copyright (c) 2026 AI Safety Formalization Atlas contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.GameTheory.BayesianPersuasion

/-!
# Optimal signals and the bi-conjugate: which hypotheses are needed

Written in this repository, beside the vendored `PaperLib.Optimization.GameTheory.BayesianPersuasion`.

Velicheti, Bose and Başar, *Harnessing Information in Incentive Design* (arXiv:2509.02493v1),
Lemma 2, page 9, equates the least expected cost over signals with the bi-conjugate of the cost, and
states no regularity condition there. The vendored theorem `exists_splitting_eq_simplexBiconjugate`
assumes that the cost is lower semicontinuous and bounded above on the simplex.

* `exists_splitting_eq_simplexBiconjugate_of_lowerSemicontinuousOn`: the upper bound is not needed.
* `simplexBiconjugate_add_one_le_expectedPosteriorVal`: some regularity is needed. With two states,
  let the cost be `1` when the belief is certain of state `0`, and `0` otherwise. At the prior that
  is certain of state `0` every signal costs `1`, and the bi-conjugate is at most `0`.

The second result is about costs in general. It does not show that Lemma 2 fails for the equilibrium
costs of that paper's game; whether those are lower semicontinuous is not examined here.

In Kamenica and Gentzkow, *Bayesian Persuasion*, American Economic Review 101 (2011), semicontinuity
holds: ties are broken in Sender's favour (page 2594), which makes the value upper semicontinuous
(page 2596), and a value is the negative of a cost. The prior there is interior (page 2593), and the
prior of the counterexample is not.
-/

public section

open GameTheory

namespace FormalPapers.PersuasionEnvelope

/-! ### The upper bound on the cost is not needed -/

private lemma lowerSemicontinuous_mul {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hg : LowerSemicontinuous g) (hg0 : ∀ x, 0 ≤ g x) :
    LowerSemicontinuous fun x ↦ f x * g x := by
  intro x y hy
  rcases lt_or_ge y 0 with hneg | hy0
  · exact Filter.Eventually.of_forall fun z ↦ hneg.trans_le (mul_nonneg (hf0 z) (hg0 z))
  have hfx : 0 < f x := (hf0 x).lt_of_ne fun h ↦ by
    change y < f x * g x at hy
    rw [← h, zero_mul] at hy
    exact absurd hy (not_lt.2 hy0)
  have ⟨c, hc1, hc2⟩ := exists_between ((div_lt_iff₀' hfx).2 hy)
  have hc0 : 0 < c := (div_nonneg hy0 hfx.le).trans_lt hc1
  have h1 : ∀ᶠ z in nhds x, y < f z * c :=
    ((hf.mul continuous_const).tendsto x).eventually (lt_mem_nhds ((div_lt_iff₀' hfx).1 hc1))
  filter_upwards [h1, hg x c hc2] with z hz1 hz2
  exact hz1.trans_le (mul_le_mul_of_nonneg_left hz2.le (hf0 z))

private lemma simplexBiconjugate_mono {Θ : Type*} [Fintype Θ] {φ ψ : (Θ → ℝ) → ℝ}
    (hφ : BddBelow (φ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (hψ : BddBelow (ψ '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (h : ∀ x, φ x ≤ ψ x) (μ₀ : Convexity.StdSimplex ℝ Θ) :
    simplexBiconjugate φ μ₀.weights ≤ simplexBiconjugate ψ μ₀.weights := by
  rw [← EReal.coe_le_coe_iff, coe_simplexBiconjugate_eq_fenchelBiconjugate hφ,
    coe_simplexBiconjugate_eq_fenchelBiconjugate hψ]
  refine TauCeti.fenchelConjugate_antitone _ (TauCeti.fenchelConjugate_antitone _ fun x ↦ ?_) _
  rw [simplexExtend_def, simplexExtend_def]
  split_ifs
  · exact EReal.coe_le_coe_iff.2 (h x)
  · exact le_rfl

/-- `exists_splitting_eq_simplexBiconjugate` without its boundedness hypothesis: for every lower
semicontinuous cost, some split of the prior into as many posteriors as there are states attains the
bi-conjugate. -/
theorem exists_splitting_eq_simplexBiconjugate_of_lowerSemicontinuousOn {Θ : Type*} [Fintype Θ]
    {φ : (Θ → ℝ) → ℝ}
    (hlsc : LowerSemicontinuousOn φ
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)))
    (μ₀ : Convexity.StdSimplex ℝ Θ) :
    ∃ (α : Convexity.StdSimplex ℝ (Fin (Fintype.card Θ)))
      (ν : Fin (Fintype.card Θ) → Convexity.StdSimplex ℝ Θ),
      IsBayesPlausible μ₀ α ν ∧
      ∑ s, α.weights s * φ (ν s).weights = simplexBiconjugate φ μ₀.weights := by
  let n := Fintype.card Θ
  have hw : Continuous fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ Θ).continuous
  have hwn : Continuous fun μ : Convexity.StdSimplex ℝ (Fin n) ↦ (μ.weights : Fin n → ℝ) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  have hbdd := hlsc.bddBelow_of_isCompact (isCompact_range hw)
  have ⟨m, hm⟩ := hbdd
  have hm' (μ : Convexity.StdSimplex ℝ Θ) : m ≤ φ μ.weights := hm ⟨_, ⟨μ, rfl⟩, rfl⟩
  let b := simplexBiconjugate φ μ₀.weights
  -- the cost capped at `m + k`
  let ψ : ℕ → (Θ → ℝ) → ℝ := fun k x ↦ min (φ x) (m + k)
  have hψlsc (k : ℕ) : LowerSemicontinuousOn (ψ k)
      (Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    hlsc.inf lowerSemicontinuousOn_const
  have hψm (k : ℕ) (μ : Convexity.StdSimplex ℝ Θ) : 0 ≤ ψ k μ.weights - m :=
    sub_nonneg.2 (le_min (hm' μ) (by simp))
  have hψb (k : ℕ) : BddBelow
      (ψ k '' Set.range fun μ : Convexity.StdSimplex ℝ Θ ↦ (μ.weights : Θ → ℝ)) :=
    ⟨m, by rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩; exact sub_nonneg.1 (hψm k μ)⟩
  let F : ℕ → Convexity.StdSimplex ℝ (Fin n) × (Fin n → Convexity.StdSimplex ℝ Θ) → ℝ :=
    fun k p ↦ ∑ s, p.1.weights s * (ψ k (p.2 s).weights - m)
  let C : ℕ → Set (Convexity.StdSimplex ℝ (Fin n) × (Fin n → Convexity.StdSimplex ℝ Θ)) :=
    fun k ↦ {p | IsBayesPlausible μ₀ p.1 p.2} ∩ {p | F k p ≤ b - m}
  have hF (k : ℕ) (p : Convexity.StdSimplex ℝ (Fin n) × (Fin n → Convexity.StdSimplex ℝ Θ)) :
      F k p = ∑ s, p.1.weights s * ψ k (p.2 s).weights - m := by
    simp only [F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, p.1.total_of_fintype, one_mul]
  have hclosed (k : ℕ) : IsClosed (C k) := by
    refine IsClosed.inter ?_ (LowerSemicontinuous.isClosed_preimage ?_ (b - m))
    · have h (s : Fin n) : Continuous fun p : Convexity.StdSimplex ℝ (Fin n) ×
          (Fin n → Convexity.StdSimplex ℝ Θ) ↦
            p.1.weights s • ((p.2 s).weights : Θ → ℝ) :=
        ((continuous_apply s).comp (hwn.comp continuous_fst)).smul
          (hw.comp ((continuous_apply s).comp continuous_snd))
      simp only [isBayesPlausible_def]
      exact isClosed_eq (continuous_finsetSum _ fun s _ ↦ h s) continuous_const
    · refine lowerSemicontinuous_sum fun s _ ↦ lowerSemicontinuous_mul
        ((continuous_apply s).comp (hwn.comp continuous_fst))
        (fun p ↦ p.1.weights_nonneg s) ?_ (fun p ↦ hψm k (p.2 s))
      have h1 : LowerSemicontinuous fun μ : Convexity.StdSimplex ℝ Θ ↦ ψ k μ.weights := by
        rw [← lowerSemicontinuousOn_univ_iff]
        exact (hψlsc k).comp hw.continuousOn fun μ _ ↦ ⟨μ, rfl⟩
      have h2 := h1.comp ((continuous_apply s).comp continuous_snd :
        Continuous fun p : Convexity.StdSimplex ℝ (Fin n) ×
          (Fin n → Convexity.StdSimplex ℝ Θ) ↦ p.2 s)
      have h3 := h2.add (lowerSemicontinuous_const (z := -m))
      simpa only [sub_eq_add_neg, Function.comp_def] using h3
  have hanti (k : ℕ) : C (k + 1) ⊆ C k := fun p hp ↦ ⟨hp.1, le_trans
    (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
      (sub_le_sub_right (min_le_min_left _ (by push_cast; linarith)) m)
      (p.1.weights_nonneg s)) hp.2⟩
  have hne (k : ℕ) : (C k).Nonempty := by
    have ⟨α, ν, hbp, hval⟩ := exists_splitting_eq_simplexBiconjugate (φ := ψ k)
      ⟨m + k, by rintro _ ⟨x, -, rfl⟩; exact min_le_right _ _⟩ (hψlsc k) μ₀
    refine ⟨(α, ν), hbp, ?_⟩
    change F k (α, ν) ≤ b - m
    rw [hF, hval]
    exact sub_le_sub_right
      (simplexBiconjugate_mono (hψb k) hbdd (fun x ↦ min_le_left _ _) μ₀) m
  have ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hanti hne
    (hclosed 0).isCompact hclosed
  rw [Set.mem_iInter] at hp
  have ⟨k, hk⟩ := exists_nat_ge (∑ s, (φ (p.2 s).weights - m))
  have hcap (s : Fin n) : ψ k (p.2 s).weights = φ (p.2 s).weights := by
    refine min_eq_left ?_
    have := Finset.single_le_sum (f := fun s ↦ φ (p.2 s).weights - m)
      (fun t _ ↦ sub_nonneg.2 (hm' (p.2 t))) (Finset.mem_univ s)
    have h' : φ (p.2 s).weights - m ≤ k := this.trans hk
    linarith
  refine ⟨p.1, p.2, (hp 0).1, le_antisymm ?_ ?_⟩
  · have h := (hp k).2
    change F k p ≤ b - m at h
    rw [hF] at h
    simp only [hcap] at h
    linarith
  · have h := simplexBiconjugate_le_expectedPosteriorVal hbdd μ₀
      (splittingKernel μ₀ p.1 p.2 (hp 0).1)
    rwa [expectedPosteriorVal_splittingKernel] at h

/-! ### Lower semicontinuity is needed -/

/-- The cost: `1` at certainty of state `0`, and `0` at every other belief. -/
@[expose] noncomputable def cost (x : Fin 2 → ℝ) : ℝ := by
  classical
  exact if x 0 = 1 then 1 else 0

/-- The prior that is certain of state `0`. -/
@[expose] noncomputable def prior : Convexity.StdSimplex ℝ (Fin 2) :=
  simplexOfWeights ![1, 0] (by intro θ; fin_cases θ <;> simp) (by simp)

theorem prior_zero : prior.weights 0 = 1 := by simp [prior]

theorem prior_one : prior.weights 1 = 0 := by simp [prior]

theorem cost_nonneg (x : Fin 2 → ℝ) : 0 ≤ cost x := by
  unfold cost; split_ifs <;> norm_num

theorem cost_le_one (x : Fin 2 → ℝ) : cost x ≤ 1 := by
  unfold cost; split_ifs <;> norm_num

/-- Every signal costs `1` at the certain prior. -/
theorem expectedPosteriorVal_cost {S : Type*} [Fintype S]
    (π : Fin 2 → Convexity.StdSimplex ℝ S) :
    expectedPosteriorVal prior π cost = 1 := by
  rw [expectedPosteriorVal_def, ← (signalMarginal prior π).total_of_fintype]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : (signalMarginal prior π).weights s = 0
  · simp [h]
  · have h1 : (bayesUpdate prior π s).weights 0 = 1 := by
      have hs : (signalMarginal prior π).weights s = (π 0).weights s := by
        simp [signalMarginal_apply, Fin.sum_univ_two, prior_zero, prior_one]
      rw [bayesUpdate_apply_of_ne_zero _ _ h, prior_zero, one_mul, ← hs, div_self h]
    simp [cost, h1]

/-- The bi-conjugate of the cost is at most `0` at the certain prior. -/
theorem simplexBiconjugate_cost_le : simplexBiconjugate cost prior.weights ≤ 0 := by
  rw [simplexBiconjugate_def]
  refine csSup_le ⟨_, 0, rfl⟩ ?_
  rintro _ ⟨y, rfl⟩
  have hbdd : BddAbove ((fun x : Fin 2 → ℝ ↦ dotPairing (Fin 2) x y - cost x) ''
      Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦ (μ.weights : Fin 2 → ℝ)) := by
    refine ⟨max (y 0) (y 1), ?_⟩
    rintro _ ⟨_, ⟨μ, rfl⟩, rfl⟩
    have h0 := μ.weights_nonneg 0
    have h1 := μ.weights_nonneg 1
    have hs : μ.weights 0 + μ.weights 1 = 1 := by
      rw [← Fin.sum_univ_two]; exact μ.total_of_fintype
    have hc := cost_nonneg μ.weights
    have a0 := mul_le_mul_of_nonneg_left (le_max_left (y 0) (y 1)) h0
    have a1 := mul_le_mul_of_nonneg_left (le_max_right (y 0) (y 1)) h1
    simp only [dotPairing_apply, Fin.sum_univ_two]
    have hm : (μ.weights 0 + μ.weights 1) * max (y 0) (y 1) = max (y 0) (y 1) := by
      rw [hs, one_mul]
    linarith [add_mul (μ.weights 0) (μ.weights 1) (max (y 0) (y 1))]
  have key (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
      (1 - t) * y 0 + t * y 1 ≤ simplexConjugate cost y := by
    let μ : Convexity.StdSimplex ℝ (Fin 2) :=
      simplexOfWeights ![1 - t, t] (by intro θ; fin_cases θ <;> simp <;> linarith) (by simp)
    have h := le_csSup hbdd (Set.mem_image_of_mem _ ⟨μ, rfl⟩)
    have h0 : cost μ.weights = 0 := by
      have : (1 : ℝ) - t ≠ 1 := by linarith
      simp [cost, μ, this]
    have hw : dotPairing (Fin 2) μ.weights y = (1 - t) * y 0 + t * y 1 := by
      simp [μ, dotPairing_apply, Fin.sum_univ_two]
    rw [simplexConjugate_def, ← hw]
    change dotPairing (Fin 2) μ.weights y - cost μ.weights ≤ _ at h
    rwa [h0, sub_zero] at h
  have hlim : y 0 ≤ simplexConjugate cost y := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let d := |y 0 - y 1| + 1
    have hd : 0 < d := by positivity
    have ht : 0 < min 1 (ε / d) := lt_min one_pos (div_pos hε hd)
    have h := key _ ht (min_le_left _ _)
    have h2 : min 1 (ε / d) * (y 0 - y 1) ≤ ε := by
      calc min 1 (ε / d) * (y 0 - y 1) ≤ min 1 (ε / d) * d :=
            mul_le_mul_of_nonneg_left (by linarith [le_abs_self (y 0 - y 1)]) ht.le
        _ ≤ ε / d * d := mul_le_mul_of_nonneg_right (min_le_right _ _) hd.le
        _ = ε := div_mul_cancel₀ _ hd.ne'
    nlinarith
  have hp : dotPairing (Fin 2) prior.weights y = y 0 := by
    simp [dotPairing_apply, Fin.sum_univ_two, prior_zero, prior_one]
  change dotPairing (Fin 2) prior.weights y - simplexConjugate cost y ≤ 0
  rw [hp]; linarith

/-- A bounded cost for which no signal, on any finite set, attains or approaches the bi-conjugate.
Lower semicontinuity cannot be dropped from `exists_splitting_eq_simplexBiconjugate`. -/
theorem simplexBiconjugate_add_one_le_expectedPosteriorVal {S : Type*} [Fintype S]
    (π : Fin 2 → Convexity.StdSimplex ℝ S) :
    simplexBiconjugate cost prior.weights + 1 ≤ expectedPosteriorVal prior π cost := by
  rw [expectedPosteriorVal_cost]; linarith [simplexBiconjugate_cost_le]

/-- The cost of the counterexample is not lower semicontinuous on the simplex. -/
theorem not_lowerSemicontinuousOn_cost :
    ¬ LowerSemicontinuousOn cost (Set.range fun μ : Convexity.StdSimplex ℝ (Fin 2) ↦
      (μ.weights : Fin 2 → ℝ)) := by
  intro h
  have ⟨α, ν, hbp, hν⟩ := exists_splitting_eq_simplexBiconjugate
    (φ := cost) ⟨1, by rintro _ ⟨x, -, rfl⟩; exact cost_le_one x⟩ h prior
  have h2 := simplexBiconjugate_add_one_le_expectedPosteriorVal (splittingKernel prior α ν hbp)
  rw [expectedPosteriorVal_splittingKernel, hν] at h2
  linarith

end FormalPapers.PersuasionEnvelope
