module

public import AISafetyAtlas.Learning.Decoys.Audits

/-!
# Audits that never err

`regret_audited_le` leaves out audits that never err, as it asks that nothing possible under one hypothesis is impossible under
another. There is a reason. The learner of `Learning.Decoys.Likelihood` adds up losses `-log`, and in Lean `log 0 = 0`: a reply that a
hypothesis rules out costs it nothing. Such a learner can stay wrong for ever, though each step is audited and no audit errs
(`Examples.Learning.PerfectAudits`).

Here the learner compares the likelihoods themselves, so a hypothesis that was refuted is given up.

* `IsMostLikely`, `exists_isMostLikely` -- this learner, and that it can be run.
* `mistakes_le_of_mostLikely` -- it makes at most `|H| / (1 - ρ)` mistakes on average.
* `regret_audited_le_of_mostLikely` -- **random audits remove all decoys**, with the bound of `regret_audited_le` and without its
  two conditions on what is possible.

## Scope

The truth is one of finitely many hypotheses, and the audit works at the wrong actions too. The number of hypotheses enters the
bound in full. If each audit refutes many of them at once, this is far from the truth.

## Provenance

The setting is that of A. Slivkins, Y. Xu and S. Zuo (2025), as in `Learning.Decoys.Greedy`. The proof follows the root of the
likelihood ratio, a textbook method. No novelty is claimed.
-/

namespace AISafetyAtlas.Learning.Decoys

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open scoped ENNReal

universe u v w z

variable {H : Type u} {A : Type v} {O : Type w} {X : Type z} {f : H → A → PMF O} {r : H → A → ℝ}

/-- **A learner that gives up what was refuted.** After the first `T₀` steps it takes a hypothesis under which the replies were most
likely, and an action that is best under it. A hypothesis under which some reply was impossible has the likelihood `0`. -/
@[expose] public def IsMostLikely (f : H → A → PMF O) (r : H → A → ℝ) (T₀ : ℕ) (σ : Policy (Option O) A) : Prop :=
  ∀ l : List (A × Option O), T₀ ≤ l.length → ∀ a ∈ (σ (none, l)).support,
    ∃ η, (∀ η', likelihoodOf f η' l ≤ likelihoodOf f η l) ∧ (likelihood f r).Best η a

/-- **It can be run**, after any first steps. -/
public theorem exists_isMostLikely [Finite H] [Nonempty H] [Finite A] [Nonempty A] (f : H → A → PMF O) (r : H → A → ℝ) (T₀ : ℕ)
    (first : Policy (Option O) A) :
    ∃ σ : Policy (Option O) A, IsMostLikely f r T₀ σ ∧ ∀ l, l.length < T₀ → σ (none, l) = first (none, l) := by
  classical
  have h : ∀ l : List (A × Option O), ∃ a η, (∀ η', likelihoodOf f η' l ≤ likelihoodOf f η l) ∧ (likelihood f r).Best η a :=
    fun l => by
      obtain ⟨η, hη⟩ := Finite.exists_max fun η => likelihoodOf f η l
      obtain ⟨a, ha⟩ := Finite.exists_max (r η)
      exact ⟨a, η, hη, ha⟩
  choose act hact using h
  refine ⟨fun h => if h.2.length < T₀ then first h else PMF.pure (act h.2), fun l hl a ha => ?_, fun l hl => if_pos hl⟩
  simp only [if_neg (not_lt.2 hl)] at ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  exact hact l

/-- Root of the likelihood ratio, step by step. -/
private noncomputable def rat (f : H → A → PMF O) (η η' : H) (l : List (A × Option O)) : ℝ≥0∞ :=
  (l.map fun q => q.2.elim 1 fun o => (f η' q.1 o / f η q.1 o) ^ (1 / 2 : ℝ)).prod

private theorem rat_append (η η' : H) (l : List (A × Option O)) (a : A) (o : O) :
    rat f η η' (l ++ [(a, some o)]) = rat f η η' l * (f η' a o / f η a o) ^ (1 / 2 : ℝ) := by
  simp [rat]

private theorem lik_append (η : H) (l : List (A × Option O)) (a : A) (o : O) :
    likelihoodOf f η (l ++ [(a, some o)]) = likelihoodOf f η l * f η a o := by
  simp [likelihoodOf]

private theorem lik_ne_top (η : H) (l : List (A × Option O)) : likelihoodOf f η l ≠ ⊤ := by
  induction l with
  | nil => simp [likelihoodOf]
  | cons q l ih =>
      simp only [likelihoodOf, List.map_cons, List.prod_cons] at ih ⊢
      refine ENNReal.mul_ne_top ?_ ih
      rcases q.2 with _ | o
      · simp
      · exact PMF.apply_ne_top _ _

private theorem rat_mul {η η' : H} {l : List (A × Option O)} (h : likelihoodOf f η l ≠ 0) :
    rat f η η' l * likelihoodOf f η l ^ (1 / 2 : ℝ) = likelihoodOf f η' l ^ (1 / 2 : ℝ) := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  induction l with
  | nil => simp [rat, likelihoodOf]
  | cons q l ih =>
      have e (θ : H) : likelihoodOf f θ (q :: l) = q.2.elim 1 (f θ q.1) * likelihoodOf f θ l := by simp [likelihoodOf]
      have e' : rat f η η' (q :: l) =
          q.2.elim 1 (fun o => (f η' q.1 o / f η q.1 o) ^ (1 / 2 : ℝ)) * rat f η η' l := by simp [rat]
      rw [e] at h
      have h1 := mul_ne_zero_iff.1 h
      rw [e, e, e', ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.mul_rpow_of_nonneg _ _ h2, ← ih h1.2, mul_mul_mul_comm]
      congr 1
      rcases hq : q.2 with _ | o
      · simp
      · simp only [Option.elim_some]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.div_mul_cancel (by simpa [hq] using h1.1) (PMF.apply_ne_top _ _)]

private theorem one_le_rat {η η' : H} {l : List (A × Option O)} (h : likelihoodOf f η l ≠ 0)
    (hl : likelihoodOf f η l ≤ likelihoodOf f η' l) : 1 ≤ rat f η η' l := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : likelihoodOf f η l ^ (1 / 2 : ℝ) ≠ 0 := by simp [ENNReal.rpow_eq_zero_iff, h]
  have h3 : likelihoodOf f η l ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg h2.le (lik_ne_top _ _)
  refine (ENNReal.mul_le_mul_iff_left h1 h3).1 ?_
  rw [one_mul, rat_mul h]
  gcongr

private theorem lexp_rat_le (p q : PMF O) : lexp p (fun o => (q o / p o) ^ (1 / 2 : ℝ)) ≤ overlap p q := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  refine ENNReal.tsum_le_tsum fun o => ?_
  by_cases h0 : p o = 0
  · simp [h0]
  have ht := PMF.apply_ne_top p o
  have e : p o = p o ^ (1 / 2 : ℝ) * p o ^ (1 / 2 : ℝ) := by
    rw [← ENNReal.rpow_add _ _ h0 ht]; norm_num
  conv_lhs => rw [e]
  rw [mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ h2, ENNReal.mul_div_cancel h0 ht, ← ENNReal.mul_rpow_of_nonneg _ _ h2]

private theorem run_facts {η : H} {σ : Policy (Option O) A} {t : ℕ} {p : Option O × History (Option O) A}
    (hp : p ∈ ((likelihood f r).world.run η σ t).support) : p.2.1 = none ∧ likelihoodOf f η p.2.2 ≠ 0 := by
  induction t generalizing p with
  | zero =>
      obtain rfl := ((likelihood f r).world.mem_support_run_zero η σ p).1 hp
      exact ⟨rfl, by simp [likelihoodOf]⟩
  | succ n ih =>
      obtain ⟨p₀, h0, a, -, s, hs, rfl⟩ := ((likelihood f r).world.mem_support_run_succ η σ n p).1 hp
      obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hs
      refine ⟨(ih h0).1, ?_⟩
      change likelihoodOf f η (p₀.2.2 ++ [(a, some o)]) ≠ 0
      rw [lik_append]
      exact mul_ne_zero (ih h0).2 ((PMF.mem_support_iff _ _).1 ho)

private theorem rat_budget {ρ : ℝ≥0∞} (hρ : ρ ≤ 1) (D : A → Prop) [DecidablePred D] {η η' : H}
    (h : ∀ a, D a → overlap (f η a) (f η' a) ≤ ρ) (σ : Policy (Option O) A) (n : ℕ) :
    lexp ((likelihood f r).world.run η σ n) (fun p => rat f η η' p.2.2)
      + (1 - ρ) * ∑ t ∈ Finset.range n, lexp ((likelihood f r).world.run η σ t) (fun p => lexp (σ p.2) fun a =>
          if D a then rat f η η' p.2.2 else 0) ≤ 1 := by
  induction n with
  | zero =>
      change lexp (PMF.pure _) _ + _ ≤ _
      rw [lexp_pure]; simp [rat]
  | succ n ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, add_right_comm]
      refine add_le_add ?_ le_rfl
      rw [lexp_run_succ, ← lexp_const_mul, ← lexp_add]
      refine lexp_mono _ fun p _ => ?_
      rw [← lexp_const_mul, ← lexp_add]
      refine (lexp_mono _ (g := fun _ => rat f η η' p.2.2) fun a _ => ?_).trans (lexp_const _ _).le
      simp only [rat_append, lexp_const_mul]
      have h1 : lexp ((likelihood f r).feedback η a) (fun o => (f η' a o / f η a o) ^ (1 / 2 : ℝ)) ≤
          overlap (f η a) (f η' a) := lexp_rat_le _ _
      by_cases ha : D a
      · rw [if_pos ha]
        calc _ ≤ rat f η η' p.2.2 * ρ + (1 - ρ) * rat f η η' p.2.2 := by gcongr; exact h1.trans (h a ha)
          _ = rat f η η' p.2.2 * (ρ + (1 - ρ)) := by ring
          _ = _ := by rw [add_tsub_cancel_of_le hρ, mul_one]
      · rw [if_neg ha, mul_zero, add_zero]
        exact mul_le_of_le_one_right zero_le (h1.trans (overlap_le_one _ _))

/-- **Few mistakes**: if the feedback of each wrong action tells the truth, with an overlap of at most `ρ`, from each hypothesis that
recommends it, the learner makes at most `|H| / (1 - ρ)` mistakes on average, in all time. -/
public theorem mistakes_le_of_mostLikely [Fintype H] {ρ : ℝ≥0∞} (hρ : ρ < 1) {η : H}
    (h : ∀ a, ¬ (likelihood f r).Best η a → ∀ η', (likelihood f r).Best η' a → overlap (f η a) (f η' a) ≤ ρ)
    {T₀ : ℕ} {σ : Policy (Option O) A} (hσ : IsMostLikely f r T₀ σ) (T : ℕ) :
    (likelihood f r).mistakes η σ T₀ T ≤ Fintype.card H * (1 - ρ)⁻¹ := by
  classical
  let D : H → A → Prop := fun η' a => ¬ (likelihood f r).Best η a ∧ (likelihood f r).Best η' a
  have h3 : ∀ η', ∑ t ∈ Finset.range T, lexp ((likelihood f r).world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      if D η' a then rat f η η' p.2.2 else 0) ≤ (1 - ρ)⁻¹ := fun η' => by
    have h := le_add_self.trans (rat_budget (r := r) hρ.le (D η') (fun a ha => h a ha.1 η' ha.2) σ T)
    rw [← one_div]
    refine (ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hρ).ne') (Or.inl (by simp))).2 ?_
    rw [mul_comm]; exact h
  calc _ ≤ ∑ t ∈ Finset.Ico T₀ T, ∑ η', lexp ((likelihood f r).world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        if D η' a then rat f η η' p.2.2 else 0) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun p hp => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun a ha => ?_
        split_ifs with hb
        · exact zero_le
        · obtain ⟨h0, hne⟩ := run_facts hp
          have hlen := (likelihood f r).world.length_of_mem_support_run hp
          obtain ⟨η', h4, h5⟩ := hσ p.2.2 (by have := (Finset.mem_Ico.1 ht).1; omega) a
            (by rwa [show ((none : Option O), p.2.2) = p.2 from Prod.ext h0.symm rfl])
          refine (one_le_rat hne (h4 η)).trans (le_trans (le_of_eq ?_)
            (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ η')))
          rw [if_pos ⟨hb, h5⟩]
    _ ≤ ∑ η', ∑ t ∈ Finset.range T, lexp ((likelihood f r).world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        if D η' a then rat f η η' p.2.2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun η' _ => Finset.sum_le_sum_of_subset fun t ht =>
          Finset.mem_range.2 (Finset.mem_Ico.1 ht).2
    _ ≤ ∑ _η' : H, (1 - ρ)⁻¹ := Finset.sum_le_sum fun η' _ => h3 η'
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Random audits remove all decoys, also if they never err.** The bound is that of `regret_audited_le`. What is possible under one
hypothesis may be impossible under another. -/
public theorem regret_audited_le_of_mostLikely [Fintype H] {q : PMF Bool} {g : H → A → PMF X} (hr : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1)
    {η : H} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hq : q true ≠ 0)
    (h : ∀ a, ¬ (likelihood f r).Best η a → ∀ η', (likelihood f r).Best η' a →
      overlap (g η a) (g η' a) ≤ ENNReal.ofReal ρ)
    {T₀ : ℕ} {σ : Policy (Option (O × Option X)) A} (hσ : IsMostLikely (audited q f g) r T₀ σ) (T : ℕ) :
    (likelihood (audited q f g) r).regret η σ T ≤ T₀ + Fintype.card H / ((q true).toReal * (1 - ρ)) := by
  have hq1 : q false + q true = 1 := by
    have := q.tsum_coe; rwa [tsum_bool] at this
  have hqt : q true ≠ ⊤ := PMF.apply_ne_top _ _
  have hqf : q false ≠ ⊤ := PMF.apply_ne_top _ _
  have hq0 : 0 < (q true).toReal := ENNReal.toReal_pos hq hqt
  set c := (q true).toReal * (1 - ρ) with hc
  have hc0 : 0 < c := mul_pos hq0 (sub_pos.2 hρ)
  have hrate : q false + q true * ENNReal.ofReal ρ = ENNReal.ofReal (1 - c) := by
    have h1 : (q false).toReal = 1 - (q true).toReal := by
      rw [← ENNReal.toReal_one, ← hq1, ENNReal.toReal_add hqf hqt]; ring
    rw [← ENNReal.ofReal_toReal hqf, ← ENNReal.ofReal_toReal hqt, h1, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (by rw [← h1]; exact ENNReal.toReal_nonneg) (by positivity)]
    congr 1
    rw [hc]; ring
  have h3 := mistakes_le_of_mostLikely (f := audited q f g) (r := r) (η := η) (ρ := ENNReal.ofReal (1 - c))
    (by rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]; linarith)
    (fun a ha η' h' => by
      rw [overlap_audited, ← hrate]
      calc _ ≤ 1 * (q false + q true * ENNReal.ofReal ρ) := by
            gcongr
            · exact overlap_le_one _ _
            · exact h a ha η' h'
        _ = _ := one_mul _) hσ T
  have h4 : (1 - ENNReal.ofReal (1 - c))⁻¹ = ENNReal.ofReal (1 / c) := by
    have hc1 : 0 ≤ 1 - c := by
      have : (q true).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
        rw [ENNReal.ofReal_one]; exact PMF.coe_le_one q true)
      nlinarith
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hc1, ← ENNReal.ofReal_inv_of_pos (by linarith)]
    congr 1; rw [one_div]; congr 1; ring
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1
    ((regret_le_mistakes (P := likelihood (audited q f g) r) hr η σ T₀ T).trans ((add_le_add le_rfl h3).trans_eq ?_))
  rw [h4, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), mul_one_div]

end AISafetyAtlas.Learning.Decoys
