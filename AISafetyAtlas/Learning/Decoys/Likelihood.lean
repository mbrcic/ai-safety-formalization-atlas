module

public import AISafetyAtlas.Learning.Decoys.Greedy
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Greedy with the likelihood: it corrects itself for a bounded price, or may never do so

The learner takes the hypothesis under which the data are most likely, and does what is best under it. This is
GreedyMLE of Slivkins, Xu and Zuo (NeurIPS 2025, section 5), and the theorems are the two halves of their Theorem 3.

| Declaration | In the paper |
|---|---|
| `likelihood` | the algorithm's fit, (5.1) and (5.2); `total_eq_neg_log`, `total_le_total_iff` say that it is |
| `RatioLE` | Assumption 1 |
| `kl`, `GapGE` | the model gap; `kl_eq_klDiv` says that `kl` is the divergence of Mathlib |
| `regret_le_of_selfIdentifiable` | Theorem 3(a), **with a bound that does not grow with time** |
| `stuck_of_decoy` | Theorem 3(b), with the constants |
| `bounded_or_linear` | what the paper says after it: success exactly when there is no decoy |

## Against the paper

* In (a) the paper has `T₀ + (|Π| ln B / Γ) ^ 2 * O(ln (|M| t))`. Here it is `T₀ + |A| * (2 * (ln B / Γ) ^ 2 *
  (ln |H| + 1) + 2)` for all `t`, linear in the number of actions. The first `T₀` steps may depend on what was seen.
* In (b) the gap is that of the decoy, as in the paper's proof (Lemmas 25 and 26). Its statement has the gap of the
  truth; whether it holds with that one is not decided here.
* Ties are allowed. All best actions of the decoy must then look as it says, as in the paper's Definition 8.
* The paper has the reward among what is seen. Here it need not be, and nothing in the proofs changes.
* "In all rounds" is stated for each length of the run, with one lower bound for all of them.

No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.Decoys

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open scoped ENNReal MeasureTheory

universe u v w

variable {H : Type u} {A : Type v} {O : Type w}

/-! ## The likelihood as a loss -/

/-- **Fitting by likelihood**: the loss is minus the logarithm of the probability of what was seen. -/
@[expose] public noncomputable def likelihood (f : H → A → PMF O) (r : H → A → ℝ) : Problem H A O :=
  ⟨f, r, fun a o η => -Real.log (f η a o).toReal⟩

/-- The probability of the replies in a history if `η` is true and the actions are given: (5.2) of the paper. -/
@[expose] public noncomputable def likelihoodOf (f : H → A → PMF O) (η : H) (l : List (A × Option O)) : ℝ≥0∞ :=
  (l.map fun q => q.2.elim 1 (f η q.1)).prod

variable {f : H → A → PMF O} {r : H → A → ℝ}

/-- **The total loss is minus the logarithm of the likelihood**, for a history that is possible. -/
public theorem total_eq_neg_log {η : H} {l : List (A × Option O)} (h : likelihoodOf f η l ≠ 0) :
    (likelihood f r).total η l = -Real.log (likelihoodOf f η l).toReal := by
  induction l with
  | nil => simp [total, likelihoodOf]
  | cons q l ih =>
      simp only [likelihoodOf, List.map_cons, List.prod_cons] at h ih ⊢
      have h1 := (mul_ne_zero_iff.1 h)
      have h2 : (l.map fun q => q.2.elim 1 (f η q.1)).prod ≠ ⊤ := by
        clear ih h h1
        induction l with
        | nil => simp
        | cons q l ih =>
            rw [List.map_cons, List.prod_cons]
            refine ENNReal.mul_ne_top ?_ ih
            rcases q.2 with _ | o
            · simp
            · exact PMF.apply_ne_top _ _
      have h3 := ih h1.2
      simp only [total, List.map_cons, List.sum_cons] at h3 ⊢
      rw [h3]
      rcases hq : q.2 with _ | o
      · simp
      · simp only [hq, Option.elim_some] at h1 ⊢
        rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos h1.1 (PMF.apply_ne_top _ _)).ne'
          (ENNReal.toReal_pos h1.2 h2).ne']
        simp only [likelihood]; ring

private theorem likelihoodOf_ne_top (η : H) (l : List (A × Option O)) : likelihoodOf f η l ≠ ⊤ := by
  induction l with
  | nil => simp [likelihoodOf]
  | cons q l ih =>
      simp only [likelihoodOf, List.map_cons, List.prod_cons] at ih ⊢
      refine ENNReal.mul_ne_top ?_ ih
      rcases q.2 with _ | o
      · simp
      · exact PMF.apply_ne_top _ _

/-- **Least loss is greatest likelihood.** -/
public theorem total_le_total_iff {η η' : H} {l : List (A × Option O)} (h : likelihoodOf f η l ≠ 0)
    (h' : likelihoodOf f η' l ≠ 0) :
    (likelihood f r).total η l ≤ (likelihood f r).total η' l ↔ likelihoodOf f η' l ≤ likelihoodOf f η l := by
  rw [total_eq_neg_log h, total_eq_neg_log h', neg_le_neg_iff, Real.log_le_log_iff
    (ENNReal.toReal_pos h' (likelihoodOf_ne_top _ _)) (ENNReal.toReal_pos h (likelihoodOf_ne_top _ _)),
    ENNReal.toReal_le_toReal (likelihoodOf_ne_top _ _) (likelihoodOf_ne_top _ _)]

/-! ## Ratios and divergences -/

/-- **Assumption 1**: no reply is more than `B` times as likely under one hypothesis as under another. -/
@[expose] public def RatioLE (f : H → A → PMF O) (B : ℝ) : Prop :=
  ∀ η η' a o, f η a o ≤ ENNReal.ofReal B * f η' a o

/-- **The divergence of `q` from `p`**. -/
@[expose] public noncomputable def kl (p q : PMF O) : ℝ :=
  expect p fun o => Real.log ((p o).toReal / (q o).toReal)

/-- **The model gap of `η` is at least `Γ`**: where another hypothesis differs, it differs by a divergence of `Γ`. -/
@[expose] public def GapGE (f : H → A → PMF O) (η : H) (Γ : ℝ) : Prop :=
  ∀ η' a, f η' a ≠ f η a → Γ ≤ kl (f η a) (f η' a)

private theorem abs_log_ratio_le {p q : PMF O} {B : ℝ} (hB : 1 < B) (h : ∀ o, p o ≤ ENNReal.ofReal B * q o)
    (h' : ∀ o, q o ≤ ENNReal.ofReal B * p o) (o : O) : |Real.log ((p o).toReal / (q o).toReal)| ≤ Real.log B := by
  have hB0 : 0 < B := one_pos.trans hB
  have key : ∀ {p q : PMF O}, (∀ o, p o ≤ ENNReal.ofReal B * q o) → (p o).toReal ≤ B * (q o).toReal := fun {p q} h => by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top q o)) (h o)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0.le] at this
  have h1 := key h
  have h2 := key h'
  rcases (ENNReal.toReal_nonneg (a := p o)).eq_or_lt with hp | hp
  · rw [← hp]; simp [Real.log_nonneg hB.le]
  have hq : 0 < (q o).toReal := by
    by_contra hc
    have := le_antisymm (not_lt.1 hc) ENNReal.toReal_nonneg
    rw [this] at h1; linarith
  rw [abs_le]
  constructor
  · rw [← Real.log_inv]
    refine Real.log_le_log (inv_pos.2 hB0) ?_
    rw [le_div_iff₀ hq, inv_mul_le_iff₀ hB0]; exact h2
  · exact Real.log_le_log (div_pos hp hq) ((div_le_iff₀ hq).2 h1)

private theorem loss_diff_eq {η η' : H} {a : A} {o : O} (h : f η a o = 0 ↔ f η' a o = 0) :
    (likelihood f r).loss a o η - (likelihood f r).loss a o η' = -Real.log ((f η a o).toReal / (f η' a o).toReal) := by
  simp only [likelihood]
  by_cases h0 : f η a o = 0
  · simp [h0, h.1 h0]
  · rw [Real.log_div (ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)).ne'
      (ENNReal.toReal_pos (fun h1 => h0 (h.2 h1)) (PMF.apply_ne_top _ _)).ne']
    ring

private theorem RatioLE.zero_iff {B : ℝ} (h : RatioLE f B) (η η' : H) (a : A) (o : O) :
    f η a o = 0 ↔ f η' a o = 0 :=
  ⟨fun h0 => by have := h η' η a o; rwa [h0, mul_zero, nonpos_iff_eq_zero] at this,
    fun h0 => by have := h η η' a o; rwa [h0, mul_zero, nonpos_iff_eq_zero] at this⟩

/-- Where two hypotheses agree the edge does not change. -/
private theorem blur_of_eq {x : ℝ} {η η' : H} {a : A} (h : f η' a = f η a) (p : PMF O) :
    (likelihood f r).blur x p a η η' = 1 := by
  simp [blur, likelihood, h, lexp_const]

/-- **Where they differ it shrinks**, by a factor that the gap and the ratio give. -/
private theorem blur_le {B Γ : ℝ} (hB : 1 < B) (hr : RatioLE f B) {η η' : H} {a : A}
    (hg : Γ ≤ kl (f η a) (f η' a)) {x : ℝ} (hx : 0 ≤ x) :
    (likelihood f r).blur x (f η a) a η η' ≤ ENNReal.ofReal (Real.exp (-(x * Γ) + (x * Real.log B) ^ 2 / 2)) := by
  have hs : 0 < Real.log B := Real.log_pos hB
  set Y : O → ℝ := fun o => Real.log ((f η a o).toReal / (f η' a o).toReal) with hY
  have hYb : ∀ o, |Y o| ≤ Real.log B := abs_log_ratio_le hB (hr η η' a) (hr η' η a)
  have h1 := lexp_exp_le (f η a) (f := fun o => Y o / Real.log B) (fun o => by
    have := abs_le.1 (hYb o)
    exact ⟨by rw [le_div_iff₀ hs]; linarith [this.1], by rw [div_le_iff₀ hs]; linarith [this.2]⟩) (x * Real.log B)
  have h2 : expect (f η a) (fun o => Y o / Real.log B) = kl (f η a) (f η' a) / Real.log B := by
    simp only [expect, kl, div_eq_mul_inv, ← tsum_mul_right, hY, mul_assoc]
  calc _ = lexp (f η a) fun o => ENNReal.ofReal (Real.exp (-(x * kl (f η a) (f η' a)))) * ENNReal.ofReal
        (Real.exp (x * Real.log B * (expect (f η a) (fun o => Y o / Real.log B) - Y o / Real.log B))) := by
        refine congrArg _ (funext fun o => ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, loss_diff_eq (hr.zero_iff η η' a o), h2]
        congr 2
        field_simp
        ring
    _ ≤ ENNReal.ofReal (Real.exp (-(x * kl (f η a) (f η' a)))) *
        ENNReal.ofReal (Real.exp ((x * Real.log B) ^ 2 / 2)) := by rw [lexp_const_mul]; gcongr
    _ = ENNReal.ofReal (Real.exp (-(x * kl (f η a) (f η' a)) + (x * Real.log B) ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    _ ≤ _ := by gcongr

/-- The best choice of `x`. -/
private theorem blur_le_best {B Γ : ℝ} (hB : 1 < B) (hΓ : 0 < Γ) (hr : RatioLE f B) {η : H} (hg : GapGE f η Γ)
    {η' : H} {a : A} (h : f η' a ≠ f η a) :
    (likelihood f r).blur (Γ / Real.log B ^ 2) (f η a) a η η'
      ≤ ENNReal.ofReal (Real.exp (-(Γ ^ 2 / (2 * Real.log B ^ 2)))) := by
  have hs : 0 < Real.log B := Real.log_pos hB
  refine (blur_le hB hr (hg η' a h) (by positivity)).trans (le_of_eq ?_)
  congr 2
  field_simp
  ring

private theorem blur_le_one {B Γ : ℝ} (hB : 1 < B) (hΓ : 0 < Γ) (hr : RatioLE f B) {η : H} (hg : GapGE f η Γ)
    (η' : H) (a : A) : (likelihood f r).blur (Γ / Real.log B ^ 2) (f η a) a η η' ≤ 1 := by
  by_cases h : f η' a = f η a
  · exact (blur_of_eq h _).le
  · refine (blur_le_best hB hΓ hr hg h).trans (ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_))
    have hs : 0 < Real.log B := Real.log_pos hB
    exact neg_nonpos.2 (by positivity)

/-! ## Without a decoy -/

/-- **Theorem 3(a), for ever**: if there is no decoy, the regret of the greedy learner is at most the number of its
free first steps and a constant. The constant depends on the gap, the ratio, the number of actions and the logarithm of
the number of hypotheses, and not on how long the learner goes on. -/
public theorem regret_le_of_selfIdentifiable [Fintype H] [Fintype A] {B Γ : ℝ} (hB : 1 < B) (hΓ : 0 < Γ)
    (hr : RatioLE f B) {η : H} (hg : GapGE f η Γ) (hb : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1)
    (hη : (likelihood f r).SelfIdentifiable η) {T₀ : ℕ} {σ : Policy (Option O) A}
    (hσ : (likelihood f r).IsGreedy T₀ σ) (T : ℕ) :
    (likelihood f r).regret η σ T
      ≤ T₀ + Fintype.card A * (2 * (Real.log B / Γ) ^ 2 * (Real.log (Fintype.card H) + 1) + 2) := by
  have hs : 0 < Real.log B := Real.log_pos hB
  refine (regret_le_log (P := likelihood f r) (η := η) hb (x := Γ / Real.log B ^ 2)
    (y := Γ ^ 2 / (2 * Real.log B ^ 2)) (by positivity) (by positivity) (blur_le_one hB hΓ hr hg)
    (fun a ha η' h' => blur_le_best hB hΓ hr hg fun h => hη a ha η' h h') hσ T).trans (le_of_eq ?_)
  field_simp

/-! ## With a decoy -/

/-- The first `T₀` actions are fixed in advance. -/
@[expose] public def Scheduled (w : ℕ → A) (T₀ : ℕ) (σ : Policy (Option O) A) : Prop :=
  ∀ l : List (A × Option O), l.length < T₀ → σ (none, l) = PMF.pure (w l.length)

/-- **Another truth changes the chances by at most `B` for each step.** -/
public theorem lexp_run_le {P : Problem H A O} {B : ℝ≥0∞} {η η' : H}
    (h : ∀ a o, P.feedback η' a o ≤ B * P.feedback η a o) (σ : Policy (Option O) A) (n : ℕ)
    (g : Option O × History (Option O) A → ℝ≥0∞) :
    lexp (P.world.run η' σ n) g ≤ B ^ n * lexp (P.world.run η σ n) g := by
  induction n generalizing g with
  | zero => simp only [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
      rw [lexp_run_succ, lexp_run_succ]
      refine (ih _).trans ?_
      rw [pow_succ, mul_assoc]
      gcongr
      rw [← lexp_const_mul]
      refine lexp_mono _ fun p _ => ?_
      rw [← lexp_const_mul]
      refine lexp_mono _ fun a _ => ?_
      rw [lexp, lexp, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun o => ?_
      rw [← mul_assoc]
      gcongr
      exact h a o

private theorem map_fst_of_scheduled {P : Problem H A O} {w : ℕ → A} {T₀ : ℕ} {σ : Policy (Option O) A}
    (hw : Scheduled w T₀ σ) {η : H} {n : ℕ} (hn : n ≤ T₀) {p : Option O × History (Option O) A}
    (hp : p ∈ (P.world.run η σ n).support) : p.2.1 = none ∧ p.2.2.map Prod.fst = (List.range n).map w := by
  induction n generalizing p with
  | zero => obtain rfl := (P.world.mem_support_run_zero η σ p).1 hp; exact ⟨rfl, rfl⟩
  | succ n ih =>
      obtain ⟨p₀, h0, a, ha, s, -, rfl⟩ := (P.world.mem_support_run_succ η σ n p).1 hp
      obtain ⟨h1, h2⟩ := ih (by omega) h0
      have hlen := P.world.length_of_mem_support_run h0
      rw [show p₀.2 = (none, p₀.2.2) from Prod.ext h1 rfl, hw _ (by omega), hlen] at ha
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
      exact ⟨h1, by simp [h2, List.range_succ]⟩

open Classical in
/-- **Theorem 3(b)**: a decoy can hold the greedy learner for ever. Let `η'` be a hypothesis whose best actions give
just the feedback that it predicts, and let each action be tried `N` times first, with
`2 * (ln B / Γ) ^ 2 * ln (2 * |H|) ≤ N` for the gap `Γ` of `η'`. Then with probability at least `1 / 2 * B ^ (-T₀)` the
learner takes only best actions of `η'` after that. -/
public theorem stuck_of_decoy [Fintype H] [DecidableEq A] {B Γ : ℝ} (hB : 1 < B) (hΓ : 0 < Γ) (hr : RatioLE f B) {η η' : H}
    (hg : GapGE f η' Γ) (hne : ∀ θ, θ ≠ η' → ∃ a, f θ a ≠ f η' a)
    (hdec : ∀ a, (likelihood f r).Best η' a → f η' a = f η a) {T₀ N : ℕ}
    (hN : 2 * (Real.log B / Γ) ^ 2 * Real.log (2 * Fintype.card H) ≤ N) {w : ℕ → A}
    (hw : ∀ a, N ≤ (List.range T₀).countP fun t => w t = a) {σ : Policy (Option O) A} (hs : Scheduled w T₀ σ)
    (hσ : (likelihood f r).IsGreedy T₀ σ) {n : ℕ} (hn : T₀ ≤ n) :
    ENNReal.ofReal (1 / 2 * (B ^ T₀)⁻¹) ≤ lexp ((likelihood f r).world.run η σ n) fun p =>
      if (likelihood f r).Stuck η' T₀ p.2.2 then 1 else 0 := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  have hB0 : 0 < B := one_pos.trans hB
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨η⟩
  set P := likelihood f r with hP
  set x := Γ / Real.log B ^ 2
  have hx : 0 < x := by positivity
  set y := Γ ^ 2 / (2 * Real.log B ^ 2) with hy
  have hy0 : 0 < y := by positivity
  set ρ := ENNReal.ofReal (Real.exp (-y)) with hρ
  have hρ1 : ρ ≤ 1 := ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith))
  refine le_trans ?_ (lead_le_stuck (P := P) hx (η := η) (η' := η') (fun a ha θ => ?_) hσ hn)
  swap
  · rw [show P.feedback η a = f η' a from (hdec a ha).symm]
    exact blur_le_one hB hΓ hr hg θ a
  -- the same if the decoy were true
  have h1 := lexp_run_le (P := P) (B := ENNReal.ofReal B) (η := η) (η' := η') (hr η' η) σ T₀
    fun p => 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2
  have h2 : ∀ θ ∈ Finset.univ.erase η', lexp (P.world.run η' σ T₀) (fun p => P.edge x η' θ p.2.2) ≤ ρ ^ N :=
    fun θ hθ => by
      obtain ⟨a, ha⟩ := hne θ (Finset.ne_of_mem_erase hθ)
      have h3 := le_self_add.trans (edge_budget (P := P) (x := x) (η := η') (η' := θ) (D := (· = a)) hρ1
        (blur_le_one hB hΓ hr hg θ) (fun b hb => by subst hb; exact blur_le_best hB hΓ hr hg ha) σ N T₀)
      refine le_trans (lexp_mono _ fun p hp => ?_) h3
      have h4 : N ≤ hits (· = a) p.2.2 := by
        have h5 := (map_fst_of_scheduled hs le_rfl hp).2
        refine (hw a).trans (le_of_eq ?_)
        have h6 := congrArg (List.countP fun b => decide (b = a)) h5
        rw [List.countP_map, List.countP_map] at h6
        exact h6.symm
      rw [Nat.sub_eq_zero_of_le h4, pow_zero, mul_one]
  have h3 : (Fintype.card H : ℝ≥0∞) * ρ ^ N ≤ ENNReal.ofReal (1 / 2) := by
    rw [hρ, ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : Real.log (2 * Fintype.card H) ≤ N * y := by
      have h5 : 2 * (Real.log B / Γ) ^ 2 * y = 1 := by rw [hy]; field_simp
      calc _ = 2 * (Real.log B / Γ) ^ 2 * Real.log (2 * Fintype.card H) * y := by rw [mul_right_comm, h5, one_mul]
        _ ≤ _ := by gcongr
    calc _ ≤ (Fintype.card H : ℝ) * Real.exp (-Real.log (2 * Fintype.card H)) := by gcongr; linarith
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have h4 : ENNReal.ofReal (1 / 2) ≤ lexp (P.world.run η' σ T₀) fun p =>
      1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2 := by
    have h5 : lexp (P.world.run η' σ T₀) (fun p => ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2)
        ≤ ENNReal.ofReal (1 / 2) := by
      rw [lexp_sum]
      refine (Finset.sum_le_card_nsmul _ _ _ h2).trans (le_trans ?_ h3)
      rw [nsmul_eq_mul]
      gcongr
      exact Finset.card_le_univ _
    have h6 : 1 ≤ lexp (P.world.run η' σ T₀) (fun p => 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2)
        + ENNReal.ofReal (1 / 2) := by
      refine le_trans ?_ (add_le_add le_rfl h5)
      rw [← lexp_add]
      exact (lexp_const (P.world.run η' σ T₀) 1).symm.le.trans (lexp_mono _ fun o _ => le_tsub_add)
    have h7 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (h7.symm.le.trans h6)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos (by positivity), ← div_eq_mul_inv]
  refine ENNReal.div_le_of_le_mul' ?_
  rw [ENNReal.ofReal_pow hB0.le]
  exact h4.trans h1

/-! ## Nothing in between -/

open Classical in
private theorem exists_schedule [Fintype A] [Nonempty A] (N : ℕ) :
    ∃ w : ℕ → A, ∃ T₀, ∀ a, N ≤ (List.range T₀).countP fun t => w t = a := by
  induction N with
  | zero => exact ⟨fun _ => Classical.arbitrary A, 0, fun a => Nat.zero_le _⟩
  | succ N ih =>
      obtain ⟨w, T, h⟩ := ih
      let e := Fintype.equivFin A
      refine ⟨fun t => if h : t - T < Fintype.card A ∧ T ≤ t then e.symm ⟨t - T, h.1⟩ else w t, T + Fintype.card A,
        fun a => ?_⟩
      rw [List.range_add, List.countP_append]
      refine add_le_add ?_ ?_
      · refine (h a).trans (le_of_eq (List.countP_congr fun t ht => ?_))
        have h1 : ¬ (t - T < Fintype.card A ∧ T ≤ t) := by have := List.mem_range.1 ht; omega
        simp only [h1, dite_false]
      · rw [Nat.succ_le_iff, List.countP_pos_iff]
        refine ⟨T + e a, List.mem_map.2 ⟨e a, List.mem_range.2 (e a).2, rfl⟩, ?_⟩
        simp

/-- **The divergence is that of Mathlib.** -/
public theorem kl_eq_klDiv [Countable O] [MeasurableSpace O] [MeasurableSingletonClass O] {p q : PMF O} {B : ℝ}
    (hB : 1 < B) (h : ∀ o, p o ≤ ENNReal.ofReal B * q o) (h' : ∀ o, q o ≤ ENNReal.ofReal B * p o) :
    (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal = kl p q := by
  have hz : ∀ o, q o = 0 → p o = 0 := fun o h0 => by
    have := h o; rwa [h0, mul_zero, nonpos_iff_eq_zero] at this
  have hd : p.toMeasure = q.toMeasure.withDensity fun o => p o / q o := by
    refine MeasureTheory.Measure.ext_of_singleton fun o => ?_
    rw [MeasureTheory.withDensity_apply _ (measurableSet_singleton o), MeasureTheory.lintegral_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton o)]
    by_cases h0 : q o = 0
    · rw [h0, mul_zero, hz o h0]
    · rw [ENNReal.div_mul_cancel h0 (PMF.apply_ne_top _ _)]
  have hac : p.toMeasure ≪ q.toMeasure := by
    rw [hd]; exact MeasureTheory.withDensity_absolutelyContinuous _ _
  have hae : ∀ᵐ o ∂p.toMeasure, MeasureTheory.llr p.toMeasure q.toMeasure o
      = Real.log ((p o).toReal / (q o).toReal) := by
    refine hac.ae_le ?_
    have h1 := MeasureTheory.Measure.rnDeriv_withDensity q.toMeasure
      (f := fun o => p o / q o) (measurable_of_countable _)
    rw [← hd] at h1
    filter_upwards [h1] with o ho
    rw [MeasureTheory.llr, ho, ENNReal.toReal_div]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp), MeasureTheory.integral_congr_ae hae, kl]
  refine (expect_eq_integral p _ ?_).symm
  exact MeasureTheory.Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.log B)
    (Filter.Eventually.of_forall fun o => abs_log_ratio_le hB h h' o)

/-- **The divergence of different distributions is positive.** -/
public theorem kl_pos {p q : PMF O} {B : ℝ} (hB : 1 < B) (h : ∀ o, p o ≤ ENNReal.ofReal B * q o)
    (h' : ∀ o, q o ≤ ENNReal.ofReal B * p o) (hne : p ≠ q) : 0 < kl p q := by
  have hz : ∀ o, p o = 0 ↔ q o = 0 := fun o =>
    ⟨fun h0 => by have := h' o; rwa [h0, mul_zero, nonpos_iff_eq_zero] at this,
      fun h0 => by have := h o; rwa [h0, mul_zero, nonpos_iff_eq_zero] at this⟩
  have hs : ∑' o, ((p o).toReal - (q o).toReal) = 0 := by
    rw [(summable_prob p).tsum_sub (summable_prob q), tsum_prob, tsum_prob, sub_self]
  have hlt : ∀ o, p o ≠ q o → (p o).toReal - (q o).toReal < (p o).toReal * Real.log ((p o).toReal / (q o).toReal) :=
    fun o ho => by
      have h0 : p o ≠ 0 := fun h0 => ho (h0.trans ((hz o).1 h0).symm)
      have hp := ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)
      have hq := ENNReal.toReal_pos (fun h1 => h0 ((hz o).2 h1)) (PMF.apply_ne_top q o)
      have h1 : (q o).toReal / (p o).toReal ≠ 1 := fun h1 => ho ((ENNReal.toReal_eq_toReal_iff'
        (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).1 ((div_eq_one_iff_eq hp.ne').1 h1).symm)
      have h2 := Real.log_lt_sub_one_of_pos (div_pos hq hp) h1
      rw [← inv_div, Real.log_inv]
      have h3 := mul_lt_mul_of_pos_left h2 hp
      have h4 : (p o).toReal * ((q o).toReal / (p o).toReal - 1) = (q o).toReal - (p o).toReal := by field_simp
      linarith
  obtain ⟨o₀, ho⟩ : ∃ o, p o ≠ q o := by
    by_contra hc; push Not at hc; exact hne (PMF.ext hc)
  rw [← hs, kl, expect]
  refine Summable.tsum_lt_tsum (i := o₀) (fun o => ?_) (hlt o₀ ho) ((summable_prob p).sub (summable_prob q))
    (summable_of_abs_le p (abs_log_ratio_le hB h h'))
  by_cases h1 : p o = q o
  · by_cases h0 : q o = 0
    · simp [h1, h0]
    · rw [h1, div_self (ENNReal.toReal_pos h0 (PMF.apply_ne_top _ _)).ne']; simp
  · exact (hlt o h1).le

/-- Some gap there is. -/
public theorem exists_gapGE [Finite H] [Finite A] {B : ℝ} (hB : 1 < B) (hr : RatioLE f B) (η : H) :
    ∃ Γ, 0 < Γ ∧ GapGE f η Γ := by
  classical
  let S := {q : H × A // f q.1 q.2 ≠ f η q.2}
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨1, one_pos, fun η' a h => (hS.false ⟨(η', a), h⟩).elim⟩
  · obtain ⟨⟨q, hq⟩, hmin⟩ := Finite.exists_min fun q : S => kl (f η q.1.2) (f q.1.1 q.1.2)
    exact ⟨_, kl_pos hB (hr η q.1 q.2) (hr q.1 η q.2) hq.symm, fun η' a h => hmin ⟨(η', a), h⟩⟩

/-- **Bounded for ever, or linear.** Let there be finitely many hypotheses and actions, with different predictions and
one best action each. Without a decoy the regret of the greedy learner has a bound for all times, whatever its first
steps were. With a decoy there are first steps after which it grows in proportion to time. Nothing lies in between. -/
public theorem bounded_or_linear [Finite H] [Finite A] {B : ℝ} (hB : 1 < B) (hr : RatioLE f B)
    (hf : Function.Injective f) (hb : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1)
    (hu : ∀ η a b, (likelihood f r).Best η a → (likelihood f r).Best η b → a = b) (η : H) :
    ((likelihood f r).SelfIdentifiable η ∧ ∃ C : ℝ, ∀ T₀ σ, (likelihood f r).IsGreedy T₀ σ →
        ∀ T, (likelihood f r).regret η σ T ≤ T₀ + C) ∨
      (¬ (likelihood f r).SelfIdentifiable η ∧ ∃ (w : ℕ → A) (T₀ : ℕ) (c : ℝ), 0 < c ∧ ∀ σ,
        Scheduled w T₀ σ → (likelihood f r).IsGreedy T₀ σ →
          ∀ T, T₀ ≤ T → c * (T - T₀) ≤ (likelihood f r).regret η σ T) := by
  classical
  have := Fintype.ofFinite H
  have := Fintype.ofFinite A
  by_cases hη : (likelihood f r).SelfIdentifiable η
  · obtain ⟨Γ, hΓ, hg⟩ := exists_gapGE hB hr η
    exact Or.inl ⟨hη, _, fun T₀ σ hσ T => regret_le_of_selfIdentifiable hB hΓ hr hg hb hη hσ T⟩
  · refine Or.inr ⟨hη, ?_⟩
    rw [selfIdentifiable_iff, not_not] at hη
    obtain ⟨η', a, h1, h2, h3⟩ := hη
    have : Nonempty A := ⟨a⟩
    obtain ⟨Γ, hΓ, hg⟩ := exists_gapGE hB hr η'
    obtain ⟨w, T₀, hw⟩ := exists_schedule (A := A) ⌈2 * (Real.log B / Γ) ^ 2 * Real.log (2 * Fintype.card H)⌉₊
    have hB0 : 0 < B := one_pos.trans hB
    have hΔ : 0 < (⨆ b, (likelihood f r).reward η b) - (likelihood f r).reward η a := by
      simp only [Problem.Best, not_forall, not_le] at h3
      obtain ⟨b, hb'⟩ := h3
      exact sub_pos.2 (hb'.trans_le (le_ciSup (Set.finite_range _).bddAbove b))
    refine ⟨w, T₀, 1 / 2 * (B ^ T₀)⁻¹ * ((⨆ b, (likelihood f r).reward η b) - (likelihood f r).reward η a),
      by positivity, fun σ hs hσ T hT => ?_⟩
    refine stuck_regret_ge hb (η' := η') hΔ.le (fun b hb' => by rw [hu η' b a hb' h1])
      (fun n hn => stuck_of_decoy hB hΓ hr hg (fun θ hθ => ?_) (fun b hb' => by rw [hu η' b a hb' h1]; exact h2)
        (Nat.le_ceil _) hw hs hσ hn) hT
    by_contra hc
    push Not at hc
    exact hθ (hf (funext hc))

end AISafetyAtlas.Learning.Decoys
