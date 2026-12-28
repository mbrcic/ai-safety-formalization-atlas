module

public import AISafetyAtlas.Learning.Decoys.Audits
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# What learning from random audits must cost

`regret_audited_le` bounds the regret of a greedy learner by `T₀ + |H| / (q * (1 - ρ))`, where `q` is the chance of an audit
and `ρ` says how alike two audits look. These are bounds from below, for any learner.

* `regret_add_ge_of_shared`, `regret_add_ge_of_overlap` -- what any learner pays while two hypotheses look alike.
* `regret_audited_ge` -- with random audits, any learner pays about `Δ / (4 * (q * (1 - ρ)))` in two worlds together. This
  has the same `q * (1 - ρ)` as the upper bound.
* `regret_audited_ge_of_shared` -- about `Δ / (q * (1 - c))`, if two audits share the mass `c`. At `c = 0` this holds for all
  audits, however exact: no learner pays less than about `Δ / q` in the two worlds together.

## Scope

* The two bounds meet in `q * (1 - ρ)` only. For the worse of the two worlds the factor between them is
  `8 * |H| / Δ`, and `T₀` is extra, so nothing here says
  that the growth with `|H|` is needed.
* The lower bounds ask that audits look alike by at least `ρ` at EVERY action. If one action has better audits than the
  others, a learner that tries it first can do much better than a greedy one.
* The two hypotheses have the same usual feedback, and the audits come at random, whatever is done.

The method is textbook statistics. See `AISafetyAtlas.Decision.RunOverlap`.
-/

namespace AISafetyAtlas.Learning.Decoys

open AISafetyAtlas.Decision AISafetyAtlas.Learning.LanguageFeedback
open AISafetyAtlas.Learning.LanguageFeedback.Problem
open scoped ENNReal

universe u v w z

variable {H : Type u} {A : Type v} {O : Type w} {Z : Type z}

/-- From a price at each step to a price in regret. -/
private theorem regret_add_ge {P : Problem H A O} (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H} {Δ : ℝ}
    (hΔ : ∀ a, Δ ≤ ((⨆ b, P.reward η b) - P.reward η a) + ((⨆ b, P.reward η' b) - P.reward η' a))
    (σ : Policy (Option O) A) {w : ℕ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (h : ∀ t, ∀ f g : Option O × History (Option O) A → ℝ≥0∞, (∀ p, ENNReal.ofReal Δ ≤ f p + g p) →
      ENNReal.ofReal (w t) ≤ lexp (P.world.run η σ t) f + lexp (P.world.run η' σ t) g) (T : ℕ) :
    ∑ t ∈ Finset.range T, w t ≤ P.regret η σ T + P.regret η' σ T := by
  have hr : ∀ η, 0 ≤ P.regret η σ T := fun η => Finset.sum_nonneg fun t _ => expect_nonneg _ fun p =>
    expect_nonneg _ fun a => (gap_mem hb η a).1
  have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) => h t
    (fun p => lexp (σ p.2) fun a => ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a))
    (fun p => lexp (σ p.2) fun a => ENNReal.ofReal ((⨆ b, P.reward η' b) - P.reward η' a)) fun p => by
      rw [← lexp_add]
      refine (lexp_const (σ p.2) (ENNReal.ofReal Δ)).symm.le.trans (lexp_mono _ fun a _ => ?_)
      rw [← ENNReal.ofReal_add (gap_mem hb η a).1 (gap_mem hb η' a).1]
      exact ENNReal.ofReal_le_ofReal (hΔ a)
  rw [Finset.sum_add_distrib, ← ofReal_regret_eq hb, ← ofReal_regret_eq hb, ← ENNReal.ofReal_add (hr η) (hr η'),
    ← ENNReal.ofReal_sum_of_nonneg fun t _ => hw t] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (hr η) (hr η'))).1 h2

/-- **What any learner pays while two hypotheses look alike.** If the feedback to every action shares the mass `κ`, and
each action loses at least `Δ` under the two together, then the two regrets add up to at least `Δ * ∑ t < T, κ ^ t`.
At `κ = 1` this is the bound of `regret_add_ge_of_alike`. -/
public theorem regret_add_ge_of_shared {P : Problem H A O} (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H}
    {κ Δ : ℝ} (hκ : 0 ≤ κ) (hκ' : ∀ a, ENNReal.ofReal κ ≤ shared (P.feedback η a) (P.feedback η' a)) (hD : 0 ≤ Δ)
    (hΔ : ∀ a, Δ ≤ ((⨆ b, P.reward η b) - P.reward η a) + ((⨆ b, P.reward η' b) - P.reward η' a))
    (σ : Policy (Option O) A) (T : ℕ) :
    Δ * ∑ t ∈ Finset.range T, κ ^ t ≤ P.regret η σ T + P.regret η' σ T := by
  rw [Finset.mul_sum]
  refine regret_add_ge hb hΔ σ (fun t => by positivity) (fun t f g h => ?_) T
  refine le_trans ?_ (shared_mul_le_lexp_add _ _ h)
  rw [ENNReal.ofReal_mul hD, ENNReal.ofReal_pow hκ]
  have := MDP.shared_run_ge (P.world.mdp η) (P.world.mdp η') id σ σ none (κ := 1) (l := ENNReal.ofReal κ)
    (fun k => (shared_self _).ge) (fun _ a => (hκ' a).trans (shared_map_ge _ _ _)) t
  rw [one_mul] at this
  gcongr; exact this

/-- The same with the overlap: at least `Δ / 2 * ∑ t < T, κ ^ (2 * t)`. It is the better one if the feedback differs
slightly at every step. -/
public theorem regret_add_ge_of_overlap {P : Problem H A O} (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H}
    {κ Δ : ℝ} (hκ : 0 ≤ κ) (hκ' : ∀ a, ENNReal.ofReal κ ≤ overlap (P.feedback η a) (P.feedback η' a)) (hD : 0 ≤ Δ)
    (hΔ : ∀ a, Δ ≤ ((⨆ b, P.reward η b) - P.reward η a) + ((⨆ b, P.reward η' b) - P.reward η' a))
    (σ : Policy (Option O) A) (T : ℕ) :
    Δ / 2 * ∑ t ∈ Finset.range T, (κ ^ 2) ^ t ≤ P.regret η σ T + P.regret η' σ T := by
  rw [Finset.mul_sum]
  refine regret_add_ge hb hΔ σ (fun t => by positivity) (fun t f g h => ?_) T
  have h1 := overlap_sq_mul_le_lexp_add (P.world.run η σ t) (P.world.run η' σ t) h
  have := MDP.overlap_run_ge (P.world.mdp η) (P.world.mdp η') id σ σ none (κ := 1) (l := ENNReal.ofReal κ)
    (fun k => (overlap_self _).ge) (fun _ a => (hκ' a).trans (overlap_map_ge _ _ _)) t
  rw [one_mul] at this
  have h2 : ENNReal.ofReal 2 * ENNReal.ofReal (Δ / 2 * (κ ^ 2) ^ t) ≤ 2 * (lexp (P.world.run η σ t) f
      + lexp (P.world.run η' σ t) g) := by
    rw [← ENNReal.ofReal_mul two_pos.le, show 2 * (Δ / 2 * (κ ^ 2) ^ t) = Δ * (κ ^ t) ^ 2 by ring, ENNReal.ofReal_mul hD,
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hκ]
    refine le_trans ?_ h1
    gcongr; exact this
  rw [ENNReal.ofReal_ofNat] at h2
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 h2

variable {q : PMF Bool} {f : H → A → PMF O} {g : H → A → PMF Z} {r : H → A → ℝ}

/-- What a step with a chance of an audit leaves alike. -/
private theorem rate {ρ : ℝ} (hq : q true ≠ 0) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    0 < (q true).toReal * (1 - ρ) ∧ (q true).toReal * (1 - ρ) ≤ 1 ∧
      q false + q true * ENNReal.ofReal ρ = ENNReal.ofReal (1 - (q true).toReal * (1 - ρ)) := by
  have hq1 : q false + q true = 1 := by have := q.tsum_coe; rwa [tsum_bool] at this
  have hqt : q true ≠ ⊤ := PMF.apply_ne_top _ _
  have hqf : q false ≠ ⊤ := PMF.apply_ne_top _ _
  have hq0 : 0 < (q true).toReal := ENNReal.toReal_pos hq hqt
  have hqs : (q false).toReal = 1 - (q true).toReal := by
    rw [← ENNReal.toReal_one, ← hq1, ENNReal.toReal_add hqf hqt]; ring
  have hqle : (q true).toReal ≤ 1 := by have : 0 ≤ (q false).toReal := ENNReal.toReal_nonneg; linarith
  refine ⟨mul_pos hq0 (by linarith), by nlinarith, ?_⟩
  rw [show 1 - (q true).toReal * (1 - ρ) = (q false).toReal + (q true).toReal * ρ by rw [hqs]; ring,
    ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hqf, ENNReal.ofReal_toReal hqt]

/-- **How much two worlds share at a step with a chance of an audit.** -/
public theorem shared_audited_ge {η η' : H} {a : A} (hf : f η a = f η' a) {c : ℝ≥0∞} (h : c ≤ shared (g η a) (g η' a)) :
    q false + q true * c ≤ shared (audited q f g η a) (audited q f g η' a) := by
  rw [audited, audited, hf]
  refine le_trans ?_ (shared_bind_ge (f η' a) (f η' a) _ _ (κ := q false + q true * c) fun o => ?_)
  · rw [shared_self, one_mul]
  · have h1 : ∀ b : Bool, (if b then c else 1) ≤ shared
        (if b then (g η a).map fun x => (o, some x) else PMF.pure (o, none))
        (if b then (g η' a).map fun x => (o, some x) else PMF.pure (o, none)) := fun b => by
      cases b
      · simp
      · simpa using h.trans (shared_map_ge _ _ _)
    calc q false + q true * c = ∑' b, q b * (if b then c else 1) := by rw [tsum_bool]; simp
      _ ≤ ∑' b, q b * shared (if b then (g η a).map fun x => (o, some x) else PMF.pure (o, none))
          (if b then (g η' a).map fun x => (o, some x) else PMF.pure (o, none)) := by gcongr with b; exact h1 b
      _ ≤ _ := by
          simp only [shared]
          simp_rw [← ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_comm]
          refine ENNReal.tsum_le_tsum fun y => ?_
          rw [PMF.bind_apply, PMF.bind_apply]
          exact le_min (ENNReal.tsum_le_tsum fun b => by gcongr; exact min_le_left _ _)
            (ENNReal.tsum_le_tsum fun b => by gcongr; exact min_le_right _ _)

/-- **What random audits leave to pay, at least.** Two hypotheses give the same usual feedback, and an audit, which
comes with the chance `q`, overlaps by at least `ρ` under them. Then for every learner the two regrets add up to at least
`Δ / (4 * (q * (1 - ρ)))`, up to a term that vanishes with time. -/
public theorem regret_audited_ge (hr : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H} (hf : f η = f η') {ρ Δ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hq : q true ≠ 0) (hD : 0 ≤ Δ)
    (h : ∀ a, ENNReal.ofReal ρ ≤ overlap (g η a) (g η' a))
    (hΔ : ∀ a, Δ ≤ ((⨆ b, r η b) - r η a) + ((⨆ b, r η' b) - r η' a))
    (σ : Policy (Option (O × Option Z)) A) (T : ℕ) :
    Δ / (4 * ((q true).toReal * (1 - ρ))) * (1 - (1 - (q true).toReal * (1 - ρ)) ^ (2 * T))
      ≤ (likelihood (audited q f g) r).regret η σ T + (likelihood (audited q f g) r).regret η' σ T := by
  obtain ⟨hc0, hc1, hrate⟩ := rate hq hρ0 hρ
  set c := (q true).toReal * (1 - ρ) with hc
  refine le_trans ?_ (regret_add_ge_of_overlap (P := likelihood (audited q f g) r) hr (κ := 1 - c) (by linarith)
    (fun a => ?_) hD hΔ σ T)
  · have hne : (1 - c) ^ 2 ≠ 1 := by nlinarith
    have hgeom : ∑ t ∈ Finset.range T, ((1 - c) ^ 2) ^ t = (1 - ((1 - c) ^ 2) ^ T) / (1 - (1 - c) ^ 2) := by
      rw [geom_sum_eq hne, ← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hgeom, pow_mul]
    have hx : 0 ≤ 1 - ((1 - c) ^ 2) ^ T := sub_nonneg.2 (pow_le_one₀ (by positivity) (by nlinarith))
    have hd : 0 < 1 - (1 - c) ^ 2 := by nlinarith
    calc _ = Δ / 2 * ((1 - ((1 - c) ^ 2) ^ T) / (2 * c)) := by field_simp; ring
      _ ≤ _ := by gcongr; nlinarith
  · change _ ≤ overlap (audited q f g η a) (audited q f g η' a)
    rw [overlap_audited, congrFun hf a, overlap_self, one_mul, ← hrate]
    gcongr; exact h a

/-- **The same for audits that share the mass `c`**: at least `Δ / (q * (1 - c))`, up to a term that vanishes with time.
With `c = 0` it holds for all audits, however exact. -/
public theorem regret_audited_ge_of_shared (hr : ∀ η a, r η a ∈ Set.Icc (0 : ℝ) 1) {η η' : H} (hf : f η = f η') {c Δ : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 1) (hq : q true ≠ 0) (hD : 0 ≤ Δ)
    (h : ∀ a, ENNReal.ofReal c ≤ shared (g η a) (g η' a))
    (hΔ : ∀ a, Δ ≤ ((⨆ b, r η b) - r η a) + ((⨆ b, r η' b) - r η' a))
    (σ : Policy (Option (O × Option Z)) A) (T : ℕ) :
    Δ / ((q true).toReal * (1 - c)) * (1 - (1 - (q true).toReal * (1 - c)) ^ T)
      ≤ (likelihood (audited q f g) r).regret η σ T + (likelihood (audited q f g) r).regret η' σ T := by
  obtain ⟨h0, h1, hrate⟩ := rate hq hc0 hc
  refine le_trans (le_of_eq ?_) (regret_add_ge_of_shared (P := likelihood (audited q f g) r) hr
    (κ := 1 - (q true).toReal * (1 - c)) (by linarith) (fun a => ?_) hD hΔ σ T)
  · rw [geom_sum_eq (by linarith)]
    generalize (q true).toReal * (1 - c) = d at h0
    have : (1 - d - 1) ≠ 0 := by linarith
    field_simp; ring
  · rw [← hrate]; exact shared_audited_ge (congrFun hf a) (h a)

end AISafetyAtlas.Learning.Decoys
