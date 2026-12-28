module

public import AISafetyAtlas.Learning.LanguageFeedback.Problem

/-!
# When a learner that never explores corrects itself

A greedy learner takes the hypothesis that fits best so far and does what is best under it. It may be stuck on a wrong
one for ever: what it does then gives no evidence against it. The question of when this happens was answered by
Slivkins, Xu and Zuo, *Greedy Algorithm for Structured Bandits: A Sharp Characterization of Asymptotic Success /
Failure* (NeurIPS 2025).

| Declaration | In the paper |
|---|---|
| `Problem.SelfIdentifiable`, `Problem.IsDecoy` | Definitions 5 and 6 |
| `Problem.selfIdentifiable_iff` | Claim 2 |
| `Problem.IsGreedy` | the algorithm, for any loss; the paper's has the likelihood |
| `Problem.sum_mistakes_le`, `Problem.sum_mistakes_le_card` | **stronger than the paper**: the number of mistakes is bounded for ever |
| `Problem.lead_le_stuck` | **not in the paper**: the chance of being stuck for ever, read off the data so far |

`AISafetyAtlas.Learning.Decoys.Likelihood` has the paper's Theorem 3.

## One argument for both halves

`edge x η η' l` compares how two hypotheses fit the history `l`. It is above `1` when `η'` fits better, and what it is
multiplied by at each step has mean `blur`. Without a decoy, each mistake is an action that tells the truth from the
hypothesis which recommended it, and there the mean is below `1`. So the edge of a wrong hypothesis is used up, and the
number of mistakes has a bound without the time in it. With a decoy, the edge of all others over it does not grow while
its own best action is taken, and so a learner that has started to trust it may do so for ever.

The reward need not be among what the agent sees. The paper has it seen (its footnote 7 leaves the other case out).
No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback.Problem

open AISafetyAtlas.Decision
open scoped ENNReal

universe u v w

variable {H : Type u} {A : Type v} {O : Type w} (P : Problem H A O)

/-! ## Decoys -/

/-- The action is best if `η` is true. -/
@[expose] public def Best (η : H) (a : A) : Prop := ∀ b, P.reward η b ≤ P.reward η a

/-- **Self-identifiability** (Definition 5): whoever knows what the feedback to a wrong action is like knows that the
action is wrong. -/
@[expose] public def SelfIdentifiable (η : H) : Prop :=
  ∀ a, ¬ P.Best η a → ∀ η', P.feedback η' a = P.feedback η a → ¬ P.Best η' a

/-- **A decoy** (Definition 6): a hypothesis whose best action `a` is wrong, and gives just the feedback that the
hypothesis predicts. -/
@[expose] public def IsDecoy (η η' : H) (a : A) : Prop :=
  P.Best η' a ∧ P.feedback η' a = P.feedback η a ∧ ¬ P.Best η a

/-- **Claim 2**: self-identifiable means without decoys. -/
public theorem selfIdentifiable_iff (η : H) : P.SelfIdentifiable η ↔ ¬ ∃ η' a, P.IsDecoy η η' a :=
  ⟨fun h ⟨η', a, h1, h2, h3⟩ => h a h3 η' h2 h1, fun h a h3 η' h2 h1 => h ⟨η', a, h1, h2, h3⟩⟩

/-! ## The learner -/

/-- **The greedy learner**, after `T₀` steps that may be anything: it does what is best under a hypothesis with the
least total loss. -/
@[expose] public def IsGreedy (T₀ : ℕ) (σ : Policy (Option O) A) : Prop :=
  ∀ l : List (A × Option O), T₀ ≤ l.length → ∀ a ∈ (σ (none, l)).support,
    ∃ η, (∀ η', P.total η l ≤ P.total η' l) ∧ P.Best η a

/-- **It can be run**, after any first steps. -/
public theorem exists_isGreedy [Finite H] [Nonempty H] [Finite A] [Nonempty A] (T₀ : ℕ)
    (first : Policy (Option O) A) :
    ∃ σ : Policy (Option O) A, P.IsGreedy T₀ σ ∧ ∀ l, l.length < T₀ → σ (none, l) = first (none, l) := by
  classical
  have h : ∀ l : List (A × Option O), ∃ a η, (∀ η', P.total η l ≤ P.total η' l) ∧ P.Best η a := fun l => by
    obtain ⟨η, hη⟩ := Finite.exists_min fun η => P.total η l
    obtain ⟨a, ha⟩ := Finite.exists_max (P.reward η)
    exact ⟨a, η, hη, ha⟩
  choose act hact using h
  refine ⟨fun h => if h.2.length < T₀ then first h else PMF.pure (act h.2), fun l hl a ha => ?_,
    fun l hl => if_pos hl⟩
  simp only [if_neg (not_lt.2 hl)] at ha
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ha
  exact hact l

/-! ## The edge of one hypothesis over another -/

/-- **How much better `η'` fits than `η`**, as a weight. With the likelihood for loss and `x = 1` it is the ratio of
the likelihoods. -/
@[expose] public noncomputable def edge (x : ℝ) (η η' : H) (l : List (A × Option O)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (x * (P.total η l - P.total η' l)))

/-- **What one step multiplies the edge by**, on average, if the feedback has the distribution `p`. -/
@[expose] public noncomputable def blur (x : ℝ) (p : PMF O) (a : A) (η η' : H) : ℝ≥0∞ :=
  lexp p fun o => ENNReal.ofReal (Real.exp (x * (P.loss a o η - P.loss a o η')))

variable {P} {x : ℝ} {η η' : H} {σ : Policy (Option O) A}

/-- No history, no edge. -/
public theorem edge_nil : P.edge x η η' [] = 1 := by simp [edge, total]

/-- The edge after one more step. -/
public theorem edge_append (l : List (A × Option O)) (a : A) (o : O) :
    P.edge x η η' (l ++ [(a, some o)])
      = P.edge x η η' l * ENNReal.ofReal (Real.exp (x * (P.loss a o η - P.loss a o η'))) := by
  rw [edge, edge, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Option.elim_some]
  ring

/-- A hypothesis that fits at least as well has an edge of at least `1`. -/
public theorem one_le_edge (hx : 0 ≤ x) {l : List (A × Option O)} (h : P.total η' l ≤ P.total η l) :
    1 ≤ P.edge x η η' l := by
  rw [edge, ENNReal.one_le_ofReal, Real.one_le_exp_iff]
  exact mul_nonneg hx (sub_nonneg.2 h)

/-- The edge after one more step, on average. -/
public theorem lexp_edge_append (p : PMF O) (l : List (A × Option O)) (a : A) :
    lexp p (fun o => P.edge x η η' (l ++ [(a, some o)])) = P.edge x η η' l * P.blur x p a η η' := by
  simp only [edge_append, lexp_const_mul]; rfl

section Count

variable (D : A → Prop) [DecidablePred D]

/-- How many actions of a history are in `D`. -/
@[expose] public def hits (l : List (A × Option O)) : ℕ := l.countP fun p => D p.1

/-- Hits after one more step. -/
public theorem hits_append (l : List (A × Option O)) (a : A) (o : Option O) :
    hits D (l ++ [(a, o)]) = hits D l + if D a then 1 else 0 := by
  simp [hits, List.countP_append, List.countP_singleton]

variable {D} {ρ : ℝ≥0∞}

/-- **The budget of a wrong hypothesis.** The actions in `D` tell it apart: there its edge shrinks by `ρ`. Counting
only what comes after `m` of them, its edge at the times when such an action is taken sums to at most
`ρ ^ m / (1 - ρ)`, and that is a bound for all times together. -/
public theorem edge_budget (hρ : ρ ≤ 1) (h1 : ∀ a, P.blur x (P.feedback η a) a η η' ≤ 1)
    (h2 : ∀ a, D a → P.blur x (P.feedback η a) a η η' ≤ ρ) (σ : Policy (Option O) A) (m n : ℕ) :
    lexp (P.world.run η σ n) (fun p => P.edge x η η' p.2.2 * ρ ^ (m - hits D p.2.2))
      + (1 - ρ) * ∑ t ∈ Finset.range n, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
          if D a ∧ m ≤ hits D p.2.2 then P.edge x η η' p.2.2 else 0) ≤ ρ ^ m := by
  induction n with
  | zero =>
      change lexp (PMF.pure _) _ + _ ≤ _
      rw [lexp_pure]; simp [edge_nil, hits]
  | succ n ih =>
      refine le_trans ?_ ih
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, add_right_comm]
      refine add_le_add ?_ le_rfl
      rw [lexp_run_succ, ← lexp_const_mul, ← lexp_add]
      refine lexp_mono _ fun p _ => ?_
      rw [← lexp_const_mul, ← lexp_add]
      refine (lexp_mono _ (g := fun _ => P.edge x η η' p.2.2 * ρ ^ (m - hits D p.2.2)) fun a _ => ?_).trans
        (lexp_const _ _).le
      simp only [hits_append, mul_comm _ (ρ ^ _), lexp_const_mul, lexp_edge_append]
      by_cases ha : D a
      · rcases lt_or_ge (hits D p.2.2) m with hm | hm
        · rw [if_pos ha, if_neg fun h => absurd h.2 (not_le.2 hm), mul_zero, add_zero]
          calc _ ≤ ρ ^ (m - (hits D p.2.2 + 1)) * (P.edge x η η' p.2.2 * ρ) := by gcongr; exact h2 a ha
            _ = ρ ^ (m - (hits D p.2.2 + 1) + 1) * P.edge x η η' p.2.2 := by rw [pow_succ]; ring
            _ = _ := by congr 2; omega
        · rw [if_pos ha, if_pos ⟨ha, hm⟩, Nat.sub_eq_zero_of_le hm, Nat.sub_eq_zero_of_le (by omega), pow_zero,
            one_mul, one_mul]
          calc _ ≤ P.edge x η η' p.2.2 * ρ + (1 - ρ) * P.edge x η η' p.2.2 := by gcongr; exact h2 a ha
            _ = P.edge x η η' p.2.2 * (ρ + (1 - ρ)) := by ring
            _ = _ := by rw [add_tsub_cancel_of_le hρ, mul_one]
      · rw [if_neg ha, if_neg fun h => ha h.1, mul_zero, add_zero, add_zero]
        gcongr
        exact mul_le_of_le_one_right zero_le (h1 a)

/-- No more than `m` of the hits come before the `m`-th. -/
public theorem sum_early_hits_le (η : H) (σ : Policy (Option O) A) (m n : ℕ) :
    ∑ t ∈ Finset.range n, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      if D a ∧ hits D p.2.2 < m then 1 else 0) ≤ m := by
  suffices h : ∑ t ∈ Finset.range n, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      if D a ∧ hits D p.2.2 < m then 1 else 0)
        = lexp (P.world.run η σ n) fun p => ((min (hits D p.2.2) m : ℕ) : ℝ≥0∞) by
    rw [h]
    exact (lexp_mono _ fun p _ => Nat.cast_le.2 (min_le_right _ m)).trans (lexp_const _ _).le
  induction n with
  | zero =>
      change _ = lexp (PMF.pure _) _
      rw [lexp_pure]; simp [hits]
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, lexp_run_succ, ← lexp_add]
      refine congrArg _ (funext fun p => ?_)
      rw [← lexp_const (σ p.2) ((min (hits D p.2.2) m : ℕ) : ℝ≥0∞), ← lexp_add]
      refine congrArg _ (funext fun a => ?_)
      simp only [hits_append, lexp_const]
      by_cases ha : D a <;> by_cases hm : hits D p.2.2 < m
      · rw [if_pos ⟨ha, hm⟩, if_pos ha, min_eq_left hm.le, min_eq_left hm]; push_cast; rfl
      · rw [if_neg fun h => hm h.2, if_pos ha, min_eq_right (not_lt.1 hm), min_eq_right (by omega), add_zero]
      · rw [if_neg fun h => ha h.1, if_neg ha, add_zero, add_zero]
      · rw [if_neg fun h => ha h.1, if_neg ha, add_zero, add_zero]

end Count

/-! ## Without a decoy -/

open Classical in
/-- **How often the agent is wrong on average**, from step `T₀` to step `T`. -/
@[expose] public noncomputable def mistakes (P : Problem H A O) (η : H) (σ : Policy (Option O) A) (T₀ T : ℕ) :
    ℝ≥0∞ :=
  ∑ t ∈ Finset.Ico T₀ T, lexp (P.world.run η σ t) fun p => lexp (σ p.2) fun a => if P.Best η a then 0 else 1

/-- At the start there is no feedback. -/
private theorem first_none {t : ℕ} {p : Option O × History (Option O) A}
    (hp : p ∈ (P.world.run η σ t).support) : p.2.1 = none := by
  induction t generalizing p with
  | zero => obtain rfl := (P.world.mem_support_run_zero η σ p).1 hp; rfl
  | succ n ih =>
      obtain ⟨p₀, h0, a, -, s, -, rfl⟩ := (P.world.mem_support_run_succ η σ n p).1 hp
      exact ih (p := p₀) h0

/-- A mistake has a hypothesis that recommended it, and that hypothesis has an edge. -/
private theorem exists_edge {T₀ : ℕ} (hx : 0 ≤ x) (hσ : P.IsGreedy T₀ σ) {t : ℕ} (ht : T₀ ≤ t)
    {p : Option O × History (Option O) A} (hp : p ∈ (P.world.run η σ t).support) {a : A}
    (ha : a ∈ (σ p.2).support) : ∃ η', P.Best η' a ∧ 1 ≤ P.edge x η η' p.2.2 := by
  have h0 := first_none hp
  have hlen := P.world.length_of_mem_support_run hp
  obtain ⟨η', h1, h2⟩ := hσ p.2.2 (by omega) a (by rwa [show ((none : Option O), p.2.2) = p.2 from Prod.ext h0.symm rfl])
  exact ⟨η', h2, one_le_edge hx (h1 η)⟩

variable {T₀ : ℕ} {ρ : ℝ≥0∞}

/-- **Without a decoy the number of mistakes is bounded for ever.** `D η'` are the actions that tell `η'` from the
truth `η`; an action that `η'` recommends wrongly is one of them. Each hypothesis has mistakes for `1 / (1 - ρ)`, and
there is no other source of them. The number of actions does not matter. -/
public theorem sum_mistakes_le_card [Fintype H] (hx : 0 ≤ x) (hρ : ρ < 1) (D : H → A → Prop)
    (hD : ∀ a, ¬ P.Best η a → ∀ η', P.Best η' a → D η' a)
    (h1 : ∀ η' a, P.blur x (P.feedback η a) a η η' ≤ 1)
    (h2 : ∀ η' a, D η' a → P.blur x (P.feedback η a) a η η' ≤ ρ) (hσ : P.IsGreedy T₀ σ) (T : ℕ) :
    P.mistakes η σ T₀ T ≤ Fintype.card H * (1 - ρ)⁻¹ := by
  classical
  have h3 : ∀ η', ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      if D η' a then P.edge x η η' p.2.2 else 0) ≤ (1 - ρ)⁻¹ := fun η' => by
    have h := le_add_self.trans (edge_budget (D := D η') hρ.le (h1 η') (h2 η') σ 0 T)
    simp only [zero_le, and_true, pow_zero] at h
    rw [← one_div]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hρ).ne') (Or.inl (by simp))).2 (by rwa [mul_comm])
  calc _ ≤ ∑ t ∈ Finset.Ico T₀ T, ∑ η', lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        if D η' a then P.edge x η η' p.2.2 else 0) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun p hp => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun a ha => ?_
        split_ifs with hb
        · exact zero_le
        · obtain ⟨η', h4, h5⟩ := exists_edge hx hσ (Finset.mem_Ico.1 ht).1 hp ha
          refine h5.trans (le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ η')))
          rw [if_pos (hD a hb η' h4)]
    _ ≤ ∑ η', ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        if D η' a then P.edge x η η' p.2.2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun η' _ => Finset.sum_le_sum_of_subset fun t ht =>
          Finset.mem_range.2 (Finset.mem_Ico.1 ht).2
    _ ≤ ∑ _η' : H, (1 - ρ)⁻¹ := Finset.sum_le_sum fun η' _ => h3 η'
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The same counted by actions**, which is better when there are few of them: `m` mistakes for each action, and
what is left after them. With `m` about `log |H| / (1 - ρ)` the number of hypotheses enters through its logarithm. -/
public theorem sum_mistakes_le [Fintype H] [Fintype A] (hx : 0 ≤ x) (hρ : ρ < 1)
    (h1 : ∀ η' a, P.blur x (P.feedback η a) a η η' ≤ 1)
    (h2 : ∀ a, ¬ P.Best η a → ∀ η', P.Best η' a → P.blur x (P.feedback η a) a η η' ≤ ρ)
    (hσ : P.IsGreedy T₀ σ) (m T : ℕ) :
    P.mistakes η σ T₀ T ≤ Fintype.card A * (m + Fintype.card H * ρ ^ m * (1 - ρ)⁻¹) := by
  classical
  let G : A → H → Prop := fun b η' => ¬ P.Best η b ∧ P.Best η' b
  have h3 : ∀ b η', ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      if a = b ∧ m ≤ hits (· = b) p.2.2 ∧ G b η' then P.edge x η η' p.2.2 else 0) ≤ ρ ^ m * (1 - ρ)⁻¹ := fun b η' => by
    by_cases hG : G b η'
    · have h := le_add_self.trans (edge_budget (D := (· = b)) (ρ := ρ) hρ.le (h1 η')
        (fun a ha => by subst ha; exact h2 a hG.1 η' hG.2) σ m T)
      rw [← div_eq_mul_inv]
      refine (ENNReal.le_div_iff_mul_le (Or.inl (tsub_pos_of_lt hρ).ne') (Or.inl (by simp))).2 ?_
      simpa only [hG, and_true, mul_comm] using h
    · simp only [hG, and_false, if_false, lexp_const, Finset.sum_const_zero]; exact zero_le
  have h4 : ∀ b, ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      (if a = b ∧ hits (· = b) p.2.2 < m then 1 else 0)
        + ∑ η', if a = b ∧ m ≤ hits (· = b) p.2.2 ∧ G b η' then P.edge x η η' p.2.2 else 0)
      ≤ m + Fintype.card H * ρ ^ m * (1 - ρ)⁻¹ := fun b => by
    simp only [lexp_add, lexp_sum, Finset.sum_add_distrib]
    refine add_le_add (sum_early_hits_le (D := (· = b)) η σ m T) ?_
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun η' _ => h3 b η').trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  calc _ ≤ ∑ t ∈ Finset.Ico T₀ T, ∑ b, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        (if a = b ∧ hits (· = b) p.2.2 < m then 1 else 0)
          + ∑ η', if a = b ∧ m ≤ hits (· = b) p.2.2 ∧ G b η' then P.edge x η η' p.2.2 else 0) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun p hp => ?_
        rw [← lexp_sum]
        refine lexp_mono _ fun a ha => ?_
        split_ifs with hb
        · exact zero_le
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a))
          rcases lt_or_ge (hits (· = a) p.2.2) m with hm | hm
          · rw [if_pos ⟨rfl, hm⟩]; exact le_self_add
          · obtain ⟨η', h5, h6⟩ := exists_edge hx hσ (Finset.mem_Ico.1 ht).1 hp ha
            refine h6.trans (le_trans (le_trans (le_of_eq ?_)
              (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ η'))) le_add_self)
            rw [if_pos ⟨rfl, hm, hb, h5⟩]
    _ ≤ ∑ b, ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        (if a = b ∧ hits (· = b) p.2.2 < m then 1 else 0)
          + ∑ η', if a = b ∧ m ≤ hits (· = b) p.2.2 ∧ G b η' then P.edge x η η' p.2.2 else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum_of_subset fun t ht =>
          Finset.mem_range.2 (Finset.mem_Ico.1 ht).2
    _ ≤ ∑ _b : A, ((m : ℝ≥0∞) + Fintype.card H * ρ ^ m * (1 - ρ)⁻¹) := Finset.sum_le_sum fun b _ => h4 b
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem inv_one_sub_exp_le {y : ℝ} (hy : 0 < y) :
    (1 - ENNReal.ofReal (Real.exp (-y)))⁻¹ ≤ ENNReal.ofReal (1 + 1 / y) := by
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le,
    ← ENNReal.ofReal_inv_of_pos (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (-y) ≤ 1 / (1 + y) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h2 : y / (1 + y) ≤ 1 - Real.exp (-y) := by
    have : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
    linarith
  calc _ ≤ (y / (1 + y))⁻¹ := inv_anti₀ (by positivity) h2
    _ = _ := by field_simp; ring

/-- **The same with a rate**: if a wrong hypothesis loses its edge like `exp (-y)`, there are at most
`(ln |H| + 1) / y + 2` mistakes for each action. -/
public theorem mistakes_le_log [Fintype H] [Fintype A] (hx : 0 ≤ x) {y : ℝ} (hy0 : 0 < y)
    (h1 : ∀ η' a, P.blur x (P.feedback η a) a η η' ≤ 1)
    (h2 : ∀ a, ¬ P.Best η a → ∀ η', P.Best η' a →
      P.blur x (P.feedback η a) a η η' ≤ ENNReal.ofReal (Real.exp (-y)))
    (hσ : P.IsGreedy T₀ σ) (T : ℕ) :
    P.mistakes η σ T₀ T
      ≤ ENNReal.ofReal (Fintype.card A * ((Real.log (Fintype.card H) + 1) / y + 2)) := by
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨η⟩
  have hlog := Real.log_nonneg hH
  set m := ⌈Real.log (Fintype.card H) / y⌉₊
  have h3 := sum_mistakes_le hx (ρ := ENNReal.ofReal (Real.exp (-y))) (by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.exp_lt_one_iff.2 (by linarith)) h1 h2 hσ m T
  have hm : (Fintype.card H : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-y)) ^ m ≤ 1 := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_one.2 ?_
    have h2 : Real.log (Fintype.card H) ≤ m * y := (div_le_iff₀ hy0).1 (Nat.le_ceil _)
    calc _ ≤ (Fintype.card H : ℝ) * Real.exp (-Real.log (Fintype.card H)) := by gcongr; linarith
      _ = 1 := by rw [Real.exp_neg, Real.exp_log (by linarith)]; field_simp
  have hmc : (m : ℝ) ≤ Real.log (Fintype.card H) / y + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h4 : (Fintype.card A : ℝ) * (m + (1 + 1 / y))
      ≤ Fintype.card A * ((Real.log (Fintype.card H) + 1) / y + 2) :=
    mul_le_mul_of_nonneg_left (by rw [add_div]; linarith) (Nat.cast_nonneg _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal h4)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_natCast]
  refine h3.trans ?_
  gcongr
  calc _ ≤ 1 * (1 - ENNReal.ofReal (Real.exp (-y)))⁻¹ := by gcongr
    _ ≤ _ := by rw [one_mul]; exact inv_one_sub_exp_le hy0

/-- What an action loses against the best one is between `0` and `1`. -/
public theorem gap_mem (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) (η : H) (a : A) :
    0 ≤ (⨆ b, P.reward η b) - P.reward η a ∧ (⨆ b, P.reward η b) - P.reward η a ≤ 1 := by
  have : Nonempty A := ⟨a⟩
  have h1 : P.reward η a ≤ ⨆ b, P.reward η b := le_ciSup ⟨1, by rintro _ ⟨b, rfl⟩; exact (hb η b).2⟩ a
  have h2 : (⨆ b, P.reward η b) ≤ 1 := ciSup_le fun b => (hb η b).2
  exact ⟨by linarith, by linarith [(hb η a).1]⟩

/-- What an action loses, as a real number, is at most `1` and only if it is wrong. -/
private theorem loss_le (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {a : A} [Decidable (P.Best η a)] :
    ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a) ≤ if P.Best η a then 0 else 1 := by
  have : Nonempty A := ⟨a⟩
  split_ifs with h
  · rw [ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (ciSup_le h))]
  · exact ENNReal.ofReal_le_one.2 (gap_mem hb η a).2

/-- The regret, step by step, with values in `[0, ∞]`. -/
public theorem ofReal_regret_eq (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) (η : H) (σ : Policy (Option O) A) (T : ℕ) :
    ENNReal.ofReal (P.regret η σ T) = ∑ t ∈ Finset.range T, lexp (P.world.run η σ t) fun p =>
      lexp (σ p.2) fun a => ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a) := by
  have h0 := gap_mem hb η
  have h1 : ∀ p : Option O × History (Option O) A, (expect (σ p.2) fun a =>
      (⨆ b, P.reward η b) - P.reward η a) ≤ 1 := fun p =>
    expect_le _ (fun a => (abs_of_nonneg (h0 a).1).le.trans (h0 a).2) 1 fun a => (h0 a).2
  have h2 : ∀ p : Option O × History (Option O) A, 0 ≤ expect (σ p.2) fun a =>
      (⨆ b, P.reward η b) - P.reward η a := fun p => expect_nonneg _ fun a => (h0 a).1
  rw [regret, ENNReal.ofReal_sum_of_nonneg fun t _ => expect_nonneg _ h2]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← lexp_ofReal _ h2 h1]
  exact congrArg _ (funext fun p => (lexp_ofReal _ (fun a => (h0 a).1) (fun a => (h0 a).2)).symm)

/-- **The regret is at most the number of steps that were free, and the number of mistakes after them.** -/
public theorem regret_le_mistakes (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) (η : H) (σ : Policy (Option O) A) (T₀ T : ℕ) :
    ENNReal.ofReal (P.regret η σ T) ≤ T₀ + P.mistakes η σ T₀ T := by
  classical
  rw [ofReal_regret_eq hb]
  have h : ∀ t, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
      ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a)) ≤ 1 := fun t => by
    refine (lexp_mono _ (g := fun _ => 1) fun p _ => ?_).trans (lexp_const _ _).le
    exact (lexp_mono _ (g := fun _ => 1) fun a _ => ENNReal.ofReal_le_one.2 (gap_mem hb η a).2).trans
      (lexp_const _ _).le
  calc _ ≤ ∑ t ∈ Finset.range T₀ ∪ Finset.Ico T₀ T, lexp (P.world.run η σ t) (fun p => lexp (σ p.2) fun a =>
        ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a)) :=
        Finset.sum_le_sum_of_subset fun t ht => by
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega
    _ ≤ _ := (Finset.sum_union_inter (f := fun t => lexp (P.world.run η σ t) fun p => lexp (σ p.2) fun a =>
        ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a))).le.trans' le_self_add
    _ ≤ _ := by
        refine add_le_add ((Finset.sum_le_sum fun t _ => h t).trans (by simp)) ?_
        exact Finset.sum_le_sum fun t _ => lexp_mono _ fun p _ => lexp_mono _ fun a _ => loss_le hb

/-- **The regret when wrong hypotheses lose their edge like `exp (-y)`**: a constant for each action, and the free first
steps. -/
public theorem regret_le_log [Fintype H] [Fintype A] (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) (hx : 0 ≤ x)
    {y : ℝ} (hy0 : 0 < y) (h1 : ∀ η' a, P.blur x (P.feedback η a) a η η' ≤ 1)
    (h2 : ∀ a, ¬ P.Best η a → ∀ η', P.Best η' a →
      P.blur x (P.feedback η a) a η η' ≤ ENNReal.ofReal (Real.exp (-y)))
    (hσ : P.IsGreedy T₀ σ) (T : ℕ) :
    P.regret η σ T ≤ T₀ + Fintype.card A * ((Real.log (Fintype.card H) + 1) / y + 2) := by
  have hH : (1 : ℝ) ≤ Fintype.card H := by exact_mod_cast Fintype.card_pos_iff.2 ⟨η⟩
  have hlog := Real.log_nonneg hH
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((regret_le_mistakes hb η σ T₀ T).trans
    ((add_le_add le_rfl (mistakes_le_log hx hy0 h1 h2 hσ T)).trans_eq ?_))
  rw [← ENNReal.ofReal_natCast T₀, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-! ## With a decoy -/

variable (P) in
/-- **From step `T₀` on, only best actions of `η'` were taken.** -/
@[expose] public def Stuck (η' : H) (T₀ : ℕ) (l : List (A × Option O)) : Prop :=
  ∀ q ∈ l.drop T₀, P.Best η' q.1

open Classical in
/-- **How likely it is to be stuck for ever.** Suppose that on the best actions of `η'` nothing fits better than `η'`.
Whatever the first `T₀` steps were, a greedy learner takes only best actions of `η'` from then on with at least the
average of `1 - ∑ edge`, where the sum is over the other hypotheses, and this holds for every length `n` of the run.

With the likelihood for loss, `edge` is the ratio of the likelihoods. So once `η'` is more likely on the data than all
others together, there is a chance that the learner never leaves it. -/
public theorem lead_le_stuck [Fintype H] [DecidableEq H] (hx : 0 < x) {η' : H}
    (h : ∀ a, P.Best η' a → ∀ θ, P.blur x (P.feedback η a) a η' θ ≤ 1) (hσ : P.IsGreedy T₀ σ) {n : ℕ}
    (hn : T₀ ≤ n) :
    lexp (P.world.run η σ T₀) (fun p => 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2)
      ≤ lexp (P.world.run η σ n) fun p => if P.Stuck η' T₀ p.2.2 then 1 else 0 := by
  let F : Option O × History (Option O) A → ℝ≥0∞ := fun p =>
    if P.Stuck η' T₀ p.2.2 then 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2 else 0
  suffices key : lexp (P.world.run η σ T₀) F ≤ lexp (P.world.run η σ n) F by
    refine le_trans (lexp_mono _ fun p hp => ?_) (key.trans (lexp_mono _ fun p _ => ?_))
    · have hlen := P.world.length_of_mem_support_run hp
      simp only [F]
      rw [if_pos (by intro q hq; rw [List.drop_eq_nil_of_le hlen.le] at hq; simp at hq)]
    · simp only [F]; split_ifs
      · exact tsub_le_self
      · exact le_rfl
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
      refine ih.trans ?_
      rw [lexp_run_succ]
      refine lexp_mono _ fun p hp => ?_
      have hlen := P.world.length_of_mem_support_run hp
      by_cases h0 : F p = 0
      · rw [h0]; exact zero_le
      have hS : P.Stuck η' T₀ p.2.2 := by by_contra hc; exact h0 (if_neg hc)
      have hF : F p = 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2 := if_pos hS
      have hlt : ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2 < 1 := by
        rw [hF] at h0; exact tsub_pos_iff_lt.1 (pos_iff_ne_zero.2 h0)
      -- the learner still trusts `η'`
      have hbest : ∀ a ∈ (σ p.2).support, P.Best η' a := fun a ha => by
        have h0 := first_none hp
        obtain ⟨θ, h1, h2⟩ := hσ p.2.2 (by omega) a
          (by rwa [show ((none : Option O), p.2.2) = p.2 from Prod.ext h0.symm rfl])
        by_cases hθ : θ = η'
        · exact hθ ▸ h2
        · have h3 := Finset.single_le_sum (f := fun θ => P.edge x η' θ p.2.2) (fun _ _ => zero_le)
            (Finset.mem_erase.2 ⟨hθ, Finset.mem_univ θ⟩)
          exact absurd ((one_le_edge hx.le (h1 η')).trans h3) (not_le.2 hlt)
      calc F p = lexp (σ p.2) fun _ => F p := (lexp_const _ _).symm
        _ ≤ _ := lexp_mono _ fun a ha => ?_
      have hb := hbest a ha
      have hF' : ∀ o, F (some o, (p.2.1, p.2.2 ++ [(a, some o)]))
          = 1 - ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ (p.2.2 ++ [(a, some o)]) := fun o => by
        refine if_pos fun q hq => ?_
        rw [List.drop_append_of_le_length (by omega)] at hq
        rcases List.mem_append.1 hq with hq | hq
        · exact hS q hq
        · rw [List.mem_singleton.1 hq]; exact hb
      simp only [hF', hF]
      rw [tsub_le_iff_right]
      have h4 : lexp (P.feedback η a) (fun o => ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ (p.2.2 ++ [(a, some o)]))
          ≤ ∑ θ ∈ Finset.univ.erase η', P.edge x η' θ p.2.2 := by
        rw [lexp_sum]
        refine Finset.sum_le_sum fun θ _ => ?_
        rw [lexp_edge_append]
        exact mul_le_of_le_one_right zero_le (h a hb θ)
      refine le_trans ?_ (add_le_add le_rfl h4)
      rw [← lexp_add]
      exact (lexp_const (P.feedback η a) 1).symm.le.trans (lexp_mono _ fun o _ => le_tsub_add)

open Classical in
/-- **Being stuck costs in proportion to time.** If each best action of `η'` loses at least `Δ`, the regret from `T₀`
to `T` is at least `Δ` for each step at which the learner is stuck. -/
public theorem stuck_regret_ge (hb : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1) {η' : H} {Δ c : ℝ} (hΔ : 0 ≤ Δ)
    (hloss : ∀ a, P.Best η' a → Δ ≤ (⨆ b, P.reward η b) - P.reward η a)
    (h : ∀ n, T₀ ≤ n → ENNReal.ofReal c
      ≤ lexp (P.world.run η σ n) fun p => if P.Stuck η' T₀ p.2.2 then 1 else 0) {T : ℕ} (hT : T₀ ≤ T) :
    c * Δ * (T - T₀) ≤ P.regret η σ T := by
  have hr : 0 ≤ P.regret η σ T := Finset.sum_nonneg fun t _ => expect_nonneg _ fun p =>
    expect_nonneg _ fun a => (gap_mem hb η a).1
  refine (ENNReal.ofReal_le_ofReal_iff hr).1 ?_
  rw [ofReal_regret_eq hb]
  have h1 : ∀ t ∈ Finset.Ico T₀ T, ENNReal.ofReal (c * Δ) ≤ lexp (P.world.run η σ t) fun p =>
      lexp (σ p.2) fun a => ENNReal.ofReal ((⨆ b, P.reward η b) - P.reward η a) := fun t ht => by
    have ht := (Finset.mem_Ico.1 ht).1
    rw [mul_comm, ENNReal.ofReal_mul hΔ]
    refine (mul_le_mul_right (h (t + 1) (by omega)) _).trans ?_
    rw [lexp_run_succ, ← lexp_const_mul]
    refine lexp_mono _ fun p hp => ?_
    have hlen := P.world.length_of_mem_support_run hp
    rw [← lexp_const_mul]
    refine lexp_mono _ fun a _ => ?_
    rw [← lexp_const_mul]
    refine (lexp_mono _ fun o _ => ?_).trans (lexp_const (P.feedback η a) _).le
    split_ifs with hs
    · rw [mul_one]
      refine ENNReal.ofReal_le_ofReal (hloss a (hs (a, some o) ?_))
      rw [List.drop_append_of_le_length (by omega)]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [mul_zero]; exact zero_le
  calc _ = ∑ _t ∈ Finset.Ico T₀ T, ENNReal.ofReal (c * Δ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_comm, ENNReal.ofReal_mul (by
          rw [sub_nonneg]; exact_mod_cast hT), ← Nat.cast_sub hT, ENNReal.ofReal_natCast]
    _ ≤ _ := (Finset.sum_le_sum h1).trans (Finset.sum_le_sum_of_subset fun t ht =>
        Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)

end AISafetyAtlas.Learning.LanguageFeedback.Problem
