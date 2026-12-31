module

public import AISafetyAtlas.Goodhart.FiniteHackability
public import AISafetyAtlas.Examples.Goodhart.Hackability
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Uniform

/-!
# Finite policy sets: print's two-state environment, and where the printed count fails

Skalse, Howe, Krasheninnikov and Krueger, NeurIPS 2022, §5.2, read from rendered
page 8.

> … we examine the set of deterministic policies in a simple `MDP \ ℛ` with
> `S = {0, 1}`, `A = {0, 1}`, `T(s, a) = a`, `I = {0 : 0.5, 1 : 0.5}`, `γ = 0.5`.
> Denote `π_ij` the policy that takes action `i` from state 0 and action `j` from
> state 1. There are exactly four deterministic policies. We find that of the
> `4! = 24` possible policy orderings, 12 are realizable via some reward function.
> In each of those 12 orderings, exactly two policies (of the six available pairs of
> policies in the ordering) can be set to equal value without resulting in the trivial
> reward function (*which* pair can be equated depends on the ordering in
> consideration). Attempting to set three policies equal always results in the trivial
> reward simplification.

`ncard_isRealizable` is the count 12, `ncard_tiedPairs` is the count two, and
`trivial_of_three_tied` is the last sentence. **Print's "exactly two policies (of the
six available pairs …)" means two of the six pairs**: the list in appendix D.1 of the
arXiv version has two for each ordering, for example `π₀₀ = π₀₁` and `π₁₁ = π₁₀` for
`π₀₀ < π₀₁ < π₁₁ < π₁₀`.

Everything follows from one equation (`exists_reward_iff`): four numbers are the values
of the four policies under some reward iff `2 J(π₀₀) + 2 J(π₁₁) = 3 J(π₀₁) + J(π₁₀)`.

The one-state environment of `AISafetyAtlas.Examples.Goodhart.Hackability` is where
the printed Theorem 2, Theorem 3 and Corollary 3 fail
(`no_unhackable_partner_oneState`, `no_nontrivial_simplification_oneState`). The two-state
environment is where the corrected statements give a partner and a simplification.

`no_simplification_hist` and `unhackable_partner_hist_iff` are about policies with a memory.
The last examples are outside print: `no_simplification_of_one_number` and
`no_partner_of_one_number` for outcomes that are single numbers, and `finrank_span_lotteries`
for lotteries.
-/

namespace AISafetyAtlas.Examples.Goodhart.FiniteHackability

open AISafetyAtlas.Goodhart
open AISafetyAtlas.Decision
open AISafetyAtlas.Examples.Decision
open AISafetyAtlas.Examples.Goodhart
open Module

/-! ## Print's environment -/

/-- Print's `T(s, a) = a`: the action is the next state. -/
@[expose] public noncomputable def twoState : MDP Bool Bool where
  transition := fun _ a => PMF.pure a

/-- Print's `I = {0 : 0.5, 1 : 0.5}`. -/
@[expose] public noncomputable def evenStart : PMF Bool := PMF.uniformOfFintype Bool

/-- Print's `π_ij`: action `i` from state 0 and action `j` from state 1. -/
@[expose] public noncomputable def detPolicy (i j : Bool) : Bool → PMF Bool :=
  fun s => PMF.pure (if s then j else i)

/-- The four of them, in the order `π₀₀, π₀₁, π₁₀, π₁₁`. -/
@[expose] public noncomputable def det : Fin 4 → Bool → PMF Bool :=
  ![detPolicy false false, detPolicy false true, detPolicy true false, detPolicy true true]

/-- The set of all deterministic policies. -/
@[expose] public def detSet : Set (Bool → PMF Bool) :=
  {π | ∃ f : Bool → Bool, π = fun s => PMF.pure (f s)}

/-- There are the four of print and no others. -/
public theorem detSet_eq_range : detSet = Set.range det := by
  ext π
  constructor
  · rintro ⟨f, rfl⟩
    have hf : (fun s => PMF.pure (f s)) = detPolicy (f false) (f true) := by
      funext s; cases s <;> rfl
    rw [hf]
    cases f false <;> cases f true
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨fun s => if s then false else false, rfl⟩
    · exact ⟨fun s => if s then true else false, rfl⟩
    · exact ⟨fun s => if s then false else true, rfl⟩
    · exact ⟨fun s => if s then true else true, rfl⟩

private theorem stepKernel_detPolicy (i j s : Bool) :
    stepKernel twoState (detPolicy i j) s = PMF.pure (if s then j else i) := by
  simp [stepKernel, twoState, detPolicy]

private theorem coe_half : ((half : NNReal) : ℝ) = 1 / 2 := by
  unfold half
  norm_num

/-- The occupancies of the four policies, solved from the flow equation. -/
private theorem occ_detPolicy (i j : Bool) :
    stateOcc twoState (detPolicy i j) evenStart half false
        = (if i then (if j then 1 / 2 else 1) else (if j then 1 else 3 / 2)) ∧
      stateOcc twoState (detPolicy i j) evenStart half true
        = (if i then (if j then 3 / 2 else 1) else (if j then 1 else 1 / 2)) := by
  have h0 := stateOcc_eq_add_sum twoState (detPolicy i j) evenStart half_lt_one false
  have h1 := stateOcc_eq_add_sum twoState (detPolicy i j) evenStart half_lt_one true
  simp only [stepKernel_detPolicy, Fintype.sum_bool, coe_half, evenStart,
    PMF.uniformOfFintype_apply, Fintype.card_bool, PMF.pure_apply] at h0 h1 ⊢
  cases i <;> cases j <;> norm_num at h0 h1 ⊢ <;> constructor <;> linarith

/-- The value of a reward at the four policies. -/
@[expose] public noncomputable def value (R : Bool → Bool → ℝ) (k : Fin 4) : ℝ :=
  J twoState evenStart half R (det k)

private theorem J_detPolicy (R : Bool → Bool → ℝ) (i j : Bool) :
    J twoState evenStart half R (detPolicy i j)
      = R false i * stateOcc twoState (detPolicy i j) evenStart half false
        + R true j * stateOcc twoState (detPolicy i j) evenStart half true := by
  simp only [J, visitCount, Fintype.sum_bool, detPolicy, PMF.pure_apply]
  cases i <;> cases j <;> simp <;> ring

/-- **The four values**, in the order `π₀₀, π₀₁, π₁₀, π₁₁`. -/
public theorem value_eq (R : Bool → Bool → ℝ) :
    value R 0 = 3 / 2 * R false false + 1 / 2 * R true false ∧
      value R 1 = R false false + R true true ∧
      value R 2 = R false true + R true false ∧
      value R 3 = 1 / 2 * R false true + 3 / 2 * R true true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (J_detPolicy R false false).trans (by
      rw [(occ_detPolicy _ _).1, (occ_detPolicy _ _).2]; norm_num; ring)
  · exact (J_detPolicy R false true).trans (by
      rw [(occ_detPolicy _ _).1, (occ_detPolicy _ _).2]; norm_num)
  · exact (J_detPolicy R true false).trans (by
      rw [(occ_detPolicy _ _).1, (occ_detPolicy _ _).2]; norm_num)
  · exact (J_detPolicy R true true).trans (by
      rw [(occ_detPolicy _ _).1, (occ_detPolicy _ _).2]; norm_num; ring)

/-- The coefficients of the one relation between the four values. -/
@[expose] public def coef : Fin 4 → ℤ := ![2, -3, -1, 2]

/-- **Which four numbers are the values of the four policies under some reward**: those
with `2 J(π₀₀) + 2 J(π₁₁) = 3 J(π₀₁) + J(π₁₀)`. -/
public theorem exists_reward_iff (x : Fin 4 → ℝ) :
    (∃ R, value R = x) ↔ ∑ k, (coef k : ℝ) * x k = 0 := by
  simp only [Fin.sum_univ_four, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor
  · rintro ⟨R, rfl⟩
    obtain ⟨h0, h1, h2, h3⟩ := value_eq R
    rw [h0, h1, h2, h3]
    push_cast
    ring
  · intro h
    push_cast at h
    refine ⟨fun s a => if s then (if a then x 1 else 2 * x 0)
      else (if a then x 2 - 2 * x 0 else 0), ?_⟩
    obtain ⟨h0, h1, h2, h3⟩ := value_eq fun s a => if s then (if a then x 1 else 2 * x 0)
      else (if a then x 2 - 2 * x 0 else 0)
    funext k
    fin_cases k
    · exact h0.trans (by norm_num; ring)
    · exact h1.trans (by norm_num)
    · show _ = x 2
      exact h2.trans (by norm_num)
    · show _ = x 3
      refine h3.trans ?_
      norm_num
      linarith

/-! ## Twelve of the twenty-four orderings -/

/-- **An ordering is realizable** when some reward gives the policies strictly increasing
values in that order. The ordering is a permutation: `σ 0` is the worst policy and `σ 3`
the best. -/
@[expose] public def IsRealizable (σ : Equiv.Perm (Fin 4)) : Prop :=
  ∃ R, StrictMono fun k => value R (σ k)

/-- The coefficients summed over the policies above each of the three steps of an
ordering. -/
@[expose] public def above (σ : Equiv.Perm (Fin 4)) : Fin 3 → ℤ :=
  ![coef (σ 1) + coef (σ 2) + coef (σ 3), coef (σ 2) + coef (σ 3), coef (σ 3)]

/-- Both signs occur. -/
@[expose] public def Mixed (T : Fin 3 → ℤ) : Prop := (∃ k, 0 < T k) ∧ ∃ k, T k < 0

public instance (T : Fin 3 → ℤ) : Decidable (Mixed T) :=
  inferInstanceAs (Decidable ((∃ k, 0 < T k) ∧ ∃ k, T k < 0))

/-- Step heights that balance the coefficients. -/
@[expose] public def balance (T : Fin 3 → ℤ) (k : Fin 3) : ℤ :=
  if 0 < T k then -∑ i, min (T i) 0 else if T k < 0 then ∑ i, max (T i) 0 else 0

/-- The values reached by climbing the steps from zero. -/
@[expose] public def climb (g : Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![0, g 0, g 0 + g 1, g 0 + g 1 + g 2]

private theorem above_ne_zero : ∀ σ k, above σ k ≠ 0 := by decide +kernel

private theorem sum_coef (σ : Equiv.Perm (Fin 4)) :
    coef (σ 0) + coef (σ 1) + coef (σ 2) + coef (σ 3) = 0 := by
  have h : ∑ k, coef (σ k) = ∑ k, coef k := Equiv.sum_comp σ coef
  simpa [Fin.sum_univ_four, coef] using h

/-- The relation between the values, in terms of the three steps of an ordering. -/
private theorem steps_eq (R : Bool → Bool → ℝ) (σ : Equiv.Perm (Fin 4)) :
    (above σ 0 : ℝ) * (value R (σ 1) - value R (σ 0))
        + above σ 1 * (value R (σ 2) - value R (σ 1))
        + above σ 2 * (value R (σ 3) - value R (σ 2)) = 0 := by
  have h := (exists_reward_iff (value R)).1 ⟨R, rfl⟩
  rw [← Equiv.sum_comp σ, Fin.sum_univ_four] at h
  have h0 : (coef (σ 0) : ℝ) = -(coef (σ 1) + coef (σ 2) + coef (σ 3)) := by
    have := sum_coef σ
    have h' : coef (σ 0) = -(coef (σ 1) + coef (σ 2) + coef (σ 3)) := by linarith
    rw [h']; push_cast; ring
  rw [h0] at h
  simp only [above, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linarith

/-- Climbing balanced steps gives the values of a reward. -/
private theorem exists_reward_climb (σ : Equiv.Perm (Fin 4)) (g : Fin 3 → ℤ)
    (h : ∑ k, above σ k * g k = 0) :
    ∃ R, ∀ k, value R (σ k) = climb g k := by
  obtain ⟨R, hR⟩ := (exists_reward_iff fun i => (climb g (σ.symm i) : ℝ)).2 (by
    rw [← Equiv.sum_comp σ]
    simp only [Equiv.symm_apply_apply]
    have h' : ∑ k, coef (σ k) * climb g k = 0 := by
      rw [← h]
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, above, climb, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact_mod_cast h')
  exact ⟨R, fun k => by simp only [hR, Equiv.symm_apply_apply]⟩

private theorem balance_pos : ∀ σ, Mixed (above σ) →
    (∀ k, 0 < balance (above σ) k) ∧ ∑ k, above σ k * balance (above σ) k = 0 := by
  decide +kernel

/-- **An ordering is realizable iff its three sums have both signs.** -/
public theorem isRealizable_iff (σ : Equiv.Perm (Fin 4)) :
    IsRealizable σ ↔ Mixed (above σ) := by
  constructor
  · rintro ⟨R, hR⟩
    have g0 : 0 < value R (σ 1) - value R (σ 0) := sub_pos.2 (hR (by decide))
    have g1 : 0 < value R (σ 2) - value R (σ 1) := sub_pos.2 (hR (by decide))
    have g2 : 0 < value R (σ 3) - value R (σ 2) := sub_pos.2 (hR (by decide))
    have h := steps_eq R σ
    by_contra hcon
    rw [Mixed, not_and_or] at hcon
    push Not at hcon
    rcases hcon with hle | hge
    · have t : ∀ k, (above σ k : ℝ) < 0 := fun k => by
        exact_mod_cast lt_of_le_of_ne (hle k) (above_ne_zero σ k)
      linarith [mul_neg_of_neg_of_pos (t 0) g0, mul_neg_of_neg_of_pos (t 1) g1,
        mul_neg_of_neg_of_pos (t 2) g2]
    · have t : ∀ k, 0 < (above σ k : ℝ) := fun k => by
        exact_mod_cast lt_of_le_of_ne (hge k) (above_ne_zero σ k).symm
      linarith [mul_pos (t 0) g0, mul_pos (t 1) g1, mul_pos (t 2) g2]
  · intro hm
    obtain ⟨hpos, hsum⟩ := balance_pos σ hm
    obtain ⟨R, hR⟩ := exists_reward_climb σ _ hsum
    refine ⟨R, Fin.strictMono_iff_lt_succ.2 fun k => ?_⟩
    simp only [hR]
    have := hpos k
    have : climb (balance (above σ)) k.castSucc < climb (balance (above σ)) k.succ := by
      fin_cases k <;> simp [climb] at this ⊢ <;> assumption
    exact_mod_cast this

/-- **Print's count: 12 of the 24 orderings are realizable.** -/
public theorem ncard_isRealizable : {σ | IsRealizable σ}.ncard = 12 ∧
    Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  refine ⟨?_, by decide +kernel⟩
  have : {σ | IsRealizable σ} = ↑(Finset.univ.filter fun σ => Mixed (above σ)) := by
    ext σ
    simp [isRealizable_iff]
  rw [this, Set.ncard_coe_finset]
  decide +kernel

/-! ## Two of the six pairs can be tied, and three policies never -/

/-- Triviality on the four policies, in terms of the values. -/
private theorem trivial_detSet_iff (R : Bool → Bool → ℝ) :
    Trivial detSet (J twoState evenStart half R) ↔ ∀ k l, value R k = value R l := by
  rw [detSet_eq_range]
  constructor
  · intro h k l
    exact h _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
  · rintro h _ ⟨k, rfl⟩ _ ⟨l, rfl⟩
    exact h k l

/-- **Print: "attempting to set three policies equal always results in the trivial reward
simplification".** -/
public theorem trivial_of_three_tied (R : Bool → Bool → ℝ) {i j k : Fin 4} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (h₁ : value R i = value R j) (h₂ : value R j = value R k) :
    Trivial detSet (J twoState evenStart half R) := by
  have h := (exists_reward_iff (value R)).1 ⟨R, rfl⟩
  simp only [Fin.sum_univ_four, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  push_cast at h
  have key : value R 0 = value R 1 ∧ value R 0 = value R 2 ∧ value R 0 = value R 3 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk h₁ h₂ <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨a, b, c⟩ := key
  rw [trivial_detSet_iff]
  intro k l
  fin_cases k <;> fin_cases l <;> simp <;> linarith

/-- The pairs of policies that a non-trivial simplification of `R` can tie. -/
@[expose] public def tiedPairs (R : Bool → Bool → ℝ) : Set (Fin 4 × Fin 4) :=
  {p | p.1 < p.2 ∧ ∃ R₂, ¬ Trivial detSet (J twoState evenStart half R₂) ∧
    SimplifiesRewards twoState evenStart half detSet R₂ R ∧ value R₂ p.1 = value R₂ p.2}

/-- The step `k` of the ordering can be flattened: the sums of the other two have opposite
signs. -/
@[expose] public def CanTie (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Prop :=
  Mixed (Function.update (above σ) k 0)

public instance (σ : Equiv.Perm (Fin 4)) (k : Fin 3) : Decidable (CanTie σ k) :=
  inferInstanceAs (Decidable (Mixed _))

private theorem balance_canTie : ∀ σ k, CanTie σ k →
    (∀ l, 0 ≤ balance (Function.update (above σ) k 0) l) ∧
      balance (Function.update (above σ) k 0) k = 0 ∧
      (∃ l, 0 < balance (Function.update (above σ) k 0) l) ∧
      ∑ l, above σ l * balance (Function.update (above σ) k 0) l = 0 := by
  decide +kernel

/-- If the step `k` is flat and the values are not all equal, the step can be tied, and
the other two steps are not flat. -/
private theorem canTie_of_flat {σ : Equiv.Perm (Fin 4)} {g : Fin 3 → ℝ} (hg : ∀ l, 0 ≤ g l)
    (hsum : (above σ 0 : ℝ) * g 0 + above σ 1 * g 1 + above σ 2 * g 2 = 0)
    (hne : ∃ l, g l ≠ 0) {k : Fin 3} (hk : g k = 0) :
    CanTie σ k ∧ ∀ l, l ≠ k → 0 < g l := by
  have key : ∀ (a b : ℤ) (x y : ℝ), a ≠ 0 → b ≠ 0 → 0 ≤ x → 0 ≤ y →
      (a : ℝ) * x + b * y = 0 → (x ≠ 0 ∨ y ≠ 0) →
      (0 < a ∧ b < 0 ∨ a < 0 ∧ 0 < b) ∧ 0 < x ∧ 0 < y := by
    intro a b x y ha hb hx hy h hxy
    have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
    have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
    have hx0 : x ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_add] at h
      exact (hxy.resolve_left (not_not.2 h0)) ((mul_eq_zero.1 h).resolve_left hb')
    have hy0 : y ≠ 0 := fun h0 => by
      rw [h0, mul_zero, add_zero] at h
      exact hx0 ((mul_eq_zero.1 h).resolve_left ha')
    have hxp := lt_of_le_of_ne hx hx0.symm
    have hyp := lt_of_le_of_ne hy hy0.symm
    refine ⟨?_, hxp, hyp⟩
    rcases lt_or_gt_of_ne ha with ha1 | ha1 <;> rcases lt_or_gt_of_ne hb with hb1 | hb1
    · have h1 : (a : ℝ) < 0 := by exact_mod_cast ha1
      have h2 : (b : ℝ) < 0 := by exact_mod_cast hb1
      linarith [mul_neg_of_neg_of_pos h1 hxp, mul_neg_of_neg_of_pos h2 hyp]
    · exact Or.inr ⟨ha1, hb1⟩
    · exact Or.inl ⟨ha1, hb1⟩
    · have h1 : (0 : ℝ) < a := by exact_mod_cast ha1
      have h2 : (0 : ℝ) < b := by exact_mod_cast hb1
      linarith [mul_pos h1 hxp, mul_pos h2 hyp]
  obtain ⟨l, hl⟩ := hne
  have t := above_ne_zero σ
  fin_cases k
  · simp only [Fin.zero_eta] at hk
    obtain ⟨hs, h1, h2⟩ := key _ _ _ _ (t 1) (t 2) (hg 1) (hg 2)
      (by rw [hk] at hsum; linarith)
      (by fin_cases l; exacts [absurd hk hl, Or.inl hl, Or.inr hl])
    refine ⟨?_, fun l hl => by fin_cases l; exacts [absurd rfl hl, h1, h2]⟩
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨1, by simpa using a⟩, ⟨2, by simpa using b⟩⟩
    · exact ⟨⟨2, by simpa using b⟩, ⟨1, by simpa using a⟩⟩
  · simp only [Fin.mk_one] at hk
    obtain ⟨hs, h1, h2⟩ := key _ _ _ _ (t 0) (t 2) (hg 0) (hg 2)
      (by rw [hk] at hsum; linarith)
      (by fin_cases l; exacts [Or.inl hl, absurd hk hl, Or.inr hl])
    refine ⟨?_, fun l hl => by fin_cases l; exacts [h1, absurd rfl hl, h2]⟩
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨0, by simpa using a⟩, ⟨2, by simpa using b⟩⟩
    · exact ⟨⟨2, by simpa using b⟩, ⟨0, by simpa using a⟩⟩
  · simp only [Fin.reduceFinMk] at hk
    obtain ⟨hs, h1, h2⟩ := key _ _ _ _ (t 0) (t 1) (hg 0) (hg 1)
      (by rw [hk] at hsum; linarith)
      (by fin_cases l; exacts [Or.inl hl, Or.inr hl, absurd hk hl])
    refine ⟨?_, fun l hl => by fin_cases l; exacts [h1, h2, absurd rfl hl]⟩
    rcases hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact ⟨⟨0, by simpa using a⟩, ⟨1, by simpa using b⟩⟩
    · exact ⟨⟨1, by simpa using b⟩, ⟨0, by simpa using a⟩⟩

/-- **Which pairs can be tied**: the two policies at a step of the ordering that can be
flattened. -/
public theorem mem_tiedPairs_iff {R : Bool → Bool → ℝ} {σ : Equiv.Perm (Fin 4)}
    (hR : StrictMono fun k => value R (σ k)) (p : Fin 4 × Fin 4) :
    p ∈ tiedPairs R ↔ p.1 < p.2 ∧ ∃ k : Fin 3, CanTie σ k ∧
      (p = (σ k.castSucc, σ k.succ) ∨ p = (σ k.succ, σ k.castSucc)) := by
  refine and_congr_right fun hlt => ⟨?_, ?_⟩
  · rintro ⟨R₂, hnt, ⟨hle, -, -⟩, htie⟩
    -- the values of `R₂` climb weakly along the ordering
    have hmono : Monotone fun k => value R₂ (σ k) := fun a b hab => by
      rcases hab.eq_or_lt with rfl | h
      · exact le_rfl
      · exact hle _ (by rw [detSet_eq_range]; exact ⟨σ a, rfl⟩) _
          (by rw [detSet_eq_range]; exact ⟨σ b, rfl⟩) (hR h)
    let g : Fin 3 → ℝ := fun k => value R₂ (σ k.succ) - value R₂ (σ k.castSucc)
    have hg : ∀ l, 0 ≤ g l := fun l => sub_nonneg.2 (hmono (Fin.castSucc_lt_succ).le)
    have hsum : (above σ 0 : ℝ) * g 0 + above σ 1 * g 1 + above σ 2 * g 2 = 0 :=
      steps_eq R₂ σ
    have hne : ∃ l, g l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      refine hnt ((trivial_detSet_iff R₂).2 fun a b => ?_)
      have h0 : value R₂ (σ 1) - value R₂ (σ 0) = 0 := hcon 0
      have h1 : value R₂ (σ 2) - value R₂ (σ 1) = 0 := hcon 1
      have h2 : value R₂ (σ 3) - value R₂ (σ 2) = 0 := hcon 2
      have hall : ∀ k, value R₂ (σ k) = value R₂ (σ 0) := fun k => by
        fin_cases k <;> simp <;> linarith
      rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b]
      exact (hall _).trans (hall _).symm
    -- the tie of the pair flattens every step between them
    have main : ∀ i j : Fin 4, i < j → value R₂ (σ i) = value R₂ (σ j) →
        ∃ k : Fin 3, CanTie σ k ∧ i = k.castSucc ∧ j = k.succ := by
      intro i j hij he
      have hi3 : (i : ℕ) < 3 := by omega
      let k : Fin 3 := ⟨i, hi3⟩
      have hki : k.castSucc = i := Fin.ext rfl
      have hkj : k.succ ≤ j := by
        rw [Fin.le_def, Fin.val_succ]
        exact hij
      have hk : g k = 0 := by
        refine le_antisymm (sub_nonpos.2 ?_) (hg k)
        rw [hki, he]
        exact hmono hkj
      obtain ⟨hct, hpos⟩ := canTie_of_flat hg hsum hne hk
      refine ⟨k, hct, hki.symm, ?_⟩
      by_contra hjk
      have hlt' : k.succ < j := lt_of_le_of_ne hkj (Ne.symm hjk)
      have hk2 : (i : ℕ) + 1 < 3 := by
        have := Fin.lt_def.1 hlt'
        rw [Fin.val_succ] at this
        have h4 := j.isLt
        change (i : ℕ) + 1 < j at this
        omega
      let l : Fin 3 := ⟨(i : ℕ) + 1, hk2⟩
      have hlk : l ≠ k := fun h => by
        have := congrArg Fin.val h
        change (i : ℕ) + 1 = i at this
        omega
      have hlc : l.castSucc = k.succ := Fin.ext rfl
      have hls : l.succ ≤ j := by
        rw [Fin.le_def, Fin.val_succ]
        have := Fin.lt_def.1 hlt'
        rw [Fin.val_succ] at this
        exact this
      have hl := hpos l hlk
      have h1 : value R₂ (σ l.succ) ≤ value R₂ (σ j) := hmono hls
      have h2 : value R₂ (σ i) ≤ value R₂ (σ l.castSucc) := by
        rw [hlc, ← hki]
        exact hmono (Fin.castSucc_lt_succ).le
      have h3 : 0 < value R₂ (σ l.succ) - value R₂ (σ l.castSucc) := hl
      linarith
    obtain ⟨a, b⟩ := p
    simp only at hlt htie ⊢
    have ha := σ.apply_symm_apply a
    have hb := σ.apply_symm_apply b
    rcases lt_trichotomy (σ.symm a) (σ.symm b) with h | h | h
    · obtain ⟨k, hk, h1, h2⟩ := main _ _ h (by rw [ha, hb, htie])
      exact ⟨k, hk, Or.inl (by rw [← h1, ← h2, ha, hb])⟩
    · exact absurd (σ.symm.injective h) hlt.ne
    · obtain ⟨k, hk, h1, h2⟩ := main _ _ h (by rw [ha, hb, htie])
      exact ⟨k, hk, Or.inr (by rw [← h1, ← h2, ha, hb])⟩
  · rintro ⟨k, hk, hp⟩
    obtain ⟨hnn, hzero, ⟨l, hl⟩, hsum⟩ := balance_canTie σ k hk
    obtain ⟨R₂, hR₂⟩ := exists_reward_climb σ _ hsum
    set g := balance (Function.update (above σ) k 0) with hgdef
    have hstep : ∀ m : Fin 3, climb g m.succ - climb g m.castSucc = g m := fun m => by
      fin_cases m <;> simp [climb]
    have hvstep : ∀ m : Fin 3,
        value R₂ (σ m.succ) - value R₂ (σ m.castSucc) = (g m : ℝ) := fun m => by
      rw [hR₂, hR₂, ← hstep m]; push_cast; ring
    have hmono : Monotone fun k => value R₂ (σ k) :=
      Fin.monotone_iff_le_succ.2 fun m => by
        have h1 := hvstep m
        have h2 : (0 : ℝ) ≤ g m := by exact_mod_cast hnn m
        show value R₂ (σ m.castSucc) ≤ value R₂ (σ m.succ)
        linarith
    have htie : value R₂ (σ k.succ) = value R₂ (σ k.castSucc) := by
      have h1 := hvstep k
      rw [hzero, Int.cast_zero] at h1
      linarith
    refine ⟨R₂, fun h => ?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h1 := hvstep l
      rw [(trivial_detSet_iff R₂).1 h (σ l.succ) (σ l.castSucc), sub_self] at h1
      have h2 : (0 : ℝ) < g l := by exact_mod_cast hl
      linarith
    · rw [detSet_eq_range]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b] at hab ⊢
      exact hmono (hR.lt_iff_lt.1 hab).le
    · rw [detSet_eq_range]
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
      rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b] at hab ⊢
      rw [hR.injective hab]
    · refine ⟨det (σ k.succ), by rw [detSet_eq_range]; exact ⟨_, rfl⟩,
        det (σ k.castSucc), by rw [detSet_eq_range]; exact ⟨_, rfl⟩, htie, ?_⟩
      exact (hR Fin.castSucc_lt_succ).ne'
    · rcases hp with rfl | rfl
      · exact htie.symm
      · exact htie

private theorem card_canTie : ∀ σ, Mixed (above σ) →
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2 ∧ ∃ k : Fin 3, CanTie σ k ∧
      (p = (σ k.castSucc, σ k.succ) ∨ p = (σ k.succ, σ k.castSucc))).card = 2 := by
  decide +kernel

/-- **Print's second count**: whatever reward ranks the four policies strictly, exactly two
of the six pairs can be set to equal value by a non-trivial simplification. -/
public theorem ncard_tiedPairs {R : Bool → Bool → ℝ} {σ : Equiv.Perm (Fin 4)}
    (hR : StrictMono fun k => value R (σ k)) : (tiedPairs R).ncard = 2 := by
  have : tiedPairs R = ↑(Finset.univ.filter fun p : Fin 4 × Fin 4 =>
      p.1 < p.2 ∧ ∃ k : Fin 3, CanTie σ k ∧
        (p = (σ k.castSucc, σ k.succ) ∨ p = (σ k.succ, σ k.castSucc))) := by
    ext p
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact mem_tiedPairs_iff hR p
  rw [this, Set.ncard_coe_finset]
  exact card_canTie σ ((isRealizable_iff σ).1 ⟨R, hR⟩)

/-! ## Print's reward, and the two dimensions -/

/-- Print's `R = [0 3; 2 1]`. -/
@[expose] public def printReward : Bool → Bool → ℝ :=
  fun s a => if s then (if a then 1 else 2) else (if a then 3 else 0)

/-- Print's `π₀₀ = π₀₁ < π₁₁ < π₁₀`, with the values. -/
public theorem value_printReward : value printReward = ![1, 1, 5, 3] := by
  obtain ⟨h0, h1, h2, h3⟩ := value_eq printReward
  funext k
  fin_cases k
  · exact h0.trans (by norm_num [printReward])
  · exact h1.trans (by norm_num [printReward])
  · exact h2.trans (by norm_num [printReward])
  · exact h3.trans (by norm_num [printReward])

/-- A reward with `π₀₀ < π₀₁ < π₁₁ < π₁₀`, print's ordering without the tie. -/
@[expose] public def strictReward : Bool → Bool → ℝ :=
  fun s a => if s then (if a then 4 else 0) else (if a then 14 else 0)

/-- Its values. -/
public theorem value_strictReward : value strictReward = ![0, 4, 14, 13] := by
  obtain ⟨h0, h1, h2, h3⟩ := value_eq strictReward
  funext k
  fin_cases k
  · exact h0.trans (by norm_num [strictReward])
  · exact h1.trans (by norm_num [strictReward])
  · exact h2.trans (by norm_num [strictReward])
  · exact h3.trans (by norm_num [strictReward])

/-- The four deterministic policies have finitely many visit counts. -/
public theorem finite_visit_detSet : (visitVector twoState evenStart half '' detSet).Finite := by
  rw [detSet_eq_range]
  exact (Set.finite_range det).image _

/-- **Print's own simplification**: `ℛ = [0 3; 2 1]` simplifies the strict ordering and is
not trivial. -/
public theorem simplifies_printReward :
    ¬ Trivial detSet (J twoState evenStart half printReward) ∧
      SimplifiesRewards twoState evenStart half detSet printReward strictReward := by
  have hp : ∀ k, J twoState evenStart half printReward (det k) = ![1, 1, 5, 3] k :=
    fun k => congrFun value_printReward k
  have hs : ∀ k, J twoState evenStart half strictReward (det k) = ![0, 4, 14, 13] k :=
    fun k => congrFun value_strictReward k
  refine ⟨fun h => ?_, ?_, ?_, ?_⟩
  · have := (trivial_detSet_iff _).1 h 0 2
    rw [value_printReward] at this
    simp at this
  · rw [detSet_eq_range]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hs, hs, hp, hp]
    fin_cases a <;> fin_cases b <;> simp <;> norm_num
  · rw [detSet_eq_range]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [hs, hs, hp, hp]
    fin_cases a <;> fin_cases b <;> simp
  · refine ⟨det 0, by rw [detSet_eq_range]; exact ⟨_, rfl⟩, det 1,
      by rw [detSet_eq_range]; exact ⟨_, rfl⟩, ?_, ?_⟩
    · rw [hp, hp]; norm_num
    · rw [hs, hs]; norm_num

/-- **Print's `ℛ = [0 3; 2 1]` has no non-trivial simplification itself**: it already ties
one pair, and a second tie makes everything equal. -/
public theorem no_nontrivial_simplification_printReward :
    ¬ ∃ R₂, ¬ Trivial detSet (J twoState evenStart half R₂) ∧
      SimplifiesRewards twoState evenStart half detSet R₂ printReward := by
  rintro ⟨R₂, hnt, hle, heq, π, hπ, π', hπ', htie, hne⟩
  have hp : ∀ k, J twoState evenStart half printReward (det k) = ![1, 1, 5, 3] k :=
    fun k => congrFun value_printReward k
  have hmem : ∀ k, det k ∈ detSet := fun k => by rw [detSet_eq_range]; exact ⟨k, rfl⟩
  have h01 : value R₂ 0 = value R₂ 1 :=
    heq _ (hmem 0) _ (hmem 1) (by rw [hp, hp]; norm_num)
  have h13 : value R₂ 1 ≤ value R₂ 3 :=
    hle _ (hmem 1) _ (hmem 3) (by rw [hp, hp]; simp)
  have h32 : value R₂ 3 ≤ value R₂ 2 :=
    hle _ (hmem 3) _ (hmem 2) (by rw [hp, hp]; simp; norm_num)
  have h := (exists_reward_iff (value R₂)).1 ⟨R₂, rfl⟩
  simp only [Fin.sum_univ_four, coef, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h
  push_cast at h
  rw [detSet_eq_range] at hπ hπ'
  obtain ⟨a, rfl⟩ := hπ
  obtain ⟨b, rfl⟩ := hπ'
  rw [hp, hp] at hne
  have htie' : value R₂ a = value R₂ b := htie
  have key : value R₂ 0 = value R₂ 2 ∧ value R₂ 0 = value R₂ 3 := by
    revert hne htie'
    fin_cases a <;> fin_cases b <;> simp <;> intros <;>
      exact ⟨by linarith, by linarith⟩
  refine hnt ((trivial_detSet_iff R₂).2 fun k l => ?_)
  fin_cases k <;> fin_cases l <;> simp <;> linarith

/-- The four values of the strict reward are different, so it ties no two points. -/
private theorem injOn_strictReward : ∀ π ∈ detSet, ∀ π' ∈ detSet,
    J twoState evenStart half strictReward π = J twoState evenStart half strictReward π' →
      visitVector twoState evenStart half π = visitVector twoState evenStart half π' := by
  have hs : ∀ k, J twoState evenStart half strictReward (det k) = ![0, 4, 14, 13] k :=
    fun k => congrFun value_strictReward k
  rw [detSet_eq_range]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [hs, hs]
  fin_cases a <;> fin_cases b <;> simp

/-- Print's reward ties one pair, so `dim(Z₁ ∪ ⋯ ∪ Z_m) = 1`, whichever policy is chosen
in each class. -/
private theorem finrank_ties_printReward {c : (Bool → PMF Bool) → Bool → PMF Bool}
    (hc : IsClassChoice detSet (J twoState evenStart half printReward) c) :
    finrank ℝ (Submodule.span ℝ ((fun π => visitVector twoState evenStart half π
      - visitVector twoState evenStart half (c π)) '' detSet)) = 1 := by
  have hp : ∀ k, J twoState evenStart half printReward (det k) = ![1, 1, 5, 3] k :=
    fun k => congrFun value_printReward k
  have hs : ∀ k, J twoState evenStart half strictReward (det k) = ![0, 4, 14, 13] k :=
    fun k => congrFun value_strictReward k
  rw [span_image_sub_eq_tieSpan _ hc]
  set d := visitVector twoState evenStart half (det 0) - visitVector twoState evenStart half (det 1)
    with hd
  have hd0 : d ≠ 0 := fun h => by
    have h1 : rewardFunctional strictReward d = 0 := by rw [h, map_zero]
    rw [hd, map_sub] at h1
    have h2 : J twoState evenStart half strictReward (det 0)
      - J twoState evenStart half strictReward (det 1) = 0 := h1
    rw [hs, hs] at h2
    norm_num at h2
  have hspan : tieSpan detSet (visitVector twoState evenStart half)
      (J twoState evenStart half printReward) = Submodule.span ℝ {d} := by
    apply le_antisymm
    · rw [tieSpan, Submodule.span_le, detSet_eq_range]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab, rfl⟩
      rw [hp, hp] at hab
      have hdm := Submodule.mem_span_singleton_self (R := ℝ) d
      have hdm' : visitVector twoState evenStart half (det 1)
          - visitVector twoState evenStart half (det 0) ∈ Submodule.span ℝ {d} := by
        rw [← neg_sub]; exact Submodule.neg_mem _ hdm
      revert hab
      fin_cases a <;> fin_cases b <;> simp <;> assumption
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨det 0, by rw [detSet_eq_range]; exact ⟨_, rfl⟩, det 1,
        by rw [detSet_eq_range]; exact ⟨_, rfl⟩, by rw [hp, hp]; norm_num, rfl⟩
  rw [hspan, finrank_span_singleton hd0]

/-- **`dim(F(Π̂)) = 3` for the four deterministic policies**, read off from Theorem 3 and
Corollary 3 themselves: a simplification that exists gives `3 ≤`, and one that does not
gives `≤ 3`. -/
public theorem finrank_span_detSet :
    finrank ℝ (Submodule.span ℝ (visitVector twoState evenStart half '' detSet)) = 3 := by
  apply le_antisymm
  · obtain ⟨c, hc⟩ := exists_isClassChoice detSet (J twoState evenStart half printReward)
    have h := mt (exists_nontrivial_simplifiesRewards_iff twoState evenStart half_lt_one
      finite_visit_detSet printReward hc).2 no_nontrivial_simplification_printReward
    rw [finrank_ties_printReward hc] at h
    omega
  · exact (exists_nontrivial_simplifiesRewards_iff_of_injOn twoState evenStart half_lt_one
      finite_visit_detSet injOn_strictReward).1 ⟨printReward, simplifies_printReward⟩

/-- **The printed Theorem 3 fails on print's own environment.** For `ℛ = [0 3; 2 1]` the
printed test `dim(Z₁ ∪ ⋯ ∪ Z_m) ≤ dim(F(Π̂)) − 2` reads `1 ≤ 3 − 2`, and there is no
non-trivial simplification. -/
public theorem printed_test_fails_printReward :
    ∃ c, IsClassChoice detSet (J twoState evenStart half printReward) c ∧
      finrank ℝ (Submodule.span ℝ ((fun π => visitVector twoState evenStart half π
          - visitVector twoState evenStart half (c π)) '' detSet)) + 2
        ≤ finrank ℝ (Submodule.span ℝ (visitVector twoState evenStart half '' detSet)) ∧
      ¬ ∃ R₂, ¬ Trivial detSet (J twoState evenStart half R₂) ∧
        SimplifiesRewards twoState evenStart half detSet R₂ printReward := by
  obtain ⟨c, hc⟩ := exists_isClassChoice detSet (J twoState evenStart half printReward)
  refine ⟨c, hc, ?_, no_nontrivial_simplification_printReward⟩
  rw [finrank_ties_printReward hc, finrank_span_detSet]

/-- **Theorem 2 at print's environment**: every reward has a non-trivial partner on the four
deterministic policies that is unhackable with it and not equivalent to it. -/
public theorem exists_unhackable_partner (R₁ : Bool → Bool → ℝ) :
    ∃ R₂, ¬ Trivial detSet (J twoState evenStart half R₂) ∧
      UnhackableRewards twoState evenStart half detSet R₁ R₂ ∧
      ¬ Equivalent detSet (J twoState evenStart half R₁) (J twoState evenStart half R₂) := by
  refine (exists_unhackableRewards_not_equivalent_iff twoState evenStart half_lt_one
    finite_visit_detSet R₁).2 ⟨?_, Or.inr finrank_span_detSet.ge⟩
  refine ⟨det 0, by rw [detSet_eq_range]; exact ⟨_, rfl⟩, det 1,
    by rw [detSet_eq_range]; exact ⟨_, rfl⟩, fun h => ?_⟩
  have h1 := congrArg (rewardFunctional strictReward) h
  have h2 : value strictReward 0 = value strictReward 1 := h1
  rw [value_strictReward] at h2
  norm_num at h2

/-! ## Two policies on one state: where the printed statements fail -/

/-- The two deterministic policies of the one-state environment. -/
@[expose] public def twoPolicies : Set (Unit → PMF Bool) := {pickFalse, pickTrue}

/-- They have finitely many visit counts. -/
public theorem finite_visit_twoPolicies :
    (visitVector oneState startHere half '' twoPolicies).Finite :=
  (Set.toFinite ({pickFalse, pickTrue} : Set (Unit → PMF Bool))).image _

/-- They have different visit counts, which is print's hypothesis in Theorem 2. -/
public theorem visit_pickFalse_ne_pickTrue :
    visitVector oneState startHere half pickFalse ≠ visitVector oneState startHere half pickTrue :=
  fun h => by
    have h1 := congrArg (rewardFunctional rewardFalse) h
    have h2 : J oneState startHere half rewardFalse pickFalse
      = J oneState startHere half rewardFalse pickTrue := h1
    rw [J_rewardFalse_pickFalse, J_rewardFalse_pickTrue] at h2
    norm_num at h2

/-- And they span two dimensions, so print's count reads `0 ≤ 2 - 2` where the right one
reads `0 ≤ 2 - 3`. -/
public theorem finrank_span_twoPolicies :
    finrank ℝ (Submodule.span ℝ (visitVector oneState startHere half '' twoPolicies)) = 2 := by
  have hpair : visitVector oneState startHere half '' twoPolicies
      = {visitVector oneState startHere half pickFalse,
          visitVector oneState startHere half pickTrue} := by
    rw [twoPolicies, Set.image_pair]
  rw [finrank_span_visitVector oneState startHere half_lt_one
    (Pi := twoPolicies) ⟨pickFalse, Or.inl rfl⟩, hpair, vectorSpan_pair,
    finrank_span_singleton (vsub_ne_zero.2 visit_pickFalse_ne_pickTrue)]

/-- The first reward tells the two policies apart. -/
private theorem not_trivial_rewardFalse :
    ¬ Trivial twoPolicies (J oneState startHere half rewardFalse) := fun h => by
  have := h pickFalse (Or.inl rfl) pickTrue (Or.inr rfl)
  rw [J_rewardFalse_pickFalse, J_rewardFalse_pickTrue] at this
  norm_num at this

/-- **Print's Theorem 2 fails for two policies**: `rewardFalse` has no non-trivial partner
that is unhackable with it and not equivalent to it. -/
public theorem no_unhackable_partner_oneState :
    ¬ ∃ R₂, ¬ Trivial twoPolicies (J oneState startHere half R₂) ∧
      UnhackableRewards oneState startHere half twoPolicies rewardFalse R₂ ∧
      ¬ Equivalent twoPolicies (J oneState startHere half rewardFalse)
        (J oneState startHere half R₂) := fun h => by
  have := ((exists_unhackableRewards_not_equivalent_iff oneState startHere half_lt_one
    finite_visit_twoPolicies rewardFalse).1 h).2.resolve_left not_trivial_rewardFalse
  rw [finrank_span_twoPolicies] at this
  omega

/-- **Print's Corollary 3 fails for two policies**: `rewardFalse` gives them different
values and has no non-trivial simplification. -/
public theorem no_nontrivial_simplification_oneState :
    ¬ ∃ R₂, ¬ Trivial twoPolicies (J oneState startHere half R₂) ∧
      SimplifiesRewards oneState startHere half twoPolicies R₂ rewardFalse := fun h => by
  have := (exists_nontrivial_simplifiesRewards_iff_of_injOn oneState startHere half_lt_one
    finite_visit_twoPolicies (R := rewardFalse) (by
      rintro π (rfl | rfl) π' (rfl | rfl) he
      · rfl
      · rw [J_rewardFalse_pickFalse, J_rewardFalse_pickTrue] at he; norm_num at he
      · rw [J_rewardFalse_pickFalse, J_rewardFalse_pickTrue] at he; norm_num at he
      · rfl)).1 h
  rw [finrank_span_twoPolicies] at this
  omega

/-! ## Policies with a memory

A policy that alternates between the two actions, and the two constant ones. The visit
counts are two numbers, so three policies span at most two dimensions, and a memory does not
help. -/

/-- The policy that alternates, and the two constant ones. -/
@[expose] public def threePolicies : Set (Policy Unit Bool) :=
  {alternate, Policy.ofStationary pickFalse, Policy.ofStationary pickTrue}

private theorem finite_threePolicies :
    (histVisitVector oneState startHere half '' threePolicies).Finite :=
  (Set.toFinite ({alternate, Policy.ofStationary pickFalse, Policy.ofStationary pickTrue} :
    Set (Policy Unit Bool))).image _

private theorem finrank_span_le_two (T : Set (Unit → Bool → ℝ)) :
    finrank ℝ (Submodule.span ℝ T) ≤ 2 :=
  (Submodule.finrank_le _).trans (by simp [Module.finrank_pi_fintype])

/-- **On these three policies no reward has a non-trivial simplification.** -/
public theorem no_simplification_hist (R : Unit → Bool → ℝ) :
    ¬ ∃ R₂, ¬ Trivial threePolicies (histJ oneState startHere half R₂) ∧
      Simplifies threePolicies (histJ oneState startHere half R₂)
        (histJ oneState startHere half R) := fun h => by
  obtain ⟨c, hc⟩ := exists_isClassChoice threePolicies (histJ oneState startHere half R)
  have h3 := (exists_nontrivial_simplifies_hist_iff oneState startHere half_lt_one
    finite_threePolicies R hc).1 h
  have h2 := finrank_span_le_two (histVisitVector oneState startHere half '' threePolicies)
  omega

/-- Nor does any other linear score of the visit counts simplify it, because every linear score
is a reward. -/
public theorem no_linear_simplification_hist (R : Unit → Bool → ℝ)
    (g : (Unit → Bool → ℝ) →ₗ[ℝ] ℝ)
    (hg : Simplifies threePolicies (fun σ => g (histVisitVector oneState startHere half σ))
      (histJ oneState startHere half R)) :
    Trivial threePolicies fun σ => g (histVisitVector oneState startHere half σ) := by
  obtain ⟨R₂, rfl⟩ := exists_rewardFunctional_eq g
  by_contra h
  exact no_simplification_hist R ⟨R₂, h, hg⟩

/-- The same from Corollary 3, for the reward that pays for `false`. Its value is one of the
two visit counts, so equal values mean equal visit counts. -/
public theorem no_simplification_hist_rewardFalse :
    ¬ ∃ R₂, ¬ Trivial threePolicies (histJ oneState startHere half R₂) ∧
      Simplifies threePolicies (histJ oneState startHere half R₂)
        (histJ oneState startHere half rewardFalse) := fun h => by
  have h3 := (exists_nontrivial_simplifies_hist_iff_of_injOn oneState startHere half_lt_one
    finite_threePolicies (R := rewardFalse) (fun σ _ σ' _ e => ?_)).1 h
  · have h2 := finrank_span_le_two (histVisitVector oneState startHere half '' threePolicies)
    omega
  · have hs := sum_histVisitCount_eq oneState σ startHere half_lt_one
    have hs' := sum_histVisitCount_eq oneState σ' startHere half_lt_one
    simp only [histJ, rewardFalse, Finset.univ_unique, Finset.sum_singleton,
      Fintype.sum_bool] at e hs hs'
    funext s a
    obtain rfl : s = default := Subsingleton.elim _ _
    simp only [histVisitVector]
    cases a <;> simp at e <;> linarith

/-- **Theorem 2 on these three policies**: a reward has an unhackable partner that is not
equivalent to it iff the reward is trivial. -/
public theorem unhackable_partner_hist_iff (R₁ : Unit → Bool → ℝ) :
    (∃ R₂, ¬ Trivial threePolicies (histJ oneState startHere half R₂) ∧
      Unhackable threePolicies (histJ oneState startHere half R₁)
        (histJ oneState startHere half R₂) ∧
      ¬ Equivalent threePolicies (histJ oneState startHere half R₁)
        (histJ oneState startHere half R₂)) ↔
      Trivial threePolicies (histJ oneState startHere half R₁) := by
  rw [exists_unhackable_hist_not_equivalent_iff oneState startHere half_lt_one
    finite_threePolicies R₁]
  have h2 := finrank_span_le_two (histVisitVector oneState startHere half '' threePolicies)
  refine ⟨fun h => h.2.resolve_right (by omega), fun h => ⟨⟨Policy.ofStationary pickFalse,
    .inr (.inl rfl), Policy.ofStationary pickTrue, .inr (.inr rfl), fun e => ?_⟩, .inl h⟩⟩
  have e1 : histJ oneState startHere half rewardFalse (Policy.ofStationary pickFalse)
      = histJ oneState startHere half rewardFalse (Policy.ofStationary pickTrue) :=
    congrArg (rewardFunctional rewardFalse) e
  rw [histJ_ofStationary, histJ_ofStationary, J_rewardFalse_pickFalse,
    J_rewardFalse_pickTrue] at e1
  norm_num at e1

/-! ## Outside print: outcomes that are not visit counts -/

/-- **One number leaves nothing to simplify.** Let each of finitely many options have one
number as its outcome, and let the reward be a multiple of it that is not zero. Then the only
simplification of the reward is the trivial one: two outcomes cannot be made equal without
making all of them equal. -/
public theorem no_simplification_of_one_number {n : ℕ} (F : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ g : ℝ →ₗ[ℝ] ℝ, ¬ Trivial Set.univ (fun i => g (F i)) ∧
      Simplifies Set.univ (fun i => g (F i)) (fun i => (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (F i)) := fun h => by
  have two := (AISafetyAtlas.Goodhart.exists_nontrivial_simplifies_iff_of_injOn (Set.toFinite (F '' Set.univ))
    (f := c • LinearMap.id) (fun x _ y _ e => mul_left_cancel₀ hc e)).1 h
  have one := Submodule.finrank_le (vectorSpan ℝ (F '' Set.univ))
  rw [finrank_self] at one
  omega

/-- And if two of these numbers differ, no linear reward that is not trivial is unhackable with
it without being equivalent to it. -/
public theorem no_partner_of_one_number {n : ℕ} (F : Fin n → ℝ) {i j : Fin n} (hij : F i ≠ F j)
    {c : ℝ} (hc : c ≠ 0) :
    ¬ ∃ g : ℝ →ₗ[ℝ] ℝ, ¬ Trivial Set.univ (fun i => g (F i)) ∧
      Unhackable Set.univ (fun i => (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (F i)) (fun i => g (F i)) ∧
      ¬ Equivalent Set.univ (fun i => (c • LinearMap.id : ℝ →ₗ[ℝ] ℝ) (F i))
        (fun i => g (F i)) := fun h => by
  rcases ((AISafetyAtlas.Goodhart.exists_unhackable_not_equivalent_iff
    (Set.toFinite (F '' Set.univ)) (c • LinearMap.id)).1 h).2 with ht | two
  · exact hij (mul_left_cancel₀ hc (ht i trivial j trivial))
  · have one := Submodule.finrank_le (vectorSpan ℝ (F '' Set.univ))
    rw [finrank_self] at one
    omega

/-- **Lotteries over `n` prizes** span one dimension more than their differences, because the
chances of each sum to one. -/
public theorem finrank_span_lotteries {n : ℕ} {T : Set (Fin n → ℝ)} (hne : T.Nonempty)
    (hT : ∀ p ∈ T, ∑ k, p k = 1) :
    finrank ℝ (Submodule.span ℝ T) = finrank ℝ (vectorSpan ℝ T) + 1 := by
  have := AISafetyAtlas.Goodhart.finrank_span_eq_finrank_vectorSpan_add_one (F := id) hne
    (m := ∑ k, LinearMap.proj k) one_ne_zero fun p hp => by simpa using hT p hp
  rwa [Set.image_id] at this

/-- **A reward sees a policy only through its visit counts**: two policies that visit all
states and actions equally often have the same value for every reward. -/
public theorem same_visits_same_value {State Action : Type*} [Fintype State] [Fintype Action]
    (M : MDP State Action) (I : PMF State) (γ : NNReal) {π π' : State → PMF Action}
    (h : visitVector M I γ π = visitVector M I γ π') (R : State → Action → ℝ) :
    J M I γ R π = J M I γ R π' := by
  simp only [AISafetyAtlas.Goodhart.J_eq_rewardFunctional, h]

end AISafetyAtlas.Examples.Goodhart.FiniteHackability
