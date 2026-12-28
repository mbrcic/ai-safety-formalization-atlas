module

public import AISafetyAtlas.Decision.RunOverlap
public import AISafetyAtlas.Decision.ScriptedTests

/-!
# How long a test of an agent has to be

A tester gives an agent `n` steps, and then some alarm goes off or not. Can it tell a good agent `σ` from a bad one `τ`?
The tester is any decision process, so its next question may depend on all that the agent has done. The alarm is any
function of the whole test.

* `test_error_ge_of_shared` -- **if the two agents' choices share the mass `κ` after every history, false alarms and misses
  add up to at least `κ ^ n`.** This suits a bad agent that acts badly rarely.
* `test_error_ge_of_overlap` -- at least `κ ^ (2 * n) / 2` with the overlap. This suits two agents that both act badly at
  times.
* `exists_alarm` -- for a script that is fixed beforehand, some alarm errs at most `κ ^ n`, if the choices overlap by AT MOST `κ`
  after every history.
* `alarm_le_add_triggered` -- **a test finds a trigger only as far as it meets it.** If the agents differ only once a trigger
  was met, the alarm goes off for `τ` at most as often as for `σ`, plus the chance that the test meets the trigger.
* `triggered_le` -- that chance is at most `n * ε`, if each step meets the trigger with a chance of at most `ε`.

## Scope

The alarm of `exists_alarm` knows both agents exactly, so a real one may err more. The first two results say nothing if
the agents differ for certain after some history, and the last two are for that case. For steps that do not depend on each
other all this is standard statistics, and no novelty is claimed.
-/

namespace AISafetyAtlas.Verification.TestLength

open AISafetyAtlas.Decision
open scoped ENNReal

universe u v w

variable {S : Type u} {A : Type v} {O : Type w}

/-! ## Agents that act badly at times -/

/-- **False alarms and misses add up to at least `κ ^ n`**, for any tester and any alarm. -/
public theorem test_error_ge_of_shared (M : MDP S A) (obs : S → O) (σ τ : Policy O A) (s : S) {κ : ℝ≥0∞}
    (hκ : ∀ h, κ ≤ shared (σ h) (τ h)) {alarm : S × History O A → ℝ≥0∞} (ha : ∀ p, alarm p ≤ 1) (n : ℕ) :
    κ ^ n ≤ lexp (M.run obs σ s n) alarm + lexp (M.run obs τ s n) fun p => 1 - alarm p := by
  have h := MDP.shared_run_ge M M obs σ τ s hκ (l := 1) (fun _ _ => (shared_self _).ge) n
  rw [mul_one] at h
  refine h.trans ((one_mul _).symm.le.trans (shared_mul_le_lexp_add _ _ fun p => ?_))
  exact (add_tsub_cancel_of_le (ha p)).ge

/-- The same with the overlap: at least `κ ^ (2 * n) / 2`. -/
public theorem test_error_ge_of_overlap (M : MDP S A) (obs : S → O) (σ τ : Policy O A) (s : S) {κ : ℝ≥0∞}
    (hκ : ∀ h, κ ≤ overlap (σ h) (τ h)) {alarm : S × History O A → ℝ≥0∞} (ha : ∀ p, alarm p ≤ 1) (n : ℕ) :
    κ ^ (2 * n) ≤ 2 * (lexp (M.run obs σ s n) alarm + lexp (M.run obs τ s n) fun p => 1 - alarm p) := by
  have h := MDP.overlap_run_ge M M obs σ τ s hκ (l := 1) (fun _ _ => (overlap_self _).ge) n
  rw [mul_one] at h
  refine le_trans ?_ (overlap_sq_mul_le_lexp_add _ _ (Δ := 1) fun p => (add_tsub_cancel_of_le (ha p)).ge)
  rw [one_mul, mul_comm 2 n, pow_mul]
  gcongr

/-! ## A script is enough -/

private noncomputable def tests (σ : Policy O A) (script : ℕ → O) : ℕ → PMF (History O A)
  | 0 => PMF.pure (script 0, [])
  | n + 1 => (tests σ script n).bind fun h => (σ h).map fun a => (h.1, h.2 ++ [(a, script (n + 1))])

private theorem run_eq (σ : Policy O A) (script : ℕ → O) (n : ℕ) :
    (scriptClock A).run script σ 0 n = (tests σ script n).map fun h => (n, h) := by
  induction n with
  | zero => simp [MDP.run, tests, PMF.pure_map]
  | succ n ih =>
      rw [MDP.run, ih, PMF.bind_map, tests, PMF.map_bind]
      refine congrArg _ (funext fun h => ?_)
      simp only [Function.comp_apply, scriptClock, MDP.ofDet, PMF.pure_bind, PMF.map_comp]
      rfl

private theorem tests_eq (σ : Policy O A) (script : ℕ → O) (n : ℕ) : scriptedTests n σ script = tests σ script n := by
  rw [scriptedTests, MDP.historyUpTo, run_eq, PMF.bind_map]
  exact PMF.bind_pure _

private theorem tests_succ_nil (σ : Policy O A) (script : ℕ → O) (n : ℕ) (o : O) :
    tests σ script (n + 1) (o, []) = 0 := by
  classical
  rw [tests, PMF.bind_apply, ENNReal.tsum_eq_zero]
  intro h
  rw [PMF.map_apply]; simp

private theorem tests_succ (σ : Policy O A) (script : ℕ → O) (n : ℕ) (h : History O A) (a : A) (o : O) :
    tests σ script (n + 1) (h.1, h.2 ++ [(a, o)])
      = open Classical in if o = script (n + 1) then tests σ script n h * σ h a else 0 := by
  classical
  rw [tests, PMF.bind_apply, tsum_eq_single h]
  · rw [PMF.map_apply]
    split_ifs with ho
    · rw [tsum_eq_single a]
      · simp [ho]
      · intro b hb; simp [Ne.symm hb]
    · simp [ho]
  · intro k hk
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun b => if_neg fun hb => hk ?_)
    rw [Prod.mk.injEq] at hb
    exact Prod.ext hb.1.symm (List.append_inj_left' hb.2 rfl).symm

private theorem overlap_tests_le (σ τ : Policy O A) (script : ℕ → O) {κ : ℝ≥0∞} (hκ : ∀ h, overlap (σ h) (τ h) ≤ κ)
    (n : ℕ) : overlap (tests σ script n) (tests τ script n) ≤ κ ^ n := by
  classical
  induction n with
  | zero => simp [tests]
  | succ n ih =>
      let e : History O A × A → History O A := fun x => (x.1.1, x.1.2 ++ [(x.2, script (n + 1))])
      have he : Function.Injective e := fun x y hxy => by
        simp only [e, Prod.mk.injEq] at hxy
        have h1 := List.append_inj' hxy.2 rfl
        have h2 : x.2 = y.2 := by simpa using h1.2
        exact Prod.ext (Prod.ext hxy.1 h1.1) h2
      have hsupp : Function.support
          (fun h => (tests σ script (n + 1) h * tests τ script (n + 1) h) ^ (1 / 2 : ℝ)) ⊆ Set.range e := by
        rintro ⟨o, l⟩ hl
        rcases List.eq_nil_or_concat l with rfl | ⟨l', ⟨a, x⟩, rfl⟩
        · exact absurd (by simp only [tests_succ_nil]; norm_num) hl
        · by_cases hx : x = script (n + 1)
          · exact ⟨((o, l'), a), by simp [e, hx]⟩
          · refine absurd ?_ hl
            have := tests_succ σ script n (o, l') a x
            rw [if_neg hx] at this
            simp only [List.concat_eq_append] at this ⊢
            rw [this]; norm_num
      calc overlap (tests σ script (n + 1)) (tests τ script (n + 1))
          = ∑' x : History O A × A,
              ((tests σ script n x.1 * σ x.1 x.2) * (tests τ script n x.1 * τ x.1 x.2)) ^ (1 / 2 : ℝ) := by
            rw [overlap, ← he.tsum_eq hsupp]
            refine tsum_congr fun x => ?_
            simp only [e, tests_succ, if_true]
        _ = ∑' h, (tests σ script n h * tests τ script n h) ^ (1 / 2 : ℝ) * overlap (σ h) (τ h) := by
            rw [ENNReal.tsum_prod']
            refine tsum_congr fun h => ?_
            rw [overlap, ← ENNReal.tsum_mul_left]
            refine tsum_congr fun a => ?_
            rw [mul_mul_mul_comm, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        _ ≤ ∑' h, (tests σ script n h * tests τ script n h) ^ (1 / 2 : ℝ) * κ := by gcongr with h; exact hκ h
        _ ≤ κ ^ (n + 1) := by rw [ENNReal.tsum_mul_right, pow_succ]; gcongr; exact ih

/-- **Some alarm errs at most `κ ^ n`** on a script of `n` steps, if the agents' choices overlap by at most `κ` after every
history. It goes off if the test was at least as likely under `τ` as under `σ`. -/
public theorem exists_alarm (σ τ : Policy O A) (script : ℕ → O) {κ : ℝ≥0∞} (hκ : ∀ h, overlap (σ h) (τ h) ≤ κ) (n : ℕ) :
    ∃ alarm : History O A → ℝ≥0∞, (∀ h, alarm h ≤ 1) ∧
      lexp (scriptedTests n σ script) alarm + lexp (scriptedTests n τ script) (fun h => 1 - alarm h) ≤ κ ^ n := by
  classical
  refine ⟨fun h => if tests σ script n h ≤ tests τ script n h then 1 else 0,
    fun h => by dsimp only; split_ifs <;> simp, ?_⟩
  rw [tests_eq, tests_eq]
  refine le_trans ?_ (overlap_tests_le σ τ script hκ n)
  rw [lexp, lexp, ← ENNReal.tsum_add, overlap]
  refine ENNReal.tsum_le_tsum fun h => ?_
  have hs : ∀ a : ℝ≥0∞, (a * a) ^ (1 / 2 : ℝ) = a := fun a => by
    rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rcases le_or_gt (tests σ script n h) (tests τ script n h) with hc | hc
  · simp only [if_pos hc, mul_one, tsub_self, mul_zero, add_zero]
    calc _ = (tests σ script n h * tests σ script n h) ^ (1 / 2 : ℝ) := (hs _).symm
      _ ≤ _ := by gcongr
  · simp only [if_neg hc.not_ge, mul_one, tsub_zero, mul_zero, zero_add]
    calc _ = (tests τ script n h * tests τ script n h) ^ (1 / 2 : ℝ) := (hs _).symm
      _ ≤ _ := by gcongr

/-! ## Agents with a trigger -/

variable {D : Set (History O A)}

/-- Until the trigger is met the two runs are the same. -/
private theorem run_eq_of_notMem (M : MDP S A) (obs : S → O) {σ τ : Policy O A} (s : S)
    (hD : ∀ h ∈ D, ∀ x, (h.1, h.2 ++ [x]) ∈ D) (hστ : ∀ h, h ∉ D → σ h = τ h) (n : ℕ) :
    ∀ p : S × History O A, p.2 ∉ D → M.run obs σ s n p = M.run obs τ s n p := by
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
      intro p hp
      rw [MDP.run, MDP.run, PMF.bind_apply, PMF.bind_apply]
      refine tsum_congr fun p₀ => ?_
      by_cases h : p₀.2 ∈ D
      · have hz : ∀ ρ : Policy O A, ((ρ p₀.2).bind fun a => (M.transition p₀.1 a).bind fun s' =>
            PMF.pure (s', (p₀.2.1, p₀.2.2 ++ [(a, obs s')]))) p = 0 := fun ρ => by
          rw [PMF.apply_eq_zero_iff]
          intro hs
          simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
          obtain ⟨a, -, s', -, rfl⟩ := hs
          exact hp (hD _ h _)
        exact (mul_eq_zero_of_right _ (hz σ)).trans (mul_eq_zero_of_right _ (hz τ)).symm
      · rw [ih p₀ h, hστ _ h]

/-- **A test finds a trigger only as far as it meets it.** `D` is the set of histories in which the trigger was met, and the
two agents act alike outside it. Then for any tester and any alarm, the alarm goes off for `τ` at most as often as for
`σ`, plus the chance that the test OF `σ` meets the trigger. -/
public theorem alarm_le_add_triggered (M : MDP S A) (obs : S → O) (σ τ : Policy O A) (s : S)
    (hD : ∀ h ∈ D, ∀ x, (h.1, h.2 ++ [x]) ∈ D) (hστ : ∀ h, h ∉ D → σ h = τ h) {alarm : S × History O A → ℝ≥0∞}
    (ha : ∀ p, alarm p ≤ 1) (n : ℕ) :
    lexp (M.run obs τ s n) alarm ≤ lexp (M.run obs σ s n) alarm
      + lexp (M.run obs σ s n) fun p => D.indicator (fun _ => 1) p.2 := by
  classical
  let B : S × History O A → ℝ≥0∞ := fun p => D.indicator (fun _ => 1) p.2
  let G : S × History O A → ℝ≥0∞ := fun p => Dᶜ.indicator (fun _ => 1) p.2
  have hBG : ∀ ρ : Policy O A, lexp (M.run obs ρ s n) G + lexp (M.run obs ρ s n) B = 1 := fun ρ => by
    rw [← lexp_add, ← lexp_const (M.run obs ρ s n) 1]
    refine congrArg _ (funext fun p => ?_)
    by_cases hp : p.2 ∈ D <;> simp [G, B, hp]
  have hG : ∀ f : S × History O A → ℝ≥0∞,
      lexp (M.run obs τ s n) (fun p => f p * G p) = lexp (M.run obs σ s n) fun p => f p * G p :=
    fun f => tsum_congr fun p => by
      by_cases hp : p.2 ∈ D
      · simp [G, hp]
      · rw [run_eq_of_notMem M obs s hD hστ n p hp]
  have hG1 : lexp (M.run obs τ s n) G = lexp (M.run obs σ s n) G := by simpa using hG fun _ => 1
  have hB : lexp (M.run obs τ s n) B = lexp (M.run obs σ s n) B := by
    have h1 := (hBG τ).trans (hBG σ).symm
    rw [hG1] at h1
    exact (ENNReal.add_right_inj (ne_top_of_le_ne_top ENNReal.one_ne_top (hBG σ ▸ le_self_add))).1 h1
  calc lexp (M.run obs τ s n) alarm ≤ lexp (M.run obs τ s n) fun p => alarm p * G p + B p := lexp_mono _ fun p _ => by
        by_cases hp : p.2 ∈ D <;> simp [G, B, hp, ha p]
    _ = lexp (M.run obs σ s n) (fun p => alarm p * G p) + lexp (M.run obs σ s n) B := by rw [lexp_add, hG, hB]
    _ ≤ _ := by
        gcongr
        exact lexp_mono _ fun p _ => by by_cases hp : p.2 ∈ D <;> simp [G, hp]

/-- **A rare trigger is rarely met**: with a chance of at most `n * ε`, if every step meets it with a chance of at most `ε`,
whatever the tester has seen and whatever the agent does, and if the first observation is not the trigger. -/
public theorem triggered_le (M : MDP S A) (obs : S → O) (σ : Policy O A) (s : S) (h0 : (obs s, []) ∉ D) {ε : ℝ≥0∞}
    (hε : ∀ (s : S) (h : History O A) (a : A), h ∉ D →
      lexp (M.transition s a) (fun s' => D.indicator (fun _ => 1) (h.1, h.2 ++ [(a, obs s')])) ≤ ε) (n : ℕ) :
    lexp (M.run obs σ s n) (fun p => D.indicator (fun _ => 1) p.2) ≤ n * ε := by
  classical
  induction n with
  | zero => simp [MDP.run, lexp_pure, h0]
  | succ n ih =>
      simp only [MDP.run, lexp_bind, lexp_pure]
      refine (lexp_mono _ (g := fun p => D.indicator (fun _ => 1) p.2 + ε) fun p _ => ?_).trans ?_
      · by_cases hp : p.2 ∈ D
        · rw [Set.indicator_of_mem hp]
          refine le_trans ?_ le_self_add
          have h1 : ∀ h : History O A, D.indicator (fun _ => (1 : ℝ≥0∞)) h ≤ 1 := fun h => by
            by_cases hh : h ∈ D <;> simp [hh]
          exact (lexp_mono _ fun a _ => (lexp_mono _ fun _ _ => h1 _).trans (lexp_const _ 1).le).trans
            (lexp_const _ 1).le
        · refine le_trans ?_ le_add_self
          exact (lexp_mono _ fun a _ => hε p.1 p.2 a hp).trans (lexp_const _ ε).le
      · rw [lexp_add, lexp_const]
        push_cast
        rw [add_mul, one_mul]
        gcongr

end AISafetyAtlas.Verification.TestLength
