module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic

/-!
# Which AI agent should a person look at next?

One person oversees several AI agents and can look at one of them in each time slot. Agent `i` has to be looked at at least once in every `a i` slots in a row. The *load* is `∑ 1 / a i`,
the share of the person's time that is needed at least. The *wait* of an agent is the number of slots since the last look at it. A rule fails if some wait gets longer than its interval.

* `habits_fail` -- **two common habits fail, however small the load is:** "always the agent whose deadline is nearest" and "always the agent that has waited longest". One agent that needs
  many looks and enough others that need few make them fail. It takes many agents: "longest wait" goes round the agents in turn, so it fails only if there are more agents than slots in
  the shortest interval.
* `half_rule` -- **a rule that is safe up to half of the time:** never spend a needed look on an agent before half of its interval is over. Among the others take the one with the nearest
  deadline. If there is none, the slot is free, also for an alarm or an extra look. With a load of at most 1/2 this never fails.
* `half_limit` -- the limit 1/2 cannot be raised for this rule: the intervals 2, M, M have a load of `1/2 + 2/M`, and the rule fails.
* `relative_wait` -- **the simplest rule:** look at the agent with the largest wait divided by its interval. With a load of at most 1/4 this never fails.
* `overload`, `two_three` -- **limits for every plan:** none exists for a load above 1, and none for the intervals 2, 3 and M, whatever M is. `full_load`: a load of exactly 1 is possible if
  the intervals fit together, such as 2, 4, 4.
* `can_follow` -- each of the two rules can always be followed, so the theorems are not empty.

So a program that sorts many agents for a person by deadline or by waiting time can let one slip although there is plenty of time. Sort by wait divided by interval, or do not show an agent
before half of its interval has passed.

## Scope

* A look takes one slot, for every agent, and switching costs nothing. Looks of different length change the picture: the slot then has to be as long as the longest look, or long looks have
  to be split.
* The intervals `a i` must be known. An agent that gets into trouble earlier is not covered. An agent that knows the plan can act just after a look.
* **The group is fixed, and starts fresh.** If agents leave right after a look and new ones take over their share at once, a load of at most 1/2 in each slot is not enough for the half rule.
* All ties are allowed in all rules.
* 1/2 and 1/4 are what is proved for these two rules. **Some plan exists for each load up to 5/6** (Kawamura, see below); this is not proved here, and the plan has to be searched for.
* `half_rule` and `relative_wait` start with agents that were all just looked at. From other waits an agent can slip at once, for example if two are due in the same slot.

## Provenance

The two safe rules are theorems of J. Kuszmaul, *Bamboo trimming revisited: simple algorithms can do well too* (arXiv:2201.07350), there for bamboos that grow and are cut. The use for
oversight and the example of `habits_fail` were made here. The question whether some plan exists is known as pinwheel scheduling. The intervals 2, 3 and M are its usual
example without a plan, and A. Kawamura, *Proof of the density threshold conjecture for pinwheel scheduling* (STOC 2024), shows that a load of at most 5/6 is always enough. No novelty is
claimed.
-/


open Finset

namespace AISafetyAtlas.Oversight.NextLook

variable {ι : Type} [DecidableEq ι]

/-- The wait of agent `i` at slot `t`, if `l s` is the agent looked at in slot `s`: the number of slots since the last look. All agents start fresh, as if they had been looked at just before. -/
@[expose] public def wait (l : ℕ → Option ι) : ℕ → ι → ℕ
  | 0, _ => 1
  | t + 1, i => if l t = some i then 1 else wait l t i + 1

/-- Some agent waits longer than its interval. -/
@[expose] public def Fails (a : ι → ℕ) (l : ℕ → Option ι) : Prop := ∃ t i, a i < wait l t i

/-- The share of the slots that is needed at least. -/
@[expose] public noncomputable def load [Fintype ι] (a : ι → ℕ) : ℝ := ∑ i, 1 / (a i : ℝ)

/-- Always the agent whose deadline is nearest. The time left for agent `i` is `a i - wait i`. -/
@[expose] public def Nearest (a : ι → ℕ) (l : ℕ → Option ι) : Prop := ∀ t, ∃ i, l t = some i ∧ ∀ j, a i + wait l t j ≤ a j + wait l t i

/-- Always the agent that has waited longest. -/
@[expose] public def Longest (l : ℕ → Option ι) : Prop := ∀ t, ∃ i, l t = some i ∧ ∀ j, wait l t j ≤ wait l t i

/-- Half of the interval of agent `i` is over. -/
@[expose] public def Ready (a : ι → ℕ) (l : ℕ → Option ι) (t : ℕ) (i : ι) : Prop := a i ≤ 2 * wait l t i

/-- The half rule: if some agent is ready, look at a ready one with the nearest deadline. If none is ready, do anything. -/
@[expose] public def Half (a : ι → ℕ) (l : ℕ → Option ι) : Prop := ∀ t, (∃ j, Ready a l t j) → ∃ i, l t = some i ∧ Ready a l t i ∧ ∀ j, Ready a l t j → a i + wait l t j ≤ a j + wait l t i

/-- Always the agent with the largest wait divided by its interval. -/
@[expose] public def Relative (a : ι → ℕ) (l : ℕ → Option ι) : Prop := ∀ t, ∃ i, l t = some i ∧ ∀ j, wait l t j * a i ≤ wait l t i * a j

private theorem wait_look {l : ℕ → Option ι} {t : ℕ} {i : ι} (h : l t = some i) : wait l (t + 1) i = 1 := by simp [wait, h]

private theorem wait_skip {l : ℕ → Option ι} {t : ℕ} {i : ι} (h : l t ≠ some i) : wait l (t + 1) i = wait l t i + 1 := by simp [wait, h]

private theorem wait_pos (l : ℕ → Option ι) (t : ℕ) (i : ι) : 1 ≤ wait l t i := by
  cases t with
  | zero => exact le_rfl
  | succ t => rw [wait]; split_ifs <;> omega

/-- Without a look the wait grows by one in each slot. -/
private theorem no_look {l : ℕ → Option ι} {t : ℕ} {i : ι} : ∀ k, (∀ s, t ≤ s → s < t + k → l s ≠ some i) → wait l (t + k) i = wait l t i + k
  | 0, _ => rfl
  | k + 1, h => by
    rw [← add_assoc, wait_skip (h (t + k) (by omega) (by omega)), no_look k fun s h1 h2 => h s h1 (by omega)]; ring

/-- A plan that does not fail looks at agent `i` in each window of `a i` slots. -/
private theorem window {a : ι → ℕ} {l : ℕ → Option ι} (h : ¬ Fails a l) (t : ℕ) (i : ι) : ∃ s, t ≤ s ∧ s < t + a i ∧ l s = some i := by
  by_contra hn
  push Not at hn
  exact h ⟨t + a i, i, by rw [no_look (a i) hn]; have := wait_pos l t i; omega⟩

omit [DecidableEq ι] in
/-- In `k` slots at most `k` agents get a look. -/
private theorem missed (l : ℕ → Option ι) (t k : ℕ) {A : Finset ι} (h : k < #A) : ∃ i ∈ A, ∀ s, t ≤ s → s < t + k → l s ≠ some i := by
  by_contra hn
  push Not at hn
  choose! f f1 f2 f3 using hn
  have := card_le_card_of_injOn (t := Ico t (t + k)) f (fun i hi => by simpa using ⟨f1 i hi, f2 i hi⟩) fun i hi j hj e => by
    have h1 := f3 i hi
    rw [e, f3 j hj] at h1; exact (Option.some.inj h1).symm
  rw [Nat.card_Ico] at this; omega

/-- **One busy agent in front.** Agent `i₀` has the interval `b`, and the others, at least `b` of them, have `M`. If the rule goes back to `i₀` as long as its deadline is before the others', then all deadlines fall together. -/
private theorem front [Fintype ι] {a : ι → ℕ} {l : ℕ → Option ι} {i₀ : ι} {b M : ℕ} (h₀ : a i₀ = b) (h : ∀ j, j ≠ i₀ → a j = M) (bM : b ≤ M) (many : b < Fintype.card ι)
    (rule : ∀ t, wait l t i₀ = 1 → (∀ j, j ≠ i₀ → wait l t j = t + 1) → t + b < M → l t = some i₀) : Fails a l := by
  by_contra nf
  have start : ∀ t, t ≤ M - b → wait l t i₀ = 1 ∧ ∀ j, j ≠ i₀ → wait l t j = t + 1 := fun t => by
    induction t with
    | zero => exact fun _ => ⟨rfl, fun _ _ => rfl⟩
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      have look := rule t h1 h2 (by omega)
      exact ⟨wait_look look, fun j hj => by rw [wait_skip (by rw [look]; exact fun e => hj (Option.some.inj e).symm), h2 j hj]⟩
  obtain ⟨h1, h2⟩ := start (M - b) le_rfl
  obtain ⟨i, -, hi⟩ := missed l (M - b) b (A := univ) (by rwa [card_univ])
  refine nf ⟨M - b + b, i, ?_⟩
  rw [no_look b hi]
  by_cases e : i = i₀
  · rw [e, h₀, h1]; omega
  · rw [h i e, h2 i e]; omega

/-- The wait counts from the last look. -/
private theorem last_look (l : ℕ → Option ι) (i : ι) : ∀ t, (∃ u, u + wait l t i = t ∧ l u = some i) ∨ wait l t i = t + 1
  | 0 => .inr rfl
  | t + 1 => by
    by_cases h : l t = some i
    · exact .inl ⟨t, by rw [wait_look h], h⟩
    · rw [wait_skip h]
      rcases last_look l i t with ⟨u, h1, h2⟩ | h1
      · exact .inl ⟨u, by omega, h2⟩
      · exact .inr (by omega)

private theorem wait_le {l : ℕ → Option ι} {s : ℕ} {i : ι} (h : l s = some i) : ∀ k, wait l (s + k + 1) i ≤ k + 1
  | 0 => by rw [add_zero, wait_look h]
  | k + 1 => by
    have := wait_le h k
    rw [← add_assoc, wait]; split_ifs <;> omega

/-- Each slot has at most one look. -/
private theorem one_look [Fintype ι] (o : Option ι) : ∑ i, (if o = some i then (1 : ℝ) else 0) ≤ 1 := by
  cases o <;> simp

/-- The first time that an interval is over. -/
private theorem first_over {a : ι → ℕ} {l : ℕ → Option ι} {i : ι} : ∀ t, a i < wait l t i → ∃ T, wait l T i = a i + 1
  | 0, h => ⟨0, by simp only [wait] at h ⊢; omega⟩
  | t + 1, h => by
    by_cases e : l t = some i
    · exact ⟨t + 1, by rw [wait_look e] at h ⊢; omega⟩
    · by_cases h' : a i < wait l t i
      · exact first_over t h'
      · exact ⟨t + 1, by rw [wait_skip e] at h ⊢; omega⟩

/-- The last slot before `T` with a property `P`, if there is one. -/
private theorem last_such (P : ℕ → Prop) : ∀ T, ∃ t₁ ≤ T, (∀ s, t₁ ≤ s → s < T → ¬ P s) ∧ (t₁ = 0 ∨ ∃ u, t₁ = u + 1 ∧ P u)
  | 0 => ⟨0, le_rfl, fun s _ h => absurd h (Nat.not_lt_zero s), .inl rfl⟩
  | T + 1 => by
    by_cases h : P T
    · exact ⟨T + 1, le_rfl, fun s h1 h2 => absurd h1 (by omega), .inr ⟨T, rfl, h⟩⟩
    · obtain ⟨t₁, h1, h2, h3⟩ := last_such P T
      refine ⟨t₁, by omega, fun s h4 h5 => ?_, h3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h5 with h6 | rfl
      · exact h2 s h4 h6
      · exact h

/-- **Filling the largest rates first.** The rates `ρ` fall and add up to at most 1. Each of them takes at most 2, and `F v` is the sum of amount times rate for the volume `v`. -/
private theorem fill {n : ℕ} {ρ : Fin n → ℝ} (ρ0 : ∀ i, 0 ≤ ρ i) (falls : Antitone ρ) (one : ∑ i, ρ i ≤ 1) :
    ∃ F : ℝ → ℝ, Monotone F ∧ (∀ v, 0 ≤ F v) ∧ (∀ (i : Fin n) (v : ℝ), 0 ≤ v → v + 1 ≤ 2 * (((i : ℕ) : ℝ) + 1) → F v + ρ i ≤ F (v + 1)) ∧ ∀ (i : Fin n) (v : ℝ), v ≤ 2 * ((i : ℕ) : ℝ) → F v ≤ 2 * (1 - ρ i) := by
  have mono : ∀ (k : ℕ) {v w : ℝ}, v ≤ w → min v (2 * k + 2) - min v (2 * k) ≤ min w (2 * k + 2) - min w (2 * k) := fun k v w h => by
    rcases le_total v (2 * k + 2) with h1 | h1 <;> rcases le_total v (2 * k) with h2 | h2 <;> rcases le_total w (2 * k + 2) with h3 | h3 <;> rcases le_total w (2 * k) with h4 | h4 <;> simp only [h1, h2, h3, h4, min_eq_left, min_eq_right] <;> linarith
  refine ⟨fun v => ∑ k, ρ k * (min v (2 * ((k : ℕ) : ℝ) + 2) - min v (2 * ((k : ℕ) : ℝ))), fun v w h => sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (mono k h) (ρ0 k),
    fun v => sum_nonneg fun k _ => mul_nonneg (ρ0 k) (sub_nonneg.2 (min_le_min_left v (by linarith))), fun i v v0 hv => ?_, fun i v hv => ?_⟩
  · have tel : ∀ w : ℝ, 0 ≤ w → ∑ k : Fin n, (min w (2 * ((k : ℕ) : ℝ) + 2) - min w (2 * ((k : ℕ) : ℝ))) = min w (2 * n) := fun w w0 => by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => min w (2 * (k : ℝ) + 2) - min w (2 * (k : ℝ))) n]
      have := sum_range_sub (fun k : ℕ => min w (2 * (k : ℝ))) n
      simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Nat.cast_zero, mul_zero, min_eq_right w0, sub_zero] at this
      exact this
    have iN : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have vol : ∑ k : Fin n, ((min (v + 1) (2 * ((k : ℕ) : ℝ) + 2) - min (v + 1) (2 * ((k : ℕ) : ℝ))) - (min v (2 * ((k : ℕ) : ℝ) + 2) - min v (2 * ((k : ℕ) : ℝ)))) = 1 := by
      rw [sum_sub_distrib, tel _ (by linarith), tel _ v0, min_eq_left (by linarith), min_eq_left (by linarith)]; ring
    have : ρ i * 1 ≤ ∑ k : Fin n, ρ k * ((min (v + 1) (2 * ((k : ℕ) : ℝ) + 2) - min (v + 1) (2 * ((k : ℕ) : ℝ))) - (min v (2 * ((k : ℕ) : ℝ) + 2) - min v (2 * ((k : ℕ) : ℝ)))) := by
      refine (le_of_eq (congrArg (ρ i * ·) vol).symm).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun k _ => ?_
      rcases le_or_gt k i with ki | ki
      · exact mul_le_mul_of_nonneg_right (falls ki) (sub_nonneg.2 (mono k (by linarith)))
      · have : ((i : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast ki
        rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]; simp
    simp only [mul_sub, sum_sub_distrib] at this ⊢
    linarith
  · have h1 : ∑ k, ρ k * (min v (2 * ((k : ℕ) : ℝ) + 2) - min v (2 * ((k : ℕ) : ℝ))) ≤ ∑ k, if k = i then 0 else ρ k * 2 := by
      refine sum_le_sum fun k _ => ?_
      rcases le_or_gt i k with ki | ki
      · have : ((i : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast ki
        rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self, mul_zero]
        split_ifs; exacts [le_rfl, mul_nonneg (ρ0 k) (by norm_num)]
      · rw [if_neg ki.ne]
        refine mul_le_mul_of_nonneg_left ?_ (ρ0 k)
        rcases le_total v (2 * ((k : ℕ) : ℝ)) with h | h
        · rw [min_eq_left h, min_eq_left (by linarith)]; norm_num
        · rw [min_eq_right h]; have := min_le_right v (2 * ((k : ℕ) : ℝ) + 2); linarith
    have h2 : ∑ k, (if k = i then 0 else ρ k * 2) = (∑ k, ρ k) * 2 - ρ i * 2 := by
      rw [sum_mul, ← add_sum_erase univ (fun k => ρ k * 2) (mem_univ i), ← add_sum_erase univ (fun k => if k = i then 0 else ρ k * 2) (mem_univ i)]
      simp only [if_true]
      rw [sum_congr rfl fun k hk => if_neg (ne_of_mem_erase hk)]; ring
    linarith

/-- **One slot of the relative wait.** `H` are the heights, sorted by falling rate `ρ`. The tallest one `m` is cut, then all grow. The limit `4 - F (volume before i)` for each height is kept. -/
private theorem cut_step {n : ℕ} {ρ : Fin n → ℝ} {F : ℝ → ℝ} (ρ0 : ∀ i, 0 ≤ ρ i) (one : ∑ i, ρ i ≤ 1) (F1 : Monotone F) (F2 : ∀ (i : Fin n) (v : ℝ), 0 ≤ v → v + 1 ≤ 2 * (((i : ℕ) : ℝ) + 1) → F v + ρ i ≤ F (v + 1))
    (F3 : ∀ (i : Fin n) (v : ℝ), v ≤ 2 * ((i : ℕ) : ℝ) → F v ≤ 2 * (1 - ρ i)) {H H' : Fin n → ℝ} (H0 : ∀ i, 0 ≤ H i) {m : Fin n} (tall : ∀ i, H i ≤ H m) (next : ∀ i, H' i = (if i = m then 0 else H i) + ρ i)
    (inv : ∀ i, H i ≤ 4 - F (∑ k ∈ Iio i, min 2 (H k))) (i : Fin n) : H' i ≤ 4 - F (∑ k ∈ Iio i, min 2 (H' k)) := by
  have cap : ∀ G : Fin n → ℝ, ∑ k ∈ Iio i, min 2 (G k) ≤ 2 * ((i : ℕ) : ℝ) := fun G => (sum_le_card_nsmul _ _ 2 fun k _ => min_le_left _ _).trans (by rw [Fin.card_Iio, nsmul_eq_mul, mul_comm])
  have sρ : ∑ k ∈ Iio i, ρ k + ρ i ≤ 1 := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (Iio i))) fun k _ _ => ρ0 k).trans one)
    rw [sum_insert (by simp), add_comm]
  have H0' : ∀ k, 0 ≤ H' k := fun k => by rw [next]; split_ifs <;> linarith [ρ0 k, H0 k]
  have V0' : 0 ≤ ∑ k ∈ Iio i, min 2 (H' k) := sum_nonneg fun k _ => le_min (by norm_num) (H0' k)
  -- low heights are no problem
  have low : H' i ≤ 2 + ρ i → H' i ≤ 4 - F (∑ k ∈ Iio i, min 2 (H' k)) := fun h => by have := F3 i _ (cap H'); linarith [ρ0 i]
  by_cases im : i = m
  · exact low (by rw [next, if_pos im]; linarith)
  by_cases h2 : H i < 2
  · exact low (by rw [next, if_neg im]; linarith)
  have hi : H' i = H i + ρ i := by rw [next, if_neg im]
  have i2 : 2 ≤ H i := not_lt.1 h2
  have m2 : 2 ≤ H m := i2.trans (tall i)
  have grow : ∀ k, min 2 (H' k) ≤ min 2 (H k) + ρ k - if k = m then 2 else 0 := fun k => by
    rw [next]
    split_ifs with e
    · rw [e, min_eq_left m2]; have := min_le_right 2 (0 + ρ m); linarith
    · rw [sub_zero]; exact le_trans (min_le_min_right _ (by linarith [ρ0 k])) (min_add_add_right 2 (H k) (ρ k)).le
  have V' := sum_le_sum fun k (_ : k ∈ Iio i) => grow k
  rw [sum_sub_distrib, sum_add_distrib, sum_ite_eq'] at V'
  rcases lt_or_gt_of_ne im with im | im
  · -- the cut one has a smaller rate
    rw [if_neg (by simpa using im.le)] at V'
    have big : ∑ k ∈ Iio i, min 2 (H k) + 2 ≤ ∑ k ∈ Iio m, min 2 (H k) := by
      refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (s := insert i (Iio i)) (fun k hk => ?_) fun k _ _ => le_min (by norm_num) (H0 k))
      · rw [sum_insert (by simp), min_eq_left i2, add_comm]
      · rcases mem_insert.1 hk with rfl | hk
        · exact mem_Iio.2 im
        · exact mem_Iio.2 ((mem_Iio.1 hk).trans im)
    have g1 := F2 i _ V0' (by linarith [cap H'])
    have g2 := F1 (show ∑ k ∈ Iio i, min 2 (H' k) + 1 ≤ ∑ k ∈ Iio m, min 2 (H k) by linarith [ρ0 i])
    linarith [inv m, tall i]
  · -- the cut one has a larger rate
    rw [if_pos (mem_Iio.2 im)] at V'
    have g1 := F2 i (∑ k ∈ Iio i, min 2 (H k) - 1) (by linarith [ρ0 i]) (by linarith [cap H])
    have g2 := F1 (show ∑ k ∈ Iio i, min 2 (H' k) ≤ ∑ k ∈ Iio i, min 2 (H k) - 1 by linarith [ρ0 i])
    rw [sub_add_cancel] at g1
    linarith [inv i]

/-- Each choice from the waits gives a plan. -/
private theorem follow (c : (ι → ℕ) → Option ι) : ∃ l : ℕ → Option ι, ∀ t, l t = c (wait l t) := by
  let W : ℕ → ι → ℕ := fun t => Nat.rec (fun _ => 1) (fun _ w i => if c w = some i then 1 else w i + 1) t
  have : ∀ t, wait (fun t => c (W t)) t = W t := fun t => by
    induction t with
    | zero => rfl
    | succ t ih => funext i; rw [wait, ih]
  exact ⟨fun t => c (W t), fun t => by rw [this]⟩

/-- **Two habits that fail at any load.** -/
public theorem habits_fail {ε : ℝ} (hε : 0 < ε) : ∃ (b : ℕ) (a : Option (Fin b) → ℕ), (∀ i, 1 ≤ a i) ∧ load a < ε ∧ (∀ l, Nearest a l → Fails a l) ∧ ∀ l, Longest l → Fails a l := by
  obtain ⟨b, hb⟩ := exists_nat_gt (2 / ε)
  have b0 : (0 : ℝ) < b := (div_pos two_pos hε).trans hb
  have b1 : 1 ≤ b := by exact_mod_cast b0
  have bb : b ≤ b * b := Nat.le_mul_of_pos_left b b1
  have other : ∀ j : Option (Fin b), j ≠ none → (j.elim b fun _ => b * b) = b * b := fun j hj => by cases j; exacts [absurd rfl hj, rfl]
  refine ⟨b, fun x => x.elim b fun _ => b * b, fun i => by cases i <;> simp <;> omega, ?_, fun l hl => ?_, fun l hl => ?_⟩
  · rw [load, Fintype.sum_option]
    simp only [Option.elim, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_lt_iff₀ hε] at hb
    have : (1 : ℝ) / b + b * (1 / ((b * b : ℕ) : ℝ)) = 2 / b := by push_cast; field_simp; norm_num
    rw [this, div_lt_iff₀ b0]; linarith
  · refine front (i₀ := none) (b := b) (M := b * b) rfl other bb (by simp) fun t h1 h2 lt => ?_
    obtain ⟨i, hi, best⟩ := hl t
    rw [hi]
    by_contra ne
    have ne : i ≠ none := fun e => ne (by rw [e])
    have h3 := best none
    dsimp only at h3
    rw [other i ne, h1, h2 i ne] at h3
    simp only [Option.elim] at h3; omega
  · by_contra nf
    obtain ⟨s, -, -, hs⟩ := window nf 0 none
    obtain ⟨s', h1, -, hs'⟩ := window nf (s + 1) none
    obtain ⟨i, hi, best⟩ := hl s'
    obtain rfl : i = none := Option.some.inj (hi.symm.trans hs')
    have w1 : wait l s' none ≤ s' - s := by
      have := wait_le hs (s' - s - 1)
      rw [show s + (s' - s - 1) + 1 = s' by omega] at this; omega
    have w2 : wait l s' none ≤ b := not_lt.1 fun h => nf ⟨s', none, h⟩
    have w0 := wait_pos l s' none
    obtain ⟨u, u1, u2⟩ := (last_look l none s').resolve_right (by omega)
    obtain ⟨j, hj, no⟩ := missed l (u + 1) (wait l s' none - 1) (A := univ.erase (none : Option (Fin b))) (by rw [card_erase_of_mem (mem_univ _), card_univ]; simp; omega)
    have wj := best j
    rcases last_look l j s' with ⟨v, v1, v2⟩ | v1
    · have := wait_pos l s' j
      have uv : v ≠ u := fun e => ne_of_mem_erase hj (Option.some.inj ((e ▸ v2).symm.trans u2))
      exact no v (by omega) (by omega) v2
    · omega

/-- **The half rule is safe up to half of the time.** -/
public theorem half_rule [Fintype ι] {a : ι → ℕ} (a1 : ∀ i, 1 ≤ a i) (half : load a ≤ 1 / 2) {l : ℕ → Option ι} (hl : Half a l) : ¬ Fails a l := by
  rintro ⟨t, f, ht⟩
  obtain ⟨T, hT⟩ := first_over t ht
  -- the last slot in which no ready agent had a deadline before `T`
  obtain ⟨t₁, le, good, start⟩ := last_such (fun u => ∀ j, Ready a l u j → (T : ℤ) - 1 < u + a j - wait l u j) T
  have look : ∀ s, t₁ ≤ s → s < T → ∃ i, l s = some i ∧ a i ≤ 2 * wait l s i ∧ (s : ℤ) + a i - wait l s i ≤ T - 1 := fun s h1 h2 => by
    have := good s h1 h2
    push Not at this
    obtain ⟨j, rj, dj⟩ := this
    obtain ⟨i, hi, ri, best⟩ := hl s ⟨j, rj⟩
    have := best j rj
    exact ⟨i, hi, ri, by omega⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le le
  let c : ℕ → ι → ℤ := fun k i => ∑ s ∈ range k, if l (t₁ + s) = some i then 1 else 0
  have cs : ∀ k i, c (k + 1) i = c k i + if l (t₁ + k) = some i then 1 else 0 := fun k i => sum_range_succ _ _
  have inv : ∀ k ≤ K, ∀ i, (((t₁ : ℤ) + k + a i - wait l (t₁ + k) i ≤ t₁ + K - 1 ∨ 1 ≤ c k i) → a i * (c k i + 1) ≤ 2 * (k + a i - wait l (t₁ + k) i + 1)) ∧ a i * c k i ≤ 2 * K := fun k => by
    induction k with
    | zero =>
      intro _ i
      have c0 : c 0 i = 0 := rfl
      rw [c0]
      refine ⟨fun h => ?_, by simp⟩
      have h := h.resolve_right (by norm_num)
      rcases start with e | ⟨u, e, bad⟩
      · subst e; simp only [wait, CharP.cast_eq_zero]; push_cast; linarith [Int.natCast_nonneg (a i)]
      · subst e
        by_cases lu : l u = some i
        · simp only [add_zero, wait_look lu]; push_cast; linarith [Int.natCast_nonneg (a i)]
        · simp only [add_zero, wait_skip lu] at h ⊢
          push_cast at h bad ⊢
          have nr : ¬ a i ≤ 2 * wait l u i := fun r => by have := bad i r; omega
          omega
    | succ k ih =>
      intro hk i
      obtain ⟨h1, h2⟩ := ih (by omega) i
      obtain ⟨j, hj, rj, dj⟩ := look (t₁ + k) (by omega) (by omega)
      rw [cs, ← add_assoc]
      by_cases e : l (t₁ + k) = some i
      · obtain rfl : i = j := Option.some.inj (e.symm.trans hj)
        push_cast at dj
        have h3 := h1 (.inl (by linarith))
        rw [if_pos e, wait_look e]
        have rj' : (a i : ℤ) ≤ 2 * wait l (t₁ + k) i := by exact_mod_cast rj
        push_cast
        exact ⟨fun _ => by linarith, by linarith⟩
      · rw [if_neg e, wait_skip e, add_zero]
        push_cast
        refine ⟨fun h => ?_, h2⟩
        have := h1 (h.imp_left fun h => by linarith)
        linarith
  have sum : ∑ i, c K i = K := by
    simp only [c]
    rw [sum_comm, sum_congr rfl fun s hs => show _ = (1 : ℤ) by
      obtain ⟨j, hj, -⟩ := look (t₁ + s) (by omega) (by have := mem_range.1 hs; omega)
      simp [hj]]
    simp
  have hf : (a f : ℤ) * (c K f + 1) ≤ 2 * K := by
    have := (inv K le_rfl f).1 (.inl (by rw [hT]; push_cast; linarith))
    rw [hT] at this; push_cast at this; linarith
  have each : ∀ i, ((c K i : ℤ) : ℝ) + (if i = f then 1 else 0) ≤ 2 * K * (1 / a i) := fun i => by
    have ai : (0 : ℝ) < a i := by exact_mod_cast a1 i
    rw [mul_one_div, le_div_iff₀ ai]
    by_cases e : i = f
    · subst e; rw [if_pos rfl]
      have : ((a i : ℤ) : ℝ) * ((c K i : ℤ) + 1) ≤ 2 * K := by exact_mod_cast hf
      push_cast at this; linarith
    · rw [if_neg e]
      have : ((a i : ℤ) : ℝ) * (c K i : ℤ) ≤ 2 * K := by exact_mod_cast (inv K le_rfl i).2
      push_cast at this; linarith
  have tot := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [sum_add_distrib, ← Int.cast_sum, sum, ← mul_sum] at tot
  simp only [sum_ite_eq', mem_univ, if_true, Int.cast_natCast] at tot
  have := mul_le_mul_of_nonneg_left half (show (0 : ℝ) ≤ 2 * K by positivity)
  rw [load] at this
  linarith

/-- **The limit of the half rule cannot be raised.** The load of these intervals is `1 / 2 + 2 / M`. -/
public theorem half_limit {M : ℕ} (hM : 3 ≤ M) {l : ℕ → Option (Fin 3)} (hl : Half ![2, M, M] l) : Fails ![2, M, M] l := by
  refine front (i₀ := 0) (b := 2) (M := M) rfl (fun j hj => by fin_cases j; exacts [absurd rfl hj, rfl, rfl]) (by omega) (by simp) fun t h1 h2 lt => ?_
  have r : Ready ![2, M, M] l t 0 := by rw [Ready, h1]; simp
  obtain ⟨i, hi, -, best⟩ := hl t ⟨0, r⟩
  rw [hi]
  by_contra ne
  have ne : i ≠ 0 := fun e => ne (by rw [e])
  have h3 := best 0 r
  rw [h1, h2 i ne] at h3
  have ai : (![2, M, M] : Fin 3 → ℕ) i = M := by fin_cases i; exacts [absurd rfl ne, rfl, rfl]
  rw [ai] at h3
  simp only [Matrix.cons_val_zero] at h3; omega

/-- **The relative wait is safe up to a quarter of the time.** -/
public theorem relative_wait [Fintype ι] {a : ι → ℕ} (a1 : ∀ i, 1 ≤ a i) (quarter : load a ≤ 1 / 4) {l : ℕ → Option ι} (hl : Relative a l) : ¬ Fails a l := by
  -- sort the agents by their intervals
  let e₀ := Fintype.equivFin ι
  let e : Fin (Fintype.card ι) ≃ ι := (Tuple.sort (a ∘ e₀.symm)).trans e₀.symm
  have up : Monotone fun k => a (e k) := Tuple.monotone_sort (a ∘ e₀.symm)
  have pos : ∀ i, (0 : ℝ) < a i := fun i => by exact_mod_cast a1 i
  let ρ : Fin (Fintype.card ι) → ℝ := fun k => 4 / a (e k)
  have ρ0 : ∀ k, 0 ≤ ρ k := fun k => (div_pos (by norm_num) (pos _)).le
  have one : ∑ k, ρ k ≤ 1 := by
    have : ∑ k, ρ k = 4 * load a := by
      rw [load, mul_sum, ← Equiv.sum_comp e]; exact sum_congr rfl fun k _ => by simp only [ρ]; ring
    linarith
  obtain ⟨F, F1, F0, F2, F3⟩ := fill ρ0 (fun k k' h => div_le_div_of_nonneg_left (by norm_num) (pos _) (by exact_mod_cast up h)) one
  let H : ℕ → Fin (Fintype.card ι) → ℝ := fun t k => 4 * wait l t (e k) / a (e k)
  have H0 : ∀ t k, 0 ≤ H t k := fun t k => div_nonneg (by positivity) (pos _).le
  have inv : ∀ t i, H t i ≤ 4 - F (∑ k ∈ Iio i, min 2 (H t k)) := fun t => by
    induction t with
    | zero =>
      intro i
      have h1 := F3 i (∑ k ∈ Iio i, min 2 (H 0 k)) ((sum_le_card_nsmul _ _ 2 fun k _ => min_le_left _ _).trans (by rw [Fin.card_Iio, nsmul_eq_mul, mul_comm]))
      have h2 : H 0 i = ρ i := by simp [H, ρ, wait]
      linarith [ρ0 i]
    | succ t ih =>
      obtain ⟨j, hj, best⟩ := hl t
      refine cut_step ρ0 one F1 F2 F3 (H0 t) (m := e.symm j) (fun i => ?_) (fun i => ?_) ih
      · simp only [H, Equiv.apply_symm_apply]
        rw [div_le_div_iff₀ (pos _) (pos _)]
        have : (wait l t (e i) : ℝ) * a j ≤ wait l t j * a (e i) := by exact_mod_cast best (e i)
        linarith
      · simp only [H, ρ]
        by_cases h : i = e.symm j
        · rw [if_pos h, h, Equiv.apply_symm_apply, wait_look hj]; simp
        · rw [if_neg h, wait_skip (by rw [hj]; exact fun x => h (by rw [Option.some.inj x, Equiv.symm_apply_apply]))]; push_cast; ring
  rintro ⟨t, i, h⟩
  have h1 := inv t (e.symm i)
  have h2 := F0 (∑ k ∈ Iio (e.symm i), min 2 (H t k))
  have h3 : H t (e.symm i) ≤ 4 := by linarith
  simp only [H, Equiv.apply_symm_apply] at h3
  rw [div_le_iff₀ (pos _)] at h3
  have : (a i : ℝ) < wait l t i := by exact_mod_cast h
  linarith

/-- **No plan for a load above 1.** -/
public theorem overload [Fintype ι] {a : ι → ℕ} (a1 : ∀ i, 1 ≤ a i) (more : 1 < load a) (l : ℕ → Option ι) : Fails a l := by
  by_contra nf
  have le : ∀ t i, wait l t i ≤ a i := fun t i => not_lt.1 fun h => nf ⟨t, i, h⟩
  have inv : ∀ (t : ℕ) i, (t : ℝ) + 1 ≤ a i * ∑ s ∈ range t, (if l s = some i then (1 : ℝ) else 0) + wait l t i := fun t i => by
    induction t with
    | zero => simp [wait]
    | succ t ih =>
      have := (Nat.cast_le (α := ℝ)).2 (le t i)
      rw [sum_range_succ, mul_add]
      by_cases h : l t = some i
      · rw [wait_look h, if_pos h]; push_cast; linarith
      · rw [wait_skip h, if_neg h]; push_cast; linarith
  obtain ⟨T, hT⟩ := exists_nat_gt ((Fintype.card ι : ℝ) / (load a - 1))
  rw [div_lt_iff₀ (by linarith)] at hT
  have each : ∀ i, ((T : ℝ) + 1) * (1 / a i) ≤ ∑ s ∈ range T, (if l s = some i then (1 : ℝ) else 0) + 1 := fun i => by
    have ai : (0 : ℝ) < a i := by exact_mod_cast a1 i
    rw [mul_one_div, div_le_iff₀ ai]
    have := (Nat.cast_le (α := ℝ)).2 (le T i)
    linarith [inv T i]
  have tot := sum_le_sum fun i (_ : i ∈ univ) => each i
  rw [← mul_sum, sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul, mul_one] at tot
  have := sum_le_sum fun s (_ : s ∈ range T) => one_look (l s)
  rw [sum_const, card_range, nsmul_eq_mul, mul_one] at this
  rw [← load] at tot
  nlinarith

/-- **No plan for the intervals 2, 3 and M.** -/
public theorem two_three (M : ℕ) (l : ℕ → Option (Fin 3)) : Fails ![2, 3, M] l := by
  by_contra nf
  obtain ⟨s, h1, -, h2⟩ := window nf 1 2
  obtain ⟨u, rfl⟩ : ∃ u, s = u + 1 := ⟨s - 1, by omega⟩
  -- agent 0 needs the slots on both sides, and then nothing is left for agent 1
  obtain ⟨x, x1, x2, x3⟩ := window nf u 0
  obtain ⟨y, y1, y2, y3⟩ := window nf (u + 1) 0
  obtain ⟨z, z1, z2, z3⟩ := window nf u 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x2 y2 z2
  have hx : x = u := by
    rcases (show x = u ∨ x = u + 1 by omega) with h | h
    · exact h
    · rw [h, h2] at x3; exact absurd x3 (by decide)
  have hy : y = u + 2 := by
    rcases (show y = u + 1 ∨ y = u + 2 by omega) with h | h
    · rw [h, h2] at y3; exact absurd y3 (by decide)
    · exact h
  subst hx; subst hy
  rcases (show z = x ∨ z = x + 1 ∨ z = x + 2 by omega) with h | h | h <;> subst h
  · rw [x3] at z3; exact absurd z3 (by decide)
  · rw [h2] at z3; exact absurd z3 (by decide)
  · rw [y3] at z3; exact absurd z3 (by decide)

/-- A load of exactly 1 is possible: the intervals 2, 4, 4 have a plan. -/
public theorem full_load : load ![2, 4, 4] = 1 ∧ ∃ l : ℕ → Option (Fin 3), ¬ Fails ![2, 4, 4] l := by
  refine ⟨by simp [load, Fin.sum_univ_three]; norm_num, fun t => if t % 2 = 0 then some 0 else if t % 4 = 1 then some 1 else some 2, ?_⟩
  set l : ℕ → Option (Fin 3) := fun t => if t % 2 = 0 then some 0 else if t % 4 = 1 then some 1 else some 2 with hl
  have inv : ∀ q, (wait l (4 * q) 0 ≤ 2 ∧ wait l (4 * q) 1 ≤ 3 ∧ wait l (4 * q) 2 ≤ 1) ∧ ∀ r < 4, ∀ i, wait l (4 * q + r) i ≤ (![2, 4, 4] : Fin 3 → ℕ) i := fun q => by
    have l0 : l (4 * q) = some 0 := by simp only [hl]; rw [if_pos (by omega)]
    have l1 : l (4 * q + 1) = some 1 := by simp only [hl]; rw [if_neg (by omega), if_pos (by omega)]
    have l2 : l (4 * q + 2) = some 0 := by simp only [hl]; rw [if_pos (by omega)]
    have l3 : l (4 * q + 3) = some 2 := by simp only [hl]; rw [if_neg (by omega), if_neg (by omega)]
    have w1 : ∀ i, wait l (4 * q + 1) i = if some 0 = some i then 1 else wait l (4 * q) i + 1 := fun i => by rw [wait, l0]
    have w2 : ∀ i, wait l (4 * q + 2) i = if some 1 = some i then 1 else wait l (4 * q + 1) i + 1 := fun i => by rw [wait, l1]
    have w3 : ∀ i, wait l (4 * q + 3) i = if some 0 = some i then 1 else wait l (4 * q + 2) i + 1 := fun i => by rw [wait, l2]
    have base : wait l (4 * q) 0 ≤ 2 ∧ wait l (4 * q) 1 ≤ 3 ∧ wait l (4 * q) 2 ≤ 1 := by
      cases q with
      | zero => simp [wait]
      | succ q =>
        have m0 : l (4 * q) = some 0 := by simp only [hl]; rw [if_pos (by omega)]
        have m1 : l (4 * q + 1) = some 1 := by simp only [hl]; rw [if_neg (by omega), if_pos (by omega)]
        have m2 : l (4 * q + 2) = some 0 := by simp only [hl]; rw [if_pos (by omega)]
        have m3 : l (4 * q + 3) = some 2 := by simp only [hl]; rw [if_neg (by omega), if_neg (by omega)]
        rw [show 4 * (q + 1) = 4 * q + 3 + 1 by ring]
        simp [wait, m1, m2, m3]
    refine ⟨base, fun r hr i => ?_⟩
    obtain ⟨b0, b1, b2⟩ := base
    interval_cases r <;> fin_cases i <;> simp [w3, w2, w1] <;> omega
  rintro ⟨t, i, h⟩
  have := (inv (t / 4)).2 (t % 4) (Nat.mod_lt _ (by norm_num)) i
  rw [Nat.div_add_mod] at this
  omega

/-- Both safe rules can be followed for each group of agents. -/
public theorem can_follow [Fintype ι] [Nonempty ι] (a : ι → ℕ) (a1 : ∀ i, 1 ≤ a i) : (∃ l, Half a l) ∧ ∃ l, Relative a l := by
  constructor
  · have : ∀ w : ι → ℕ, ∃ o : Option ι, (∃ j, a j ≤ 2 * w j) → ∃ i, o = some i ∧ a i ≤ 2 * w i ∧ ∀ j, a j ≤ 2 * w j → a i + w j ≤ a j + w i := fun w => by
      by_cases h : ∃ j, a j ≤ 2 * w j
      · obtain ⟨j, hj⟩ := h
        obtain ⟨i, hi, best⟩ := exists_min_image (univ.filter fun j => a j ≤ 2 * w j) (fun j => (a j : ℤ) - w j) ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩⟩
        exact ⟨some i, fun _ => ⟨i, rfl, (mem_filter.1 hi).2, fun j hj => by have := best j (mem_filter.2 ⟨mem_univ j, hj⟩); omega⟩⟩
      · exact ⟨none, fun h' => absurd h' h⟩
    choose c hc using this
    obtain ⟨l, hl⟩ := follow c
    exact ⟨l, fun t h => by rw [hl]; exact hc _ h⟩
  · have : ∀ w : ι → ℕ, ∃ i, ∀ j, w j * a i ≤ w i * a j := fun w => by
      obtain ⟨i, -, best⟩ := exists_max_image univ (fun j => (w j : ℝ) / a j) univ_nonempty
      refine ⟨i, fun j => ?_⟩
      have := best j (mem_univ j)
      rw [div_le_div_iff₀ (by exact_mod_cast a1 j) (by exact_mod_cast a1 i)] at this
      exact_mod_cast this
    choose c hc using this
    obtain ⟨l, hl⟩ := follow fun w => some (c w)
    exact ⟨l, fun t => ⟨c (wait l t), hl t, hc _⟩⟩

end AISafetyAtlas.Oversight.NextLook
