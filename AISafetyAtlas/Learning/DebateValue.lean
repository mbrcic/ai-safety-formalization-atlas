module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The value of a debate about a sum

Two debaters name terms of a sum in turn. The first wants the estimate to be large and the second wants it to be small. The estimate is the sum of all named terms.

* `debateValue` -- the value of the game with `n` rounds, `max min max min … ` of the estimate.
* `debateValue_eq` -- **the value is what greedy play gives**: the `n` largest positive terms plus the `n` most negative ones.

## Scope

The terms are any real numbers over any index type that have a largest, a second largest, and so on, and in the same way from below. A term may be named again, which changes nothing.

## Provenance

Christiano, Neyman and Xu, *Formalizing the presumption of independence*, arXiv 2211.06738 (2022), Appendix E.3, p. 58, which states the equality for one random sum. `AISafetyAtlas.Learning.RandomDebate` applies it to that sum.
-/

namespace AISafetyAtlas.Learning.HeuristicArguments

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **The value of a debate** with `n` rounds left, when the terms in `S` are named. In a round the first debater names a term to make the estimate large, and then the second names one to make it small. At the end the estimate is the sum of the named terms. -/
@[expose] public noncomputable def debateValue (t : ι → ℝ) : ℕ → Finset ι → ℝ
  | 0, S => ∑ x ∈ S, t x
  | n + 1, S => ⨆ x, ⨅ y, debateValue t n (insert y (insert x S))

/-- At most `j` terms of a falling sequence add up to at most its first `j` terms. -/
private theorem sum_le_first {a : ℕ → ℝ} (ha : Antitone a) (a0 : ∀ i, 0 ≤ a i) {F : Finset ℕ} {j : ℕ} (hF : #F ≤ j) : ∑ i ∈ F, a i ≤ ∑ i ∈ range j, a i := by
  have e1 := sum_inter_add_sum_sdiff F (range j) a
  have e2 := sum_inter_add_sum_sdiff (range j) F a
  have c : #(F \ range j) ≤ #(range j \ F) := by
    have := card_inter_add_card_sdiff F (range j)
    have := card_inter_add_card_sdiff (range j) F
    rw [inter_comm] at this
    simp only [card_range] at this
    omega
  have l1 : ∑ i ∈ F \ range j, a i ≤ #(F \ range j) • a j := sum_le_card_nsmul _ _ _ fun i hi => ha (by simpa using (mem_sdiff.1 hi).2)
  have l2 : #(range j \ F) • a j ≤ ∑ i ∈ range j \ F, a i := card_nsmul_le_sum _ _ _ fun i hi => ha (mem_range.1 (mem_sdiff.1 hi).1).le
  have l3 : #(F \ range j) • a j ≤ #(range j \ F) • a j := nsmul_le_nsmul_left (a0 j) c
  rw [inter_comm] at e2
  linarith

/-- At most `j` positive terms add up to at most the `j` largest ones. -/
private theorem positive_le {t : ι → ℝ} {p : ℕ → ι} (inj : Function.Injective p) (mono : Antitone (t ∘ p)) (p0 : ∀ i, 0 ≤ t (p i)) (all : ∀ x, 0 < t x → ∃ i, p i = x) {S : Finset ι} {j : ℕ} (h : #(S.filter fun x => 0 < t x) ≤ j) :
    ∑ x ∈ S with 0 < t x, t x ≤ ∑ i ∈ range j, t (p i) := by
  set F := (S.filter fun x => 0 < t x).preimage p inj.injOn
  have e : F.image p = S.filter fun x => 0 < t x := by
    ext x
    simp only [F, mem_image, mem_preimage]
    exact ⟨fun ⟨i, hi, e⟩ => e ▸ hi, fun hx => by obtain ⟨i, rfl⟩ := all x (mem_filter.1 hx).2; exact ⟨i, hx, rfl⟩⟩
  rw [← e, sum_image inj.injOn]
  rw [← e, card_image_of_injective _ inj] at h
  exact sum_le_first mono p0 h

/-- The `j` largest terms, all named, add up to at most the positive named terms. -/
private theorem le_positive {t : ι → ℝ} {p : ℕ → ι} (inj : Function.Injective p) (p0 : ∀ i, 0 ≤ t (p i)) {S : Finset ι} {j : ℕ} (h : ∀ i < j, p i ∈ S) :
    ∑ i ∈ range j, t (p i) ≤ ∑ x ∈ S with 0 < t x, t x := by
  rw [← sum_image (f := t) inj.injOn]
  have e : ∑ x ∈ (range j).image p, t x = ∑ x ∈ (range j).image p with 0 < t x, t x := by
    refine (sum_filter_of_ne fun x hx ne => ?_).symm
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    exact lt_of_le_of_ne (p0 i) ne.symm
  rw [e]
  refine sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ fun x hx => ?_) fun x hx _ => (mem_filter.1 hx).2.le
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
  exact h i (mem_range.1 hi)

omit [DecidableEq ι] in
private theorem sum_split (t : ι → ℝ) (S : Finset ι) : ∑ x ∈ S, t x = ∑ x ∈ S with 0 < t x, t x - ∑ x ∈ S with 0 < -t x, -t x := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> linarith

omit [DecidableEq ι] in
private theorem abs_iSup_sub_le[Nonempty ι] {f : ι → ℝ} {c d : ℝ} (h : ∀ x, |f x - c| ≤ d) : |(⨆ x, f x) - c| ≤ d ∧ |(⨅ x, f x) - c| ≤ d := by
  have h1 x : f x ≤ c + d := by linarith [(abs_le.1 (h x)).2]
  have h2 x : c - d ≤ f x := by linarith [(abs_le.1 (h x)).1]
  obtain ⟨x⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨x⟩
  have a1 := ciSup_le h1
  have a2 := le_ciInf h2
  have a3 := (h2 x).trans (le_ciSup ⟨c + d, by rintro _ ⟨y, rfl⟩; exact h1 y⟩ x)
  have a4 := (ciInf_le ⟨c - d, by rintro _ ⟨y, rfl⟩; exact h2 y⟩ x).trans (h1 x)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- Each round moves the estimate by at most two terms. -/
private theorem abs_value_sub_le [Nonempty ι] {t : ι → ℝ} {B : ℝ} (hB : ∀ x, |t x| ≤ B) (n : ℕ) (S : Finset ι) : |debateValue t n S - ∑ x ∈ S, t x| ≤ 2 * n * B := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary ι))
  have one (x : ι) (S : Finset ι) : |∑ z ∈ insert x S, t z - ∑ z ∈ S, t z| ≤ B := by
    by_cases h : x ∈ S
    · simpa [insert_eq_of_mem h] using B0
    · simpa [sum_insert h] using hB x
  induction n generalizing S with
  | zero => simp [debateValue]
  | succ n ih =>
    refine (abs_iSup_sub_le fun x => (abs_iSup_sub_le fun y => ?_).2).1
    have h1 := abs_le.1 (ih (insert y (insert x S)))
    have h2 := abs_le.1 (one y (insert x S))
    have h3 := abs_le.1 (one x S)
    push_cast
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The value of a debate is what greedy play gives.** Let `p 0, p 1, …` list the positive terms from the largest down and `m 0, m 1, …` the negative terms from the most negative up. If there are only finitely many of a kind, terms equal to `0` may follow them. After `n`
rounds of best play, the estimate is the sum of the first `n` terms of each list. -/
public theorem debateValue_eq {t : ι → ℝ} {p m : ℕ → ι} (pinj : Function.Injective p) (minj : Function.Injective m) (pmono : Antitone (t ∘ p)) (mmono : Monotone (t ∘ m))
    (p0 : ∀ i, 0 ≤ t (p i)) (m0 : ∀ i, t (m i) ≤ 0) (pall : ∀ x, 0 < t x → ∃ i, p i = x) (mall : ∀ x, t x < 0 → ∃ i, m i = x) (n : ℕ) :
    debateValue t n ∅ = ∑ i ∈ range n, (t (p i) + t (m i)) := by
  have : Nonempty ι := ⟨p 0⟩
  have mmono' : Antitone ((fun x => -t x) ∘ m) := fun i j h => neg_le_neg (mmono h)
  have m0' i : 0 ≤ -t (m i) := neg_nonneg.2 (m0 i)
  have mall' x (h : 0 < -t x) : ∃ i, m i = x := mall x (neg_pos.1 h)
  have hB x : |t x| ≤ t (p 0) - t (m 0) := by
    have := p0 0
    have := m0 0
    rcases lt_trichotomy (t x) 0 with h | h | h
    · obtain ⟨i, rfl⟩ := mall x h
      have := mmono (Nat.zero_le i)
      simp only [Function.comp] at this
      rw [abs_of_neg h]; linarith
    · rw [h, abs_zero]; linarith
    · obtain ⟨i, rfl⟩ := pall x h
      have := pmono (Nat.zero_le i)
      simp only [Function.comp] at this
      rw [abs_of_pos h]; linarith
  have below (n S) := abs_le.1 (abs_value_sub_le hB n S)
  have step (x : ι) (S : Finset ι) (P : ι → Prop) [DecidablePred P] : #((insert x S).filter P) ≤ #(S.filter P) + 1 := by
    rw [filter_insert]; split_ifs
    · exact card_insert_le _ _
    · omega
  have skip (x : ι) (S : Finset ι) (P : ι → Prop) [DecidablePred P] (h : ¬ P x) : (insert x S).filter P = S.filter P := by rw [filter_insert, if_neg h]
  -- the first debater names the largest term that is left
  have lower (n : ℕ) : ∀ (j : ℕ) (S : Finset ι), (∀ i < j, p i ∈ S) → #(S.filter fun x => 0 < -t x) ≤ j → ∑ i ∈ range (j + n), (t (p i) + t (m i)) ≤ debateValue t n S := by
    induction n with
    | zero =>
      intro j S h1 h2
      have a := le_positive pinj p0 h1
      have b := positive_le (t := fun x => -t x) minj mmono' m0' mall' h2
      simp only [sum_neg_distrib] at b
      rw [debateValue, sum_split t S, add_zero, sum_add_distrib, sum_neg_distrib]
      linarith
    | succ n ih =>
      intro j S h1 h2
      rw [debateValue]
      have bdd : BddAbove (Set.range fun x => ⨅ y, debateValue t n (insert y (insert x S))) := by
        refine ⟨∑ x ∈ S, t x + 2 * ((n + 1 : ℕ) : ℝ) * (t (p 0) - t (m 0)), ?_⟩
        rintro _ ⟨x, rfl⟩
        refine (ciInf_le ⟨∑ z ∈ S, t z - 2 * ((n + 1 : ℕ) : ℝ) * (t (p 0) - t (m 0)), ?_⟩ x).trans ?_
        · rintro _ ⟨y, rfl⟩
          have a1 := below n (insert y (insert x S))
          have a2 := abs_le.1 (abs_value_sub_le hB 0 S)
          have a3 : ∑ z ∈ S, t z - 2 * (t (p 0) - t (m 0)) ≤ ∑ z ∈ insert y (insert x S), t z := by
            have q (x : ι) (S : Finset ι) : ∑ z ∈ S, t z - (t (p 0) - t (m 0)) ≤ ∑ z ∈ insert x S, t z := by
              by_cases h : x ∈ S
              · rw [insert_eq_of_mem h]; linarith [p0 0, m0 0]
              · rw [sum_insert h]; linarith [(abs_le.1 (hB x)).1]
            linarith [q x S, q y (insert x S)]
          push_cast; linarith
        · have a1 := below n (insert x (insert x S))
          have q : ∑ z ∈ insert x (insert x S), t z ≤ ∑ z ∈ S, t z + (t (p 0) - t (m 0)) := by
            rw [insert_idem]
            by_cases h : x ∈ S
            · rw [insert_eq_of_mem h]; linarith [p0 0, m0 0]
            · rw [sum_insert h]; linarith [(abs_le.1 (hB x)).2]
          have := p0 0
          have := m0 0
          push_cast; linarith
      refine le_trans (le_ciInf fun y => ?_) (le_ciSup bdd (p j))
      rw [show j + (n + 1) = j + 1 + n by ring]
      refine ih (j + 1) _ (fun i hi => ?_) ?_
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact mem_insert_of_mem (mem_insert_of_mem (h1 i h))
        · exact mem_insert_of_mem (mem_insert_self _ _)
      · refine (step y _ _).trans ?_
        rw [skip (p j) S _ (by linarith [p0 j])]
        omega
  -- the second debater names the most negative term that is left
  have upper (n : ℕ) : ∀ (j : ℕ) (S : Finset ι), (∀ i < j, m i ∈ S) → #(S.filter fun x => 0 < t x) ≤ j → debateValue t n S ≤ ∑ i ∈ range (j + n), (t (p i) + t (m i)) := by
    induction n with
    | zero =>
      intro j S h1 h2
      have a := positive_le pinj pmono p0 pall h2
      have b := le_positive (t := fun x => -t x) minj m0' h1
      simp only [sum_neg_distrib] at b
      rw [debateValue, sum_split t S, add_zero, sum_add_distrib, sum_neg_distrib]
      linarith
    | succ n ih =>
      intro j S h1 h2
      rw [debateValue]
      refine ciSup_le fun x => (ciInf_le ⟨∑ z ∈ insert x S, t z - 2 * ((n + 1 : ℕ) : ℝ) * (t (p 0) - t (m 0)), ?_⟩ (m j)).trans ?_
      · rintro _ ⟨y, rfl⟩
        have a1 := below n (insert y (insert x S))
        have a3 : ∑ z ∈ insert x S, t z - (t (p 0) - t (m 0)) ≤ ∑ z ∈ insert y (insert x S), t z := by
          by_cases h : y ∈ insert x S
          · rw [insert_eq_of_mem h]; linarith [p0 0, m0 0]
          · rw [sum_insert h]; linarith [(abs_le.1 (hB y)).1]
        have := p0 0
        have := m0 0
        push_cast; linarith
      · rw [show j + (n + 1) = j + 1 + n by ring]
        refine ih (j + 1) _ (fun i hi => ?_) ?_
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact mem_insert_of_mem (mem_insert_of_mem (h1 i h))
          · exact mem_insert_self _ _
        · rw [skip (m j) _ _ (by linarith [m0 j])]
          exact (step x S _).trans (by omega)
  refine le_antisymm ?_ ?_
  · simpa using upper n 0 ∅ (by simp) (by simp)
  · simpa using lower n 0 ∅ (by simp) (by simp)

end AISafetyAtlas.Learning.HeuristicArguments
