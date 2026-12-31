module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import Mathlib.Tactic

/-!
# Who chooses the comparisons? Which answers can a reward model be made to rank first

People compare answers two at a time. `p i j` is the share that prefers `i` to `j`. A model with one score for each answer is fitted, as in a leaderboard or a table of rewards. People
differ, so usually no scores explain all shares, and then the fit depends on **how often each pair was shown**: the design `w`. Whoever chooses the pairs (a matchmaker, an active-learning
rule, an AI that decides what is shown) has some control over the result, with no false answer from anybody.

* `fit_iff` -- **which scores can come out:** exactly those without an overrated group, that is a group whose lead over the others is at least what the direct comparisons say for each pair,
  and more for one.
* `canTop_iff` -- **which answers can be made the single best:** `a` can, if and only if there is a tree of comparisons from `a` to all other answers in which the running total of the margins
  `m` stays positive.
* `canTop_walk` -- **a cheap check:** if some answer cannot be reached from `a` by a walk with positive running totals, then `a` can never be first.
* `loser_never_top` -- an answer that wins no direct comparison is never first.
* `exact_shares` -- if some scores explain all shares, only the true best can be first. So the control exists only because people differ from the model.
* `winner_displaced` -- five voters, three answers: `0` beats both others by 3 to 2, and still `1` can be made first.
* `fit_unique` -- a design fixes the scores up to a common shift, so "the first answer of a design" makes sense.

So do not accept a top answer from such a fit without a look at how the pairs were chosen. If the cheap check excludes every rival, the choice of pairs did not matter. Otherwise report the
direct comparisons, or fix the design before the data.

## Scope

* Endless data for each pair, no sampling noise. Each pair is shown at least a little.
* One score for each answer. A neural reward model that shares information between answers is not covered.
* `σ` is any increasing function with `σ (-x) = 1 - σ x`, for instance the logistic one (Bradley and Terry). Each share must be a value of `σ`. The margin `m i j` is the lead that gives the
  share `p i j`.
* That each design has a fit is standard for the logistic `σ` and is not proved here.
* `canTop_walk` goes in one direction only. An answer that passes the check may still not be able to come first.

## Provenance

A. Hamilton, A. Kalenkova and M. Roughan, *Elo ratings in the presense of intransitivity* (arXiv:2412.14427), prove that the fit depends on the pairs that were compared if no scores explain all
shares (Theorem 4.1, with designs on trees), and that a connected design has exactly one fit (Theorems 5.1 and 6.1), which gives `fit_unique`. See also arXiv:2602.10286. Added here: which scores, and
which first answers, can come out over all designs (search record NC-019 in `docs/provenance/formalization-search.json`).
-/


open Finset

namespace AISafetyAtlas.Goodhart.PairChoice

variable {I : Type} [Fintype I] [DecidableEq I]

/-- How a lead in score becomes a share of preferences. -/
public structure Link (σ : ℝ → ℝ) : Prop where
  mono : StrictMono σ
  symm : ∀ x, σ (-x) = 1 - σ x

/-- How often each pair is shown. Each pair gets a positive weight. -/
@[expose] public def Design (w : I → I → ℝ) : Prop := ∀ i j, i ≠ j → 0 < w i j ∧ w i j = w j i

/-- The scores `r` are fitted to the shares `p` with the design `w`: for each answer the weighted errors add up to zero. For the logistic `σ` these are the equations of the greatest likelihood. -/
@[expose] public def Fit (σ : ℝ → ℝ) (p w : I → I → ℝ) (r : I → ℝ) : Prop := ∀ i, ∑ j with j ≠ i, w i j * (p i j - σ (r i - r j)) = 0

/-- The margins `m` explain the shares `p` pair by pair, and each pair of shares adds up to 1. -/
public structure Margins (σ : ℝ → ℝ) (p m : I → I → ℝ) : Prop where
  share : ∀ i j, i ≠ j → p i j = σ (m i j)
  both : ∀ i j, i ≠ j → p i j + p j i = 1

/-- With some design, `a` is the single first answer. -/
@[expose] public def CanTop (σ : ℝ → ℝ) (p : I → I → ℝ) (a : I) : Prop := ∃ w r, Design w ∧ Fit σ p w r ∧ ∀ j, j ≠ a → r j < r a

/-- Each answer in `S` leads each answer outside by at least the margin of the pair, and one leads by more. -/
@[expose] public def Overrated (m : I → I → ℝ) (r : I → ℝ) (S : Finset I) : Prop := (∀ i ∈ S, ∀ j ∉ S, m i j ≤ r i - r j) ∧ ∃ i ∈ S, ∃ j ∉ S, m i j < r i - r j

/-- A tree of comparisons from `a` to all other answers. `total` adds up the margins along the way from `a`, and it is positive at each other answer. -/
public structure Tree (m : I → I → ℝ) (a : I) where
  parent : I → I
  depth : I → ℕ
  total : I → ℝ
  down : ∀ j, j ≠ a → depth (parent j) < depth j
  start : total a = 0
  step : ∀ j, j ≠ a → total j = total (parent j) + m (parent j) j
  pos : ∀ j, j ≠ a → 0 < total j

/-- `Walk m a j x`: some walk from `a` to `j` has the total margin `x`, and the running total was positive after each step. -/
public inductive Walk (m : I → I → ℝ) (a : I) : I → ℝ → Prop
  | start : Walk m a a 0
  | step {i j : I} {x : ℝ} : Walk m a i x → i ≠ j → 0 < x + m i j → Walk m a j (x + m i j)

/-- One unit sent along a path. -/
private theorem path_flow {R : I → I → Prop} {i j : I} (h : Relation.ReflTransGen R i j) : ∃ f : I → I → ℝ, (∀ x y, 0 ≤ f x y) ∧ (∀ x y, f x y ≠ 0 → R x y) ∧
    ∀ x, ∑ y, f x y - ∑ y, f y x = (if x = i then 1 else 0) - if x = j then 1 else 0 := by
  induction h with
  | refl => exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h, fun x => by simp⟩
  | @tail k l _ kl ih =>
    obtain ⟨f, f0, fR, fs⟩ := ih
    refine ⟨fun x y => f x y + if x = k ∧ y = l then 1 else 0, fun x y => add_nonneg (f0 x y) (by split_ifs <;> norm_num), fun x y h => ?_, fun x => ?_⟩
    · by_cases e : x = k ∧ y = l
      · rw [e.1, e.2]; exact kl
      · exact fR x y (by simpa [e] using h)
    · have a : ∑ y, (if x = k ∧ y = l then (1 : ℝ) else 0) = if x = k then 1 else 0 := by by_cases e : x = k <;> simp [e]
      have b : ∑ y, (if y = k ∧ x = l then (1 : ℝ) else 0) = if x = l then 1 else 0 := by by_cases e : x = l <;> simp [e]
      rw [sum_add_distrib, sum_add_distrib, a, b]
      linarith [fs x]

omit [Fintype I] [DecidableEq I] in
/-- The margin of a pair changes its sign with the order. -/
private theorem skew {σ : ℝ → ℝ} (hσ : Link σ) {p m : I → I → ℝ} (hm : Margins σ p m) {i j : I} (h : i ≠ j) : m j i = -m i j := by
  apply hσ.mono.injective
  rw [hσ.symm, ← hm.share i j h, ← hm.share j i h.symm]; linarith [hm.both i j h]

/-- The errors of a design as a flow between answers. -/
private theorem flow_of_fit {σ : ℝ → ℝ} (hσ : Link σ) {p m w : I → I → ℝ} (hm : Margins σ p m) (hw : Design w) {r : I → ℝ} (h : Fit σ p w r) :
    ∃ F : I → I → ℝ, (∀ i j, F j i = -F i j) ∧ (∀ i, ∑ j, F i j = 0) ∧ ∀ i j, i ≠ j → (0 < F i j ↔ r i - r j < m i j) := by
  refine ⟨fun i j => if j ≠ i then w i j * (p i j - σ (r i - r j)) else 0, fun i j => ?_, fun i => by rw [← sum_filter]; exact h i, fun i j ij => ?_⟩
  · by_cases e : i = j
    · subst e; simp
    · simp only [ne_eq, e, Ne.symm e, not_false_eq_true, if_true]
      rw [(hw i j e).2, show r j - r i = -(r i - r j) by ring, hσ.symm]
      have := hm.both i j e
      rw [show p j i = 1 - p i j by linarith]; ring
  · simp only [ne_eq, ij.symm, not_false_eq_true, if_true]
    rw [mul_pos_iff_of_pos_left (hw i j ij).1, sub_pos, hm.share i j ij, hσ.mono.lt_iff_lt]

/-- Each flow with the right signs comes from a design. -/
private theorem fit_of_flow {σ : ℝ → ℝ} (hσ : Link σ) {p m : I → I → ℝ} (hm : Margins σ p m) {r : I → ℝ} {F : I → I → ℝ} (anti : ∀ i j, F j i = -F i j) (zero : ∀ i, ∑ j, F i j = 0)
    (sign : ∀ i j, i ≠ j → (0 < F i j ↔ r i - r j < m i j)) : ∃ w, Design w ∧ Fit σ p w r := by
  have pos : ∀ i j, i ≠ j → (0 < F i j ↔ 0 < p i j - σ (r i - r j)) := fun i j h => by rw [sign i j h, sub_pos, hm.share i j h, hσ.mono.lt_iff_lt]
  have swap : ∀ i j, i ≠ j → p j i - σ (r j - r i) = -(p i j - σ (r i - r j)) := fun i j h => by
    rw [show r j - r i = -(r i - r j) by ring, hσ.symm]; linarith [hm.both i j h]
  have neg : ∀ i j, i ≠ j → (F i j < 0 ↔ p i j - σ (r i - r j) < 0) := fun i j h => by
    have := pos j i h.symm
    rw [anti i j, swap i j h, neg_pos, neg_pos] at this; exact this
  refine ⟨fun i j => if F i j = 0 then 1 else F i j / (p i j - σ (r i - r j)), fun i j h => ⟨?_, ?_⟩, fun i => ?_⟩
  · dsimp only
    split_ifs with e
    · exact one_pos
    · rcases lt_or_gt_of_ne e with n | n
      · exact div_pos_of_neg_of_neg n ((neg i j h).1 n)
      · exact div_pos n ((pos i j h).1 n)
  · dsimp only
    rw [anti i j, swap i j h, neg_div_neg_eq]; simp only [neg_eq_zero]
  · have F0 : F i i = 0 := by have := anti i i; linarith
    refine Eq.trans ?_ (zero i)
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : j = i
    · subst h; simp [F0]
    rw [if_pos h]
    dsimp only
    split_ifs with e
    · have h1 := mt (pos i j (Ne.symm h)).2 (by rw [e]; exact lt_irrefl 0)
      have h2 := mt (neg i j (Ne.symm h)).2 (by rw [e]; exact lt_irrefl 0)
      rw [e, one_mul]; exact le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    · refine div_mul_cancel₀ _ fun z => ?_
      rcases lt_or_gt_of_ne e with n | n
      · exact absurd ((neg i j (Ne.symm h)).1 n) (by rw [z]; exact lt_irrefl 0)
      · exact absurd ((pos i j (Ne.symm h)).1 n) (by rw [z]; exact lt_irrefl 0)

omit [Fintype I] [DecidableEq I] in
/-- Nothing is left over inside a group. -/
private theorem inside_zero {F : I → I → ℝ} (anti : ∀ i j, F j i = -F i j) (S : Finset I) : ∑ i ∈ S, ∑ j ∈ S, F i j = 0 := by
  have h : ∑ i ∈ S, ∑ j ∈ S, F i j = -∑ i ∈ S, ∑ j ∈ S, F i j := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => anti i j
  linarith

/-- A fit has no overrated group. -/
private theorem not_overrated {σ : ℝ → ℝ} (hσ : Link σ) {p m w : I → I → ℝ} (hm : Margins σ p m) (hw : Design w) {r : I → ℝ} (h : Fit σ p w r) (S : Finset I) : ¬ Overrated m r S := by
  rintro ⟨all, i, hi, j, hj, lt⟩
  obtain ⟨F, anti, zero, sign⟩ := flow_of_fit hσ hm hw h
  have ne : ∀ {i j}, i ∈ S → j ∉ S → i ≠ j := fun hi hj e => hj (e ▸ hi)
  have le : ∀ i ∈ S, ∀ j ∈ Sᶜ, F i j ≤ 0 := fun i hi j hj => by
    have hj := mem_compl.1 hj
    exact not_lt.1 fun x => absurd ((sign i j (ne hi hj)).1 x) (not_lt.2 (all i hi j hj))
  have cut : ∑ i ∈ S, ∑ j ∈ Sᶜ, F i j = 0 := by
    have h1 : ∑ i ∈ S, ∑ j, F i j = 0 := sum_eq_zero fun i _ => zero i
    simp only [← sum_add_sum_compl S] at h1
    rw [sum_add_distrib, inside_zero anti] at h1; linarith
  have h2 := (sum_eq_zero_iff_of_nonpos fun i hi => sum_nonpos (le i hi)).1 cut i hi
  have h3 := (sum_eq_zero_iff_of_nonpos (le i hi)).1 h2 j (mem_compl.2 hj)
  have ij := ne hi hj
  have h4 := (sign j i ij.symm).2 (by rw [skew hσ hm ij]; linarith)
  rw [anti i j, h3] at h4; simp at h4

/-- **A design fixes the scores up to a common shift.** -/
public theorem fit_unique {σ : ℝ → ℝ} (hσ : Link σ) {p w : I → I → ℝ} (hw : Design w) {r r' : I → ℝ} (h : Fit σ p w r) (h' : Fit σ p w r') : ∀ i j, r i - r j = r' i - r' j := by
  intro i j
  obtain ⟨k, -, top⟩ := exists_max_image univ (fun i => r i - r' i) ⟨i, mem_univ i⟩
  have le : ∀ l, r' k - r' l ≤ r k - r l := fun l => by have := top l (mem_univ l); linarith
  have z : ∑ l with l ≠ k, w k l * (σ (r k - r l) - σ (r' k - r' l)) = 0 := by
    have e := (h' k).trans (h k).symm
    rw [← sub_eq_zero, ← sum_sub_distrib] at e
    rw [← e]; exact sum_congr rfl fun l _ => by ring
  have same : ∀ l, r k - r l = r' k - r' l := fun l => by
    by_cases e : l = k
    · rw [e, sub_self, sub_self]
    · have w0 := (hw k l (Ne.symm e)).1
      have h1 := (sum_eq_zero_iff_of_nonneg fun l hl => mul_nonneg (hw k l (Ne.symm (mem_filter.1 hl).2)).1.le (sub_nonneg.2 (hσ.mono.monotone (le l)))).1 z l (mem_filter.2 ⟨mem_univ l, e⟩)
      exact hσ.mono.injective (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left w0.ne'))
  have := same i
  have := same j
  linarith

/-- **The scores that can come out are those without an overrated group.** -/
public theorem fit_iff {σ : ℝ → ℝ} (hσ : Link σ) {p m : I → I → ℝ} (hm : Margins σ p m) (r : I → ℝ) : (∃ w, Design w ∧ Fit σ p w r) ↔ ∀ S, ¬ Overrated m r S := by
  refine ⟨fun ⟨w, hw, h⟩ S => not_overrated hσ hm hw h S, fun no => ?_⟩
  let R : I → I → Prop := fun i j => i ≠ j ∧ r i - r j < m i j
  have back : ∀ u v, R u v → Relation.ReflTransGen R v u := fun u v huv => by
    classical
    by_contra hn
    refine no (univ.filter fun x => Relation.ReflTransGen R v x) ⟨fun i hi j hj => ?_, v, mem_filter.2 ⟨mem_univ v, .refl⟩, u, fun h => hn (mem_filter.1 h).2, ?_⟩
    · by_contra lt
      have hi := (mem_filter.1 hi).2
      exact hj (mem_filter.2 ⟨mem_univ j, hi.tail ⟨fun e => hj (e ▸ mem_filter.2 ⟨mem_univ i, hi⟩), not_le.1 lt⟩⟩)
    · rw [skew hσ hm huv.1]; linarith [huv.2]
  have cyc : ∀ u v, ∃ f : I → I → ℝ, (∀ x y, 0 ≤ f x y) ∧ (∀ x y, f x y ≠ 0 → R x y) ∧ (∀ x, ∑ y, f x y - ∑ y, f y x = 0) ∧ (R u v → 0 < f u v) := fun u v => by
    by_cases h : R u v
    · obtain ⟨f, f0, fR, fs⟩ := path_flow ((back u v h).tail h)
      obtain ⟨g, g0, gR, gs⟩ := path_flow (back u v h)
      refine ⟨fun x y => g x y + if x = u ∧ y = v then 1 else 0, fun x y => add_nonneg (g0 x y) (by split_ifs <;> norm_num), fun x y hx => ?_, fun x => ?_, fun _ => ?_⟩
      · by_cases e : x = u ∧ y = v
        · rw [e.1, e.2]; exact h
        · exact gR x y (by simpa [e] using hx)
      · have a : ∑ y, (if x = u ∧ y = v then (1 : ℝ) else 0) = if x = u then 1 else 0 := by by_cases e : x = u <;> simp [e]
        have b : ∑ y, (if y = u ∧ x = v then (1 : ℝ) else 0) = if x = v then 1 else 0 := by by_cases e : x = v <;> simp [e]
        rw [sum_add_distrib, sum_add_distrib, a, b]; linarith [gs x]
      · have := g0 u v; simp only [and_self, if_true]; linarith
    · exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => absurd rfl h, fun _ => by simp, fun h' => absurd h' h⟩
  choose f f0 fR fs fp using cyc
  let H : I → I → ℝ := fun x y => ∑ u, ∑ v, f u v x y
  have H0 : ∀ x y, 0 ≤ H x y := fun x y => sum_nonneg fun u _ => sum_nonneg fun v _ => f0 u v x y
  have Hp : ∀ x y, R x y → 0 < H x y := fun x y h => sum_pos' (fun u _ => sum_nonneg fun v _ => f0 u v x y) ⟨x, mem_univ x, sum_pos' (fun v _ => f0 x v x y) ⟨y, mem_univ y, fp x y h⟩⟩
  have Hz : ∀ x y, ¬ R x y → H x y = 0 := fun x y h => sum_eq_zero fun u _ => sum_eq_zero fun v _ => by_contra fun e => h (fR u v x y e)
  refine fit_of_flow hσ hm (F := fun x y => H x y - H y x) (fun i j => by ring) (fun x => ?_) fun i j ij => ⟨fun h => ?_, fun h => ?_⟩
  · have a : ∑ y, H x y = ∑ u, ∑ v, ∑ y, f u v x y := by
      rw [sum_comm]; exact sum_congr rfl fun u _ => sum_comm
    have b : ∑ y, H y x = ∑ u, ∑ v, ∑ y, f u v y x := by
      rw [sum_comm]; exact sum_congr rfl fun u _ => sum_comm
    rw [sum_sub_distrib, a, b, ← sum_sub_distrib]
    refine sum_eq_zero fun u _ => ?_
    rw [← sum_sub_distrib]; exact sum_eq_zero fun v _ => fs u v x
  · by_contra n
    have := Hz i j fun x => n x.2
    have := H0 j i
    linarith
  · have h1 := Hp i j ⟨ij, h⟩
    have h2 := Hz j i fun x => by have := x.2; rw [skew hσ hm ij] at this; linarith
    linarith

/-- **The answers that can be made the single first one.** -/
public theorem canTop_iff {σ : ℝ → ℝ} (hσ : Link σ) {p m : I → I → ℝ} (hm : Margins σ p m) (a : I) : CanTop σ p a ↔ Nonempty (Tree m a) := by
  constructor
  · rintro ⟨w, r, hw, h, top⟩
    have no := not_overrated hσ hm hw h
    have grow : ∀ n < Fintype.card I, ∃ (T : Finset I) (par : I → I) (dep : I → ℕ) (tot : I → ℝ), #T = n + 1 ∧ a ∈ T ∧ tot a = 0 ∧
        ∀ j ∈ T, j ≠ a → par j ∈ T ∧ dep (par j) < dep j ∧ tot j = tot (par j) + m (par j) j ∧ r a - r j ≤ tot j := fun n => by
      induction n with
      | zero => exact fun _ => ⟨{a}, id, fun _ => 0, fun _ => 0, card_singleton a, mem_singleton_self a, rfl, fun j hj hn => absurd (mem_singleton.1 hj) hn⟩
      | succ n ih =>
        intro hn
        obtain ⟨T, par, dep, tot, cT, aT, ta, ok⟩ := ih (by omega)
        obtain ⟨j₀, -, hj₀⟩ := exists_mem_notMem_of_card_lt_card (show #T < #(univ : Finset I) by rw [cT, card_univ]; exact hn)
        obtain ⟨i, hi, j, hj, le⟩ : ∃ i ∈ T, ∃ j, j ∉ T ∧ r i - r j ≤ m i j := by
          by_contra hx
          push Not at hx
          exact no T ⟨fun i hi j hj => (hx i hi j hj).le, a, aT, j₀, hj₀, hx a aT j₀ hj₀⟩
        have stay : ∀ {β : Type} (g : I → β) (b : β), ∀ k ∈ T, Function.update g j b k = g k := fun g b k hk => Function.update_of_ne (fun e => hj (by rw [← e]; exact hk)) b g
        refine ⟨insert j T, Function.update par j i, Function.update dep j (dep i + 1), Function.update tot j (tot i + m i j), by rw [card_insert_of_notMem hj, cT], mem_insert_of_mem aT, by rw [stay _ _ a aT, ta], fun k hk ka => ?_⟩
        rcases mem_insert.1 hk with rfl | hk
        · rw [Function.update_self, Function.update_self, Function.update_self, stay _ _ i hi, stay _ _ i hi]
          refine ⟨mem_insert_of_mem hi, Nat.lt_succ_self _, rfl, ?_⟩
          by_cases ia : i = a
          · subst ia; rw [ta]; linarith
          · linarith [(ok i hi ia).2.2.2]
        · obtain ⟨h1, h2, h3, h4⟩ := ok k hk ka
          rw [stay par _ k hk, stay dep _ k hk, stay tot _ k hk, stay dep _ _ h1, stay tot _ _ h1]
          exact ⟨mem_insert_of_mem h1, h2, h3, h4⟩
    have c0 : 0 < Fintype.card I := Fintype.card_pos_iff.2 ⟨a⟩
    obtain ⟨T, par, dep, tot, cT, aT, ta, ok⟩ := grow (Fintype.card I - 1) (by omega)
    have all : ∀ j, j ∈ T := fun j => by
      rw [eq_univ_of_card T (by omega)]; exact mem_univ j
    exact ⟨⟨par, dep, tot, fun j hj => (ok j (all j) hj).2.1, ta, fun j hj => (ok j (all j) hj).2.2.1, fun j hj => by linarith [(ok j (all j) hj).2.2.2, top j hj]⟩⟩
  · rintro ⟨T⟩
    -- the part of each margin that the tree does not explain
    set δ : I → I → ℝ := fun i j => if i = j then 0 else m i j - (T.total j - T.total i) with hδ
    have δa : ∀ i j, δ j i = -δ i j := fun i j => by
      by_cases e : i = j
      · subst e; simp [hδ]
      · simp only [hδ, e, Ne.symm e, if_false]; rw [skew hσ hm e]; ring
    -- scores that send the rest back through the pairs that the tree explains
    let L : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
      { toFun := fun x i => ∑ j, (if δ i j = 0 then x i - x j else 0) + ∑ k, x k
        map_add' := fun x y => by
          funext i
          simp only [Pi.add_apply, sum_add_distrib]
          have : ∀ j, (if δ i j = 0 then x i + y i - (x j + y j) else 0) = (if δ i j = 0 then x i - x j else 0) + if δ i j = 0 then y i - y j else 0 := fun j => by split_ifs <;> ring
          simp only [this, sum_add_distrib]; ring
        map_smul' := fun c x => by
          funext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
          congr 1
          exact sum_congr rfl fun j _ => by split_ifs <;> ring }
    have anti : ∀ x : I → ℝ, ∑ i, ∑ j, (if δ i j = 0 then x i - x j else 0) = 0 := fun x => inside_zero (F := fun i j => if δ i j = 0 then x i - x j else 0) (fun i j => by
      simp only [δa i j, neg_eq_zero]; split_ifs <;> ring) univ
    have c0 : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos_iff.2 ⟨a⟩).ne'
    have sum0 : ∀ x b : I → ℝ, L x = b → ∑ i, b i = 0 → ∑ k, x k = 0 := fun x b h hb => by
      have : ∑ i, L x i = Fintype.card I * ∑ k, x k := by
        change ∑ i, (∑ j, (if δ i j = 0 then x i - x j else 0) + ∑ k, x k) = _
        rw [sum_add_distrib, anti, zero_add, sum_const, card_univ, nsmul_eq_mul]
      rw [h, hb] at this
      exact (mul_eq_zero.1 this.symm).resolve_left c0
    have inj : Function.Injective L := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have s0 := sum0 x 0 hx (by simp)
      have row : ∀ i, ∑ j, (if δ i j = 0 then x i - x j else 0) = 0 := fun i => by
        have : ∑ j, (if δ i j = 0 then x i - x j else 0) + ∑ k, x k = 0 := congrFun hx i
        linarith
      have q1 : ∑ i, ∑ j, x i * (if δ i j = 0 then x i - x j else 0) = 0 := sum_eq_zero fun i _ => by rw [← mul_sum, row, mul_zero]
      have q2 : ∑ i, ∑ j, x j * (if δ i j = 0 then x j - x i else 0) = 0 := by
        rw [sum_comm]
        refine (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_).trans q1
        simp only [δa i j, neg_eq_zero]
      have q3 : ∑ i, ∑ j, (if δ i j = 0 then (x i - x j) ^ 2 else 0) = 0 := by
        refine Eq.trans ?_ ((congrArg₂ (· + ·) q1 q2).trans (add_zero 0))
        rw [← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => by split_ifs <;> ring
      have near : ∀ i j, δ i j = 0 → x i = x j := fun i j h => by
        have n : ∀ i j, 0 ≤ (if δ i j = 0 then (x i - x j) ^ 2 else 0) := fun i j => by split_ifs <;> positivity
        have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => n i j).1 q3 i (mem_univ i)
        have h2 := (sum_eq_zero_iff_of_nonneg fun j _ => n i j).1 h1 j (mem_univ j)
        rw [if_pos h] at h2
        exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 h2)
      have const : ∀ d j, T.depth j ≤ d → x j = x a := fun d => by
        induction d with
        | zero => intro j hj; by_contra e; have := T.down j fun h => e (h ▸ rfl); omega
        | succ d ih =>
          intro j hj
          by_cases e : j = a
          · rw [e]
          · have dn := T.down j e
            rw [← ih (T.parent j) (by omega)]
            refine (near _ _ ?_).symm
            have pj : T.parent j ≠ j := fun h => by rw [h] at dn; exact lt_irrefl _ dn
            simp only [hδ, pj, if_false]; rw [T.step j e]; ring
      have s1 : (Fintype.card I : ℝ) * x a = 0 := by
        rw [← s0, sum_congr rfl fun j _ => const _ j le_rfl, sum_const, card_univ, nsmul_eq_mul]
      funext j
      rw [const _ j le_rfl]; exact (mul_eq_zero.1 s1).resolve_left c0
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 inj fun i => ∑ j, δ i j
    have s0 := sum0 x _ hx (inside_zero δa univ)
    have row : ∀ i, ∑ j, (if δ i j = 0 then x i - x j else 0) = ∑ j, δ i j := fun i => by
      have : ∑ j, (if δ i j = 0 then x i - x j else 0) + ∑ k, x k = ∑ j, δ i j := congrFun hx i
      linarith
    -- a small step in that direction
    have small : ∀ c d : ℝ, 0 < d → ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ε * c < d := fun c d hd =>
      (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds).eventually_lt_const hd
    have ev : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε ∧ (∀ i j, 0 < δ i j → ε * (x i - x j) < δ i j) ∧ ∀ j, j ≠ a → ε * (x j - x a) < T.total j := by
      refine (eventually_mem_nhdsWithin.mono fun ε h => h).and ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => ?_).and (Filter.eventually_all.2 fun j => ?_))
      · by_cases h : 0 < δ i j
        · exact (small _ _ h).mono fun ε h _ => h
        · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
      · by_cases h : j = a
        · exact Filter.Eventually.of_forall fun ε h' => absurd h h'
        · exact (small _ _ (T.pos j h)).mono fun ε h _ => h
    obtain ⟨ε, ε0, e1, e2⟩ := ev.exists
    obtain ⟨w, hw, fit⟩ := fit_of_flow hσ hm (r := fun i => -T.total i + ε * x i) (F := fun i j => if δ i j = 0 then -(x i - x j) else δ i j) (fun i j => by
        simp only [δa i j, neg_eq_zero]; split_ifs <;> ring) (fun i => by
        have : ∀ j, (if δ i j = 0 then -(x i - x j) else δ i j) = δ i j - if δ i j = 0 then x i - x j else 0 := fun j => by
          split_ifs with h
          · rw [h]; ring
          · ring
        simp only [this, sum_sub_distrib]; rw [row, sub_self]) fun i j ij => by
        have dd : δ i j = m i j - (T.total j - T.total i) := by simp only [hδ, ij, if_false]
        have goal : (-T.total i + ε * x i - (-T.total j + ε * x j) < m i j) ↔ ε * (x i - x j) < δ i j := by rw [dd]; constructor <;> intro h <;> linarith
        rw [goal]
        rcases lt_trichotomy (δ i j) 0 with h | h | h
        · have h' := e1 j i (by rw [δa i j]; linarith)
          rw [δa i j] at h'
          rw [if_neg h.ne]
          exact ⟨fun h2 => absurd h2 (not_lt.2 h.le), fun h2 => by linarith⟩
        · rw [if_pos h, h]
          constructor
          · intro h2; nlinarith
          · intro h2; by_contra h3
            have := mul_nonneg ε0.le (show 0 ≤ x i - x j by linarith); linarith
        · rw [if_neg h.ne']; exact ⟨fun _ => e1 i j h, fun _ => h⟩
    exact ⟨w, _, hw, fit, fun j hj => by have := e2 j hj; rw [T.start]; linarith⟩

/-- **A cheap check:** an answer that can be first reaches all others by walks with positive running totals. -/
public theorem canTop_walk {σ : ℝ → ℝ} (hσ : Link σ) {p m : I → I → ℝ} (hm : Margins σ p m) {a : I} (h : CanTop σ p a) (j : I) : ∃ x, Walk m a j x := by
  obtain ⟨T⟩ := (canTop_iff hσ hm a).1 h
  have : ∀ d j, T.depth j ≤ d → Walk m a j (T.total j) := fun d => by
    induction d with
    | zero =>
      intro j hj
      by_cases e : j = a
      · subst e; rw [T.start]; exact .start
      · have := T.down j e; omega
    | succ d ih =>
      intro j hj
      by_cases e : j = a
      · subst e; rw [T.start]; exact .start
      · have dn := T.down j e
        have p := T.pos j e
        rw [T.step j e] at p ⊢
        exact .step (ih _ (by omega)) (fun h => by rw [h] at dn; exact lt_irrefl _ dn) p
  exact ⟨_, this _ j le_rfl⟩

/-- **An answer that wins no comparison is never first.** -/
public theorem loser_never_top {σ : ℝ → ℝ} (hσ : Link σ) {p : I → I → ℝ} {a b : I} (ab : a ≠ b) (loses : ∀ j, j ≠ a → p a j ≤ 1 / 2) : ¬ CanTop σ p a := by
  rintro ⟨w, r, hw, h, top⟩
  have half : σ 0 = 1 / 2 := by have := hσ.symm 0; rw [neg_zero] at this; linarith
  have neg : ∀ j ∈ univ.filter (fun j => j ≠ a), w a j * (p a j - σ (r a - r j)) < 0 := fun j hj => by
    have ja := (mem_filter.1 hj).2
    refine mul_neg_of_pos_of_neg (hw a j ja.symm).1 ?_
    have := hσ.mono (sub_pos.2 (top j ja))
    linarith [loses j ja]
  exact absurd (h a) (sum_neg neg ⟨b, mem_filter.2 ⟨mem_univ b, ab.symm⟩⟩).ne

/-- **If some scores `s` explain all shares, only the best by `s` can be first.** -/
public theorem exact_shares {σ : ℝ → ℝ} (hσ : Link σ) {p : I → I → ℝ} {s : I → ℝ} (exact : ∀ i j, i ≠ j → p i j = σ (s i - s j)) {a : I} (h : CanTop σ p a) : ∀ j, j ≠ a → s j < s a := by
  obtain ⟨w, r, hw, fit, top⟩ := h
  intro j hj
  have hs : Fit σ p w s := fun i => sum_eq_zero fun k hk => by rw [exact i k (Ne.symm (mem_filter.1 hk).2), sub_self, mul_zero]
  have := fit_unique hσ hw hs fit a j
  linarith [top j hj]

/-- The logistic function. -/
@[expose] public noncomputable def logistic (x : ℝ) : ℝ := 1 / (1 + Real.exp (-x))

/-- Five voters rank the answers 0, 1, 2: three times 0 1 2, once 1 2 0, once 2 1 0. The entry is the place that the voter gives to the answer. -/
@[expose] public def place : Fin 5 → Fin 3 → ℕ := ![![0, 1, 2], ![0, 1, 2], ![0, 1, 2], ![2, 0, 1], ![2, 1, 0]]

/-- The share of these voters who prefer `i` to `j`. -/
@[expose] public noncomputable def votes (i j : Fin 3) : ℝ := #{v | place v i < place v j} / 5

/-- **A majority winner can be displaced.** Answer 0 beats each other answer by 3 to 2, and the choice of pairs decides whether 0 or 1 is first. -/
public theorem winner_displaced : (∀ j, j ≠ 0 → votes 0 j = 3 / 5) ∧ CanTop logistic votes 0 ∧ CanTop logistic votes 1 := by
  have v : ∀ i j n, #{v | place v i < place v j} = n → votes i j = n / 5 := fun i j n h => by rw [votes, h]
  have v01 : votes 0 1 = 3 / 5 := by rw [v 0 1 3 (by decide)]; norm_num
  have v02 : votes 0 2 = 3 / 5 := by rw [v 0 2 3 (by decide)]; norm_num
  have v12 : votes 1 2 = 4 / 5 := by rw [v 1 2 4 (by decide)]; norm_num
  have v10 : votes 1 0 = 2 / 5 := by rw [v 1 0 2 (by decide)]; norm_num
  have v20 : votes 2 0 = 2 / 5 := by rw [v 2 0 2 (by decide)]; norm_num
  have v21 : votes 2 1 = 1 / 5 := by rw [v 2 1 1 (by decide)]; norm_num
  have link : Link logistic := by
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · have := Real.exp_lt_exp.2 (neg_lt_neg h)
      have := Real.exp_pos (-y)
      exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    · have := Real.exp_pos x
      rw [logistic, logistic, neg_neg, Real.exp_neg]; field_simp; ring
  have inv : ∀ q : ℝ, 0 < q → q < 1 → q = logistic (Real.log (q / (1 - q))) := fun q q0 q1 => by
    have : 0 < 1 - q := by linarith
    rw [logistic, ← Real.log_inv, Real.exp_log (by positivity)]; field_simp; ring
  have mar : Margins logistic votes fun i j => Real.log (votes i j / (1 - votes i j)) := by
    refine ⟨fun i j h => inv _ ?_ ?_, fun i j h => ?_⟩ <;> fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, v01, v02, v12, v10, v20, v21]; norm_num
  have l0 : 0 < Real.log ((3 / 5) / (1 - 3 / 5)) := Real.log_pos (by norm_num)
  have l1 : 0 < Real.log ((4 / 5) / (1 - 4 / 5)) := Real.log_pos (by norm_num)
  have l2 : 0 < Real.log ((4 / 5) / (1 - 4 / 5)) + Real.log ((2 / 5) / (1 - 2 / 5)) := by rw [← Real.log_mul (by norm_num) (by norm_num)]; exact Real.log_pos (by norm_num)
  refine ⟨fun j hj => ?_, (canTop_iff link mar 0).2 ⟨⟨fun _ => 0, ![0, 1, 1], ![0, Real.log ((3 / 5) / (1 - 3 / 5)), Real.log ((3 / 5) / (1 - 3 / 5))], fun j hj => ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩⟩,
    (canTop_iff link mar 1).2 ⟨⟨![2, 1, 1], ![2, 0, 1], ![Real.log ((4 / 5) / (1 - 4 / 5)) + Real.log ((2 / 5) / (1 - 2 / 5)), 0, Real.log ((4 / 5) / (1 - 4 / 5))], fun j hj => ?_, rfl, fun j hj => ?_, fun j hj => ?_⟩⟩⟩ <;>
    fin_cases j <;> first | exact absurd rfl hj | skip
  all_goals simp [v01, v02, v12, v20]
  all_goals first | exact l0 | exact l1 | exact l2

end AISafetyAtlas.Goodhart.PairChoice
