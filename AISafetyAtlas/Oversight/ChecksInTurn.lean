module

public import AISafetyAtlas.Oversight.WhoChecksWhom
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# One check after the other: how few are enough to find the bad agents?

`n` AI agents check each other's work as in `WhoChecksWhom`: a good checker says the truth about the agent that it checks, a bad one says anything, and the bad ones may work together. Any
agents of up to `s` vendors may be bad. (If single agents are meant, each is its own vendor.) Now it may depend on all reports so far who checks whom next.

* `in_turn` -- **the least number of checks is exactly `n + s - 1`,** if there are at least `2 s + 1` vendors. A plan that is fixed in advance needs `n s`. For any 10 bad agents among 100:
  109, not 1000.
* `needs_turns` -- with one check less every rule can fail, for any number of agents and also if at most `s` single agents are bad: there are reports that leave two groups possible.
* `two_rounds` -- **a middle way:** make `(2 s + 1) s` checks at once among `2 s + 1` agents of different vendors, then at most `n - (2 s + 1)` checks at once by an agent that was found
  good. In the example 289 checks.

The rule behind `in_turn`: find one good agent first and let it check the others. Take one agent of each vendor, pick one of them, `x`, and ask the others about it, one by one. If `s` of them
call `x` good, it is good, since else `x` and these `s` would be bad agents of `s + 1` vendors. If more have called it bad than good, put `x` and all who were asked aside: at least half of
this group is bad, so fewer bad ones are left among the others. Start again there with a smaller `s`. The good agent that is found in the end checks everybody who is still open, and in a
group that was put aside it checks `x` first: the answer shows that all who were wrong about `x` are bad.

## Scope

* **A good checker is always right, and `s` is known.** In `in_turn` almost everything depends on one agent. If checkers make mistakes, the fixed plan is the more careful choice.
* The number is for the worst case, over all reports and all possible groups. Often fewer are needed.
* `Within q` says that `q` checks are enough if each may be chosen after the reports before it. No agent checks itself.
* For `s = 1` nothing is won: `n` checks in both cases.
* That `n + (2 s + 1) (s - 1)` is the least number for two rounds is not claimed.

## Provenance

For single agents this is the problem of knights and spies, and the number `n + s - 1` is due to P. Blecher, *On a logical problem* (Discrete Mathematics 43, 1983), who gives it in the
closing remark, with the same first step; P. Y. Wu found it too (*Partial solution to problem 81-6*, Journal of Algorithms 3, 1982, 379-380; so reported by Hakimi and Nakajima). The rule and the answers behind the floor follow M. Wildon, *Knights, spies, games
and ballot sequences* (arXiv:0903.2869). To look for a good unit first and then let it test the others was proposed by K. Nakajima in 1981; S. Hakimi and K. Nakajima, *On adaptive system
diagnosis* (IEEE Transactions on Computers 33, 1984), do it with at most `n + 2 s - 2` tests, and report the number of Blecher and Wu. R. Beigel, S. Kosaraju and G. Sullivan, *Locating faults in a
constant number of parallel testing rounds* (SPAA 1989), find a good unit with tests that are fixed in advance, three for each unit, if few units are bad. A unit is in one test at a time in
their rounds, and here an agent may make many checks in one round. Added here: the counts for vendors and for two rounds (search record NC-015 in `docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Oversight.ChecksInTurn

open Finset WhoChecksWhom

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Q` are the bad groups that are still possible. After the report `r` of `a` about `b` (`true` means bad) a group stays possible if `a` is in it, or if the report is true for it. -/
@[expose] public def Told (Q : Finset V → Prop) (a b : V) (r : Bool) : Finset V → Prop := fun F => Q F ∧ (a ∉ F → r = decide (b ∈ F))

/-- `q` checks, made one after the other, are enough to know the bad group, whatever is reported. -/
@[expose] public def Within : ℕ → (Finset V → Prop) → Prop
  | 0, Q => ∀ F G, Q F → Q G → F = G
  | q + 1, Q => (∀ F G, Q F → Q G → F = G) ∨ ∃ a b, a ≠ b ∧ ∀ r, Within q (Told Q a b r)

omit [Fintype V] in
private theorem mono_groups : ∀ {q : ℕ} {Q Q' : Finset V → Prop}, (∀ F, Q' F → Q F) → Within q Q → Within q Q'
  | 0, _, _, h, w => fun F G hF hG => w F G (h F hF) (h G hG)
  | _ + 1, _, _, h, w => w.imp (fun u F G hF hG => u F G (h F hF) (h G hG)) fun ⟨a, b, ab, k⟩ => ⟨a, b, ab, fun r => mono_groups (fun F hF => ⟨h F hF.1, hF.2⟩) (k r)⟩

omit [Fintype V] in
private theorem one_more : ∀ {q : ℕ} {Q : Finset V → Prop}, Within q Q → Within (q + 1) Q
  | 0, _, w => Or.inl w
  | _ + 1, _, w => w.imp id fun ⟨a, b, ab, k⟩ => ⟨a, b, ab, fun r => one_more (k r)⟩

omit [Fintype V] in
private theorem mono_checks {q q' : ℕ} (le : q ≤ q') {Q : Finset V → Prop} (w : Within q Q) : Within q' Q := by
  induction le with
  | refl => exact w
  | step _ ih => exact one_more ih

/-- As long as somebody was not asked about, two groups are left. -/
private theorem two_left {f : V → V} (Q : Finset V → Prop) (A D : Finset V) (hD : ∀ d ∈ D, ∀ d' ∈ D, f d = f d' → d = d') (full : ∀ v, (∀ u, f u = f v → u ∈ A) → ∃ d ∈ D, f d = f v)
    (hDA : ∀ d ∈ D, ∀ u, f u = f d → u ∈ A)
    (hQ : ∀ k : V → V, (∀ v, f (k (f v)) = f v) → (∀ v, k (f v) ∈ D ∨ k (f v) ∉ A) → (∀ d ∈ D, k (f d) = d) →
      Q (univ.filter fun v => v ≠ k (f v)) ∧ ∀ x, x ∉ A → k (f x) = x → Q (insert x (univ.filter fun v => v ≠ k (f v)))) (few : #A < Fintype.card V) : ¬ ∀ F G, Q F → Q G → F = G := by
  intro w
  obtain ⟨x, -, xA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := univ) (by rwa [card_univ])
  have pick : ∀ c, ∃ u, ∀ v, f v = c → f u = c ∧ (u ∈ D ∨ u ∉ A) ∧ (∀ d ∈ D, f d = c → u = d) ∧ (f x = c → u = x) := by
    intro c
    by_cases cx : f x = c
    · exact ⟨x, fun v _ => ⟨cx, Or.inr xA, fun d hd e => absurd (hDA d hd x (cx.trans e.symm)) xA, fun _ => rfl⟩⟩
    by_cases cd : ∃ d ∈ D, f d = c
    · obtain ⟨d, hd, e⟩ := cd
      exact ⟨d, fun v _ => ⟨e, Or.inl hd, fun d' hd' e' => hD d hd d' hd' (e.trans e'.symm), fun h => absurd h cx⟩⟩
    by_cases cu : ∃ u, f u = c ∧ u ∉ A
    · obtain ⟨u, e, uA⟩ := cu
      exact ⟨u, fun v _ => ⟨e, Or.inr uA, fun d hd e' => absurd ⟨d, hd, e'⟩ cd, fun h => absurd h cx⟩⟩
    · refine ⟨x, fun v hv => absurd ?_ cd⟩
      obtain ⟨d, hd, e⟩ := full v fun u hu => by by_contra h; exact cu ⟨u, hu.trans hv, h⟩
      exact ⟨d, hd, e.trans hv⟩
  choose k hk using pick
  obtain ⟨h1, h2⟩ := hQ k (fun v => (hk (f v) v rfl).1) (fun v => (hk (f v) v rfl).2.1) fun d hd => (hk (f d) d rfl).2.2.1 d hd rfl
  have kx := (hk (f x) x rfl).2.2.2 rfl
  have e := w _ _ h1 (h2 x xA kx)
  have : x ∈ univ.filter fun v => v ≠ k (f v) := by rw [e]; exact mem_insert_self _ _
  exact (mem_filter.1 this).2 kx.symm

/-- The second part of the floor. `f` puts the agents into classes, `k` picks one good agent from each class, and all others are bad. Agents asked about are in `A`, those called good in `D`. The last one of a class
that is asked about is called good. -/
private theorem hard_two {f : V → V} : ∀ (q : ℕ) (Q : Finset V → Prop) (A D : Finset V), D ⊆ A → (∀ d ∈ D, ∀ d' ∈ D, f d = f d' → d = d') → (∀ v, (∀ u, f u = f v → u ∈ A) → ∃ d ∈ D, f d = f v) →
    (∀ d ∈ D, ∀ u, f u = f d → u ∈ A) →
    (∀ k : V → V, (∀ v, f (k (f v)) = f v) → (∀ v, k (f v) ∈ D ∨ k (f v) ∉ A) → (∀ d ∈ D, k (f d) = d) →
      Q (univ.filter fun v => v ≠ k (f v)) ∧ ∀ x, x ∉ A → k (f x) = x → Q (insert x (univ.filter fun v => v ≠ k (f v)))) →
    #A + q < Fintype.card V → ¬ Within q Q := by
  intro q
  induction q with
  | zero =>
    intro Q A D DA hD full hDA hQ few w
    exact two_left Q A D hD full hDA hQ (by omega) w
  | succ q ih =>
    intro Q A D DA hD full hDA hQ few w
    rcases w with w | ⟨a, b, -, w⟩
    · exact two_left Q A D hD full hDA hQ (by omega) w
    by_cases bA : b ∈ A
    · -- asked about before: the same answer
      refine ih _ A D DA hD full hDA (fun k k1 k2 k3 => ?_) (by omega) (w (decide (b ∉ D)))
      have key : b ∉ D ↔ b ≠ k (f b) := by
        constructor
        · intro h e; rcases k2 b with h' | h'
          · rw [← e] at h'; exact h h'
          · rw [← e] at h'; exact h' bA
        · intro h h'; exact h (k3 b h').symm
      obtain ⟨h1, h2⟩ := hQ k k1 k2 k3
      refine ⟨⟨h1, fun _ => decide_eq_decide.2 ?_⟩, fun x xA kx => ⟨h2 x xA kx, fun _ => decide_eq_decide.2 ?_⟩⟩
      · simpa using key
      · have : b ≠ x := by rintro rfl; exact xA bA
        simpa [this] using key
    · have cA : #(insert b A) + q < Fintype.card V := by rw [card_insert_of_notMem bA]; omega
      by_cases last : ∀ u, f u = f b → u = b ∨ u ∈ A
      · -- the last one of its class: good
        refine ih _ (insert b A) (insert b D) (insert_subset_insert b DA) ?_ ?_ ?_ (fun k k1 k2 k3 => ?_) cA (w false)
        · intro d hd d' hd' e
          rcases mem_insert.1 hd with h1 | h1 <;> rcases mem_insert.1 hd' with h2 | h2
          · rw [h1, h2]
          · exact absurd (hDA d' h2 b (by rw [← h1]; exact e)) bA
          · exact absurd (hDA d h1 b (by rw [← h2]; exact e.symm)) bA
          · exact hD d h1 d' h2 e
        · intro v hv
          by_cases e : f v = f b
          · exact ⟨b, mem_insert_self _ _, e.symm⟩
          · obtain ⟨d, hd, h⟩ := full v fun u hu => (mem_insert.1 (hv u hu)).resolve_left (by rintro rfl; exact e hu.symm)
            exact ⟨d, mem_insert_of_mem hd, h⟩
        · intro d hd u hu
          rcases mem_insert.1 hd with rfl | hd
          · exact mem_insert.2 (last u hu)
          · exact mem_insert_of_mem (hDA d hd u hu)
        · obtain ⟨h1, h2⟩ := hQ k k1 (fun v => (k2 v).elim (fun h => (mem_insert.1 h).elim (fun e => Or.inr (by rw [e]; exact bA)) Or.inl) fun h => Or.inr fun h' => h (mem_insert_of_mem h'))
            fun d hd => k3 d (mem_insert_of_mem hd)
          have kb := k3 b (mem_insert_self _ _)
          refine ⟨⟨h1, fun _ => ?_⟩, fun x xA kx => ⟨h2 x (fun h => xA (mem_insert_of_mem h)) kx, fun _ => ?_⟩⟩
          · simp [kb]
          · have : b ≠ x := by rintro rfl; exact xA (mem_insert_self _ _)
            simp [kb, this]
      · -- others of its class are left: bad
        push Not at last
        obtain ⟨u, ub, u1, u2⟩ := last
        refine ih _ (insert b A) D (DA.trans (subset_insert _ _)) hD ?_ (fun d hd u hu => mem_insert_of_mem (hDA d hd u hu)) (fun k k1 k2 k3 => ?_) cA (w true)
        · intro v hv
          by_cases e : f v = f b
          · exact absurd (hv u (ub.trans e.symm)) (by simp [u1, u2])
          · exact full v fun u hu => (mem_insert.1 (hv u hu)).resolve_left (by rintro rfl; exact e hu.symm)
        · obtain ⟨h1, h2⟩ := hQ k k1 (fun v => (k2 v).imp id fun h h' => h (mem_insert_of_mem h')) k3
          have kb : b ≠ k (f b) := fun e => by
            rcases k2 b with h | h
            · rw [← e] at h; exact bA (DA h)
            · rw [← e] at h; exact h (mem_insert_self _ _)
          refine ⟨⟨h1, fun _ => ?_⟩, fun x xA kx => ⟨h2 x (fun h => xA (mem_insert_of_mem h)) kx, fun _ => ?_⟩⟩
          · simpa using kb
          · simpa using Or.inr kb

/-- The first part of the floor: the first `s - 1` answers are 'bad'. `E a b` says that `a` was asked about `b`. -/
private theorem hard_one [Nonempty V] {s : ℕ} : ∀ (j m : ℕ) (Q : Finset V → Prop) (f : V → V) (E : V → V → Prop), (∀ F : Finset V, #F ≤ s → (∀ a b, E a b → a ∉ F → b ∈ F) → Q F) → (∀ a b, E a b → f a = f b ∧ a ≠ b) →
    Fintype.card V ≤ #(univ.image f) + m → m + j + 1 = s → ∀ q, q < Fintype.card V + j → ¬ Within q Q := by
  intro j
  induction j with
  | zero =>
    intro m Q f E hQ hE cf ms q few
    refine hard_two (f := f) q Q ∅ ∅ (empty_subset _) (by simp) (fun v h => absurd (h v rfl) (notMem_empty v)) (by simp) (fun k k1 _ _ => ?_) (by simpa using few)
    have size : #(univ.filter fun v => v ≠ k (f v)) ≤ m := by
      have h1 : #(univ.image f) ≤ #(univ.filter fun v => v = k (f v)) := by
        refine card_le_card_of_injOn k (fun c hc => ?_) fun c hc c' hc' e => ?_
        · obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
          exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, by rw [k1]⟩)
        · obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 hc)
          obtain ⟨v', -, rfl⟩ := mem_image.1 (mem_coe.1 hc')
          rw [← k1 v, ← k1 v', e]
      have h2 : #(univ.filter fun v => v = k (f v)) + #(univ.filter fun v => v ≠ k (f v)) = Fintype.card V := by
        rw [← card_univ]; exact card_filter_add_card_filter_not _
      omega
    have ok : ∀ a b, E a b → a ∉ (univ.filter fun v => v ≠ k (f v)) → b ∈ univ.filter fun v => v ≠ k (f v) := fun a b h ha => by
      obtain ⟨h1, h2⟩ := hE a b h
      simp only [mem_filter, mem_univ, true_and, not_not] at ha ⊢
      rw [← h1, ← ha]; exact h2.symm
    exact ⟨hQ _ (by omega) ok, fun x _ _ => hQ _ ((card_insert_le _ _).trans (by omega)) fun a b h ha => mem_insert_of_mem (ok a b h fun h' => ha (mem_insert_of_mem h'))⟩
  | succ j ih =>
    intro m Q f E hQ hE cf ms q few w
    have now := ih (m + 1) Q f E hQ hE (by omega) (by omega)
    by_cases small : q < Fintype.card V + j
    · exact now q small w
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · have := Fintype.card_pos (α := V)
        omega
      · exact ⟨q - 1, by omega⟩
    rcases w with w | ⟨a, b, ab, w⟩
    · have := Fintype.card_pos (α := V)
      exact now 0 (by omega) w
    refine ih (m + 1) (Told Q a b true) (fun v => if f v = f a then f b else f v) (fun x y => E x y ∨ x = a ∧ y = b) (fun F hF h => ⟨hQ F hF fun x y e => h x y (Or.inl e), fun aF => ?_⟩) ?_ ?_ (by omega) p (by omega) (w true)
    · exact (decide_eq_true (h a b (Or.inr ⟨rfl, rfl⟩) aF)).symm
    · rintro x y (e | ⟨rfl, rfl⟩)
      · obtain ⟨h1, h2⟩ := hE x y e
        exact ⟨by simp only [h1], h2⟩
      · refine ⟨?_, ab⟩
        simp only [if_true]; split_ifs <;> rfl
    · have : univ.image f ⊆ insert (f a) (univ.image fun v => if f v = f a then f b else f v) := fun c hc => by
        obtain ⟨v, -, rfl⟩ := mem_image.1 hc
        by_cases e : f v = f a
        · rw [e]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_image.2 ⟨v, mem_univ _, if_neg e⟩)
      have := (card_le_card this).trans (card_insert_le _ _)
      omega

/-- **One check less than `n + s - 1` is not enough**, for any rule. -/
public theorem needs_turns [Nonempty V] {s : ℕ} (s0 : 1 ≤ s) {q : ℕ} (few : q + 1 < Fintype.card V + s) : ¬ Within q fun F : Finset V => #F ≤ s := by
  exact hard_one (s - 1) 0 _ id (fun _ _ => False) (fun F hF _ => hF) (by simp) (by simp) (by omega) q (by omega)

omit [Fintype V] in
/-- With a good agent at hand, `c` checks are enough to know who is bad in `X`, and to go on from there. -/
private theorem settle_one (Q : Finset V → Prop) {g : V} (hg : ∀ F, Q F → g ∉ F) (x : V) {d : ℕ} (go : ∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → (∀ F G, Q' F → Q' G → (x ∈ F ↔ x ∈ G)) → Within d Q') : Within (d + 1) Q := by
  by_cases e : g = x
  · subst e
    exact one_more (go Q (fun _ h => h) fun F G hF hG => ⟨fun h => absurd h (hg F hF), fun h => absurd h (hg G hG)⟩)
  · exact Or.inr ⟨g, x, e, fun r => go _ (fun F h => h.1) fun F G hF hG => decide_eq_decide.1 ((hF.2 (hg F hF.1)).symm.trans (hG.2 (hg G hG.1)))⟩

omit [Fintype V] in
private theorem settle_set {g : V} (X : Finset V) : ∀ (Q : Finset V → Prop), (∀ F, Q F → g ∉ F) → ∀ {d : ℕ},
    (∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → (∀ F G, Q' F → Q' G → ∀ x ∈ X, (x ∈ F ↔ x ∈ G)) → Within d Q') → Within (#X + d) Q := by
  induction X using Finset.induction_on with
  | empty => intro Q _ d go; rw [card_empty, zero_add]; exact go Q (fun _ h => h) (by simp)
  | insert x X hx ih =>
    intro Q hg d go
    rw [card_insert_of_notMem hx, show #X + 1 + d = #X + d + 1 by omega]
    refine settle_one Q hg x fun Q' h1 h2 => ih Q' (fun F hF => hg F (h1 F hF)) fun Q'' h3 h4 => go Q'' (fun F hF => h1 F (h3 F hF)) fun F G hF hG y hy => ?_
    rcases mem_insert.1 hy with rfl | hy
    · exact h2 F G (h3 F hF) (h3 G hG)
    · exact h4 F G hF hG y hy

omit [Fintype V] in
/-- `Rest Q X c`: any good agent can settle `X` with `c` checks, now or later. -/
private theorem rest_union {X Y : Finset V} {c c' : ℕ} {Q : Finset V → Prop}
    (hX : ∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → ∀ g, (∀ F, Q' F → g ∉ F) → ∀ d, (∀ Q'' : Finset V → Prop, (∀ F, Q'' F → Q' F) → (∀ F G, Q'' F → Q'' G → ∀ x ∈ X, (x ∈ F ↔ x ∈ G)) → Within d Q'') → Within (c + d) Q')
    (hY : ∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → ∀ g, (∀ F, Q' F → g ∉ F) → ∀ d, (∀ Q'' : Finset V → Prop, (∀ F, Q'' F → Q' F) → (∀ F G, Q'' F → Q'' G → ∀ x ∈ Y, (x ∈ F ↔ x ∈ G)) → Within d Q'') → Within (c' + d) Q') :
    ∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → ∀ g, (∀ F, Q' F → g ∉ F) → ∀ d, (∀ Q'' : Finset V → Prop, (∀ F, Q'' F → Q' F) → (∀ F G, Q'' F → Q'' G → ∀ x ∈ X ∪ Y, (x ∈ F ↔ x ∈ G)) → Within d Q'') → Within (c + c' + d) Q' := by
  intro Q' h g hg d go
  rw [add_assoc]
  refine hX Q' h g hg _ fun Q₂ h2 k2 => hY Q₂ (fun F hF => h F (h2 F hF)) g (fun F hF => hg F (h2 F hF)) d fun Q₃ h3 k3 => go Q₃ (fun F hF => h2 F (h3 F hF)) fun F G hF hG x hx => ?_
  rcases mem_union.1 hx with hx | hx
  · exact k2 F G (h3 F hF) (h3 G hG) x hx
  · exact k3 F G hF hG x hx

/-- A group that was put aside: `x`, those in `S` who called it good, and those in `T` who called it bad. -/
private theorem rest_group {x : V} {S T : Finset V} {p : ℕ} (cS : #S ≤ p) (cT : #T ≤ p + 1) {Q : Finset V → Prop} (hS : ∀ F, Q F → ∀ a ∈ S, a ∉ F → x ∉ F) (hT : ∀ F, Q F → ∀ a ∈ T, a ∉ F → x ∈ F) :
    ∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → ∀ g, (∀ F, Q' F → g ∉ F) → ∀ d,
      (∀ Q'' : Finset V → Prop, (∀ F, Q'' F → Q' F) → (∀ F G, Q'' F → Q'' G → ∀ y ∈ insert x (S ∪ T), (y ∈ F ↔ y ∈ G)) → Within d Q'') → Within (p + 2 + d) Q' := by
  intro Q' h g hg d go
  rw [show p + 2 + d = p + 1 + d + 1 by omega]
  refine settle_one Q' hg x fun Q₂ h2 k2 => ?_
  have hg2 : ∀ F, Q₂ F → g ∉ F := fun F hF => hg F (h2 F hF)
  by_cases bad : ∃ F, Q₂ F ∧ x ∈ F
  · obtain ⟨F₀, hF₀, xF₀⟩ := bad
    have xb : ∀ F, Q₂ F → x ∈ F := fun F hF => (k2 F₀ F hF₀ hF).1 xF₀
    refine mono_checks (by omega : #T + d ≤ p + 1 + d) (settle_set T Q₂ hg2 fun Q₃ h3 k3 => go Q₃ (fun F hF => h2 F (h3 F hF)) fun F G hF hG y hy => ?_)
    rcases mem_insert.1 hy with rfl | hy
    · exact k2 F G (h3 F hF) (h3 G hG)
    rcases mem_union.1 hy with hy | hy
    · have all : ∀ F, Q₃ F → y ∈ F := fun F hF => by by_contra n; exact hS F (h F (h2 F (h3 F hF))) y hy n (xb F (h3 F hF))
      exact ⟨fun _ => all G hG, fun _ => all F hF⟩
    · exact k3 F G hF hG y hy
  · have xb : ∀ F, Q₂ F → x ∉ F := fun F hF xF => bad ⟨F, hF, xF⟩
    refine mono_checks (by omega : #S + d ≤ p + 1 + d) (settle_set S Q₂ hg2 fun Q₃ h3 k3 => go Q₃ (fun F hF => h2 F (h3 F hF)) fun F G hF hG y hy => ?_)
    rcases mem_insert.1 hy with rfl | hy
    · exact k2 F G (h3 F hF) (h3 G hG)
    rcases mem_union.1 hy with hy | hy
    · exact k3 F G hF hG y hy
    · have all : ∀ F, Q₃ F → y ∈ F := fun F hF => by by_contra n; exact xb F (h3 F hF) (hT F (h F (h2 F (h3 F hF))) y hy n)
      exact ⟨fun _ => all G hG, fun _ => all F hF⟩

/-- **The rule.** At most `t` agents of `L` are bad and more than twice as many are there; all others can be settled with `c` checks by a good agent. -/
private theorem find (t : ℕ) : ∀ (L : Finset V) (Q : Finset V → Prop) (c : ℕ), 2 * t + 1 ≤ #L → (∀ F, Q F → #(F ∩ L) ≤ t) →
    (∀ Q' : Finset V → Prop, (∀ F, Q' F → Q F) → ∀ g, (∀ F, Q' F → g ∉ F) → ∀ d, (∀ Q'' : Finset V → Prop, (∀ F, Q'' F → Q' F) → (∀ F G, Q'' F → Q'' G → ∀ x ∈ Lᶜ, (x ∈ F ↔ x ∈ G)) → Within d Q'') → Within (c + d) Q') →
    Within (c + #L + t - 1) Q := by
  induction t using Nat.strong_induction_on with
  | _ t IH =>
  intro L Q c big hL rest
  obtain ⟨x, xL⟩ : L.Nonempty := card_pos.1 (by omega)
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · -- nobody in `L` is bad
    have none : ∀ F, Q F → ∀ y ∈ L, y ∉ F := fun F hF y hy yF => by
      have := card_pos.2 ⟨y, mem_inter.2 ⟨yF, hy⟩⟩
      have := hL F hF; omega
    refine mono_checks (by omega : c + 0 ≤ _) (rest Q (fun _ h => h) x (fun F hF => none F hF x xL) 0 fun Q' h k F G hF hG => ext fun y => ?_)
    by_cases yL : y ∈ L
    · exact ⟨fun h' => absurd h' (none F (h F hF) y yL), fun h' => absurd h' (none G (h G hG) y yL)⟩
    · exact k F G hF hG y (mem_compl.2 yL)
  -- `S` called `x` good, `T` called it bad
  have inner : ∀ (u : ℕ) (S T : Finset V) (Q' : Finset V → Prop), (∀ F, Q' F → Q F) → S ⊆ L.erase x → T ⊆ L.erase x → Disjoint S T → (∀ F, Q' F → ∀ a ∈ S, a ∉ F → x ∉ F) → (∀ F, Q' F → ∀ a ∈ T, a ∉ F → x ∈ F) →
      #T ≤ #S → #S < t → u + #S + #T = 2 * t → Within (c + #L + t - 1 - (#S + #T)) Q' := by
    intro u
    induction u with
    | zero => intro S T Q' _ _ _ _ _ _ h1 h2 h3; omega
    | succ u ih =>
      intro S T Q' QQ SL TL dis hS hT h1 h2 h3
      have xS : x ∉ S := fun h => (mem_erase.1 (SL h)).1 rfl
      have xT : x ∉ T := fun h => (mem_erase.1 (TL h)).1 rfl
      have cU : #(insert x (S ∪ T)) = #S + #T + 1 := by
        rw [card_insert_of_notMem (by rw [mem_union, not_or]; exact ⟨xS, xT⟩), card_union_of_disjoint dis]
      obtain ⟨y, yL, yU⟩ := exists_mem_notMem_of_card_lt_card (s := insert x (S ∪ T)) (t := L) (by omega)
      rw [mem_insert, mem_union, not_or, not_or] at yU
      obtain ⟨yx, yS, yT⟩ := yU
      have yL' : y ∈ L.erase x := mem_erase.2 ⟨yx, yL⟩
      rw [show c + #L + t - 1 - (#S + #T) = (c + #L + t - 1 - (#S + #T) - 1) + 1 by omega]
      refine Or.inr ⟨y, x, yx, fun r => ?_⟩
      have Q1 : ∀ F, Told Q' y x r F → Q F := fun F hF => QQ F hF.1
      cases r with
      | true =>
        have cT : #(insert y T) = #T + 1 := card_insert_of_notMem yT
        have TL' : insert y T ⊆ L.erase x := insert_subset yL' TL
        have dis' : Disjoint S (insert y T) := disjoint_insert_right.2 ⟨yS, dis⟩
        have hT' : ∀ F, Told Q' y x true F → ∀ a ∈ insert y T, a ∉ F → x ∈ F := fun F hF a ha aF => by
          rcases mem_insert.1 ha with rfl | ha
          · exact of_decide_eq_true (hF.2 aF).symm
          · exact hT F hF.1 a ha aF
        have hS' : ∀ F, Told Q' y x true F → ∀ a ∈ S, a ∉ F → x ∉ F := fun F hF => hS F hF.1
        by_cases more : #T + 1 ≤ #S
        · have := ih S (insert y T) _ Q1 SL TL' dis' hS' hT' (by omega) h2 (by omega)
          rw [cT] at this
          exact mono_checks (by omega) this
        · -- put the group aside
          set U := insert x (S ∪ insert y T) with hU
          have UL : U ⊆ L := insert_subset xL (union_subset (SL.trans (erase_subset _ _)) (TL'.trans (erase_subset _ _)))
          have cU' : #U = 2 * #S + 2 := by
            rw [hU, card_insert_of_notMem (by rw [mem_union, mem_insert]; rintro (h | h | h); exacts [xS h, yx h.symm, xT h]), card_union_of_disjoint dis', cT]; omega
          have cL : #(L \ U) = #L - (2 * #S + 2) := by rw [card_sdiff_of_subset UL, cU']
          have cUL := card_le_card UL
          have e : (L \ U)ᶜ = Lᶜ ∪ U := by ext z; simp only [mem_compl, mem_sdiff, mem_union]; tauto
          have fewer : ∀ F, Told Q' y x true F → #(F ∩ (L \ U)) ≤ t - (#S + 1) := fun F hF => by
            have h := hL F (Q1 F hF)
            have : ∃ Z ⊆ F ∩ U, #S + 1 ≤ #Z := by
              by_cases xF : x ∈ F
              · refine ⟨insert x S, insert_subset (mem_inter.2 ⟨xF, mem_insert_self _ _⟩) fun a ha => mem_inter.2 ⟨?_, mem_insert_of_mem (mem_union_left _ ha)⟩, by rw [card_insert_of_notMem xS]⟩
                by_contra aF; exact hS' F hF a ha aF xF
              · refine ⟨insert y T, fun a ha => mem_inter.2 ⟨?_, mem_insert_of_mem (mem_union_right _ ha)⟩, by omega⟩
                by_contra aF; exact xF (hT' F hF a ha aF)
            obtain ⟨Z, ZU, cZ⟩ := this
            have d : Disjoint (F ∩ (L \ U)) (F ∩ U) := disjoint_left.2 fun a h1 h2 => (mem_sdiff.1 (mem_inter.1 h1).2).2 (mem_inter.1 h2).2
            have : #(F ∩ (L \ U)) + #(F ∩ U) ≤ #(F ∩ L) := by
              rw [← card_union_of_disjoint d]
              exact card_le_card (union_subset (inter_subset_inter_left sdiff_subset) (inter_subset_inter_left UL))
            have := card_le_card ZU
            omega
          have R := rest_union (Q := Told Q' y x true) (fun Q₂ h => rest Q₂ fun F hF => Q1 F (h F hF)) (rest_group (p := #S) le_rfl (by omega) hS' hT')
          rw [← hU, ← e] at R
          have := IH (t - (#S + 1)) (by omega) (L \ U) (Told Q' y x true) (c + (#S + 2)) (by omega) fewer R
          exact mono_checks (by omega) this
      | false =>
        have cS : #(insert y S) = #S + 1 := card_insert_of_notMem yS
        have SL' : insert y S ⊆ L.erase x := insert_subset yL' SL
        have dis' : Disjoint (insert y S) T := disjoint_insert_left.2 ⟨yT, dis⟩
        have hS' : ∀ F, Told Q' y x false F → ∀ a ∈ insert y S, a ∉ F → x ∉ F := fun F hF a ha aF => by
          rcases mem_insert.1 ha with rfl | ha
          · exact of_decide_eq_false (hF.2 aF).symm
          · exact hS F hF.1 a ha aF
        have hT' : ∀ F, Told Q' y x false F → ∀ a ∈ T, a ∉ F → x ∈ F := fun F hF => hT F hF.1
        by_cases more : #S + 1 < t
        · have := ih (insert y S) T _ Q1 SL' TL dis' hS' hT' (by omega) (by omega) (by omega)
          rw [cS] at this
          exact mono_checks (by omega) this
        · -- `x` is good
          have good : ∀ F, Told Q' y x false F → x ∉ F := fun F hF xF => by
            have : insert x (insert y S) ⊆ F ∩ L := insert_subset (mem_inter.2 ⟨xF, xL⟩) fun a ha => mem_inter.2 ⟨by by_contra aF; exact hS' F hF a ha aF xF, (mem_erase.1 (SL' ha)).2⟩
            have := card_le_card this
            rw [card_insert_of_notMem (by rw [mem_insert]; rintro (h | h); exacts [yx h.symm, xS h]), cS] at this
            have := hL F (Q1 F hF)
            omega
          have cR : #(L \ insert x T) = #L - (#T + 1) := by
            rw [card_sdiff_of_subset (insert_subset xL (TL.trans (erase_subset _ _))), card_insert_of_notMem xT]
          have := rest (Told Q' y x false) Q1 x good (#(L \ insert x T) + 0) fun Q₂ h k => settle_set (L \ insert x T) Q₂ (fun F hF => good F (h F hF)) fun Q₃ h3 k3 F G hF hG => ext fun z => by
            by_cases zL : z ∈ L
            · by_cases zU : z ∈ insert x T
              · rcases mem_insert.1 zU with rfl | zT
                · exact ⟨fun h' => absurd h' (good F (h F (h3 F hF))), fun h' => absurd h' (good G (h G (h3 G hG)))⟩
                · have all : ∀ F, Q₃ F → z ∈ F := fun F hF => by by_contra n; exact good F (h F (h3 F hF)) (hT' F (h F (h3 F hF)) z zT n)
                  exact ⟨fun _ => all G hG, fun _ => all F hF⟩
              · exact k3 F G hF hG z (mem_sdiff.2 ⟨zL, zU⟩)
            · exact k F G (h3 F hF) (h3 G hG) z (mem_compl.2 zL)
          exact mono_checks (by omega) this
  have := inner (2 * t) ∅ ∅ Q (fun _ h => h) (empty_subset _) (empty_subset _) (disjoint_empty_left _) (by simp) (by simp) (by simp) (by simpa using t0) (by simp)
  simpa using this

/-- **The exact number of checks in turn.** `g` gives the vendor of an agent. -/
public theorem in_turn {K : Type*} [Fintype K] [DecidableEq K] {g : V → K} (all : Function.Surjective g) {s : ℕ} (s0 : 1 ≤ s) (many : 2 * s + 1 ≤ Fintype.card K) (q : ℕ) :
    Within q (fun F : Finset V => #(F.image g) ≤ s) ↔ Fintype.card V + s - 1 ≤ q := by
  have cK : Fintype.card K ≤ Fintype.card V := Fintype.card_le_of_surjective g all
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  constructor
  · intro w
    by_contra few
    exact needs_turns s0 (q := q) (by omega) (mono_groups (fun F hF => card_image_le.trans hF) w)
  · intro enough
    set r := Function.surjInv all with hr
    have gr : ∀ k, g (r k) = k := Function.surjInv_eq all
    have inj : Function.Injective r := fun k l h => by rw [← gr k, ← gr l, h]
    set L := univ.image r with hL
    have cL : #L = Fintype.card K := by rw [hL, card_image_of_injective _ inj, card_univ]
    refine mono_checks ?_ (find s L _ #Lᶜ (by omega) (fun F hF => ?_) fun Q' _ x hx d go => settle_set Lᶜ Q' hx go)
    · rw [card_compl]; omega
    · refine le_trans (card_le_card_of_injOn g (fun a ha => ?_) fun a ha b hb e => ?_) hF
      · exact mem_coe.2 (mem_image_of_mem g (mem_inter.1 (mem_coe.1 ha)).1)
      · obtain ⟨k, -, rfl⟩ := mem_image.1 (mem_inter.1 (mem_coe.1 ha)).2
        obtain ⟨l, -, rfl⟩ := mem_image.1 (mem_inter.1 (mem_coe.1 hb)).2
        rw [gr, gr] at e; rw [e]

/-- **Two rounds.** The second plan may depend on the reports `R₁` of the first. -/
public theorem two_rounds {K : Type*} [Fintype K] [DecidableEq K] {g : V → K} (all : Function.Surjective g) {s : ℕ} (many : 2 * s + 1 ≤ Fintype.card K) :
    ∃ C₁ : Finset (V × V), #C₁ = (2 * s + 1) * s ∧ ∀ R₁, ∃ C₂ : Finset (V × V), #C₂ + (2 * s + 1) ≤ Fintype.card V ∧
      ∀ R₂ F G, #(F.image g) ≤ s → #(G.image g) ≤ s → Fits C₁ F R₁ → Fits C₁ G R₁ → Fits C₂ F R₂ → Fits C₂ G R₂ → F = G := by
  obtain ⟨e⟩ : Nonempty (ZMod (2 * s + 1) ↪ K) := Function.Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  set r : ZMod (2 * s + 1) → V := fun k => Function.surjInv all (e k) with hr
  have gr : ∀ k, g (r k) = e k := fun k => Function.surjInv_eq all (e k)
  have inj : Function.Injective r := fun k l h => e.injective (by rw [← gr k, ← gr l, h])
  obtain ⟨id1, cr⟩ := ring_exact (n := 2 * s + 1) (t := s) le_rfl
  have cV : 2 * s + 1 ≤ Fintype.card V := by
    have := Fintype.card_le_of_injective r inj
    rwa [ZMod.card] at this
  let T : Finset V → Finset (ZMod (2 * s + 1)) := fun F => univ.filter fun k => r k ∈ F
  have cT : ∀ F : Finset V, #(F.image g) ≤ s → #(T F) ≤ s := fun F hF => by
    refine le_trans (card_le_card_of_injOn e (fun k hk => ?_) e.injective.injOn) hF
    rw [← gr k]; exact mem_coe.2 (mem_image_of_mem g (mem_filter.1 (mem_coe.1 hk)).2)
  refine ⟨(ring (2 * s + 1) s).image (Prod.map r r), by rw [card_image_of_injective _ (inj.prodMap inj), cr], fun R₁ => ?_⟩
  have fit : ∀ F, Fits ((ring (2 * s + 1) s).image (Prod.map r r)) F R₁ → Fits (ring (2 * s + 1) s) (T F) fun k l => R₁ (r k) (r l) := fun F h k l hkl hk => by
    have := h (r k) (r l) (mem_image.2 ⟨(k, l), hkl, rfl⟩) fun h' => hk (mem_filter.2 ⟨mem_univ _, h'⟩)
    change R₁ (r k) (r l) = _
    rw [this]; exact decide_eq_decide.2 (by simp [T])
  by_cases some : ∃ F₀ : Finset V, #(F₀.image g) ≤ s ∧ Fits ((ring (2 * s + 1) s).image (Prod.map r r)) F₀ R₁
  · obtain ⟨F₀, h0, h1⟩ := some
    obtain ⟨k, -, hk⟩ := exists_mem_notMem_of_card_lt_card (s := T F₀) (t := univ) (by rw [card_univ, ZMod.card]; have := cT F₀ h0; omega)
    refine ⟨(univ.image r)ᶜ.image fun y => (r k, y), ?_, fun R₂ F G hF hG f1 g1 f2 g2 => ?_⟩
    · rw [card_image_of_injective _ fun y y' h => (Prod.ext_iff.1 h).2, card_compl, card_image_of_injective _ inj, card_univ, ZMod.card]; omega
    · have eF := id1 (T F) (T F₀) (cT F hF) (cT F₀ h0) _ (fit F f1) (fit F₀ h1)
      have eG := id1 (T G) (T F₀) (cT G hG) (cT F₀ h0) _ (fit G g1) (fit F₀ h1)
      have kF : r k ∉ F := fun h => hk (eF ▸ mem_filter.2 ⟨mem_univ _, h⟩)
      have kG : r k ∉ G := fun h => hk (eG ▸ mem_filter.2 ⟨mem_univ _, h⟩)
      ext y
      by_cases hy : y ∈ univ.image r
      · obtain ⟨l, -, rfl⟩ := mem_image.1 hy
        have := Finset.ext_iff.1 (eF.trans eG.symm) l
        simpa [T] using this
      · have m : (r k, y) ∈ (univ.image r)ᶜ.image fun y => (r k, y) := mem_image_of_mem _ (mem_compl.2 hy)
        exact decide_eq_decide.1 ((f2 _ _ m kF).symm.trans (g2 _ _ m kG))
  · exact ⟨∅, by simpa using cV, fun R₂ F G hF _ f1 => absurd ⟨F, hF, f1⟩ some⟩

end AISafetyAtlas.Oversight.ChecksInTurn
