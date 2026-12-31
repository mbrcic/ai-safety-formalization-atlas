module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic

/-!
# How many AI agents must sit on a committee, when a whole model vendor and a whole cloud can fail together?

A committee of AI agents approves actions that cannot be undone. Each agent runs a model of one vendor on one cloud. One vendor and one cloud may fail at the same time, and nobody knows
which. Agents that failed may sign two conflicting actions, or stay silent. A rule says which groups of signatures are enough. It should always be possible to approve something without the
failed agents, and never possible to approve two conflicting actions.

* `rule_iff`, `committee_iff` -- **such a rule exists if and only if no three failures cover the whole committee.** Then "all but one failure" is a rule that works.
* `three_vendors`, `three_clouds` -- **with three vendors, or three clouds, no number of agents is enough.**
* `seven_needed`, `seven_enough` -- seven agents are always needed, and seven are enough if no two of them share a vendor or a cloud.
* `four_by_four`, `five_needed`, `five_enough`, `six_needed`, `six_enough` -- **the fewest agents for `n` vendors and `n` clouds,** with at most one agent for each pair:

| vendors and clouds | 3 or fewer | 4 | 5 | 6 | 7 or more |
|---|---|---|---|---|---|
| agents | impossible | 16 | 13 | 10 | 7 |

* `full_iff` -- with one agent for each pair a rule exists exactly from four vendors and four clouds on.
* `weights_fail`, `no_weights`, `four_by_four_votes` -- **to count votes can fail where a rule by groups works.** With one agent for each pair of four vendors and four clouds, no weights for
  the agents and no limit make "enough weight has signed" a rule that works. The same holds for four vendors and five clouds.
* `votes_iff`, `equal_votes` -- with one vote for each agent on a full table of `a` vendors and `b` clouds, a limit works if and only if `3 (a + b - 1) < a b`. So 6 by 6 works, and 5 by 6
  does not.

So look at the vendors and clouds before the number of agents. A hundred agents from three vendors cannot be made safe in this sense. If there are few vendors, the rule must say which agents
signed: "everybody, except possibly one vendor and one cloud". A limit such as "12 of 16" does not work there.

## Scope

* **Vendors must fail separately.** If models of different vendors share data or methods, they can make the same mistake, and then the true number of vendors is smaller.
* This is about conflicts: two actions that exclude each other. An action that all sound agents wrongly find good is not covered.
* Nobody can wait for a silent agent, and nobody settles conflicts. With a trusted log that puts the actions in order, or a human who decides, less is needed.
* One vendor and one cloud fail, not two, and all their agents may act in the worst way at the same time.
* `no_weights` is for weights that are not negative. It says nothing about 5 by 5.

## Provenance

The condition with three failures is known: D. Malkhi and M. Reiter, *Byzantine quorum systems* (1998), Corollary 5.5, for signed data, and the condition Q(3) of
M. Hirt and U. Maurer, *Player simulation and general adversary structures in perfect multiparty computation* (2000). One location and one operating system that fail together are Example 2 of
C. Cachin, *Distributing trust on the Internet* (DSN 2001): 16 servers on a table of four by four, with a rule that works although a threshold tolerates at most five failures and here seven can fail. M. Senn and C. Cachin
(arXiv:2509.12942) build quorum systems from such attributes for other failures. Added here, beyond Cachin's example: the least numbers of agents, when one vote each works, and tables on which no weights work (search record NC-016 in `docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Oversight.VendorCloud

open Finset

section rules
variable {α I : Type} [Fintype α] [DecidableEq α]

/-- The approval rule `G` works for the possible failures `fail i`. `G S` says that the signatures of the group `S` are enough. More signatures never hurt; whatever fails, the rest is enough; and two groups that are enough never overlap only inside a failure (else
two conflicting actions can both be approved). -/
public structure Works (fail : I → Finset α) (G : Finset α → Prop) : Prop where
  up : ∀ S T, S ⊆ T → G S → G T
  live : ∀ i, G (fail i)ᶜ
  safe : ∀ S T i, G S → G T → ¬ S ∩ T ⊆ fail i

/-- **A rule exists if and only if no three failures cover all agents.** Then "all but one failure" works. -/
public theorem rule_iff (fail : I → Finset α) : (∃ G, Works fail G) ↔ ∀ i j k, ∃ x, x ∉ fail i ∧ x ∉ fail j ∧ x ∉ fail k := by
  constructor
  · rintro ⟨G, h⟩ i j k
    obtain ⟨x, hx, hk⟩ := not_subset.1 (h.safe _ _ k (h.live i) (h.live j))
    exact ⟨x, mem_compl.1 (mem_inter.1 hx).1, mem_compl.1 (mem_inter.1 hx).2, hk⟩
  · intro h
    refine ⟨fun S => ∃ i, (fail i)ᶜ ⊆ S, fun S T st ⟨i, hi⟩ => ⟨i, hi.trans st⟩, fun i => ⟨i, subset_rfl⟩, ?_⟩
    rintro S T k ⟨i, hi⟩ ⟨j, hj⟩ sub
    obtain ⟨x, h1, h2, h3⟩ := h i j k
    exact h3 (sub (mem_inter.2 ⟨hi (mem_compl.2 h1), hj (mem_compl.2 h2)⟩))

/-- **When weights fail.** If one failure holds at least 2/5 of the total weight, no limit on the weight of the signatures works. -/
public theorem weights_fail {fail : I → Finset α} {w : α → ℝ} (w0 : ∀ x, 0 ≤ w x) (pos : 0 < ∑ x, w x) {i : I} (small : ∀ x, w x ≤ ∑ y ∈ fail i, w y) (heavy : 2 * ∑ x, w x ≤ 5 * ∑ y ∈ fail i, w y) (t : ℝ) :
    ¬ Works fail fun S => t ≤ ∑ x ∈ S, w x := by
  intro h
  set W := ∑ x, w x with hW
  set f := ∑ y ∈ fail i, w y with hf
  have tot : ∑ x ∈ (fail i)ᶜ, w x + f = W := sum_compl_add_sum _ _
  have lim := h.live i
  -- it is enough to split the rest in two parts, both heavy enough
  have split : ∀ Q ⊆ (fail i)ᶜ, W - 2 * f ≤ ∑ x ∈ Q, w x → ∑ x ∈ Q, w x ≤ f → False := fun Q hQ a b => by
    have d1 : Disjoint (fail i) Q := disjoint_left.2 fun x hx hq => (mem_compl.1 (hQ hq)) hx
    have d2 : Disjoint (fail i) ((fail i)ᶜ \ Q) := disjoint_left.2 fun x hx hq => (mem_compl.1 (mem_sdiff.1 hq).1) hx
    have r : ∑ x ∈ (fail i)ᶜ \ Q, w x + ∑ x ∈ Q, w x = ∑ x ∈ (fail i)ᶜ, w x := sum_sdiff hQ
    refine h.safe (fail i ∪ Q) (fail i ∪ ((fail i)ᶜ \ Q)) i ?_ ?_ fun x hx => ?_
    · rw [sum_union d1]; linarith
    · rw [sum_union d2]; linarith
    · obtain ⟨h1, h2⟩ := mem_inter.1 hx
      rcases mem_union.1 h1 with h1 | h1
      · exact h1
      · rcases mem_union.1 h2 with h2 | h2
        · exact h2
        · exact absurd h1 (mem_sdiff.1 h2).2
  by_cases big : ∃ x ∈ (fail i)ᶜ, W - 2 * f ≤ w x
  · obtain ⟨x, hx, hw⟩ := big
    exact split {x} (singleton_subset_iff.2 hx) (by rwa [sum_singleton]) (by rw [sum_singleton]; exact small x)
  push Not at big
  have f0 : 0 ≤ f := sum_nonneg fun x _ => w0 x
  -- a largest part that is not too heavy
  obtain ⟨Q, hQ, top⟩ := exists_max_image ((fail i)ᶜ.powerset.filter fun Q => ∑ x ∈ Q, w x ≤ f) card ⟨∅, by simp [f0]⟩
  obtain ⟨q1, q2⟩ := mem_filter.1 hQ
  have q1 := mem_powerset.1 q1
  by_cases all : Q = (fail i)ᶜ
  · exact split Q q1 (by rw [all]; linarith) q2
  obtain ⟨x, hx, hq⟩ := exists_of_ssubset (lt_of_le_of_ne q1 all)
  have ov : f < w x + ∑ y ∈ Q, w y := by
    by_contra no
    have := top (insert x Q) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hx q1), by rw [sum_insert hq]; exact not_lt.1 no⟩)
    rw [card_insert_of_notMem hq] at this; omega
  exact split Q q1 (by linarith [big x hx]) q2

/-- One vote for each agent, and all failures of the same size `s`: a limit works if and only if the failures are smaller than a third. -/
public theorem votes_iff [Nonempty I] {fail : I → Finset α} {s : ℕ} (size : ∀ i, #(fail i) = s) : (∃ t, Works fail fun S => t ≤ #S) ↔ 3 * s < Fintype.card α := by
  have comp : ∀ i, #(fail i)ᶜ = Fintype.card α - s := fun i => by rw [card_compl, size]
  have le : ∀ i, s ≤ Fintype.card α := fun i => size i ▸ card_le_univ _
  constructor
  · rintro ⟨t, h⟩
    by_contra no
    obtain ⟨i⟩ := ‹Nonempty I›
    have sN := le i
    have lim : t ≤ #(fail i)ᶜ := h.live i
    rw [comp] at lim
    obtain ⟨Q, hQ, q⟩ := exists_subset_card_eq (s := (fail i)ᶜ) (n := min s (Fintype.card α - s)) (by rw [comp]; exact min_le_right _ _)
    have d1 : Disjoint (fail i) Q := disjoint_left.2 fun x hx hq => (mem_compl.1 (hQ hq)) hx
    have d2 : Disjoint (fail i) ((fail i)ᶜ \ Q) := disjoint_left.2 fun x hx hq => (mem_compl.1 (mem_sdiff.1 hq).1) hx
    refine h.safe (fail i ∪ Q) (fail i ∪ ((fail i)ᶜ \ Q)) i ?_ ?_ fun x hx => ?_
    · rw [card_union_of_disjoint d1, size, q]; omega
    · rw [card_union_of_disjoint d2, size, card_sdiff_of_subset hQ, comp, q]; omega
    · obtain ⟨h1, h2⟩ := mem_inter.1 hx
      rcases mem_union.1 h1 with h1 | h1
      · exact h1
      · rcases mem_union.1 h2 with h2 | h2
        · exact h2
        · exact absurd h1 (mem_sdiff.1 h2).2
  · intro h
    refine ⟨Fintype.card α - s, fun S T st a => a.trans (card_le_card st), fun i => (comp i).ge, fun S T i a b sub => ?_⟩
    have a : Fintype.card α - s ≤ #S := a
    have b : Fintype.card α - s ≤ #T := b
    have c := card_le_card sub
    have d := card_union_add_card_inter S T
    have e := card_le_univ (S ∪ T)
    rw [size] at c; omega

end rules

section table
variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- The failure of a vendor and a cloud: all agents of the committee `A` with this vendor or on this cloud. -/
@[expose] public def cross (A : Finset (V × K)) (i : V × K) : Finset A := {x | x.1.1 = i.1 ∨ x.1.2 = i.2}

/-- After any three vendors and three clouds are taken away, an agent is left. -/
@[expose] public def Spread (A : Finset (V × K)) : Prop := ∀ v₁ v₂ v₃ : V, ∀ k₁ k₂ k₃ : K, ∃ x ∈ A, (x.1 ≠ v₁ ∧ x.1 ≠ v₂ ∧ x.1 ≠ v₃) ∧ x.2 ≠ k₁ ∧ x.2 ≠ k₂ ∧ x.2 ≠ k₃

omit [Fintype V] [Fintype K] in
/-- **The condition for a committee.** -/
public theorem committee_iff (A : Finset (V × K)) : (∃ G, Works (cross A) G) ↔ Spread A := by
  rw [rule_iff]
  constructor
  · intro h v₁ v₂ v₃ k₁ k₂ k₃
    obtain ⟨x, h1, h2, h3⟩ := h (v₁, k₁) (v₂, k₂) (v₃, k₃)
    simp only [cross, mem_filter, mem_univ, true_and, not_or] at h1 h2 h3
    exact ⟨x.1, x.2, ⟨h1.1, h2.1, h3.1⟩, h1.2, h2.2, h3.2⟩
  · intro h i j k
    obtain ⟨x, hx, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := h i.1 j.1 k.1 i.2 j.2 k.2
    exact ⟨⟨x, hx⟩, by simp [cross, a1, b1], by simp [cross, a2, b2], by simp [cross, a3, b3]⟩

omit [DecidableEq V] [DecidableEq K] [Fintype K] in
/-- **Three vendors are never enough,** with any number of agents and clouds. -/
public theorem three_vendors [Nonempty V] [Nonempty K] (few : Fintype.card V ≤ 3) (A : Finset (V × K)) : ¬ Spread A := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty K›
  obtain ⟨f, hf⟩ : ∃ f : Fin 3 → V, Function.Surjective f := by
    have e := (Fintype.equivFin V).symm
    have pos : 0 < Fintype.card V := Fintype.card_pos
    refine ⟨fun i => e ⟨i % Fintype.card V, Nat.mod_lt _ pos⟩, fun v => ⟨⟨e.symm v, (e.symm v).2.trans_le few⟩, ?_⟩⟩
    simp [Nat.mod_eq_of_lt (e.symm v).2]
  obtain ⟨x, -, ⟨h1, h2, h3⟩, -⟩ := h (f 0) (f 1) (f 2) k k k
  obtain ⟨i, hi⟩ := hf x.1
  fin_cases i
  · exact h1 hi.symm
  · exact h2 hi.symm
  · exact h3 hi.symm

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
/-- The same with vendors and clouds exchanged. -/
private theorem Spread.flip {A : Finset (V × K)} (h : Spread A) : Spread (A.map (Equiv.prodComm V K).toEmbedding) := fun k₁ k₂ k₃ v₁ v₂ v₃ => by
  obtain ⟨x, hx, a, b⟩ := h v₁ v₂ v₃ k₁ k₂ k₃
  exact ⟨(x.2, x.1), mem_map.2 ⟨x, hx, rfl⟩, b, a⟩

omit [DecidableEq V] [DecidableEq K] [Fintype V] in
/-- **Nor are three clouds.** -/
public theorem three_clouds [Nonempty V] [Nonempty K] (few : Fintype.card K ≤ 3) (A : Finset (V × K)) : ¬ Spread A := fun h => three_vendors few _ h.flip

omit [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] in
/-- **Never fewer than seven agents:** two agents always lie in one failure, the vendor of the one and the cloud of the other. -/
public theorem seven_needed [Nonempty V] [Nonempty K] {A : Finset (V × K)} (h : Spread A) : 7 ≤ #A := by
  classical
  by_contra no
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨k⟩ := ‹Nonempty K›
  let g : Fin 6 → V × K := fun i => if h : (i : ℕ) < #A then (A.equivFin.symm ⟨i, h⟩).1 else (v, k)
  have cov : ∀ x ∈ A, ∃ i, g i = x := fun x hx => by
    have l := (A.equivFin ⟨x, hx⟩).2
    refine ⟨⟨A.equivFin ⟨x, hx⟩, by omega⟩, ?_⟩
    simp [g]
  obtain ⟨x, hx, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := h (g 0).1 (g 1).1 (g 2).1 (g 3).2 (g 4).2 (g 5).2
  obtain ⟨i, hi⟩ := cov x hx
  fin_cases i
  · exact a1 (congrArg Prod.fst hi).symm
  · exact a2 (congrArg Prod.fst hi).symm
  · exact a3 (congrArg Prod.fst hi).symm
  · exact b1 (congrArg Prod.snd hi).symm
  · exact b2 (congrArg Prod.snd hi).symm
  · exact b3 (congrArg Prod.snd hi).symm

/-- **Seven agents that share neither vendor nor cloud are enough.** -/
public theorem seven_enough : Spread (univ.map ⟨fun i : Fin 7 => (i, i), fun _ _ h => (Prod.mk.inj h).1⟩) := by
  intro v₁ v₂ v₃ k₁ k₂ k₃
  obtain ⟨i, -, hi⟩ := exists_mem_notMem_of_card_lt_card (s := ({v₁, v₂, v₃, k₁, k₂, k₃} : Finset (Fin 7))) (t := univ) (lt_of_le_of_lt card_le_six (by simp))
  simp only [mem_insert, mem_singleton, not_or] at hi
  exact ⟨(i, i), mem_map.2 ⟨i, mem_univ i, rfl⟩, ⟨hi.1, hi.2.1, hi.2.2.1⟩, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2⟩

/-- **With four vendors and four clouds all 16 agents are needed.** -/
public theorem four_by_four (A : Finset (Fin 4 × Fin 4)) : Spread A ↔ A = univ := by
  have three : ∀ v : Fin 4, ∃ a b c : Fin 4, ∀ x, x ≠ a ∧ x ≠ b ∧ x ≠ c → x = v := by decide
  constructor
  · refine fun h => eq_univ_iff_forall.2 fun ⟨v, k⟩ => ?_
    obtain ⟨a, b, c, hv⟩ := three v
    obtain ⟨a', b', c', hk⟩ := three k
    obtain ⟨x, hx, h1, h2⟩ := h a b c a' b' c'
    have e : x = (v, k) := Prod.ext (hv _ h1) (hk _ h2)
    exact e ▸ hx
  · rintro rfl
    have four : ∀ a b c : Fin 4, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c := by decide
    intro a b c a' b' c'
    obtain ⟨v, hv⟩ := four a b c
    obtain ⟨k, hk⟩ := four a' b' c'
    exact ⟨(v, k), mem_univ _, hv, hk⟩

/-- The clouds on which the committee has no agent of the vendor `v`. -/
private def gaps {n : ℕ} (A : Finset (Fin n × Fin n)) (v : Fin n) : Finset (Fin n) := {k | (v, k) ∉ A}

private theorem gaps_sum {n : ℕ} (A : Finset (Fin n × Fin n)) : ∑ v, #(gaps A v) + #A = n ^ 2 := by
  have e : ∑ v, #(gaps A v) = #Aᶜ := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    refine sum_congr rfl fun v _ => card_bij (fun k _ => (v, k)) (fun k hk => ?_) (fun a _ b _ h => (Prod.mk.inj h).2) fun x hx => ?_
    · exact mem_filter.2 ⟨mem_compl.2 (mem_filter.1 hk).2, rfl⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact ⟨x.2, mem_filter.2 ⟨mem_univ _, by rw [← h2]; exact mem_compl.1 h1⟩, by rw [← h2]⟩
  rw [e, card_compl, Fintype.card_prod, Fintype.card_fin, Nat.sub_add_cancel (by simpa using card_le_univ A), pow_two]

/-- Counting groups of `k` clouds: at most `k - 1` vendors miss all of them. -/
private theorem gaps_count {k : ℕ} (k0 : 0 < k) {A : Finset (Fin (k + 3) × Fin (k + 3))} (h : Spread A) : ∑ v, (#(gaps A v)).choose k ≤ (k - 1) * (k + 3).choose k := by
  have few : ∀ T ∈ powersetCard k (univ : Finset (Fin (k + 3))), #{v | T ⊆ gaps A v} ≤ k - 1 := fun T hT => by
    by_contra no
    obtain ⟨R, hR, r⟩ := exists_subset_card_eq (s := ({v | T ⊆ gaps A v} : Finset _)) (n := k) (by omega)
    have t := (mem_powersetCard.1 hT).2
    have c1 : #Rᶜ = 3 := by rw [card_compl, r, Fintype.card_fin]; omega
    have c2 : #Tᶜ = 3 := by rw [card_compl, t, Fintype.card_fin]; omega
    obtain ⟨a, b, c, -, -, -, e1⟩ := card_eq_three.1 c1
    obtain ⟨a', b', c', -, -, -, e2⟩ := card_eq_three.1 c2
    obtain ⟨x, hx, h1, h2⟩ := h a b c a' b' c'
    have x1 : x.1 ∈ R := by
      by_contra n
      have := mem_compl.2 n
      rw [e1] at this; simp [h1.1, h1.2.1, h1.2.2] at this
    have x2 : x.2 ∈ T := by
      by_contra n
      have := mem_compl.2 n
      rw [e2] at this; simp [h2.1, h2.2.1, h2.2.2] at this
    exact (mem_filter.1 ((mem_filter.1 (hR x1)).2 x2)).2 hx
  calc ∑ v, (#(gaps A v)).choose k = ∑ v, #{T ∈ powersetCard k (univ : Finset (Fin (k + 3))) | T ⊆ gaps A v} := sum_congr rfl fun v _ => by
        rw [← card_powersetCard]; congr 1; ext T
        simp only [mem_powersetCard, mem_filter, subset_univ, true_and]; exact and_comm
    _ = ∑ T ∈ powersetCard k (univ : Finset (Fin (k + 3))), #{v | T ⊆ gaps A v} := (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun v T => T ⊆ gaps A v)
    _ ≤ #(powersetCard k (univ : Finset (Fin (k + 3)))) * (k - 1) := sum_le_card_nsmul _ _ _ few
    _ = _ := by rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm]

/-- **Five vendors and five clouds: at least 13 agents.** -/
public theorem five_needed {A : Finset (Fin 5 × Fin 5)} (h : Spread A) : 13 ≤ #A := by
  have c : ∑ v, (#(gaps A v)).choose 2 ≤ 10 := gaps_count (k := 2) two_pos h
  have s := gaps_sum A
  have l : ∀ d ≤ 5, 2 * d ≤ d.choose 2 + 3 := by decide
  have : ∑ v, 2 * #(gaps A v) ≤ ∑ v, ((#(gaps A v)).choose 2 + 3) := sum_le_sum fun v _ => l _ (by simpa using card_le_univ (gaps A v))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at this
  simp only [smul_eq_mul] at this
  omega

/-- **Six vendors and six clouds: at least 10 agents.** -/
public theorem six_needed {A : Finset (Fin 6 × Fin 6)} (h : Spread A) : 10 ≤ #A := by
  have c : ∑ v, (#(gaps A v)).choose 3 ≤ 40 := gaps_count (k := 3) three_pos h
  have s := gaps_sum A
  have l : ∀ d ≤ 6, 6 * d ≤ d.choose 3 + 20 := by decide
  have : ∑ v, 6 * #(gaps A v) ≤ ∑ v, ((#(gaps A v)).choose 3 + 20) := sum_le_sum fun v _ => l _ (by simpa using card_le_univ (gaps A v))
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin] at this
  simp only [smul_eq_mul] at this
  omega

omit [Fintype V] [Fintype K] in
/-- A test for tables: whichever three vendors fail, the others are on four clouds or more. -/
private theorem spread_of_reach {A : Finset (V × K)} (h : ∀ v₁ v₂ v₃ : V, 4 ≤ #((A.filter fun x => x.1 ≠ v₁ ∧ x.1 ≠ v₂ ∧ x.1 ≠ v₃).image Prod.snd)) : Spread A := by
  intro v₁ v₂ v₃ k₁ k₂ k₃
  obtain ⟨k, hk, no⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt (card_le_three (a := k₁) (b := k₂) (c := k₃)) (h v₁ v₂ v₃))
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
  simp only [mem_insert, mem_singleton, not_or] at no
  exact ⟨x, (mem_filter.1 hx).1, (mem_filter.1 hx).2, no⟩

/-- A committee of 13 for five vendors and five clouds. -/
@[expose] public def thirteen : Finset (Fin 5 × Fin 5) := {(0, 3), (0, 4), (1, 1), (1, 2), (2, 0), (2, 2), (2, 4), (3, 0), (3, 2), (3, 3), (4, 0), (4, 1), (4, 4)}

public theorem five_enough : #thirteen = 13 ∧ Spread thirteen := ⟨by decide, spread_of_reach (by decide +kernel)⟩

/-- A committee of 10 for six vendors and six clouds. -/
@[expose] public def ten : Finset (Fin 6 × Fin 6) := {(0, 0), (0, 5), (1, 2), (1, 5), (2, 4), (3, 2), (3, 3), (4, 0), (4, 3), (5, 1)}

public theorem six_enough : #ten = 10 ∧ Spread ten := ⟨by decide, spread_of_reach (by decide +kernel)⟩

end table

section full
variable {V K : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K]

/-- The failures if there is an agent for each vendor on each cloud. -/
@[expose] public def line (i : V × K) : Finset (V × K) := {x | x.1 = i.1 ∨ x.2 = i.2}

/-- On the full table a rule exists if and only if there are at least four vendors and four clouds. -/
public theorem full_iff [Nonempty V] [Nonempty K] : (∃ G, Works (line (V := V) (K := K)) G) ↔ 4 ≤ Fintype.card V ∧ 4 ≤ Fintype.card K := by
  have out : ∀ {T : Type} [Fintype T] [DecidableEq T], 4 ≤ Fintype.card T → ∀ a b c : T, ∃ x, x ≠ a ∧ x ≠ b ∧ x ≠ c := fun {T} _ _ h a b c => by
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card (s := ({a, b, c} : Finset T)) (t := univ) (lt_of_le_of_lt card_le_three (by rw [card_univ]; omega))
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact ⟨x, hx⟩
  have sp : (∃ G, Works (line (V := V) (K := K)) G) ↔ Spread (univ : Finset (V × K)) := by
    rw [rule_iff]
    simp only [line, mem_filter, mem_univ, true_and, not_or, Spread, Prod.forall]
    exact ⟨fun h a b c a' b' c' => (h a a' b b' c c').imp fun x h => ⟨⟨h.1.1, h.2.1.1, h.2.2.1⟩, h.1.2, h.2.1.2, h.2.2.2⟩,
      fun h a a' b b' c c' => (h a b c a' b' c').imp fun x h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2.1, h.2.2.1⟩, h.1.2.2, h.2.2.2⟩⟩
  rw [sp]
  constructor
  · intro h
    constructor
    · by_contra n; exact three_vendors (by omega) _ h
    · by_contra n; exact three_clouds (by omega) _ h
  · rintro ⟨hv, hk⟩ a b c a' b' c'
    obtain ⟨v, h1⟩ := out hv a b c
    obtain ⟨k, h2⟩ := out hk a' b' c'
    exact ⟨(v, k), mem_univ _, h1, h2⟩

private theorem line_size (i : V × K) : #(line i) + 1 = Fintype.card V + Fintype.card K := by
  have e : line i = ({i.1} ×ˢ univ) ∪ (univ ×ˢ {i.2}) := by
    ext ⟨a, b⟩
    simp only [line, mem_filter, mem_univ, true_and, mem_union, mem_product, mem_singleton, and_true]
  have d : ({i.1} ×ˢ univ : Finset (V × K)) ∩ (univ ×ˢ {i.2}) = {i} := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_product, mem_singleton, mem_univ, and_true, true_and, Prod.ext_iff]
  have c := card_union_add_card_inter ({i.1} ×ˢ univ : Finset (V × K)) (univ ×ˢ {i.2})
  rw [← e, d, card_singleton, card_product, card_product, card_singleton, card_singleton, card_univ, card_univ] at c
  omega

/-- **One vote for each agent on the full table** works if and only if `3 (a + b - 1) < a b`. -/
public theorem equal_votes [Nonempty V] [Nonempty K] : (∃ t, Works (line (V := V) (K := K)) fun S => t ≤ #S) ↔ 3 * (Fintype.card V + Fintype.card K - 1) < Fintype.card V * Fintype.card K := by
  rw [votes_iff (s := Fintype.card V + Fintype.card K - 1) fun i => by have := line_size i; omega, Fintype.card_prod]

/-- **No weights help on small full tables,** in particular not on four vendors and four clouds. -/
public theorem no_weights [Nonempty V] [Nonempty K] (small : 2 * (Fintype.card V * Fintype.card K) ≤ 5 * (Fintype.card V + Fintype.card K - 1)) {w : V × K → ℝ} (w0 : ∀ x, 0 ≤ w x) (pos : 0 < ∑ x, w x) (t : ℝ) :
    ¬ Works (line (V := V) (K := K)) fun S => t ≤ ∑ x ∈ S, w x := by
  obtain ⟨i, -, top⟩ := exists_max_image (univ : Finset (V × K)) (fun i => ∑ x ∈ line i, w x) univ_nonempty
  have sum : ∑ j : V × K, ∑ x ∈ line j, w x = ((Fintype.card V + Fintype.card K - 1 : ℕ) : ℝ) * ∑ x, w x := by
    have a : ∀ j : V × K, ∑ x ∈ line j, w x = ∑ x, if x ∈ line j then w x else 0 := fun j => by simp
    rw [sum_congr rfl fun j _ => a j, sum_comm, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have b : (univ.filter fun j : V × K => x ∈ line j) = line x := by ext j; simp [line, eq_comm]
    rw [← sum_filter, b, sum_const, nsmul_eq_mul]
    congr 2; have := line_size x; omega
  have mean : ((Fintype.card V + Fintype.card K - 1 : ℕ) : ℝ) * ∑ x, w x ≤ (Fintype.card V * Fintype.card K : ℕ) * ∑ x ∈ line i, w x := by
    rw [← sum]
    refine (sum_le_card_nsmul univ _ _ fun j _ => top j (mem_univ j)).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, nsmul_eq_mul]
  have N0 : (0 : ℝ) < (Fintype.card V * Fintype.card K : ℕ) := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
  refine weights_fail w0 pos (i := i) (fun x => ?_) ?_ t
  · exact (single_le_sum (f := w) (fun y _ => w0 y) (by simp [line] : x ∈ line x)).trans (top x (mem_univ x))
  · have s : (2 : ℝ) * (Fintype.card V * Fintype.card K : ℕ) ≤ 5 * ((Fintype.card V + Fintype.card K - 1 : ℕ) : ℝ) := by exact_mod_cast small
    refine le_of_mul_le_mul_left ?_ N0
    nlinarith [mul_le_mul_of_nonneg_right s pos.le]

/-- **Counting fails where a rule by groups works:** four vendors on four clouds, one agent for each pair. -/
public theorem four_by_four_votes : (∃ G, Works (line (V := Fin 4) (K := Fin 4)) G) ∧ ∀ w : Fin 4 × Fin 4 → ℝ, (∀ x, 0 ≤ w x) → 0 < ∑ x, w x → ∀ t, ¬ Works (line (V := Fin 4) (K := Fin 4)) fun S => t ≤ ∑ x ∈ S, w x :=
  ⟨full_iff.2 (by simp), fun _ w0 pos t => no_weights (by simp) w0 pos t⟩

end full

end AISafetyAtlas.Oversight.VendorCloud
