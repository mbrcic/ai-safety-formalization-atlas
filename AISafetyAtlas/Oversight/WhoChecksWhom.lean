module

public import AISafetyAtlas.Knowledge
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic

/-!
# Who should check whom?

AI agents check each other's work. Some of them are bad, and nobody knows which. A good checker says the truth about the agent that it checks; a bad one says anything, and the bad
ones may work together. `C` is the plan: the pairs `(a, b)` such that `a` checks `b`, fixed before any report is seen.

* `identifies_iff` -- **what a plan must do, for any list of possible bad groups:** for every two different groups on the list, somebody outside both checks somebody who is in exactly
  one of them. `identifies_iff_knowable`: this is `Knowledge.Knowable` for the bad group, seen through the reports.
* `needs` -- if any `t ≥ 1` agents may be bad, at least `2 t + 1` agents are needed, and each agent needs `t` checkers, so at least `n t` checks.
* `enough` -- **`t` checkers for each agent are enough, if no two agents check each other.** `ring_exact`: let each agent check the next `t` in a ring. This makes exactly `n t` checks.
* `majority_iff` -- the usual rule, "bad if more than half of its checkers say so", needs `2 t` checkers for each agent: twice as many.
* `pair_fails` -- two agents that are checked only by each other are never told apart.
* `some_needs`, `some_enough`, `some_ring` -- **what counts is the number of vendors that can go bad, not the number of bad agents.** If any agents of up to `s` vendors may be bad, `2 s + 1`
  vendors are needed, and each agent needs checkers from `s` other vendors. This is enough if no two vendors check each other, and `n s` checks reach it.
* `whole_iff`, `whole_ring`, `whole_need` -- if a bad vendor is bad with all its agents, and at most one is, then for `v ≥ 3` vendors `v` checks in a ring of vendors are enough, however
  many agents there are, and fewer never are. With two vendors nothing helps.

So first ask which agents can be bad together. Checks inside a vendor never replace a checker from another vendor. Let each agent be checked from as many other vendors as can go bad at the
same time, let no two vendors check each other, and look for the group that explains all reports. If any 10 of 100 agents may be bad, this takes 1000 checks, and a vote 2000.

## Scope

* **A good checker is always right.** This is the strong assumption. Checkers that make mistakes need more checks, and the factor of two against the vote is not proved for them.
* If all good checkers miss the same thing, for example since they run the same model, no plan helps.
* `n t` is the least number for a plan that is fixed in advance. For checks one after the other see `ChecksInTurn`.
* `t` must be known. With more bad agents than that, a wrong group can explain all reports, and nothing shows it.
* "Bad" must show in the work that is checked. An agent that is bad only at times can look good to a checker that says the truth.
* Nothing is said about fast ways to find the group that explains the reports.

## Provenance

For single agents this is the known theory of system diagnosis: F. Preparata, G. Metze and R. Chien, *On the connection assignment problem of diagnosable systems* (1967), and
S. Hakimi and A. Amin, *Characterization of connection assignment of diagnosable systems* (1974). The first shows that `2 t + 1` agents and `t` checks
of each are needed and that a ring reaches both (Theorems 1 to 3), the second which plans are enough (Theorem 2). The parts on vendors were made
for this use, and no search was made for earlier forms. No novelty is claimed.
-/


namespace AISafetyAtlas.Oversight.WhoChecksWhom

open Finset AISafetyAtlas.Knowledge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reports `R` fit the bad group `F` if all checkers outside `F` say the truth. `R a b` is what `a` says about `b`, and `true` means bad. -/
@[expose] public def Fits (C : Finset (V × V)) (F : Finset V) (R : V → V → Bool) : Prop := ∀ a b, (a, b) ∈ C → a ∉ F → R a b = decide (b ∈ F)

/-- The plan `C` identifies the bad group among those with `P`: no reports fit two of them. -/
@[expose] public def Identifies (C : Finset (V × V)) (P : Finset V → Prop) : Prop := ∀ F G, P F → P G → ∀ R, Fits C F R → Fits C G R → F = G

/-- Those who check `b`. -/
@[expose] public def checkers (C : Finset (V × V)) (b : V) : Finset V := {a | (a, b) ∈ C}

/-- The usual rule: `b` is called bad if more than half of its checkers say so. -/
@[expose] public def Voted (C : Finset (V × V)) (R : V → V → Bool) (b : V) : Prop := #(checkers C b) < 2 * #{a ∈ checkers C b | R a b = true}

/-- Each agent checks the next `t` agents in a ring. -/
@[expose] public def ring (n t : ℕ) [NeZero n] : Finset (ZMod n × ZMod n) := {p | 1 ≤ (p.2 - p.1).val ∧ (p.2 - p.1).val ≤ t}

/-- Nobody is bad, or exactly the agents of one vendor. `g` gives the vendor of an agent. -/
@[expose] public def OneVendor {K : Type*} [DecidableEq K] (g : V → K) (F : Finset V) : Prop := F = ∅ ∨ ∃ k, F = univ.filter fun a => g a = k

private theorem mem_checkers {C : Finset (V × V)} {a b : V} : a ∈ checkers C b ↔ (a, b) ∈ C := by simp [checkers]

/-- One agent `r k` for each vendor `k`: each agent is checked by the agents `r` of the `s` vendors before its own, in a ring of `v` vendors. -/
@[expose] public def across {v : ℕ} [NeZero v] (g : V → ZMod v) (r : ZMod v → V) (s : ℕ) : Finset (V × V) := {p | p.1 = r (g p.1) ∧ 1 ≤ (g p.2 - g p.1).val ∧ (g p.2 - g p.1).val ≤ s}

/-- **What a plan must do.** -/
public theorem identifies_iff (C : Finset (V × V)) (P : Finset V → Prop) :
    Identifies C P ↔ ∀ F G, P F → P G → F ≠ G → ∃ a b, (a, b) ∈ C ∧ a ∉ F ∧ a ∉ G ∧ ¬(b ∈ F ↔ b ∈ G) := by
  constructor
  · intro h F G hF hG ne
    by_contra no
    push Not at no
    refine ne (h F G hF hG (fun a b => if a ∈ F then decide (b ∈ G) else decide (b ∈ F)) (fun a b _ ha => if_neg ha) fun a b hab ha => ?_)
    by_cases aF : a ∈ F
    · exact if_pos aF
    · change (if a ∈ F then decide (b ∈ G) else decide (b ∈ F)) = decide (b ∈ G)
      rw [if_neg aF]
      exact decide_eq_decide.2 (no a b hab aF ha)
  · intro h F G hF hG R fF fG
    by_contra ne
    obtain ⟨a, b, hab, aF, aG, hb⟩ := h F G hF hG ne
    exact hb (decide_eq_decide.1 ((fF a b hab aF).symm.trans (fG a b hab aG)))

omit [Fintype V] in
/-- A plan identifies the bad group exactly if the group is `Knowable` from the reports, among all worlds (a group on the list, and reports that fit it). -/
public theorem identifies_iff_knowable (C : Finset (V × V)) (P : Finset V → Prop) :
    Identifies C P ↔ Knowable (fun w : {w : Finset V × (V → V → Bool) // P w.1 ∧ Fits C w.1 w.2} => w.1.2) (fun w => w.1.1) := by
  rw [knowable_iff_no_collision]
  constructor
  · rintro h ⟨⟨F, R⟩, pF, fF⟩ ⟨⟨G, S⟩, pG, fG⟩ (e : R = S)
    subst e; exact h F G pF pG R fF fG
  · intro h F G pF pG R fF fG
    exact h ⟨(F, R), pF, fF⟩ ⟨(G, R), pG, fG⟩ rfl

/-- The number of checks is the sum of the numbers of checkers. -/
private theorem checks_eq (C : Finset (V × V)) (X : Finset V) : #{p ∈ C | p.2 ∈ X} = ∑ b ∈ X, #(checkers C b) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := X) fun p hp => mem_coe.2 (mem_filter.1 (mem_coe.1 hp)).2]
  refine sum_congr rfl fun b hb => ?_
  refine (card_bij (fun a _ => (a, b)) (fun a ha => ?_) (fun a _ a' _ e => (Prod.ext_iff.1 e).1) fun p hp => ?_).symm
  · exact mem_filter.2 ⟨mem_filter.2 ⟨mem_checkers.1 ha, hb⟩, rfl⟩
  · simp only [mem_filter] at hp
    exact ⟨p.1, mem_checkers.2 (by rw [← hp.2]; exact hp.1.1), by rw [← hp.2]⟩

/-- **What is needed if any `t` agents may be bad.** -/
public theorem needs [Nonempty V] {C : Finset (V × V)} (self : ∀ a, (a, a) ∉ C) {t : ℕ} (t0 : 1 ≤ t) (h : Identifies C fun F => #F ≤ t) :
    2 * t + 1 ≤ Fintype.card V ∧ (∀ b, t ≤ #(checkers C b)) ∧ Fintype.card V * t ≤ #C := by
  rw [identifies_iff] at h
  have each : ∀ b, t ≤ #(checkers C b) := fun b => by
    by_contra! small
    have nb : b ∉ checkers C b := fun hb => self b (mem_checkers.1 hb)
    obtain ⟨a, x, hax, a1, a2, hx⟩ := h (checkers C b) (insert b (checkers C b)) small.le (by rw [card_insert_of_notMem nb]; omega) fun e => nb (e ▸ mem_insert_self _ _)
    have : x = b := by
      by_contra ne
      exact hx ⟨fun h => mem_insert_of_mem h, fun h => (mem_insert.1 h).resolve_left ne⟩
    subst this
    exact a1 (mem_checkers.2 hax)
  refine ⟨?_, each, ?_⟩
  · by_contra! small
    obtain ⟨F, -, hF⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := Fintype.card V / 2) (by rw [card_univ]; omega)
    have pos := Fintype.card_pos (α := V)
    obtain ⟨a, x, -, a1, a2, -⟩ := h F Fᶜ (by rw [hF]; omega) (by rw [card_compl, hF]; omega) fun e => by
      obtain ⟨v⟩ := ‹Nonempty V›
      by_cases hv : v ∈ F
      · exact mem_compl.1 (e ▸ hv) hv
      · exact hv (e ▸ mem_compl.2 hv)
    exact a2 (mem_compl.2 a1)
  · have e := checks_eq C univ
    simp only [mem_univ, filter_true] at e
    rw [e, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun b _ => each b

/-- **`t` checkers for each agent are enough** if no two agents check each other. -/
public theorem enough {C : Finset (V × V)} {t : ℕ} (many : ∀ b, t ≤ #(checkers C b)) (oneway : ∀ a b, (a, b) ∈ C → (b, a) ∉ C) : Identifies C fun F => #F ≤ t := by
  rw [identifies_iff]
  intro F G hF hG ne
  by_contra no
  push Not at no
  set X := (F \ G) ∪ (G \ F) with hX
  have memX : ∀ b, b ∈ X ↔ ¬(b ∈ F ↔ b ∈ G) := fun b => by simp only [hX, mem_union, mem_sdiff]; tauto
  have disj : Disjoint (F \ G) (G \ F) := disjoint_left.2 fun a h1 h2 => (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1
  have cX : #X = #(F \ G) + #(G \ F) := card_union_of_disjoint disj
  have c1 : #(F \ G) + #(F ∩ G) = #F := card_sdiff_add_card_inter F G
  have c2 : #(G \ F) + #(F ∩ G) = #G := by rw [inter_comm]; exact card_sdiff_add_card_inter G F
  have pos : 0 < #X := by
    by_contra! z
    have e := card_eq_zero.1 (Nat.le_zero.1 z)
    exact ne (ext fun b => by by_contra hb; have := (memX b).2 hb; rw [e] at this; exact notMem_empty b this)
  -- the checks on `X` come from the common part or from `X` itself
  set E := {p ∈ C | p.1 ∈ X ∧ p.2 ∈ X} with hE
  have cover : {p ∈ C | p.2 ∈ X} ⊆ (F ∩ G) ×ˢ X ∪ E := fun p hp => by
    obtain ⟨pC, p2⟩ := mem_filter.1 hp
    by_cases p1 : p.1 ∈ X
    · exact mem_union_right _ (mem_filter.2 ⟨pC, p1, p2⟩)
    · refine mem_union_left _ (mem_product.2 ⟨?_, p2⟩)
      have same : p.1 ∈ F ↔ p.1 ∈ G := by by_contra h; exact p1 ((memX _).2 h)
      by_cases f : p.1 ∈ F
      · exact mem_inter.2 ⟨f, same.1 f⟩
      · exact absurd (no p.1 p.2 pC f fun g => f (same.2 g)) ((memX _).1 p2)
  have half : 2 * #E ≤ #X * #X - #X := by
    have d : Disjoint E (E.map (Equiv.prodComm V V).toEmbedding) := disjoint_left.2 fun p h1 h2 => by
      obtain ⟨q, hq, e⟩ := mem_map.1 h2
      have : (p.2, p.1) = q := by rw [← e]; rfl
      exact oneway p.1 p.2 (mem_filter.1 h1).1 (by rw [this]; exact (mem_filter.1 hq).1)
    rw [← offDiag_card, two_mul]
    nth_rewrite 2 [← card_map (Equiv.prodComm V V).toEmbedding]
    rw [← card_union_of_disjoint d]
    have loop : ∀ p ∈ C, p.1 ≠ p.2 := fun p hp e => oneway p.1 p.2 hp (by have : (p.2, p.1) = p := Prod.ext e.symm e; rw [this]; exact hp)
    refine card_le_card (union_subset (fun p hp => ?_) fun p hp => ?_)
    · obtain ⟨h1, h2, h3⟩ := mem_filter.1 hp
      exact mem_offDiag.2 ⟨h2, h3, loop p h1⟩
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      obtain ⟨h1, h2, h3⟩ := mem_filter.1 hq
      exact mem_offDiag.2 ⟨h3, h2, (loop q h1).symm⟩
  have low : #X * t ≤ #(F ∩ G) * #X + #E := by
    calc #X * t = ∑ _b ∈ X, t := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ b ∈ X, #(checkers C b) := sum_le_sum fun b _ => many b
      _ = #{p ∈ C | p.2 ∈ X} := (checks_eq C X).symm
      _ ≤ _ := (card_le_card cover).trans ((card_union_le _ _).trans (by rw [card_product]))
  have big : #X + 2 * #(F ∩ G) ≤ 2 * t := by omega
  have sq : #X ≤ #X * #X := Nat.le_mul_of_pos_left _ pos
  have h1 : 2 * (#X * t) + #X ≤ 2 * (#(F ∩ G) * #X) + #X * #X := by omega
  nlinarith [Nat.mul_le_mul_left #X big]

private theorem ring_checkers {n t : ℕ} [NeZero n] (big : 2 * t + 1 ≤ n) (b : ZMod n) : #(checkers (ring n t) b) = t := by
  have e : checkers (ring n t) b = (Icc 1 t).image fun k : ℕ => b - k := by
    ext a
    rw [mem_checkers, ring, mem_filter, mem_image]
    constructor
    · rintro ⟨-, h⟩
      exact ⟨(b - a).val, mem_Icc.2 h, by rw [ZMod.natCast_zmod_val]; ring⟩
    · rintro ⟨k, hk, rfl⟩
      have hk := mem_Icc.1 hk
      refine ⟨mem_univ _, ?_⟩
      change 1 ≤ (b - (b - (k : ZMod n))).val ∧ (b - (b - (k : ZMod n))).val ≤ t
      rw [sub_sub_cancel, ZMod.val_natCast_of_lt (by omega)]; exact hk
  rw [e, card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro k hk l hl h
    have hk := mem_Icc.1 (mem_coe.1 hk)
    have hl := mem_Icc.1 (mem_coe.1 hl)
    have h : (k : ZMod n) = l := sub_right_injective h
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at this

/-- The ring reaches the least number of checks. -/
public theorem ring_exact {n t : ℕ} [NeZero n] (big : 2 * t + 1 ≤ n) : (Identifies (ring n t) fun F => #F ≤ t) ∧ #(ring n t) = n * t := by
  refine ⟨enough (fun b => (ring_checkers big b).ge) fun a b h1 h2 => ?_, ?_⟩
  · have h1 := (mem_filter.1 h1).2
    have h2 := (mem_filter.1 h2).2
    simp only at h1 h2
    have ne : b - a ≠ 0 := fun e => by rw [e, ZMod.val_zero] at h1; omega
    have : NeZero (b - a) := ⟨ne⟩
    have := ZMod.val_neg_of_ne_zero (b - a)
    rw [neg_sub] at this
    omega
  · have e := checks_eq (ring n t) univ
    simp only [mem_univ, filter_true] at e
    rw [e, sum_congr rfl fun b _ => ring_checkers big b, sum_const, card_univ, ZMod.card, smul_eq_mul]

/-- **A vote on each agent alone needs `2 t` checkers.** -/
public theorem majority_iff {C : Finset (V × V)} (self : ∀ a, (a, a) ∉ C) {t : ℕ} (t0 : 1 ≤ t) :
    (∀ F : Finset V, #F ≤ t → ∀ R, Fits C F R → ∀ b, Voted C R b ↔ b ∈ F) ↔ ∀ b, 2 * t ≤ #(checkers C b) := by
  constructor
  · intro h b
    by_contra! small
    rcases Nat.eq_zero_or_pos #(checkers C b) with z | z
    · -- nobody checks `b`
      have := (h {b} (by rw [card_singleton]; exact t0) (fun _ x => decide (x ∈ ({b} : Finset V))) (fun _ _ _ _ => rfl) b).2 (mem_singleton_self b)
      rw [Voted, card_eq_zero.1 z] at this
      simp at this
    · obtain ⟨F, sub, hF⟩ := exists_subset_card_eq (s := checkers C b) (n := min t #(checkers C b)) (min_le_right _ _)
      have nb : b ∉ F := fun hb => self b (mem_checkers.1 (sub hb))
      refine nb ((h F (by rw [hF]; exact min_le_left _ _) (fun a x => decide (a ∈ F ∨ x ∈ F)) (fun a x _ ha => by simp [ha]) b).1 ?_)
      have e : {a ∈ checkers C b | decide (a ∈ F ∨ b ∈ F) = true} = F := by
        ext a; simp only [mem_filter, decide_eq_true_eq, nb, or_false]
        exact ⟨fun h => h.2, fun h => ⟨sub h, h⟩⟩
      rw [Voted, e, hF]; omega
  · intro many F hF R fits b
    have m := many b
    constructor
    · -- a good agent has at most `t` accusers
      intro v
      by_contra hb
      have : {a ∈ checkers C b | R a b = true} ⊆ F := fun a ha => by
        obtain ⟨h1, h2⟩ := mem_filter.1 ha
        by_contra aF
        rw [fits a b (mem_checkers.1 h1) aF] at h2
        exact hb (of_decide_eq_true h2)
      have := card_le_card this
      rw [Voted] at v; omega
    · intro hb
      have sub : checkers C b \ F.erase b ⊆ {a ∈ checkers C b | R a b = true} := fun a ha => by
        obtain ⟨h1, h2⟩ := mem_sdiff.1 ha
        have ab : a ≠ b := by rintro rfl; exact self a (mem_checkers.1 h1)
        refine mem_filter.2 ⟨h1, ?_⟩
        rw [fits a b (mem_checkers.1 h1) fun aF => h2 (mem_erase.2 ⟨ab, aF⟩)]
        exact decide_eq_true hb
      have c1 := card_le_card sub
      have c2 := le_card_sdiff (F.erase b) (checkers C b)
      have c3 := card_erase_of_mem hb
      have c4 := card_pos.2 ⟨b, hb⟩
      rw [Voted]; omega

/-- Two agents that are checked only by each other are never told apart. -/
public theorem pair_fails {C : Finset (V × V)} {a b : V} (ab : a ≠ b) (ha : ∀ c, (c, a) ∈ C → c = b) (hb : ∀ c, (c, b) ∈ C → c = a) {t : ℕ} (t0 : 1 ≤ t) : ¬ Identifies C fun F => #F ≤ t := by
  rw [identifies_iff]
  intro h
  obtain ⟨c, x, hc, c1, c2, hx⟩ := h {a} {b} (by rw [card_singleton]; exact t0) (by rw [card_singleton]; exact t0) fun e => ab (singleton_injective e)
  simp only [mem_singleton] at c1 c2 hx
  by_cases xa : x = a
  · subst xa; exact c2 (ha c hc)
  · by_cases xb : x = b
    · subst xb; exact c1 (hb c hc)
    · exact hx ⟨fun e => absurd e xa, fun e => absurd e xb⟩

/-- **What is needed if any agents of up to `s` vendors may be bad.** -/
public theorem some_needs {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {g : V → K} (all : Function.Surjective g) {C : Finset (V × V)} {s : ℕ} (s0 : 1 ≤ s) (h : Identifies C fun F => #(F.image g) ≤ s) :
    2 * s + 1 ≤ Fintype.card K ∧ (∀ b, s ≤ #(((checkers C b).image g).erase (g b))) ∧ Fintype.card V * s ≤ #C := by
  rw [identifies_iff] at h
  have each : ∀ b, s ≤ #(((checkers C b).image g).erase (g b)) := fun b => by
    by_contra! small
    set W := insert (g b) (((checkers C b).image g).erase (g b)) with hW
    have cW : #W ≤ s := (card_insert_le _ _).trans small
    set G : Finset V := {a | g a ∈ W} with hG
    have iG : #(G.image g) ≤ s := (card_le_card fun k hk => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hk; exact (mem_filter.1 ha).2).trans cW
    have bG : b ∈ G := mem_filter.2 ⟨mem_univ _, mem_insert_self _ _⟩
    obtain ⟨a, x, hax, a1, a2, hx⟩ := h (G.erase b) G ((card_le_card (image_subset_image (erase_subset _ _))).trans iG) iG fun e => notMem_erase b G (by rw [e]; exact bG)
    have : x = b := by
      by_contra ne
      exact hx ⟨fun h => (mem_erase.1 h).2, fun h => mem_erase.2 ⟨ne, h⟩⟩
    subst this
    refine a2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    by_cases e : g a = g x
    · rw [e]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_erase.2 ⟨e, mem_image_of_mem g (mem_checkers.2 hax)⟩)
  refine ⟨?_, each, ?_⟩
  · by_contra! small
    obtain ⟨W, -, hW⟩ := exists_subset_card_eq (s := (univ : Finset K)) (n := Fintype.card K / 2) (by rw [card_univ]; omega)
    have pos := Fintype.card_pos (α := K)
    have im : ∀ W : Finset K, ({a | g a ∈ W} : Finset V).image g ⊆ W := fun W k hk => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hk; exact (mem_filter.1 ha).2
    obtain ⟨a, x, -, a1, a2, -⟩ := h {a | g a ∈ W} {a | g a ∈ Wᶜ} ((card_le_card (im W)).trans (by rw [hW]; omega)) ((card_le_card (im Wᶜ)).trans (by rw [card_compl, hW]; omega)) fun e => by
      obtain ⟨k⟩ := ‹Nonempty K›
      obtain ⟨v, rfl⟩ := all k
      have e' := Finset.ext_iff.1 e v
      simp only [mem_filter, mem_univ, true_and, mem_compl] at e'
      tauto
    simp only [mem_filter, mem_univ, true_and, mem_compl] at a1 a2
    exact a2 a1
  · have e := checks_eq C univ
    simp only [mem_univ, filter_true] at e
    rw [e, ← smul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun b _ => (each b).trans ((card_le_card (erase_subset _ _)).trans card_image_le)

/-- **Checkers from `s` other vendors are enough**, if no two vendors check each other. -/
public theorem some_enough {K : Type*} [DecidableEq K] {g : V → K} {C : Finset (V × V)} {s : ℕ} (many : ∀ b, s ≤ #(((checkers C b).image g).erase (g b)))
    (oneway : ∀ p ∈ C, ∀ q ∈ C, g p.1 ≠ g p.2 → ¬(g q.1 = g p.2 ∧ g q.2 = g p.1)) : Identifies C fun F => #(F.image g) ≤ s := by
  rw [identifies_iff]
  intro F G hF hG ne
  by_contra no
  push Not at no
  set X := (F \ G) ∪ (G \ F) with hX
  have memX : ∀ b, b ∈ X ↔ ¬(b ∈ F ↔ b ∈ G) := fun b => by simp only [hX, mem_union, mem_sdiff]; tauto
  set W := X.image g with hW
  set U := (F ∪ G).image g \ W with hU
  have pos : 0 < #W := by
    by_contra! z
    have e := image_eq_empty.1 (card_eq_zero.1 (Nat.le_zero.1 z))
    exact ne (ext fun b => by by_contra hb; have := (memX b).2 hb; rw [e] at this; exact notMem_empty b this)
  -- outside `W` both groups touch the same vendors
  have UF : U ⊆ F.image g ∩ G.image g := fun k hk => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hk
    obtain ⟨a, ha, rfl⟩ := mem_image.1 h1
    have same : a ∈ F ↔ a ∈ G := by by_contra h; exact h2 (mem_image_of_mem g ((memX a).2 h))
    have aF : a ∈ F := (mem_union.1 ha).elim id same.2
    exact mem_inter.2 ⟨mem_image_of_mem g aF, mem_image_of_mem g (same.1 aF)⟩
  have WF : W ⊆ F.image g ∪ G.image g := fun k hk => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
    rw [hX, mem_union, mem_sdiff, mem_sdiff] at ha
    exact mem_union.2 (ha.imp (fun h => mem_image_of_mem g h.1) fun h => mem_image_of_mem g h.1)
  have big : #W + 2 * #U ≤ 2 * s := by
    have c := card_union_add_card_inter (F.image g) (G.image g)
    have d : Disjoint W U := disjoint_sdiff
    have h1 : #W + #U ≤ #(F.image g ∪ G.image g) := by
      rw [← card_union_of_disjoint d]
      exact card_le_card (union_subset WF fun k hk => mem_union_left _ (mem_inter.1 (UF hk)).1)
    have h2 := card_le_card UF
    omega
  have pick : ∀ k ∈ W, ∃ x ∈ X, g x = k := fun k hk => mem_image.1 hk
  have : Nonempty V := by obtain ⟨k, hk⟩ := card_pos.1 pos; obtain ⟨a, -⟩ := pick k hk; exact ⟨a⟩
  choose! x hx gx using pick
  -- pairs of vendors: `p.1` checks the chosen agent of `p.2`
  set E := {p ∈ W ×ˢ W | p.1 ≠ p.2 ∧ ∃ a, g a = p.1 ∧ (a, x p.2) ∈ C} with hE
  have cover : ∀ k ∈ W, ((checkers C (x k)).image g).erase k ⊆ U ∪ {u ∈ W | (u, k) ∈ E} := fun k hk u hu => by
    obtain ⟨uk, hu⟩ := mem_erase.1 hu
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
    have ha := mem_checkers.1 ha
    have aFG : a ∈ F ∪ G := by
      by_contra h
      rw [mem_union, not_or] at h
      exact (memX _).1 (hx k hk) (no a (x k) ha h.1 h.2)
    by_cases aW : g a ∈ W
    · exact mem_union_right _ (mem_filter.2 ⟨aW, mem_filter.2 ⟨mem_product.2 ⟨aW, hk⟩, uk, a, rfl, ha⟩⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨mem_image_of_mem g aFG, aW⟩)
  have cE : ∑ k ∈ W, #{u ∈ W | (u, k) ∈ E} = #E := by
    rw [card_eq_sum_card_fiberwise (f := Prod.snd) (s := E) (t := W) fun p hp => mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hp)).1).2]
    refine sum_congr rfl fun k _ => card_bij (fun u _ => (u, k)) (fun u hu => mem_filter.2 ⟨(mem_filter.1 hu).2, rfl⟩) (fun a _ a' _ e => (Prod.ext_iff.1 e).1) fun p hp => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hp
    have e : (p.1, k) = p := Prod.ext rfl h2.symm
    exact ⟨p.1, mem_filter.2 ⟨(mem_product.1 (mem_filter.1 h1).1).1, by rw [e]; exact h1⟩, e⟩
  have half : 2 * #E ≤ #W * #W - #W := by
    have d : Disjoint E (E.map (Equiv.prodComm K K).toEmbedding) := disjoint_left.2 fun p h1 h2 => by
      obtain ⟨q, hq, rfl⟩ := mem_map.1 h2
      obtain ⟨h3, h4, a, ha, hab⟩ := mem_filter.1 hq
      obtain ⟨-, -, a', ha', hab'⟩ := mem_filter.1 h1
      have e1 := gx q.2 (mem_product.1 h3).2
      have e2 := gx q.1 (mem_product.1 h3).1
      refine oneway _ hab _ hab' ?_ ⟨?_, ?_⟩
      · change g a ≠ g (x q.2); rw [ha, e1]; exact h4
      · change g a' = g (x q.2); rw [ha', e1]; rfl
      · change g (x q.1) = g a; rw [ha, e2]
    rw [← offDiag_card, two_mul]
    nth_rewrite 2 [← card_map (Equiv.prodComm K K).toEmbedding]
    rw [← card_union_of_disjoint d]
    refine card_le_card (union_subset (fun p hp => ?_) fun p hp => ?_)
    · obtain ⟨h1, h2, -⟩ := mem_filter.1 hp
      exact mem_offDiag.2 ⟨(mem_product.1 h1).1, (mem_product.1 h1).2, h2⟩
    · obtain ⟨q, hq, rfl⟩ := mem_map.1 hp
      obtain ⟨h1, h2, -⟩ := mem_filter.1 hq
      exact mem_offDiag.2 ⟨(mem_product.1 h1).2, (mem_product.1 h1).1, h2.symm⟩
  have low : #W * s ≤ #W * #U + #E := by
    calc #W * s = ∑ _k ∈ W, s := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ k ∈ W, (#U + #{u ∈ W | (u, k) ∈ E}) := sum_le_sum fun k hk => by
          have m := many (x k)
          rw [gx k hk] at m
          exact m.trans ((card_le_card (cover k hk)).trans (card_union_le _ _))
      _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, cE]
  have sq : #W ≤ #W * #W := Nat.le_mul_of_pos_left _ pos
  have h1 : 2 * (#W * s) + #W ≤ 2 * (#W * #U) + #W * #W := by omega
  nlinarith [Nat.mul_le_mul_left #W big]

/-- With `2 s + 1` vendors or more, `n s` checks are enough. -/
public theorem some_ring {v : ℕ} [NeZero v] {g : V → ZMod v} {r : ZMod v → V} (hr : ∀ k, g (r k) = k) {s : ℕ} (big : 2 * s + 1 ≤ v) :
    (Identifies (across g r s) fun F => #(F.image g) ≤ s) ∧ #(across g r s) = Fintype.card V * s := by
  -- the checkers of `b` are the agents `r` of the vendors before
  have e : ∀ b, checkers (across g r s) b = (checkers (ring v s) (g b)).image r := fun b => by
    ext a
    simp only [mem_checkers, mem_image, across, ring, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨g a, h2, h1.symm⟩
    · rintro ⟨k, hk, rfl⟩; rw [hr]; exact ⟨rfl, hk⟩
  have inj : Function.Injective r := fun k l h => by rw [← hr k, ← hr l, h]
  have im : ∀ b, (checkers (across g r s) b).image g = checkers (ring v s) (g b) := fun b => by
    rw [e, image_image, show g ∘ r = id from funext hr, image_id]
  have notself : ∀ k, k ∉ checkers (ring v s) k := fun k h => by
    have := (mem_filter.1 (mem_checkers.1 h)).2
    simp at this
  constructor
  · refine some_enough (fun b => ?_) fun p hp q hq _ ⟨h1, h2⟩ => ?_
    · rw [im, erase_eq_of_notMem (notself _), ring_checkers big]
    · have hp := (mem_filter.1 hp).2.2
      have hq := (mem_filter.1 hq).2.2
      rw [h1, h2] at hq
      have ne : g p.2 - g p.1 ≠ 0 := fun e => by rw [e, ZMod.val_zero] at hp; omega
      have : NeZero (g p.2 - g p.1) := ⟨ne⟩
      have := ZMod.val_neg_of_ne_zero (g p.2 - g p.1)
      rw [neg_sub] at this
      omega
  · have c := checks_eq (across g r s) univ
    simp only [mem_univ, filter_true] at c
    rw [c, sum_congr rfl fun b _ => by rw [e, card_image_of_injective _ inj, ring_checkers big], sum_const, card_univ, smul_eq_mul]

/-- **If whole vendors go bad:** each vendor must be checked from outside, and for each two vendors one of them must be checked by a third. -/
public theorem whole_iff {K : Type*} [DecidableEq K] {g : V → K} (all : Function.Surjective g) (C : Finset (V × V)) :
    Identifies C (OneVendor g) ↔ (∀ k, ∃ a b, (a, b) ∈ C ∧ g a ≠ k ∧ g b = k) ∧ ∀ k l, k ≠ l → ∃ a b, (a, b) ∈ C ∧ g a ≠ k ∧ g a ≠ l ∧ (g b = k ∨ g b = l) := by
  rw [identifies_iff]
  have mem : ∀ k b, b ∈ ({a | g a = k} : Finset V) ↔ g b = k := fun k b => by simp
  constructor
  · intro h
    refine ⟨fun k => ?_, fun k l kl => ?_⟩
    · obtain ⟨a, b, hab, -, a2, hb⟩ := h ∅ {a | g a = k} (Or.inl rfl) (Or.inr ⟨k, rfl⟩) fun e => by
        obtain ⟨x, hx⟩ := all k
        have := (mem k x).2 hx
        rw [← e] at this; exact notMem_empty x this
      rw [mem] at a2 hb
      refine ⟨a, b, hab, a2, ?_⟩
      by_contra hk
      exact hb ⟨fun h => absurd h (notMem_empty b), fun h => absurd h hk⟩
    · obtain ⟨a, b, hab, a1, a2, hb⟩ := h {a | g a = k} {a | g a = l} (Or.inr ⟨k, rfl⟩) (Or.inr ⟨l, rfl⟩) fun e => by
        obtain ⟨x, hx⟩ := all k
        have := (mem k x).2 hx
        rw [e, mem] at this; exact kl (hx.symm.trans this)
      rw [mem] at a1 a2
      rw [mem, mem] at hb
      exact ⟨a, b, hab, a1, a2, by tauto⟩
  · rintro ⟨h1, h2⟩ F G hF hG ne
    rcases hF with rfl | ⟨k, rfl⟩ <;> rcases hG with rfl | ⟨l, rfl⟩
    · exact absurd rfl ne
    · obtain ⟨a, b, hab, a1, a2⟩ := h1 l
      exact ⟨a, b, hab, notMem_empty a, by rwa [mem], by rw [mem]; simp [a2]⟩
    · obtain ⟨a, b, hab, a1, a2⟩ := h1 k
      exact ⟨a, b, hab, by rwa [mem], notMem_empty a, by rw [mem]; simp [a2]⟩
    · have kl : k ≠ l := by rintro rfl; exact ne rfl
      obtain ⟨a, b, hab, a1, a2, hb⟩ := h2 k l kl
      refine ⟨a, b, hab, by rwa [mem], by rwa [mem], ?_⟩
      rw [mem, mem]
      rcases hb with hb | hb <;> rw [hb] <;> simp [kl, kl.symm]

/-- A ring of vendors, with one agent `r k` of each vendor `k`, makes one check for each vendor and identifies the bad one. -/
public theorem whole_ring {v : ℕ} [NeZero v] (v3 : 3 ≤ v) {g : V → ZMod v} {r : ZMod v → V} (hr : ∀ k, g (r k) = k) :
    Identifies (univ.image fun k => (r k, r (k + 1))) (OneVendor g) ∧ #(univ.image fun k => (r k, r (k + 1))) = v := by
  have one : (1 : ZMod v) ≠ 0 := fun e => by
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at this; omega
  have two : (2 : ZMod v) ≠ 0 := fun e => by
    have := congrArg ZMod.val e
    rw [ZMod.val_zero, show (2 : ZMod v) = ((2 : ℕ) : ZMod v) by norm_num, ZMod.val_natCast_of_lt (by omega)] at this; omega
  have there : ∀ k, (r (k - 1), r k) ∈ univ.image fun k => (r k, r (k + 1)) := fun k => mem_image.2 ⟨k - 1, mem_univ _, by rw [sub_add_cancel]⟩
  refine ⟨(whole_iff (fun k => ⟨r k, hr k⟩) _).2 ⟨fun k => ⟨_, _, there k, ?_, hr k⟩, fun k l kl => ?_⟩, ?_⟩
  · rw [hr]; exact fun e => one (by linear_combination -e)
  · by_cases e : k - 1 = l
    · refine ⟨_, _, there l, ?_, ?_, Or.inr (hr l)⟩ <;> rw [hr]
      · exact fun e' => two (by linear_combination -e - e')
      · exact fun e' => one (by linear_combination -e')
    · refine ⟨_, _, there k, ?_, ?_, Or.inl (hr k)⟩ <;> rw [hr]
      · exact fun e' => one (by linear_combination -e')
      · exact e
  · rw [card_image_of_injective, card_univ, ZMod.card]
    intro k l e
    have e : r k = r l := (Prod.ext_iff.1 e).1
    rw [← hr k, ← hr l, e]

/-- Fewer checks than vendors never do, and two vendors are not enough. -/
public theorem whole_need {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] {g : V → K} (all : Function.Surjective g) {C : Finset (V × V)} (h : Identifies C (OneVendor g)) :
    Fintype.card K ≤ #C ∧ 3 ≤ Fintype.card K := by
  obtain ⟨h1, h2⟩ := (whole_iff all C).1 h
  constructor
  · rw [← card_univ]
    have : (univ : Finset K) ⊆ C.image fun p => g p.2 := fun k _ => by
      obtain ⟨a, b, hab, -, hb⟩ := h1 k
      exact mem_image.2 ⟨(a, b), hab, hb⟩
    exact (card_le_card this).trans card_image_le
  · obtain ⟨k⟩ := ‹Nonempty K›
    obtain ⟨a, -, -, a1, -⟩ := h1 k
    obtain ⟨c, -, -, c1, c2, -⟩ := h2 (g a) k a1
    calc 3 = #{g c, g a, k} := (card_eq_three.2 ⟨_, _, _, c1, c2, a1, rfl⟩).symm
      _ ≤ _ := card_le_univ _

end AISafetyAtlas.Oversight.WhoChecksWhom
