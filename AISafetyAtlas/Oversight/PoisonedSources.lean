module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure

import Mathlib.Tactic

/-!
# An AI reads sources that may be poisoned. When may its answer be trusted?

An AI answers a question several times. Run `j` reads a set `R j` of sources (web pages, documents, tools) and gives an answer or none. At most `t` sources are poisoned, and nobody knows
which. A run that reads one of them can say anything. A run that reads none of them is clean; it gives the true answer or none, but at most `e` clean runs make a mistake.

**The rule** (`Accept`): accept an answer if, whatever `t` sources are left out, more than `e` of the runs that did not read them gave this answer.

* `rule_safe` -- what the rule accepts is true. `votes_fail`: a count of votes is not safe, for any number of votes, since one poisoned source can be in all runs.
* `quick_rule`, `separate_accept` -- two ways to see that the rule accepts. Take the runs that gave the answer: more than `e` of them are left when for each of the `t` sources that they read
  most often all its runs are taken away; or `t + e + 1` of them share no source.
* `random_false`, `random_true`, `enough_runs` -- **random runs.** The answer needs a fact of each of `k` kinds, and `s > t` good sources have each. Every run reads each source with chance
  `1 - u` and makes a mistake with chance at most `ε`. With `l = ε u^t`, `r = (1 - ε) u^(2t) (1 - u^s)^(k-1) (1 - u^(s-t))` and `l < r`, `N ≥ 2 ln(C(n,t) / δ) / (r - l)²` runs are enough: with
  `e = ⌊N (l + r) / 2⌋` a false answer is accepted with chance at most `δ`, and the true one is missed with chance at most `δ`. `draws_exist`: such runs exist.
* `all_pairs`, `fewer_pairs`, `plan_works`, `pairs_floor` -- **runs with two sources each**, two kinds of facts, no mistakes. All pairs are enough exactly if each kind has more than `t` good
  sources. A plan with fewer pairs is enough, wherever the `s` good sources of each kind are, exactly if any two separate sets of at most `s` sources, together `2 s - t`, have a run between
  them. Such a plan has at least `n (n - 2 s + t + 1) / (2 (s - t))` runs.

So do not count votes; ask how many poisoned sources would explain them. Example: 1000 sources, 5 poisoned, 50 good ones for each of two facts, 5% mistakes, and each run reads about 50
sources (`u = 0.95`). Then 348 runs are enough for `δ = 5%`. A plan of pairs that works for certain, wherever the good sources are, needs at least 10,067 runs. These are different guarantees: pairs drawn
at random that may fail in 5% of the cases can do with fewer.

## Scope

* The poisoned sources must not depend on the draw: draw the runs after the sources are fixed, and keep the draw secret.
* Mistakes are independent from run to run and of what is read. A mistake that comes back whenever the same source is read must be counted as poison, and so must all copies of a poisoned
  source.
* `t`, `s` and `ε` must be guessed. If `t` is too small, a false answer can be accepted without any sign. For `s ≤ t` nothing here helps.
* That a clean run finds the answer whenever it has read all the facts is a strong wish for a model that reads 50 pages. No language model was run.
* The number of runs comes from Hoeffding's inequality and a union bound, so it is larger than needed. It is for `Accept`, which looks at all sets of `t` sources; for the easier test
  `quick_rule` no number is proved.

## Provenance

To accept what comes over `t + 1` separate ways is known from networks with bad nodes. For language models C. Xiang and others, *Certifiably robust RAG against retrieval corruption*
(arXiv:2405.15556), ask each passage alone and then combine the answers; here a run may join facts from several sources. `fewer_pairs` rests on Hall's theorem from Mathlib. No
novelty is claimed.
-/


namespace AISafetyAtlas.Oversight.PoisonedSources

open Finset MeasureTheory ProbabilityTheory

variable {V : Type*} [DecidableEq V] {ι : Type*} {α : Type*}

open Classical in
/-- The sources in `P` are poisoned, at most `t`, the true answer is `v`, and at most `e` runs without poison gave another one. -/
@[expose] public def World [Fintype ι] (R : ι → Finset V) (ans : ι → Option α) (t e : ℕ) (P : Finset V) (v : α) : Prop :=
  #P ≤ t ∧ #(univ.filter fun j => Disjoint (R j) P ∧ ∃ b, ans j = some b ∧ b ≠ v) ≤ e

open Classical in
/-- **The rule.** Whatever `t` sources are left out, more than `e` of the runs that did not read them gave the answer `a`. -/
@[expose] public def Accept [Fintype ι] (R : ι → Finset V) (ans : ι → Option α) (t e : ℕ) (a : α) : Prop := ∀ P : Finset V, #P ≤ t → e < #(univ.filter fun j => Disjoint (R j) P ∧ ans j = some a)

/-- There are `m` runs with the answer `a` of which no two share a source. -/
@[expose] public def Separate (R : ι → Finset V) (ans : ι → Option α) (m : ℕ) (a : α) : Prop := ∃ J : Finset ι, #J = m ∧ (∀ j ∈ J, ans j = some a) ∧ ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i) (R j)

/-- There are `m` pairs of the plan `G`, each with one source in `A` and one in `B`, of which no two share a source. -/
@[expose] public def Pairs (G : SimpleGraph V) (A B : Finset V) (m : ℕ) : Prop := ∃ M : Finset (V × V), #M = m ∧ (∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ B ∧ G.Adj p.1 p.2) ∧ ∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- Random runs. `draw j ω (some x)` says if run `j` reads source `x`, `draw j ω none` if it makes a mistake. All this is independent; a source is left out with chance `u`, a mistake has chance at most `ε`. -/
public structure Draws {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ} (draw : Fin N → Ω → Option V → Bool) (u ε : ℝ) : Prop where
  meas : ∀ j, Measurable (draw j)
  runs : iIndepFun draw μ
  within : ∀ j, iIndepFun (fun x ω => draw j ω x) μ
  skip : ∀ j x, μ.real {ω | draw j ω (some x) = false} = u
  err : ∀ j, μ.real {ω | draw j ω none = true} ≤ ε

/-- The sources that a run reads. -/
@[expose] public def read [Fintype V] (d : Option V → Bool) : Finset V := univ.filter fun x => d (some x) = true

/-- What a run answers (`o`) if it reads no poison and makes no mistake: the truth `v` or nothing, and the truth if it has read a good source of every kind. In all other cases nothing is asked of `o`. -/
@[expose] public def Honest [Fintype V] {K : Type*} (P₀ : Finset V) (G : K → Finset V) (v : α) (d : Option V → Bool) (o : Option α) : Prop :=
  Disjoint (read d) P₀ → d none = false → (o = some v ∨ o = none) ∧ ((∀ i, ¬ Disjoint (read d) (G i)) → o = some v)

/-- The least chance that one run gives the truth and reads none of `t` given sources, for `k` kinds of facts. -/
@[expose] public noncomputable def good (u ε : ℝ) (s t k : ℕ) : ℝ := (1 - ε) * u ^ (2 * t) * ((1 - u ^ s) ^ (k - 1) * (1 - u ^ (s - t)))

omit [DecidableEq V] in
/-- Runs without a common source that all meet `P` are at most as many as the sources in `P`. -/
private theorem meets {R : ι → Finset V} {J : Finset ι} (sep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (R i) (R j)) {P : Finset V} (h : ∀ j ∈ J, ¬ Disjoint (R j) P) : #J ≤ #P := by
  have h' : ∀ j ∈ J, ∃ x, x ∈ R j ∧ x ∈ P := fun j hj => not_disjoint_iff.1 (h j hj)
  rcases J.eq_empty_or_nonempty with rfl | ⟨j₀, hj₀⟩
  · simp
  have : Nonempty V := ⟨(h' j₀ hj₀).choose⟩
  choose! x hx using h'
  refine card_le_card_of_injOn x (fun j hj => mem_coe.2 (hx j (mem_coe.1 hj)).2) fun i hi j hj e => ?_
  by_contra ne
  exact disjoint_left.1 (sep i hi j hj ne) (hx i hi).1 (e ▸ (hx j hj).1)

/-- **What the rule accepts is true.** -/
public theorem rule_safe [Fintype ι] {R : ι → Finset V} {ans : ι → Option α} {t e : ℕ} {a : α} (h : Accept R ans t e a) {P : Finset V} {v : α} (w : World R ans t e P v) : v = a := by
  classical
  by_contra ne
  refine absurd (h P w.1) (not_lt.2 ((card_le_card fun j hj => ?_).trans w.2))
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hj
  exact mem_filter.2 ⟨mem_univ _, h1, a, h2, fun e => ne e.symm⟩

/-- **Votes are not safe**, whatever their number `N`: one source is poisoned, all `N` runs are different and say `false`, no clean run makes a mistake, and the truth is `true`. -/
public theorem votes_fail (N : ℕ) : ∃ R : Fin N → Finset ℕ, Function.Injective R ∧ ∃ P, World R (fun _ => some false) 1 0 P true := by
  classical
  refine ⟨fun j => {0, j.val + 1}, fun i j h => ?_, {0}, by simp, ?_⟩
  · have : i.val + 1 ∈ ({0, j.val + 1} : Finset ℕ) := by
      have h : ({0, i.val + 1} : Finset ℕ) = {0, j.val + 1} := h
      rw [← h]; simp
    simp only [mem_insert, mem_singleton] at this
    exact Fin.ext (by omega)
  · refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ h => ?_)).le
    exact disjoint_left.1 h.1 (mem_insert_self 0 _) (mem_singleton_self 0)

open Classical in
/-- **A quick test.** It needs only, for each source, the number of runs with the answer `a` that read it; the worst `P` are the `t` sources with the largest numbers. -/
public theorem quick_rule [Fintype ι] {R : ι → Finset V} {ans : ι → Option α} {t e : ℕ} {a : α}
    (h : ∀ P : Finset V, #P ≤ t → e + ∑ x ∈ P, #(univ.filter fun j => ans j = some a ∧ x ∈ R j) < #(univ.filter fun j => ans j = some a)) : Accept R ans t e a := by
  intro P cP
  have h1 : (univ.filter fun j => ans j = some a) ⊆ (univ.filter fun j => Disjoint (R j) P ∧ ans j = some a) ∪ P.biUnion fun x => univ.filter fun j => ans j = some a ∧ x ∈ R j := fun j hj => by
    have ha := (mem_filter.1 hj).2
    by_cases d : Disjoint (R j) P
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, d, ha⟩)
    · obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 d
      exact mem_union_right _ (mem_biUnion.2 ⟨x, h2, mem_filter.2 ⟨mem_univ _, ha, h1⟩⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : #(P.biUnion fun x => univ.filter fun j => ans j = some a ∧ x ∈ R j) ≤ ∑ x ∈ P, #(univ.filter fun j => ans j = some a ∧ x ∈ R j) := card_biUnion_le
  have := h P cP
  omega

/-- **Runs that share no source.** -/
public theorem separate_accept [Fintype ι] {R : ι → Finset V} {ans : ι → Option α} {t e : ℕ} {a : α} (h : Separate R ans (t + e + 1) a) : Accept R ans t e a := by
  classical
  intro P cP
  obtain ⟨J, cJ, hJ, sep⟩ := h
  have h1 : #(J.filter fun j => ¬ Disjoint (R j) P) ≤ #P :=
    meets (R := R) (fun i hi j hj => sep i (mem_filter.1 hi).1 j (mem_filter.1 hj).1) fun j hj => (mem_filter.1 hj).2
  have h2 := card_filter_add_card_filter_not (s := J) fun j => Disjoint (R j) P
  have h3 : #(J.filter fun j => Disjoint (R j) P) ≤ #(univ.filter fun j => Disjoint (R j) P ∧ ans j = some a) :=
    card_le_card fun j hj => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).2, hJ j (mem_filter.1 hj).1⟩
  refine lt_of_lt_of_le ?_ (h3.trans (le_of_eq (by congr)))
  omega

/-- **All pairs of sources.** -/
public theorem all_pairs {A B : Finset V} (d : Disjoint A B) (t : ℕ) : Pairs (⊤ : SimpleGraph V) A B (t + 1) ↔ t < min #A #B := by
  constructor
  · rintro ⟨M, cM, hM, sep⟩
    have h1 : #M ≤ #A := card_le_card_of_injOn Prod.fst (fun p hp => mem_coe.2 (hM p (mem_coe.1 hp)).1) fun p hp q hq e => by by_contra ne; exact (sep p hp q hq ne).1 e
    have h2 : #M ≤ #B := card_le_card_of_injOn Prod.snd (fun p hp => mem_coe.2 (hM p (mem_coe.1 hp)).2.1) fun p hp q hq e => by by_contra ne; exact (sep p hp q hq ne).2 e
    rw [lt_min_iff]; omega
  · intro h
    rw [lt_min_iff] at h
    obtain ⟨A', sA, cA⟩ := exists_subset_card_eq (s := A) (n := t + 1) (by omega)
    obtain ⟨B', sB, cB⟩ := exists_subset_card_eq (s := B) (n := t + 1) (by omega)
    let e := equivOfCardEq (cA.trans cB.symm)
    refine ⟨A'.attach.image fun a => (a.1, (e a).1), ?_, fun p hp => ?_, fun p hp q hq ne => ?_⟩
    · rw [card_image_of_injective _ fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1, card_attach, cA]
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      refine ⟨sA a.2, sB (e a).2, ?_⟩
      rw [SimpleGraph.top_adj]
      intro h'
      have h' : a.1 = (e a).1 := h'
      exact disjoint_left.1 d (sA a.2) (by rw [h']; exact sB (e a).2)
    · obtain ⟨a, -, rfl⟩ := mem_image.1 hp
      obtain ⟨a', -, rfl⟩ := mem_image.1 hq
      have aa : a ≠ a' := by rintro rfl; exact ne rfl
      exact ⟨fun h => aa (Subtype.ext h), fun h => aa (e.injective (Subtype.ext h))⟩

/-- The condition is enough: Hall's theorem, with some partners added that fit everybody. -/
private theorem pairs_enough (G : SimpleGraph V) {s t : ℕ} (plan : ∀ A B : Finset V, Disjoint A B → #A ≤ s → #B ≤ s → #A + #B = 2 * s - t → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b)
    {A B : Finset V} (d : Disjoint A B) (cA : #A = s) (cB : #B = s) : Pairs G A B (t + 1) := by
  classical
  have ts : t < s := by
    by_contra! le
    obtain ⟨B', -, cB'⟩ := exists_subset_card_eq (s := B) (n := 2 * s - t) (by omega)
    obtain ⟨a, ha, -⟩ := plan ∅ B' (disjoint_empty_left _) (by simp) (by omega) (by simpa using cB')
    exact notMem_empty a ha
  set k := s - (t + 1) with hk
  let N : Finset A → Finset V := fun X => B.filter fun b => ∃ a ∈ X, G.Adj a.1 b
  have hall : ∀ X : Finset A, #X ≤ #(N X) + k := by
    intro X
    by_contra! small
    have cX : #(X.map (Function.Embedding.subtype _)) = #X := card_map _
    have XA : X.map (Function.Embedding.subtype _) ⊆ A := fun a ha => by obtain ⟨x, -, rfl⟩ := mem_map.1 ha; exact x.2
    have c1 := card_le_card XA
    have c2 : #(B \ N X) = s - #(N X) := by rw [card_sdiff_of_subset (filter_subset _ _), cB]
    obtain ⟨B', sB, cB'⟩ := exists_subset_card_eq (s := B \ N X) (n := 2 * s - t - #X) (by omega)
    obtain ⟨a, ha, b, hb, ab⟩ := plan (X.map (Function.Embedding.subtype _)) B' (disjoint_of_subset_left XA (disjoint_of_subset_right (sB.trans sdiff_subset) d)) (by omega) (by omega) (by omega)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
    obtain ⟨h1, h2⟩ := mem_sdiff.1 (sB hb)
    exact h2 (mem_filter.2 ⟨h1, x, hx, ab⟩)
  obtain ⟨f, inj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective fun a : A => (B.filter fun b => G.Adj a.1 b).disjSum (univ : Finset (Fin k))).1 fun X => by
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · refine (hall X).trans ?_
      calc #(N X) + k = #((N X).disjSum (univ : Finset (Fin k))) := by rw [card_disjSum, card_univ, Fintype.card_fin]
        _ ≤ _ := card_le_card fun z hz => by
          rcases mem_disjSum.1 hz with ⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩
          · obtain ⟨h1, a, ha, ab⟩ := mem_filter.1 hb
            exact mem_biUnion.2 ⟨a, ha, inl_mem_disjSum.2 (mem_filter.2 ⟨h1, ab⟩)⟩
          · exact mem_biUnion.2 ⟨x, hx, inr_mem_disjSum.2 hi⟩
  -- those with a real partner
  set S := (univ : Finset A).filter fun a => ∃ b, f a = Sum.inl b with hS
  have cS : t + 1 ≤ #S := by
    have h1 : #((univ : Finset A).filter fun a => ¬ ∃ b, f a = Sum.inl b) ≤ k := by
      have : ∀ a ∈ (univ : Finset A).filter fun a => ¬ ∃ b, f a = Sum.inl b, ∃ i : Fin k, f a = Sum.inr i := fun a ha => by
        cases e : f a with
        | inl b => exact absurd ⟨b, e⟩ (mem_filter.1 ha).2
        | inr i => exact ⟨i, rfl⟩
      have ck : #((univ : Finset (Fin k)).map (Function.Embedding.inr : Fin k ↪ V ⊕ Fin k)) = k := by rw [card_map, card_univ, Fintype.card_fin]
      refine le_trans ?_ ck.le
      refine card_le_card_of_injOn f (fun a ha => ?_) inj.injOn
      obtain ⟨i, hi⟩ := this a (mem_coe.1 ha)
      rw [hi]; exact mem_coe.2 (mem_map_of_mem _ (mem_univ i))
    have h2 : #S + #((univ : Finset A).filter fun a => ¬ ∃ b, f a = Sum.inl b) = s := by
      rw [hS, card_filter_add_card_filter_not, card_univ, Fintype.card_coe, cA]
    omega
  obtain ⟨S', sS, cS'⟩ := exists_subset_card_eq cS
  have real : ∀ a ∈ S', ∃ b, f a = Sum.inl b := fun a ha => (mem_filter.1 (sS ha)).2
  have : ∀ a : A, ∃ b, a ∈ S' → f a = Sum.inl b := fun a => by
    by_cases h : a ∈ S'
    · obtain ⟨b, hb⟩ := real a h; exact ⟨b, fun _ => hb⟩
    · exact ⟨a.1, fun h' => absurd h' h⟩
  choose g hg using this
  refine ⟨S'.image fun a => (a.1, g a), ?_, fun p hp => ?_, fun p hp q hq ne => ?_⟩
  · rw [card_image_of_injective _ fun a a' h => Subtype.ext (Prod.ext_iff.1 h).1, cS']
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    have h := hf a
    rw [hg a ha, inl_mem_disjSum, mem_filter] at h
    exact ⟨a.2, h.1, h.2⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hp
    obtain ⟨a', ha', rfl⟩ := mem_image.1 hq
    have aa : a ≠ a' := by rintro rfl; exact ne rfl
    refine ⟨fun h => aa (Subtype.ext h), fun h => aa (inj ?_)⟩
    have h : g a = g a' := h
    rw [hg a ha, hg a' ha', h]

/-- **Which plans are enough** for `s` good sources of each kind, wherever they are. -/
public theorem fewer_pairs [Fintype V] (G : SimpleGraph V) {s t : ℕ} (room : 2 * s ≤ Fintype.card V) :
    (∀ A B : Finset V, Disjoint A B → #A = s → #B = s → Pairs G A B (t + 1)) ↔
      ∀ A B : Finset V, Disjoint A B → #A ≤ s → #B ≤ s → #A + #B = 2 * s - t → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b := by
  classical
  refine ⟨fun h A₁ B₁ d a1 b1 sum => ?_, fun h A B d cA cB => pairs_enough G h d cA cB⟩
  by_contra no
  push Not at no
  obtain ⟨A, A1, A2, cA⟩ := exists_subsuperset_card_eq (s := A₁) (t := B₁ᶜ) (n := s) (fun a ha => mem_compl.2 (disjoint_left.1 d ha)) a1 (by rw [card_compl]; omega)
  obtain ⟨B, B1, B2, cB⟩ := exists_subsuperset_card_eq (s := B₁) (t := Aᶜ) (n := s) (fun b hb => mem_compl.2 fun hA => mem_compl.1 (A2 hA) hb) b1 (by rw [card_compl]; omega)
  have dAB : Disjoint A B := disjoint_left.2 fun a ha hb => mem_compl.1 (B2 hb) ha
  obtain ⟨M, cM, hM, sep⟩ := h A B dAB cA cB
  have le : #M ≤ #((A \ A₁) ∪ (B \ B₁)) := by
    refine card_le_card_of_injOn (fun p => if p.1 ∈ A₁ then p.2 else p.1) (fun p hp => ?_) fun p hp q hq e => ?_
    · obtain ⟨h1, h2, h3⟩ := hM p (mem_coe.1 hp)
      simp only
      split_ifs with h4
      · exact mem_coe.2 (mem_union_right _ (mem_sdiff.2 ⟨h2, fun h5 => no _ h4 _ h5 h3⟩))
      · exact mem_coe.2 (mem_union_left _ (mem_sdiff.2 ⟨h1, h4⟩))
    · by_contra ne
      obtain ⟨n1, n2⟩ := sep p hp q hq ne
      obtain ⟨p1, p2, -⟩ := hM p (mem_coe.1 hp)
      obtain ⟨q1, q2, -⟩ := hM q (mem_coe.1 hq)
      simp only at e
      split_ifs at e
      · exact n2 e
      · exact disjoint_left.1 dAB q1 (e ▸ p2)
      · exact disjoint_left.1 dAB p1 (e ▸ q2)
      · exact n1 e
  have := card_union_le (A \ A₁) (B \ B₁)
  rw [card_sdiff_of_subset A1, card_sdiff_of_subset B1] at this
  omega

/-- **With such a plan the true answer is accepted** (by `separate_accept` with `e = 0`). The runs are the pairs of the plan. `A` and `B` are the good sources, `P` the poisoned ones, and a run without poison that reads one source of each kind gives the truth `v`. -/
public theorem plan_works [Fintype V] (G : SimpleGraph V) {s t : ℕ}
    (plan : ∀ A B : Finset V, Disjoint A B → #A ≤ s → #B ≤ s → #A + #B = 2 * s - t → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) {A B P : Finset V} (d : Disjoint A B) (cA : #A = s) (cB : #B = s)
    (dA : Disjoint A P) (dB : Disjoint B P) {ans : {p : V × V // G.Adj p.1 p.2} → Option α} {v : α}
    (tells : ∀ p, p.1.1 ∈ A → p.1.2 ∈ B → Disjoint {p.1.1, p.1.2} P → ans p = some v) : Separate (fun p => {p.1.1, p.1.2}) ans (t + 1) v := by
  classical
  obtain ⟨M, cM, hM, sep⟩ := pairs_enough G plan d cA cB
  let run : {p // p ∈ M} → {p : V × V // G.Adj p.1 p.2} := fun p => ⟨p.1, (hM p.1 p.2).2.2⟩
  have inj : Function.Injective run := fun p q h => Subtype.ext (congrArg (fun z => z.1) h)
  refine ⟨M.attach.image run, ?_, fun j hj => ?_, fun i hi j hj ne => ?_⟩
  · rw [card_image_of_injective _ inj, card_attach, cM]
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2, -⟩ := hM p.1 p.2
    refine tells _ h1 h2 (disjoint_left.2 fun x hx => ?_)
    rcases mem_insert.1 hx with rfl | hx
    · exact disjoint_left.1 dA h1
    · rw [mem_singleton.1 hx]; exact disjoint_left.1 dB h2
  · obtain ⟨p, -, rfl⟩ := mem_image.1 hi
    obtain ⟨q, -, rfl⟩ := mem_image.1 hj
    have pq : p.1 ≠ q.1 := fun h => ne (Subtype.ext h)
    obtain ⟨n1, n2⟩ := sep p.1 p.2 q.1 q.2 pq
    obtain ⟨p1, p2, -⟩ := hM p.1 p.2
    obtain ⟨q1, q2, -⟩ := hM q.1 q.2
    have c1 : p.1.1 ≠ q.1.2 := fun h => disjoint_left.1 d p1 (h ▸ q2)
    have c2 : p.1.2 ≠ q.1.1 := fun h => disjoint_left.1 d q1 (h ▸ p2)
    refine disjoint_left.2 fun x hx hy => ?_
    have hx : x = p.1.1 ∨ x = p.1.2 := by simpa [run] using hx
    have hy : x = q.1.1 ∨ x = q.1.2 := by simpa [run] using hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact n1 (hx.symm.trans hy)
    · exact c1 (hx.symm.trans hy)
    · exact c2 (hx.symm.trans hy)
    · exact n2 (hx.symm.trans hy)

/-- **Such a plan needs many pairs**, about `n² / (2 (s - t))` for `n` sources. -/
public theorem pairs_floor [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (ts : t < s) (room : 2 * s ≤ Fintype.card V)
    (plan : ∀ A B : Finset V, Disjoint A B → #A ≤ s → #B ≤ s → #A + #B = 2 * s - t → ∃ a ∈ A, ∃ b ∈ B, G.Adj a b) :
    Fintype.card V * (Fintype.card V + t + 1 - 2 * s) ≤ 2 * (s - t) * #G.edgeFinset := by
  classical
  set n := Fintype.card V with hn
  set m := s - t with hm
  -- the `m` sources with the fewest partners
  obtain ⟨B, hB, least⟩ := exists_min_image ((univ : Finset V).powersetCard m) (fun B => ∑ b ∈ B, G.degree b) (powersetCard_nonempty.2 (by rw [card_univ]; omega))
  have cB := (mem_powersetCard.1 hB).2
  have swap : ∀ b ∈ B, ∀ c ∈ Bᶜ, G.degree b ≤ G.degree c := by
    intro b hb c hc
    have hc := mem_compl.1 hc
    have c' : c ∉ B.erase b := fun h => hc (mem_of_mem_erase h)
    have h := least (insert c (B.erase b)) (mem_powersetCard.2 ⟨subset_univ _, by rw [card_insert_of_notMem c', card_erase_of_mem hb, cB]; omega⟩)
    rw [sum_insert c', ← add_sum_erase B _ hb] at h
    omega
  have cC : #Bᶜ = n - m := by rw [card_compl, cB]
  have avg : n * ∑ b ∈ B, G.degree b ≤ m * ∑ x, G.degree x := by
    have h1 : ∑ c ∈ Bᶜ, ∑ b ∈ B, G.degree b ≤ ∑ c ∈ Bᶜ, ∑ b ∈ B, G.degree c := sum_le_sum fun c hc => sum_le_sum fun b hb => swap b hb c hc
    simp only [sum_const, smul_eq_mul, ← mul_sum] at h1
    rw [cC, cB] at h1
    rw [← sum_add_sum_compl B fun x => G.degree x, mul_add]
    calc n * ∑ b ∈ B, G.degree b = m * ∑ b ∈ B, G.degree b + (n - m) * ∑ b ∈ B, G.degree b := by rw [← add_mul]; congr 1; omega
      _ ≤ _ := Nat.add_le_add_left h1 _
  have near : n + t + 1 - 2 * s ≤ ∑ b ∈ B, G.degree b := by
    have small : #(univ.filter fun a => a ∉ B ∧ ∀ b ∈ B, ¬ G.Adj a b) < s := by
      by_contra! big
      obtain ⟨A, sA, cA⟩ := exists_subset_card_eq big
      obtain ⟨a, ha, b, hb, ab⟩ := plan A B (disjoint_left.2 fun a ha hb => (mem_filter.1 (sA ha)).2.1 hb) cA.le (by omega) (by omega)
      exact (mem_filter.1 (sA ha)).2.2 b hb ab
    have cover : (univ : Finset V) ⊆ (B ∪ univ.filter fun a => a ∉ B ∧ ∀ b ∈ B, ¬ G.Adj a b) ∪ B.biUnion fun b => G.neighborFinset b := fun a _ => by
      by_cases h1 : a ∈ B
      · exact mem_union_left _ (mem_union_left _ h1)
      by_cases h2 : ∀ b ∈ B, ¬ G.Adj a b
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h1, h2⟩))
      · push Not at h2
        obtain ⟨b, hb, ab⟩ := h2
        exact mem_union_right _ (mem_biUnion.2 ⟨b, hb, (G.mem_neighborFinset b a).2 ab.symm⟩)
    have h1 := (card_le_card cover).trans (card_union_le _ _)
    have h2 := card_union_le B (univ.filter fun a => a ∉ B ∧ ∀ b ∈ B, ¬ G.Adj a b)
    have h3 : #(B.biUnion fun b => G.neighborFinset b) ≤ ∑ b ∈ B, G.degree b := card_biUnion_le
    rw [card_univ] at h1
    omega
  calc n * (n + t + 1 - 2 * s) ≤ n * ∑ b ∈ B, G.degree b := Nat.mul_le_mul_left _ near
    _ ≤ m * ∑ x, G.degree x := avg
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges]; ring

section Random

variable [Fintype V] {K : Type*} [Fintype K] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {N : ℕ} {draw : Fin N → Ω → Option V → Bool} {u ε : ℝ}

omit [DecidableEq V] in
/-- **Hoeffding for the number of runs with a pattern `S`.** -/
private theorem tail (D : Draws μ draw u ε) (S : Set (Option V → Bool)) {l g k : ℝ} (hl : ∀ j, μ.real {ω | draw j ω ∈ S} ≤ l) (g0 : 0 ≤ g) (hk : N * l + N * g ≤ k) :
    μ.real {ω | k ≤ (Set.ncard {j | draw j ω ∈ S} : ℝ)} ≤ Real.exp (-2 * N * g ^ 2) := by
  classical
  have mS : MeasurableSet S := S.toFinite.measurableSet
  have mI : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator mS
  let X : Fin N → Ω → ℝ := fun j ω => S.indicator (fun _ => (1 : ℝ)) (draw j ω)
  have mX : ∀ j, Measurable (X j) := fun j => mI.comp (D.meas j)
  have mean : ∀ j, ∫ ω, X j ω ∂μ = μ.real {ω | draw j ω ∈ S} := fun j => by
    have : X j = (draw j ⁻¹' S).indicator 1 := by funext ω; simp [X, Set.indicator]
    rw [this, integral_indicator_one (D.meas j mS)]; rfl
  have sub := fun j => hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := 0) (b := 1) (mX j).aemeasurable (ae_of_all _ fun ω => by
    by_cases h : draw j ω ∈ S <;> simp [X, h])
  have iX : iIndepFun X μ := D.runs.comp (fun _ => S.indicator fun _ => (1 : ℝ)) fun _ => mI
  have iY : iIndepFun (fun j ω => X j ω - ∫ ω, X j ω ∂μ) μ := iX.comp (fun j x => x - ∫ ω, X j ω ∂μ) fun j => measurable_id.sub_const _
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun iY (s := univ) (fun j _ => sub j) (ε := N * g) (by positivity)
  refine (measureReal_mono fun ω h => ?_).trans (H.trans (le_of_eq ?_))
  · have h : k ≤ (Set.ncard {j | draw j ω ∈ S} : ℝ) := h
    have h1 : ∑ j, X j ω = (Set.ncard {j | draw j ω ∈ S} : ℝ) := by
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, card_filter]
      push_cast
      exact sum_congr rfl fun j _ => by simp [X, Set.indicator]
    have h2 : ∑ j : Fin N, ∫ ω, X j ω ∂μ ≤ N * l := by
      refine (sum_le_sum fun j _ => (mean j).le.trans (hl j)).trans ?_
      simp
    change (N : ℝ) * g ≤ ∑ j, (X j ω - ∫ ω, X j ω ∂μ)
    rw [sum_sub_distrib, h1]; linarith
  · congr 1
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · simp
    · have : (N : ℝ) ≠ 0 := by positivity
      simp
      field_simp

omit [DecidableEq V] [IsProbabilityMeasure μ] [Fintype V] in
/-- Within one run the choices multiply. -/
private theorem pattern (D : Draws μ draw u ε) (j : Fin N) (T : Finset (Option V)) (c : Option V → Bool) : μ.real {ω | ∀ o ∈ T, draw j ω o = c o} = ∏ o ∈ T, μ.real {ω | draw j ω o = c o} := by
  have h := (D.within j).measure_inter_preimage_eq_mul T (sets := fun o => {c o}) fun _ _ => measurableSet_singleton _
  have e : {ω | ∀ o ∈ T, draw j ω o = c o} = ⋂ o ∈ T, (fun ω => draw j ω o) ⁻¹' {c o} := by ext ω; simp
  rw [e, measureReal_def, h, ENNReal.toReal_prod]; rfl

omit [DecidableEq V] [Fintype V] in
private theorem unit (D : Draws μ draw u ε) (j : Fin N) (x : V) : 0 ≤ u ∧ u ≤ 1 := by
  rw [← D.skip j x]; exact ⟨measureReal_nonneg, measureReal_le_one⟩

omit [DecidableEq V] [IsProbabilityMeasure μ] [Fintype V] in
/-- The chance that a run reads nothing of `P` and makes a mistake, or none (`b`). -/
private theorem avoid (D : Draws μ draw u ε) (j : Fin N) (P : Finset V) (b : Bool) :
    μ.real {ω | (∀ x ∈ P, draw j ω (some x) = false) ∧ draw j ω none = b} = u ^ #P * μ.real {ω | draw j ω none = b} := by
  have h := pattern D j (insertNone P) fun o => o.elim b fun _ => false
  have e : {ω | (∀ x ∈ P, draw j ω (some x) = false) ∧ draw j ω none = b} = {ω | ∀ o ∈ insertNone P, draw j ω o = o.elim b fun _ => false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Option.forall, mem_insertNone]
    simp [and_comm]
  rw [e, h, prod_insertNone]
  simp only [Option.elim, D.skip, prod_const]
  ring

omit [Fintype K] in
/-- **Random runs seldom make the rule accept a false answer.** -/
public theorem random_false (D : Draws μ draw u ε) {P₀ : Finset V} {G : K → Finset V} {v : α} {ans : Fin N → Ω → Option α} (honest : ∀ j ω, Honest P₀ G v (draw j ω) (ans j ω))
    {t e : ℕ} (few : #P₀ ≤ t) (room : t ≤ Fintype.card V) {g : ℝ} (g0 : 0 ≤ g) (he : N * (ε * u ^ t) + N * g ≤ e + 1) :
    μ.real {ω | ∃ a, a ≠ v ∧ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e a} ≤ Real.exp (-2 * N * g ^ 2) := by
  classical
  obtain ⟨P, sP, -, cP⟩ := exists_subsuperset_card_eq (subset_univ P₀) few (by rw [card_univ]; exact room)
  refine (measureReal_mono fun ω h => ?_).trans (tail D {d | (∀ x ∈ P, d (some x) = false) ∧ d none = true} (fun j => ?_) g0 he)
  · obtain ⟨a, ne, acc⟩ := h
    have h1 := acc P cP.le
    have h2 : #(univ.filter fun j => Disjoint (read (draw j ω)) P ∧ ans j ω = some a) ≤ Set.ncard {j | draw j ω ∈ {d : Option V → Bool | (∀ x ∈ P, d (some x) = false) ∧ d none = true}} := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)
      obtain ⟨-, d, ha⟩ := mem_filter.1 (mem_coe.1 hj)
      refine ⟨fun x hx => ?_, ?_⟩
      · by_contra hf
        exact disjoint_left.1 d (mem_filter.2 ⟨mem_univ x, by simpa using hf⟩) hx
      · by_contra hf
        rcases (honest j ω (disjoint_of_subset_right sP d) (by simpa using hf)).1 with h | h
        · rw [ha] at h; exact ne (Option.some.inj h)
        · rw [ha] at h; exact absurd h (by simp)
    have h3 : e + 1 ≤ Set.ncard {j | draw j ω ∈ {d : Option V → Bool | (∀ x ∈ P, d (some x) = false) ∧ d none = true}} := lt_of_lt_of_le (lt_of_lt_of_eq h1 (by congr)) h2
    exact_mod_cast h3
  · have h := avoid D j P true
    have : μ.real {ω | draw j ω ∈ {d : Option V → Bool | (∀ x ∈ P, d (some x) = false) ∧ d none = true}} = u ^ #P * μ.real {ω | draw j ω none = true} := h
    rw [this, cP, mul_comm]
    rcases Nat.eq_zero_or_pos t with rfl | pos
    · simpa using D.err j
    · obtain ⟨x, -⟩ := card_pos.1 (cP ▸ pos)
      exact mul_le_mul_of_nonneg_right (D.err j) (pow_nonneg (unit D j x).1 _)

omit [IsProbabilityMeasure μ] in
/-- Choices about separate sources are independent. -/
private theorem two (D : Draws μ draw u ε) (j : Fin N) {S T : Finset (Option V)} (dis : Disjoint S T) {E F : Set (Option V → Bool)} (hE : ∀ d d', (∀ o ∈ S, d o = d' o) → d ∈ E → d' ∈ E)
    (hF : ∀ d d', (∀ o ∈ T, d o = d' o) → d ∈ F → d' ∈ F) : μ.real {ω | draw j ω ∈ E ∧ draw j ω ∈ F} = μ.real {ω | draw j ω ∈ E} * μ.real {ω | draw j ω ∈ F} := by
  have ind := (D.within j).indepFun_finset S T dis fun o => (measurable_pi_apply o).comp (D.meas j)
  let ext (T : Finset (Option V)) (r : T → Bool) : Option V → Bool := fun o => if h : o ∈ T then r ⟨o, h⟩ else false
  have same : ∀ (T : Finset (Option V)) (d : Option V → Bool), ∀ o ∈ T, ext T (fun o => d o) o = d o := fun T d o ho => by simp [ext, ho]
  have eE : (fun ω (o : S) => draw j ω o) ⁻¹' {r | ext S r ∈ E} = {ω | draw j ω ∈ E} := by
    ext ω; exact ⟨hE _ _ (same S _), hE _ _ fun o ho => (same S _ o ho).symm⟩
  have eF : (fun ω (o : T) => draw j ω o) ⁻¹' {r | ext T r ∈ F} = {ω | draw j ω ∈ F} := by
    ext ω; exact ⟨hF _ _ (same T _), hF _ _ fun o ho => (same T _ o ho).symm⟩
  have h := ind.measure_inter_preimage_eq_mul {r | ext S r ∈ E} {r | ext T r ∈ F} (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  rw [eE, eF] at h
  rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, ← h]; rfl

/-- Of all ways to take `t` sources away, it is worst to take all from one kind. -/
private theorem corner {K : Type*} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) {s : ℕ} (I : Finset K) (c : K → ℕ) (h : ∑ i ∈ I, c i ≤ s) :
    (1 - u ^ s) ^ #I * (1 - u ^ (s - ∑ i ∈ I, c i)) ≤ (1 - u ^ s) * ∏ i ∈ I, (1 - u ^ (s - c i)) := by
  classical
  have nn : ∀ m : ℕ, 0 ≤ 1 - u ^ m := fun m => sub_nonneg.2 (pow_le_one₀ u0 u1)
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    rw [sum_insert ha] at h ⊢
    rw [card_insert_of_notMem ha, prod_insert ha]
    have ih := ih (by omega)
    set b := ∑ i ∈ I, c i
    have key : (1 - u ^ s) * (1 - u ^ (s - (c a + b))) ≤ (1 - u ^ (s - c a)) * (1 - u ^ (s - b)) := by
      set r := s - (c a + b)
      have e1 : s = r + c a + b := by omega
      have e2 : s - c a = r + b := by omega
      have e3 : s - b = r + c a := by omega
      rw [e2, e3, e1]
      have : 0 ≤ u ^ r * ((1 - u ^ c a) * (1 - u ^ b)) := mul_nonneg (pow_nonneg u0 _) (mul_nonneg (nn _) (nn _))
      simp only [pow_add]; nlinarith
    calc (1 - u ^ s) ^ (#I + 1) * (1 - u ^ (s - (c a + b))) = (1 - u ^ s) ^ #I * ((1 - u ^ s) * (1 - u ^ (s - (c a + b)))) := by ring
      _ ≤ (1 - u ^ s) ^ #I * ((1 - u ^ (s - c a)) * (1 - u ^ (s - b))) := mul_le_mul_of_nonneg_left key (pow_nonneg (nn _) _)
      _ = (1 - u ^ (s - c a)) * ((1 - u ^ s) ^ #I * (1 - u ^ (s - b))) := by ring
      _ ≤ (1 - u ^ (s - c a)) * ((1 - u ^ s) * ∏ i ∈ I, (1 - u ^ (s - c i))) := mul_le_mul_of_nonneg_left ih (nn _)
      _ = _ := by ring

/-- One run gives the truth without the sources in `P`: it reads nothing of `P` and `P₀`, makes no mistake, and has read a good source of every kind that is not in `P`. -/
private def Hits {K : Type*} (P P₀ : Finset V) (G : K → Finset V) : Set (Option V → Bool) := {d | ((∀ x ∈ P ∪ P₀, d (some x) = false) ∧ d none = false) ∧ ∀ i, ∃ x ∈ G i \ P, d (some x) = true}

/-- The chance of this is at least `good`. -/
private theorem hits [Nonempty K] (D : Draws μ draw u ε) (j : Fin N) {P P₀ : Finset V} {G : K → Finset V} {s t : ℕ} (cP : #P = t) (few : #P₀ ≤ t) (ts : t < s) (size : ∀ i, #(G i) = s)
    (apart : Pairwise fun i j => Disjoint (G i) (G j)) (clean : ∀ i, Disjoint (G i) P₀) : good u ε s t (Fintype.card K) ≤ μ.real {ω | draw j ω ∈ Hits P P₀ G} := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty K›
  obtain ⟨x₀, -⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le t) (ts.trans_eq (size i₀).symm))
  obtain ⟨u0, u1⟩ := unit D j x₀
  have nn : ∀ m : ℕ, 0 ≤ 1 - u ^ m := fun m => sub_nonneg.2 (pow_le_one₀ u0 u1)
  let blk : K → Finset (Option V) := fun i => (G i \ P).map Function.Embedding.some
  have p1 : ∀ i, μ.real {ω | draw j ω ∈ {d : Option V → Bool | ∃ x ∈ G i \ P, d (some x) = true}} = 1 - u ^ (s - #(G i ∩ P)) := fun i => by
    have h := pattern D j (blk i) fun _ => false
    rw [prod_map] at h
    simp only [Function.Embedding.some_apply, D.skip, prod_const] at h
    have c : #(G i \ P) = s - #(G i ∩ P) := by have := card_sdiff_add_card_inter (G i) P; rw [size] at this; omega
    have m : MeasurableSet {ω | ∀ o ∈ blk i, draw j ω o = false} := D.meas j (Set.toFinite {d : Option V → Bool | ∀ o ∈ blk i, d o = false}).measurableSet
    rw [← c, ← h, ← probReal_compl_eq_one_sub m]
    congr 1; ext ω
    change (∃ x ∈ G i \ P, draw j ω (some x) = true) ↔ ¬ ∀ o ∈ blk i, draw j ω o = false
    push Not
    constructor
    · rintro ⟨x, hx, h⟩; exact ⟨some x, mem_map_of_mem _ hx, by simp [h]⟩
    · rintro ⟨o, ho, h⟩
      obtain ⟨x, hx, rfl⟩ := mem_map.1 ho
      exact ⟨x, hx, by simpa using h⟩
  -- the kinds one after the other
  have step : ∀ I : Finset K, μ.real {ω | draw j ω ∈ {d : Option V → Bool | ((∀ x ∈ P ∪ P₀, d (some x) = false) ∧ d none = false) ∧ ∀ i ∈ I, ∃ x ∈ G i \ P, d (some x) = true}} =
      u ^ #(P ∪ P₀) * μ.real {ω | draw j ω none = false} * ∏ i ∈ I, (1 - u ^ (s - #(G i ∩ P))) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [prod_empty, mul_one, ← avoid D j (P ∪ P₀) false]
      congr 1; ext ω
      exact ⟨fun h => h.1, fun h => ⟨h, fun i hi => absurd hi (notMem_empty i)⟩⟩
    | insert a I ha ih =>
      have dis : Disjoint (insertNone (P ∪ P₀) ∪ I.biUnion blk) (blk a) := disjoint_left.2 fun o h1 h2 => by
        obtain ⟨x, hx, rfl⟩ := mem_map.1 h2
        obtain ⟨g1, g2⟩ := mem_sdiff.1 hx
        rcases mem_union.1 h1 with h1 | h1
        · rcases mem_union.1 (some_mem_insertNone.1 h1) with h | h
          · exact g2 h
          · exact disjoint_left.1 (clean a) g1 h
        · obtain ⟨i, hi, h⟩ := mem_biUnion.1 h1
          obtain ⟨y, hy, e⟩ := mem_map.1 h
          have e : y = x := Option.some.inj e
          exact disjoint_left.1 (apart fun h : i = a => ha (h ▸ hi)) (e ▸ (mem_sdiff.1 hy).1) g1
      rw [prod_insert ha, mul_left_comm, ← ih, mul_comm, ← p1 a, ← two D j dis]
      · congr 1; ext ω
        change (_ ∧ ∀ i ∈ insert a I, _) ↔ (_ ∧ ∀ i ∈ I, _) ∧ _
        rw [forall_mem_insert]
        tauto
      · rintro d d' same ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨fun x hx => ?_, ?_⟩, fun i hi => ?_⟩
        · rw [← same _ (mem_union_left _ (some_mem_insertNone.2 hx))]; exact h1 x hx
        · rw [← same _ (mem_union_left _ none_mem_insertNone)]; exact h2
        · obtain ⟨x, hx, h⟩ := h3 i hi
          exact ⟨x, hx, (same (some x) (mem_union_right _ (mem_biUnion.2 ⟨i, hi, mem_map_of_mem _ hx⟩))).symm.trans h⟩
      · rintro d d' same ⟨x, hx, h⟩
        exact ⟨x, hx, (same (some x) (mem_map_of_mem _ hx)).symm.trans h⟩
  have total : μ.real {ω | draw j ω ∈ Hits P P₀ G} = u ^ #(P ∪ P₀) * μ.real {ω | draw j ω none = false} * ∏ i, (1 - u ^ (s - #(G i ∩ P))) := by
    rw [← step univ]
    congr 1; ext ω
    exact ⟨fun h => ⟨h.1, fun i _ => h.2 i⟩, fun h => ⟨h.1, fun i => h.2 i (mem_univ i)⟩⟩
  have q0 : 1 - ε ≤ μ.real {ω | draw j ω none = false} := by
    have m : MeasurableSet {ω | draw j ω none = true} := D.meas j (Set.toFinite {d : Option V → Bool | d none = true}).measurableSet
    have : {ω | draw j ω none = false} = {ω | draw j ω none = true}ᶜ := by ext ω; simp
    rw [this, probReal_compl_eq_one_sub m]; linarith [D.err j]
  have q1 : (1 - u ^ s) ^ (Fintype.card K - 1) * (1 - u ^ (s - t)) ≤ ∏ i, (1 - u ^ (s - #(G i ∩ P))) := by
    have sum : ∑ i, #(G i ∩ P) ≤ t := by
      rw [← card_biUnion fun i _ i' _ ne => disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left (apart ne)), ← cP]
      exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
    rcases u1.lt_or_eq with lt | rfl
    · have pos : 0 < 1 - u ^ s := sub_pos.2 (pow_lt_one₀ u0 lt (by omega))
      refine le_of_mul_le_mul_left ?_ pos
      refine le_trans ?_ (corner u0 u1 univ (fun i => #(G i ∩ P)) (by omega))
      rw [card_univ, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (pow_le_pow_of_le_one u0 u1 (by omega)) _) (pow_nonneg (nn _) _)
    · simp
  have q2 : u ^ (2 * t) ≤ u ^ #(P ∪ P₀) := pow_le_pow_of_le_one u0 u1 (by have := card_union_le P P₀; omega)
  have n1 : 0 ≤ (1 - u ^ s) ^ (Fintype.card K - 1) * (1 - u ^ (s - t)) := mul_nonneg (pow_nonneg (nn _) _) (nn _)
  rw [total, good]
  calc (1 - ε) * u ^ (2 * t) * ((1 - u ^ s) ^ (Fintype.card K - 1) * (1 - u ^ (s - t)))
      ≤ μ.real {ω | draw j ω none = false} * u ^ (2 * t) * ((1 - u ^ s) ^ (Fintype.card K - 1) * (1 - u ^ (s - t))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right q0 (pow_nonneg u0 _)) n1
    _ ≤ μ.real {ω | draw j ω none = false} * u ^ #(P ∪ P₀) * ∏ i, (1 - u ^ (s - #(G i ∩ P))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left q2 measureReal_nonneg) q1 n1 (mul_nonneg measureReal_nonneg (pow_nonneg u0 _))
    _ = _ := by ring

/-- **Random runs seldom miss the true answer.** `G i` are the good sources for the fact of kind `i`. -/
public theorem random_true [Nonempty K] (D : Draws μ draw u ε) {P₀ : Finset V} {G : K → Finset V} {v : α} {ans : Fin N → Ω → Option α} (honest : ∀ j ω, Honest P₀ G v (draw j ω) (ans j ω))
    {s t e : ℕ} (few : #P₀ ≤ t) (ts : t < s) (size : ∀ i, #(G i) = s) (apart : Pairwise fun i j => Disjoint (G i) (G j)) (clean : ∀ i, Disjoint (G i) P₀)
    {g : ℝ} (g0 : 0 ≤ g) (he : e + N * g ≤ N * good u ε s t (Fintype.card K)) :
    μ.real {ω | ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e v} ≤ (Fintype.card V).choose t * Real.exp (-2 * N * g ^ 2) := by
  classical
  obtain ⟨i₀⟩ := id ‹Nonempty K›
  have room : t ≤ Fintype.card V := ts.le.trans ((size i₀).symm.le.trans (card_le_univ _))
  let few' : Finset V → Set Ω := fun P => {ω | (Set.ncard {j | draw j ω ∈ Hits P P₀ G} : ℝ) ≤ e}
  have cover : {ω | ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e v} ⊆ ⋃ P ∈ (univ : Finset V).powersetCard t, few' P := by
    intro ω h
    have h : ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e v := h
    unfold Accept at h
    push Not at h
    obtain ⟨Q, cQ, hQ⟩ := h
    obtain ⟨P, sP, -, cP⟩ := exists_subsuperset_card_eq (subset_univ Q) cQ (by rw [card_univ]; exact room)
    refine Set.mem_biUnion (mem_coe.2 (mem_powersetCard.2 ⟨subset_univ P, cP⟩)) ?_
    change (Set.ncard {j | draw j ω ∈ Hits P P₀ G} : ℝ) ≤ e
    refine Nat.cast_le.2 (le_trans ?_ hQ)
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun j hj => ?_) (Set.toFinite _)
    obtain ⟨⟨h1, h2⟩, h3⟩ := hj
    have no : ∀ T : Finset V, T ⊆ P ∪ P₀ → Disjoint (read (draw j ω)) T := fun T hT => disjoint_left.2 fun x hx hx' => by
      have := (mem_filter.1 hx).2
      rw [h1 x (hT hx')] at this; exact absurd this (by simp)
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, no Q (sP.trans subset_union_left), (honest j ω (no P₀ subset_union_right) h2).2 fun i => ?_⟩)
    obtain ⟨x, hx, h⟩ := h3 i
    exact not_disjoint_iff.2 ⟨x, mem_filter.2 ⟨mem_univ _, h⟩, (mem_sdiff.1 hx).1⟩
  have each : ∀ P ∈ (univ : Finset V).powersetCard t, μ.real (few' P) ≤ Real.exp (-2 * N * g ^ 2) := fun P hP => by
    have cP := (mem_powersetCard.1 hP).2
    refine (measureReal_mono fun ω h => ?_).trans (tail D (Hits P P₀ G)ᶜ (l := 1 - good u ε s t (Fintype.card K)) (k := N - e) (fun j => ?_) g0 (by linarith))
    · have h : (Set.ncard {j | draw j ω ∈ Hits P P₀ G} : ℝ) ≤ e := h
      have h1 := Set.ncard_add_ncard_compl {j | draw j ω ∈ Hits P P₀ G}
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h1
      have h2 : (Set.ncard {j | draw j ω ∈ Hits P P₀ G} : ℝ) + (Set.ncard {j | draw j ω ∈ Hits P P₀ G}ᶜ : ℝ) = N := by exact_mod_cast h1
      change (N : ℝ) - e ≤ (Set.ncard {j | draw j ω ∈ Hits P P₀ G}ᶜ : ℝ)
      linarith
    · have m : MeasurableSet {ω | draw j ω ∈ Hits P P₀ G} := D.meas j (Hits P P₀ G).toFinite.measurableSet
      have : {ω | draw j ω ∈ (Hits P P₀ G)ᶜ} = {ω | draw j ω ∈ Hits P P₀ G}ᶜ := rfl
      rw [this, probReal_compl_eq_one_sub m]
      linarith [hits D j cP few ts size apart clean]
  refine (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ((sum_le_sum each).trans (le_of_eq ?_)))
  rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

/-- **How many random runs are enough.** Both errors have chance at most `δ`. -/
public theorem enough_runs [Nonempty K] (D : Draws μ draw u ε) {P₀ : Finset V} {G : K → Finset V} {v : α} {ans : Fin N → Ω → Option α} (honest : ∀ j ω, Honest P₀ G v (draw j ω) (ans j ω))
    {s t : ℕ} (few : #P₀ ≤ t) (ts : t < s) (size : ∀ i, #(G i) = s) (apart : Pairwise fun i j => Disjoint (G i) (G j)) (clean : ∀ i, Disjoint (G i) P₀)
    (e0 : 0 ≤ ε) (gap : ε * u ^ t < good u ε s t (Fintype.card K)) {δ : ℝ} (d0 : 0 < δ)
    (runs : 2 * Real.log ((Fintype.card V).choose t / δ) / (good u ε s t (Fintype.card K) - ε * u ^ t) ^ 2 ≤ N) {e : ℕ}
    (he : e = ⌊N * (ε * u ^ t + good u ε s t (Fintype.card K)) / 2⌋₊) :
    μ.real {ω | ∃ a, a ≠ v ∧ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e a} ≤ δ ∧ μ.real {ω | ¬ Accept (fun j => read (draw j ω)) (fun j => ans j ω) t e v} ≤ δ := by
  obtain ⟨i₀⟩ := id ‹Nonempty K›
  have room : t ≤ Fintype.card V := ts.le.trans ((size i₀).symm.le.trans (card_le_univ _))
  obtain ⟨x₀, -⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le t) (ts.trans_eq (size i₀).symm))
  set l := ε * u ^ t with hl
  set r := good u ε s t (Fintype.card K) with hr
  have gpos : 0 < r - l := sub_pos.2 gap
  have C1 : (1 : ℝ) ≤ (Fintype.card V).choose t := by exact_mod_cast Nat.choose_pos room
  have nonneg : 0 ≤ N * (l + r) / 2 := by
    rcases Nat.eq_zero_or_pos N with rfl | pos
    · simp
    · have : 0 ≤ l := mul_nonneg e0 (pow_nonneg (unit D ⟨0, pos⟩ x₀).1 _)
      have : 0 ≤ l + r := by linarith
      positivity
  have f1 : (e : ℝ) ≤ N * (l + r) / 2 := he ▸ Nat.floor_le nonneg
  have f2 : N * (l + r) / 2 < e + 1 := he ▸ Nat.lt_floor_add_one _
  have small : (Fintype.card V).choose t * Real.exp (-2 * N * ((r - l) / 2) ^ 2) ≤ δ := by
    have pos : 0 < ((Fintype.card V).choose t : ℝ) / δ := by positivity
    have h1 : 2 * Real.log ((Fintype.card V).choose t / δ) ≤ N * (r - l) ^ 2 := (div_le_iff₀ (by positivity)).1 runs
    have h2 : Real.exp (-2 * N * ((r - l) / 2) ^ 2) ≤ Real.exp (-Real.log ((Fintype.card V).choose t / δ)) := Real.exp_le_exp.2 (by nlinarith)
    rw [Real.exp_neg, Real.exp_log pos, inv_div] at h2
    calc _ ≤ ((Fintype.card V).choose t : ℝ) * (δ / (Fintype.card V).choose t) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = δ := by field_simp
  constructor
  · refine (random_false D honest few room (g := (r - l) / 2) (by linarith) (by rw [← hl]; linarith)).trans (le_trans ?_ small)
    exact le_mul_of_one_le_left (Real.exp_nonneg _) C1
  · exact (random_true D honest few ts size apart clean (g := (r - l) / 2) (by linarith) (by rw [← hr]; linarith)).trans small

end Random

/-- Such random runs exist, for all chances `u` and `ε` and every number of runs. -/
public theorem draws_exist (V : Type) [Fintype V] (N : ℕ) {u ε : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (e0 : 0 ≤ ε) (e1 : ε ≤ 1) :
    ∃ (μ : Measure (Fin N → Option V → Bool)), IsProbabilityMeasure μ ∧ Draws μ (fun j ω => ω j) u ε := by
  classical
  let coin : ℝ → Measure Bool := fun p => ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true
  have cp : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → IsProbabilityMeasure (coin p) := fun p h0 h1 => ⟨by
    simp only [coin, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
  have cf : ∀ p : ℝ, 0 ≤ p → (coin p).real {false} = p := fun p h0 => by simp [coin, measureReal_def, h0]
  have ct : ∀ p : ℝ, p ≤ 1 → (coin p).real {true} = 1 - p := fun p h1 => by simp [coin, measureReal_def, h1]
  let law : Option V → Measure Bool := fun o => o.elim (coin (1 - ε)) fun _ => coin u
  have : ∀ o, IsProbabilityMeasure (law o) := fun o => by
    cases o with
    | none => exact cp _ (by linarith) (by linarith)
    | some x => exact cp _ u0 u1
  let one : Measure (Option V → Bool) := Measure.pi law
  have mp : ∀ j : Fin N, MeasurePreserving (fun ω : Fin N → Option V → Bool => ω j) (Measure.pi fun _ => one) one := fun j => measurePreserving_eval _ j
  have val : ∀ (j : Fin N) (o : Option V) (b : Bool), (Measure.pi fun _ : Fin N => one).real {ω | ω j o = b} = (law o).real {b} := fun j o b => by
    rw [measureReal_def, measureReal_def]
    congr 1
    exact ((measurePreserving_eval law o).comp (mp j)).measure_preimage (measurableSet_singleton b).nullMeasurableSet
  refine ⟨Measure.pi fun _ => one, inferInstance, fun j => measurable_pi_apply j, ?_, fun j => ?_, fun j x => ?_, fun j => ?_⟩
  · exact iIndepFun_pi (X := fun _ d => d) fun _ => aemeasurable_id
  · have h : iIndepFun (fun (o : Option V) (d : Option V → Bool) => d o) one := iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
    intro T sets hs
    have h := h T hs
    have m : ∀ o ∈ T, MeasurableSet ((fun d : Option V → Bool => d o) ⁻¹' sets o) := fun o ho => measurable_pi_apply o (hs o ho)
    have e : (⋂ o ∈ T, (fun ω : Fin N → Option V → Bool => ω j o) ⁻¹' sets o) = (fun ω => ω j) ⁻¹' ⋂ o ∈ T, (fun d : Option V → Bool => d o) ⁻¹' sets o := by ext ω; simp
    rw [e, (mp j).measure_preimage (T.measurableSet_biInter m).nullMeasurableSet, h]
    exact prod_congr rfl fun o ho => ((mp j).measure_preimage (m o ho).nullMeasurableSet).symm
  · exact (val j (some x) false).trans (cf u u0)
  · refine ((val j none true).trans (ct (1 - ε) (by linarith))).le.trans (by linarith)

end AISafetyAtlas.Oversight.PoisonedSources
