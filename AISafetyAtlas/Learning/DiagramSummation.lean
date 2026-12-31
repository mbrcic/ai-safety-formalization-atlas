module

public import AISafetyAtlas.Learning.JointCumulants
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

/-!
# The diagram summation formula for cumulants of polynomials

Wu et al. (2026), *Estimating the expected output of wide random MLPs more efficiently than sampling* (arXiv 2605.05179), Theorem S.2.1:
for a random vector `Z` with finite moments and a polynomial `φ`,
`κ[φ(Z_{j₁}), …, φ(Z_{j_r})] = Σ_k (Π_v φ^{(k_v)}(0) / k_v!) Σ_{π ∈ cDia(k)} Π_{S ∈ π} κ[Z_{j_v} : (v, w) ∈ S]`,
with the diagrams and their connectedness of Definition A.1.

* `IsConnected` -- **Definition A.1**: a partition of the elements of the blocks is connected if any two elements are joined by steps
  inside one block or inside one part; if some block is empty, it is connected only when there is one block.
* `IsMixed` -- the `[≤ M]`-mixed diagrams of the same definition.
* `cumulant_biUnion`, `jointCumulant_prod` -- **the cumulant of products is the sum over connected partitions** (the formula of Leonov
  and Shiryaev; Lemma S.7.1 of the paper): `κ(Π_{a ∈ B₁} Y_a, …, Π_{a ∈ B_r} Y_a) = Σ_{π connected} Π_{S ∈ π} κ(Y_a : a ∈ S)` for
  disjoint blocks. It holds for any moment function, so for random variables with no moment assumption.
* `cumulant_multilinear` -- cumulants are multilinear: the cumulant of variables that are sums is the sum of the cumulants.
* `jointCumulant_eval` -- **Theorem S.2.1**, with the coefficients of the polynomials, a different polynomial for each position.
* `jointCumulant_eval_deriv` -- the printed form, with `φ^{(k)}(0) / k!` and a sum over all `k`.

## Scope

The variables `Z_i` are any real random variables on any probability space, indexed by any type; print has `Z ∈ ℝⁿ`. The positions
`j₁, …, j_r` may repeat and form any nonempty finite type. Each position may have its own polynomial. The only moments asked for are
those the formula uses: `E[Π_v Z_{j_v}^{k_v}]` for `k_v` up to the degree of the `v`-th polynomial. Print's diagrams have elements
`(v, w)` with `1 ≤ w ≤ k_v`, as here.
-/

namespace AISafetyAtlas.Learning.DiagramSummation

open Finset AISafetyAtlas.Learning.JointCumulants

/-! ## Connected partitions -/

section Blocks

variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

/-- **Definition A.1, connected.** A partition `Q` of the elements of the blocks `blk v`, `v ∈ S`, is connected if any two elements are
joined by a path whose consecutive points lie in the same block or in the same part, and, when some block is empty, there is only one
block. -/
@[expose] public def IsConnected (blk : ι → Finset α) (S : Finset ι) (Q : Finset (Finset α)) : Prop :=
  (∀ v ∈ S, blk v = ∅ → #S = 1) ∧
    ∀ a ∈ S.biUnion blk, ∀ b ∈ S.biUnion blk,
      Relation.ReflTransGen (fun x y => (∃ v ∈ S, x ∈ blk v ∧ y ∈ blk v) ∨ ∃ B ∈ Q, x ∈ B ∧ y ∈ B) a b

/-- **Definition A.1, `[≤ M]`-mixed.** Every part of size at most `M` has elements of two different blocks. -/
@[expose] public def IsMixed (blk : ι → Finset α) (S : Finset ι) (M : ℕ) (Q : Finset (Finset α)) : Prop :=
  ∀ B ∈ Q, #B ≤ M → ∃ v ∈ S, ∃ w ∈ S, v ≠ w ∧ (∃ a ∈ B, a ∈ blk v) ∧ ∃ b ∈ B, b ∈ blk w

public instance (blk : ι → Finset α) (S : Finset ι) (M : ℕ) : DecidablePred (IsMixed blk S M) := fun Q => by
  unfold IsMixed; infer_instance

/-- Connectedness by cuts: every split of the blocks into two nonempty groups is crossed by a part. It is decidable, and it is
`IsConnected` for disjoint blocks (`isConnected_iff_isCutConnected`). -/
@[expose] public def IsCutConnected (blk : ι → Finset α) (S : Finset ι) (Q : Finset (Finset α)) : Prop :=
  ∀ U ⊆ S, U.Nonempty → U ≠ S → ∃ B ∈ Q, (∃ a ∈ B, a ∈ U.biUnion blk) ∧ ∃ b ∈ B, b ∈ (S \ U).biUnion blk

public instance (blk : ι → Finset α) (S : Finset ι) : DecidablePred (IsCutConnected blk S) := fun Q => by
  unfold IsCutConnected; infer_instance

variable {blk : ι → Finset α}

omit [DecidableEq α] in
private theorem eq_of_mem_blk (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {a : α} {u v : ι} (hu : a ∈ blk u)
    (hv : a ∈ blk v) : u = v := by
  by_contra h
  exact disjoint_left.1 (hblk h) hu hv

private theorem not_mem_biUnion_sdiff (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {U S : Finset ι} {a : α}
    (ha : a ∈ U.biUnion blk) : a ∉ (S \ U).biUnion blk := by
  intro h
  obtain ⟨u, hu, hau⟩ := mem_biUnion.1 ha
  obtain ⟨v, hv, hav⟩ := mem_biUnion.1 h
  exact (mem_sdiff.1 hv).2 (eq_of_mem_blk hblk hau hav ▸ hu)

private theorem mem_of_mem_partition {W : Finset α} {Q : Finset (Finset α)} (hQ : Q ∈ partitionsOf W) {B : Finset α} (hB : B ∈ Q)
    {x : α} (hx : x ∈ B) : x ∈ W := (mem_partitionsOf.1 hQ).2.2 ▸ mem_biUnion.2 ⟨B, hB, hx⟩

private theorem exists_part {W : Finset α} {Q : Finset (Finset α)} (hQ : Q ∈ partitionsOf W) {x : α} (hx : x ∈ W) :
    ∃ B ∈ Q, x ∈ B := by
  rw [← (mem_partitionsOf.1 hQ).2.2, mem_biUnion] at hx
  exact hx

/-- For disjoint blocks, Definition A.1's connectedness by paths is connectedness by cuts. -/
public theorem isConnected_iff_isCutConnected (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S : Finset ι} {Q : Finset (Finset α)}
    (hQ : Q ∈ partitionsOf (S.biUnion blk)) : IsConnected blk S Q ↔ IsCutConnected blk S Q := by
  classical
  set step := fun x y => (∃ v ∈ S, x ∈ blk v ∧ y ∈ blk v) ∨ ∃ B ∈ Q, x ∈ B ∧ y ∈ B
  constructor
  · rintro ⟨h1, h2⟩ U hUS hU hne
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ := hU
    obtain ⟨u', hu'⟩ : ∃ u' ∈ S, u' ∉ U := by
      by_contra h
      push Not at h
      exact hne (subset_antisymm hUS h)
    have hcard : 1 < #S := one_lt_card.2 ⟨u, hUS hu, u', hu'.1, fun h => hu'.2 (h ▸ hu)⟩
    obtain ⟨a, ha⟩ := nonempty_iff_ne_empty.2 fun h => (h1 u (hUS hu) h).not_gt hcard
    obtain ⟨b, hb⟩ := nonempty_iff_ne_empty.2 fun h => (h1 u' hu'.1 h).not_gt hcard
    have key : ∀ y, Relation.ReflTransGen step a y → y ∈ U.biUnion blk := by
      intro y hy
      induction hy with
      | refl => exact mem_biUnion.2 ⟨u, hu, ha⟩
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨v, hv, hx, hy⟩ | ⟨B, hB, hx, hy⟩
        · obtain ⟨w, hw, hxw⟩ := mem_biUnion.1 ih
          exact mem_biUnion.2 ⟨w, hw, eq_of_mem_blk hblk hx hxw ▸ hy⟩
        · have hyW := mem_of_mem_partition hQ hB hy
          by_contra hyU
          have : y ∈ (S \ U).biUnion blk := by
            obtain ⟨w, hw, hyw⟩ := mem_biUnion.1 hyW
            exact mem_biUnion.2 ⟨w, mem_sdiff.2 ⟨hw, fun h => hyU (mem_biUnion.2 ⟨w, h, hyw⟩)⟩, hyw⟩
          exact hcon B hB ⟨x, hx, ih⟩ y hy this
    have := key b (h2 a (mem_biUnion.2 ⟨u, hUS hu, ha⟩) b (mem_biUnion.2 ⟨u', hu'.1, hb⟩))
    exact not_mem_biUnion_sdiff hblk this (mem_biUnion.2 ⟨u', mem_sdiff.2 hu', hb⟩)
  · intro hcut
    refine ⟨fun v hv hempty => ?_, fun a ha b hb => ?_⟩
    · by_contra h1
      have hlt : 1 < #S := lt_of_le_of_ne (one_le_card.2 ⟨v, hv⟩) (Ne.symm h1)
      obtain ⟨B, -, ⟨x, -, hx⟩, -⟩ := hcut {v} (singleton_subset_iff.2 hv) (singleton_nonempty v) fun h => by
        rw [← h, card_singleton] at hlt; exact lt_irrefl _ hlt
      simp [hempty] at hx
    · set R := S.filter fun v => ∃ x ∈ blk v, Relation.ReflTransGen step a x
      obtain ⟨v₀, hv₀, hav₀⟩ := mem_biUnion.1 ha
      have hreach : ∀ v ∈ R, ∀ y ∈ blk v, Relation.ReflTransGen step a y := by
        intro v hv y hy
        obtain ⟨hvS, x, hx, hax⟩ := mem_filter.1 hv
        exact hax.tail (Or.inl ⟨v, hvS, hx, hy⟩)
      have hRS : R = S := by
        by_contra hne
        obtain ⟨B, hB, ⟨x, hxB, hx⟩, ⟨y, hyB, hy⟩⟩ := hcut R (filter_subset _ _)
          ⟨v₀, mem_filter.2 ⟨hv₀, a, hav₀, Relation.ReflTransGen.refl⟩⟩ hne
        obtain ⟨u, hu, hxu⟩ := mem_biUnion.1 hx
        obtain ⟨u', hu', hyu'⟩ := mem_biUnion.1 hy
        have hay : Relation.ReflTransGen step a y := (hreach u hu x hxu).tail (Or.inr ⟨B, hB, hxB, hyB⟩)
        exact (mem_sdiff.1 hu').2 (mem_filter.2 ⟨(mem_sdiff.1 hu').1, y, hyu', hay⟩)
      obtain ⟨v, hv, hbv⟩ := mem_biUnion.1 hb
      exact hreach v (hRS ▸ hv) b hbv

/-! ## Splitting a partition along a group of blocks -/

/-- Every part lies in the blocks of `U` or in those of `S \ U`. -/
private def Splits (blk : ι → Finset α) (S U : Finset ι) (Q : Finset (Finset α)) : Prop :=
  ∀ B ∈ Q, B ⊆ U.biUnion blk ∨ B ⊆ (S \ U).biUnion blk

private theorem biUnion_split {S U : Finset ι} (hU : U ⊆ S) : S.biUnion blk = U.biUnion blk ∪ (S \ U).biUnion blk := by
  rw [← union_biUnion, union_sdiff_of_subset hU]

private theorem pieces (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S U : Finset ι} (hU : U ⊆ S) {Q : Finset (Finset α)}
    (hQ : Q ∈ partitionsOf (S.biUnion blk)) (hs : Splits blk S U Q) :
    Q.filter (· ⊆ U.biUnion blk) ∈ partitionsOf (U.biUnion blk) ∧
      Q.filter (· ⊆ (S \ U).biUnion blk) ∈ partitionsOf ((S \ U).biUnion blk) ∧
      Q.filter (· ⊆ U.biUnion blk) ∪ Q.filter (· ⊆ (S \ U).biUnion blk) = Q := by
  obtain ⟨h0, hd, hu⟩ := mem_partitionsOf.1 hQ
  have part (A : Finset α) (hA : ∀ x ∈ A, ∀ B ∈ Q, x ∈ B → B ⊆ A) (hAW : A ⊆ S.biUnion blk) :
      Q.filter (· ⊆ A) ∈ partitionsOf A := by
    refine mem_partitionsOf.2 ⟨fun h => h0 (mem_filter.1 h).1, fun B hB C hC => hd B (mem_filter.1 hB).1 C (mem_filter.1 hC).1, ?_⟩
    ext x
    simp only [mem_biUnion, mem_filter, id]
    constructor
    · rintro ⟨B, ⟨-, hBA⟩, hx⟩; exact hBA hx
    · intro hx
      obtain ⟨B, hB, hxB⟩ := exists_part hQ (hAW hx)
      exact ⟨B, ⟨hB, hA x hx B hB hxB⟩, hxB⟩
  refine ⟨part _ (fun x hx B hB hxB => ?_) (by rw [biUnion_split hU]; exact subset_union_left),
    part _ (fun x hx B hB hxB => ?_) (by rw [biUnion_split hU]; exact subset_union_right), ?_⟩
  · rcases hs B hB with h | h
    · exact h
    · exact absurd (h hxB) (not_mem_biUnion_sdiff hblk hx)
  · rcases hs B hB with h | h
    · obtain ⟨v, hv, hxv⟩ := mem_biUnion.1 hx
      exact absurd (mem_biUnion.2 ⟨v, hv, hxv⟩) fun h' => not_mem_biUnion_sdiff (S := S) hblk (h hxB) h'
    · exact h
  · rw [← filter_or]
    exact filter_true_of_mem fun B hB => hs B hB

private theorem glue (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S U : Finset ι} (hU : U ⊆ S) {Q₁ Q₂ : Finset (Finset α)}
    (h₁ : Q₁ ∈ partitionsOf (U.biUnion blk)) (h₂ : Q₂ ∈ partitionsOf ((S \ U).biUnion blk)) :
    Q₁ ∪ Q₂ ∈ partitionsOf (S.biUnion blk) ∧ Splits blk S U (Q₁ ∪ Q₂) ∧ (Q₁ ∪ Q₂).filter (· ⊆ U.biUnion blk) = Q₁ ∧
      Disjoint Q₁ Q₂ := by
  obtain ⟨h01, hd1, hu1⟩ := mem_partitionsOf.1 h₁
  obtain ⟨h02, hd2, hu2⟩ := mem_partitionsOf.1 h₂
  have sub1 : ∀ B ∈ Q₁, B ⊆ U.biUnion blk := fun B hB => hu1 ▸ subset_biUnion_of_mem id hB
  have sub2 : ∀ B ∈ Q₂, B ⊆ (S \ U).biUnion blk := fun B hB => hu2 ▸ subset_biUnion_of_mem id hB
  have nonempty_of (Q : Finset (Finset α)) (h0 : ∅ ∉ Q) {B : Finset α} (hB : B ∈ Q) : B.Nonempty :=
    nonempty_iff_ne_empty.2 fun h => h0 (h ▸ hB)
  have cross : ∀ B ∈ Q₁, ∀ C ∈ Q₂, Disjoint B C := fun B hB C hC =>
    disjoint_left.2 fun x hxB hxC => not_mem_biUnion_sdiff hblk (sub1 B hB hxB) (sub2 C hC hxC)
  have hdis : Disjoint Q₁ Q₂ := disjoint_left.2 fun B hB1 hB2 => by
    obtain ⟨x, hx⟩ := nonempty_of Q₁ h01 hB1
    exact disjoint_left.1 (cross B hB1 B hB2) hx hx
  refine ⟨mem_partitionsOf.2 ⟨?_, ?_, ?_⟩, fun B hB => ?_, ?_, hdis⟩
  · rw [mem_union, not_or]; exact ⟨h01, h02⟩
  · intro B hB C hC hBC
    rcases mem_union.1 hB with hB | hB <;> rcases mem_union.1 hC with hC | hC
    · exact hd1 B hB C hC hBC
    · exact cross B hB C hC
    · exact (cross C hC B hB).symm
    · exact hd2 B hB C hC hBC
  · rw [union_biUnion, hu1, hu2, ← biUnion_split hU]
  · rcases mem_union.1 hB with hB | hB
    · exact Or.inl (sub1 B hB)
    · exact Or.inr (sub2 B hB)
  · rw [filter_union, filter_true_of_mem sub1]
    convert union_empty Q₁
    refine filter_false_of_mem fun C hC hCU => ?_
    obtain ⟨x, hx⟩ := nonempty_of Q₂ h02 hC
    exact not_mem_biUnion_sdiff hblk (hCU hx) (sub2 C hC hx)

/-- The group of blocks of a chosen index is unique. -/
private theorem group_unique (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S U U' : Finset ι} {Q : Finset (Finset α)} {a : ι}
    (ha : a ∈ U) (ha' : a ∈ U') (hU : U ⊆ S) (hs' : Splits blk S U' Q) (hc : IsCutConnected blk U (Q.filter (· ⊆ U.biUnion blk))) :
    U ⊆ U' := by
  by_contra hne
  have hlt : U ∩ U' ≠ U := fun h => hne (h ▸ inter_subset_right)
  obtain ⟨B, hB, ⟨x, hxB, hx⟩, ⟨y, hyB, hy⟩⟩ := hc (U ∩ U') inter_subset_left ⟨a, mem_inter.2 ⟨ha, ha'⟩⟩ hlt
  have hBQ := (mem_filter.1 hB).1
  have hxU' : x ∈ U'.biUnion blk := biUnion_subset_biUnion_of_subset_left blk inter_subset_right hx
  have hyU' : y ∈ (S \ U').biUnion blk := by
    obtain ⟨v, hv, hyv⟩ := mem_biUnion.1 hy
    rw [mem_sdiff, mem_inter] at hv
    exact mem_biUnion.2 ⟨v, mem_sdiff.2 ⟨hU hv.1, fun h => hv.2 ⟨hv.1, h⟩⟩, hyv⟩
  rcases hs' B hBQ with h | h
  · exact not_mem_biUnion_sdiff hblk (h hyB) hyU'
  · exact not_mem_biUnion_sdiff hblk hxU' (h hxB)

/-- A group of blocks containing a chosen index, along which the partition splits, and on which it is connected. -/
private theorem exists_group {S : Finset ι} {Q : Finset (Finset α)}
    (hQ : Q ∈ partitionsOf (S.biUnion blk)) {a : ι} (ha : a ∈ S) :
    ∃ U ⊆ S, a ∈ U ∧ Splits blk S U Q ∧ IsCutConnected blk U (Q.filter (· ⊆ U.biUnion blk)) := by
  classical
  set F := S.powerset.filter fun U => a ∈ U ∧ Splits blk S U Q
  have hSF : S ∈ F := mem_filter.2 ⟨mem_powerset_self S, ha, fun B hB =>
    Or.inl ((mem_partitionsOf.1 hQ).2.2 ▸ subset_biUnion_of_mem id hB)⟩
  obtain ⟨U, hUF, hmin⟩ := exists_min_image F card ⟨S, hSF⟩
  obtain ⟨hUS, haU, hsU⟩ := by simpa only [F, mem_filter, mem_powerset] using hUF
  refine ⟨U, hUS, haU, hsU, fun U₁ hU₁ hne1 hne2 => ?_⟩
  by_contra hno
  push Not at hno
  -- every part inside the blocks of `U` lies in those of `U₁` or in those of `U \ U₁`
  have hside : ∀ B ∈ Q, B ⊆ U.biUnion blk → B ⊆ U₁.biUnion blk ∨ B ⊆ (U \ U₁).biUnion blk := by
    intro B hB hBU
    by_cases hmeet : ∃ x ∈ B, x ∈ U₁.biUnion blk
    · left
      intro y hy
      obtain ⟨x, hxB, hx⟩ := hmeet
      have hyU := hBU hy
      rw [biUnion_split hU₁] at hyU
      rcases mem_union.1 hyU with h | h
      · exact h
      · exact absurd h (hno B (mem_filter.2 ⟨hB, hBU⟩) ⟨x, hxB, hx⟩ y hy)
    · right
      intro y hy
      have hyU := hBU hy
      rw [biUnion_split hU₁] at hyU
      rcases mem_union.1 hyU with h | h
      · exact absurd ⟨y, hy, h⟩ hmeet
      · exact h
  have hsdiff (A : Finset ι) (hA : A ⊆ U) : (S \ U).biUnion blk ⊆ (S \ A).biUnion blk :=
    biUnion_subset_biUnion_of_subset_left blk (sdiff_subset_sdiff subset_rfl hA)
  by_cases haU₁ : a ∈ U₁
  · have hF : U₁ ∈ F := by
      refine mem_filter.2 ⟨mem_powerset.2 (hU₁.trans hUS), haU₁, fun B hB => ?_⟩
      rcases hsU B hB with h | h
      · rcases hside B hB h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (h'.trans (biUnion_subset_biUnion_of_subset_left blk
            (sdiff_subset_sdiff hUS subset_rfl)))
      · exact Or.inr (h.trans (hsdiff U₁ hU₁))
    exact absurd (hmin U₁ hF) (not_le.2 (card_lt_card (ssubset_of_subset_of_ne hU₁ hne2)))
  · have hF : U \ U₁ ∈ F := by
      refine mem_filter.2 ⟨mem_powerset.2 (sdiff_subset.trans hUS), mem_sdiff.2 ⟨haU, haU₁⟩, fun B hB => ?_⟩
      rcases hsU B hB with h | h
      · rcases hside B hB h with h' | h'
        · refine Or.inr (h'.trans (biUnion_subset_biUnion_of_subset_left blk fun v hv => ?_))
          exact mem_sdiff.2 ⟨hUS (hU₁ hv), fun h => (mem_sdiff.1 h).2 hv⟩
        · exact Or.inl h'
      · exact Or.inr (h.trans (hsdiff _ sdiff_subset))
    have hlt : #(U \ U₁) < #U := card_lt_card (sdiff_ssubset hU₁ hne1)
    exact absurd (hmin _ hF) (not_le.2 hlt)

open Classical in
/-- **Splitting off the group of a chosen index.** A sum over the partitions of the elements of the blocks in `S` is a sum over the
groups `insert a T` of blocks, of connected partitions of that group, and of all partitions of the rest. -/
private theorem sum_partitions_group (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S : Finset ι} {a : ι} (ha : a ∈ S)
    (g : Finset α → ℝ) :
    ∑ Q ∈ partitionsOf (S.biUnion blk), ∏ B ∈ Q, g B =
      ∑ T ∈ (S.erase a).powerset, (∑ Q ∈ (partitionsOf ((insert a T).biUnion blk)).filter (IsCutConnected blk (insert a T)), ∏ B ∈ Q, g B) *
        ∑ Q ∈ partitionsOf ((S \ insert a T).biUnion blk), ∏ B ∈ Q, g B := by
  classical
  simp only [sum_mul_sum]
  rw [sum_sigma', sum_sigma']
  symm
  refine sum_bij (fun x _ => x.1.2 ∪ x.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨T, Q₁⟩, Q₂⟩ hx
    simp only [mem_sigma, mem_powerset, mem_filter] at hx
    have hU : insert a T ⊆ S := insert_subset ha (hx.1.1.trans (erase_subset a S))
    exact (glue hblk hU hx.1.2.1 hx.2).1
  · rintro ⟨⟨T, Q₁⟩, Q₂⟩ hx ⟨⟨T', Q₁'⟩, Q₂'⟩ hx' h
    simp only [mem_sigma, mem_powerset, mem_filter] at hx hx'
    simp only at h
    have hU : insert a T ⊆ S := insert_subset ha (hx.1.1.trans (erase_subset a S))
    have hU' : insert a T' ⊆ S := insert_subset ha (hx'.1.1.trans (erase_subset a S))
    obtain ⟨-, hs, hf, hd⟩ := glue hblk hU hx.1.2.1 hx.2
    obtain ⟨-, hs', hf', hd'⟩ := glue hblk hU' hx'.1.2.1 hx'.2
    rw [h] at hs hf
    have hc : IsCutConnected blk (insert a T) ((Q₁' ∪ Q₂').filter (· ⊆ (insert a T).biUnion blk)) := hf ▸ hx.1.2.2
    have hc' : IsCutConnected blk (insert a T') ((Q₁' ∪ Q₂').filter (· ⊆ (insert a T').biUnion blk)) := by
      rw [hf']; exact hx'.1.2.2
    have hTT : insert a T = insert a T' := subset_antisymm
      (group_unique hblk (mem_insert_self a T) (mem_insert_self a T') hU hs' hc)
      (group_unique hblk (mem_insert_self a T') (mem_insert_self a T) hU' hs hc')
    have haT : a ∉ T := fun h => by simpa using hx.1.1 h
    have haT' : a ∉ T' := fun h => by simpa using hx'.1.1 h
    have hT : T = T' := by rw [← erase_insert haT, ← erase_insert haT', hTT]
    subst hT
    have h1 : Q₁ = Q₁' := hf.symm.trans hf'
    subst h1
    have h2 : Q₂ = Q₂' := by
      rw [← union_sdiff_cancel_left hd, h, union_sdiff_cancel_left hd']
    subst h2
    rfl
  · intro Q hQ
    obtain ⟨U, hUS, haU, hs, hc⟩ := exists_group hQ ha
    obtain ⟨h1, h2, h3⟩ := pieces hblk hUS hQ hs
    have hT : insert a (U.erase a) = U := insert_erase haU
    refine ⟨⟨⟨U.erase a, Q.filter (· ⊆ U.biUnion blk)⟩, Q.filter (· ⊆ (S \ U).biUnion blk)⟩, ?_, h3⟩
    simp only [mem_sigma, mem_powerset, mem_filter, hT]
    exact ⟨⟨erase_subset_erase a hUS, h1, hc⟩, h2⟩
  · rintro ⟨⟨T, Q₁⟩, Q₂⟩ hx
    simp only [mem_sigma, mem_powerset, mem_filter] at hx
    have hU : insert a T ⊆ S := insert_subset ha (hx.1.1.trans (erase_subset a S))
    exact (prod_union (glue hblk hU hx.1.2.1 hx.2).2.2.2).symm

/-! ## The cumulant of products -/

open Classical in
/-- **The cumulant of products is the sum over connected partitions** (Leonov and Shiryaev; Lemma S.7.1). For a moment function `m` on
finite sets of elements with `m ∅ = 1` and pairwise disjoint blocks `blk v`, the cumulant at a nonempty `S` of the moment function
`U ↦ m (⋃_{v ∈ U} blk v)` is the sum, over the connected partitions of the elements of the blocks in `S`, of the products of the
cumulants of `m` over the parts. -/
public theorem cumulant_biUnion (m : Finset α → ℝ) (h0 : m ∅ = 1) (hblk : Pairwise fun i j => Disjoint (blk i) (blk j))
    {S : Finset ι} (hS : S.Nonempty) :
    cumulant (fun U => m (U.biUnion blk)) S =
      ∑ Q ∈ (partitionsOf (S.biUnion blk)).filter (IsConnected blk S), ∏ B ∈ Q, cumulant m B := by
  classical
  set g : Finset ι → ℝ := fun U => ∑ Q ∈ (partitionsOf (U.biUnion blk)).filter (IsCutConnected blk U), ∏ B ∈ Q, cumulant m B
  have hg : ∀ U, m (U.biUnion blk) = partitionSum g U := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [biUnion_empty, h0, partitionSum_empty]
      · rw [partitionSum_eq g ha, moment_eq_sum_partitions m h0, partitionSum, sum_partitions_group hblk ha]
        refine sum_congr rfl fun T hT => ?_
        have e : (U.erase a) \ T = U \ insert a T := by
          ext x; simp only [mem_sdiff, mem_erase, mem_insert]; tauto
        rw [e, ← ih _ (sdiff_ssubset (insert_subset ha ((mem_powerset.1 hT).trans (erase_subset a U)))
          (insert_nonempty a T)), moment_eq_sum_partitions m h0, partitionSum]
  rw [← cumulant_unique (fun U => m (U.biUnion blk)) hg hS]
  exact sum_congr (filter_congr fun Q hQ => (isConnected_iff_isCutConnected hblk hQ).symm) fun _ _ => rfl

open MeasureTheory in
open Classical in
/-- **The joint cumulant of products of random variables** over disjoint blocks is the sum over the connected partitions of the products
of the joint cumulants of the parts. No moment needs to be finite. -/
public theorem jointCumulant_prod {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : α → Ω → ℝ)
    (hblk : Pairwise fun i j => Disjoint (blk i) (blk j)) {S : Finset ι} (hS : S.Nonempty) :
    jointCumulant μ (fun v ω => ∏ a ∈ blk v, Y a ω) S =
      ∑ Q ∈ (partitionsOf (S.biUnion blk)).filter (IsConnected blk S), ∏ B ∈ Q, jointCumulant μ Y B := by
  have e : moment μ (fun v ω => ∏ a ∈ blk v, Y a ω) = fun U => moment μ Y (U.biUnion blk) := by
    funext U
    simp only [moment]
    congr 1
    funext ω
    rw [prod_biUnion fun i _ j _ hij => hblk hij]
  rw [jointCumulant, e, cumulant_biUnion _ (moment_empty Y) hblk hS]
  rfl

end Blocks

/-! ## Multilinearity -/

section Multilinear

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The exponents `k` with `k v ∈ K v` for `v ∈ U` and `k v = 0` elsewhere. -/
@[expose] public def box (K : ι → Finset ℕ) (U : Finset ι) : Finset (ι → ℕ) :=
  Fintype.piFinset fun v => if v ∈ U then K v else {0}

/-- `k` on `U`, and `0` elsewhere. -/
@[expose] public def restrict (U : Finset ι) (k : ι → ℕ) : ι → ℕ := fun v => if v ∈ U then k v else 0

private theorem mem_box {K : ι → Finset ℕ} {U : Finset ι} {k : ι → ℕ} :
    k ∈ box K U ↔ (∀ v ∈ U, k v ∈ K v) ∧ ∀ v ∉ U, k v = 0 := by
  simp only [box, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun v hv => by simpa [hv] using h v, fun v hv => by simpa [hv] using h v⟩
  · intro h v
    by_cases hv : v ∈ U
    · simpa [hv] using h.1 v hv
    · simpa [hv] using h.2 v hv

private theorem sum_box_union {K : ι → Finset ℕ} {A B : Finset ι} (hAB : Disjoint A B) (F : (ι → ℕ) → (ι → ℕ) → ℝ) :
    ∑ k ∈ box K (A ∪ B), F (restrict A k) (restrict B k) = ∑ k₁ ∈ box K A, ∑ k₂ ∈ box K B, F k₁ k₂ := by
  rw [← sum_product']
  refine sum_bij' (fun k _ => (restrict A k, restrict B k)) (fun p _ => p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_box] at hk
    simp only [mem_product, mem_box, restrict]
    refine ⟨⟨fun v hv => ?_, fun v hv => by simp [hv]⟩, ⟨fun v hv => ?_, fun v hv => by simp [hv]⟩⟩
    · simpa [hv] using hk.1 v (mem_union_left _ hv)
    · simpa [hv] using hk.1 v (mem_union_right _ hv)
  · rintro ⟨k₁, k₂⟩ hp
    simp only [mem_product, mem_box] at hp
    rw [mem_box]
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rcases mem_union.1 hv with h | h
      · have : v ∉ B := disjoint_left.1 hAB h
        simpa [hp.2.2 v this] using hp.1.1 v h
      · have : v ∉ A := disjoint_right.1 hAB h
        simpa [hp.1.2 v this] using hp.2.1 v h
    · rw [mem_union, not_or] at hv
      simp [hp.1.2 v hv.1, hp.2.2 v hv.2]
  · intro k hk
    rw [mem_box] at hk
    funext v
    simp only [Pi.add_apply, restrict]
    by_cases hA : v ∈ A
    · simp [hA, disjoint_left.1 hAB hA]
    · by_cases hB : v ∈ B
      · simp [hA, hB]
      · simp [hA, hB, hk.2 v (by simp [hA, hB])]
  · rintro ⟨k₁, k₂⟩ hp
    simp only [mem_product, mem_box] at hp
    ext v
    · simp only [restrict, Pi.add_apply]
      by_cases hA : v ∈ A
      · simp [hA, hp.2.2 v (disjoint_left.1 hAB hA)]
      · simp [hA, hp.1.2 v hA]
    · simp only [restrict, Pi.add_apply]
      by_cases hB : v ∈ B
      · simp [hB, hp.1.2 v (disjoint_right.1 hAB hB)]
      · simp [hB, hp.2.2 v hB]
  · intro _ _; rfl

omit [Fintype ι] in
private theorem restrict_restrict {C U : Finset ι} (h : C ⊆ U) (k : ι → ℕ) : restrict C (restrict U k) = restrict C k := by
  funext v
  by_cases hv : v ∈ C
  · simp [restrict, hv, h hv]
  · simp [restrict, hv]

/-- A product over disjoint groups of sums over exponents is a sum over exponents of products. -/
private theorem prod_sum_box (K : ι → Finset ℕ) (F : Finset ι → (ι → ℕ) → ℝ) (σ : Finset (Finset ι))
    (hσ : ∀ B ∈ σ, ∀ C ∈ σ, B ≠ C → Disjoint B C) :
    ∏ C ∈ σ, ∑ k ∈ box K C, F C k = ∑ k ∈ box K (σ.biUnion id), ∏ C ∈ σ, F C (restrict C k) := by
  induction σ using Finset.induction_on with
  | empty =>
    have : box K ((∅ : Finset (Finset ι)).biUnion id) = {fun _ => 0} := by
      ext k
      simp only [biUnion_empty, mem_box, notMem_empty, false_imp_iff, implies_true, not_false_eq_true, forall_const,
        true_and, mem_singleton]
      exact ⟨fun h => funext h, fun h v => by rw [h]⟩
    rw [this, prod_empty, sum_singleton, prod_empty]
  | insert C σ hC ih =>
    have hσ' : ∀ B ∈ σ, ∀ D ∈ σ, B ≠ D → Disjoint B D := fun B hB D hD => hσ B (mem_insert_of_mem hB) D (mem_insert_of_mem hD)
    have hdis : Disjoint C (σ.biUnion id) := by
      rw [disjoint_biUnion_right]
      exact fun D hD => hσ C (mem_insert_self C σ) D (mem_insert_of_mem hD) fun h => hC (h ▸ hD)
    rw [prod_insert hC, ih hσ', sum_mul_sum, biUnion_insert, id_eq,
      ← sum_box_union hdis fun k₁ k₂ => F C k₁ * ∏ D ∈ σ, F D (restrict D k₂)]
    refine sum_congr rfl fun k _ => ?_
    rw [prod_insert hC]
    congr 1
    refine prod_congr rfl fun D hD => ?_
    rw [restrict_restrict (show D ⊆ σ.biUnion id from subset_biUnion_of_mem id hD)]

/-- **Cumulants are multilinear.** Let `M` be a moment function on finite sets of positions which, for each `U`, is the sum over the
exponents `k ∈ box K U` of `Π_{v ∈ U} c v (k v)` times the moment `n k U`, where `n k` has `n k ∅ = 1` and `n k U` depends only on `k`
on `U`. Then each cumulant of `M` is the same sum of the cumulants of the `n k`. This is the expansion of the cumulant of variables
`X_v = Σ_k c v k A_{v,k}`. -/
public theorem cumulant_multilinear (M : Finset ι → ℝ) (n : (ι → ℕ) → Finset ι → ℝ) (hn0 : ∀ k, n k ∅ = 1)
    (hloc : ∀ k k' U, (∀ v ∈ U, k v = k' v) → n k U = n k' U) (K : ι → Finset ℕ) (c : ι → ℕ → ℝ)
    (hM : ∀ U, M U = ∑ k ∈ box K U, (∏ v ∈ U, c v (k v)) * n k U) {S : Finset ι} (hS : S.Nonempty) :
    cumulant M S = ∑ k ∈ box K S, (∏ v ∈ S, c v (k v)) * cumulant (n k) S := by
  set g : Finset ι → ℝ := fun U => ∑ k ∈ box K U, (∏ v ∈ U, c v (k v)) * cumulant (n k) U
  have hg : ∀ U, M U = partitionSum g U := by
    intro U
    rw [hM, partitionSum]
    have step (σ : Finset (Finset ι)) (hσ : σ ∈ partitionsOf U) :
        ∏ C ∈ σ, g C = ∑ k ∈ box K U, (∏ v ∈ U, c v (k v)) * ∏ C ∈ σ, cumulant (n k) C := by
      obtain ⟨-, hd, hu⟩ := mem_partitionsOf.1 hσ
      simp only [g]
      rw [prod_sum_box K (fun C k => (∏ v ∈ C, c v (k v)) * cumulant (n k) C) σ hd, hu]
      refine sum_congr rfl fun k _ => ?_
      rw [prod_mul_distrib]
      congr 1
      · have hp := prod_biUnion (s := σ) (t := id) (f := fun v => c v (k v)) fun B hB C hC hBC => hd B hB C hC hBC
        rw [← hu, hp]
        exact prod_congr rfl fun C _ => prod_congr rfl fun v hv => by simp [restrict, show v ∈ C from hv]
      · refine prod_congr rfl fun C _ => cumulant_congr fun W hW => hloc _ _ _ fun v hv => by simp [restrict, hW hv]
    rw [sum_congr rfl step, sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, moment_eq_sum_partitions (n k) (hn0 k) U, partitionSum]
  exact (cumulant_unique M hg hS).symm

/-- A product of sums is a sum over exponents of products. -/
private theorem prod_sum_eq_sum_box (K : ι → Finset ℕ) (U : Finset ι) (f : ι → ℕ → ℝ) :
    ∏ v ∈ U, ∑ i ∈ K v, f v i = ∑ k ∈ box K U, ∏ v ∈ U, f v (k v) := by
  have h1 : ∀ g : ι → ℝ, ∏ v ∈ U, g v = ∏ v, if v ∈ U then g v else 1 := fun g => by
    rw [prod_ite_mem, univ_inter]
  rw [h1, box]
  rw [show (∏ v, if v ∈ U then ∑ i ∈ K v, f v i else 1) =
      ∏ v, ∑ i ∈ (if v ∈ U then K v else {0}), (if v ∈ U then f v i else 1) from
    prod_congr rfl fun v _ => by by_cases hv : v ∈ U <;> simp [hv]]
  rw [prod_univ_sum]
  exact sum_congr rfl fun k _ => (h1 _).symm

end Multilinear

/-! ## Theorem S.2.1 -/

section Polynomial

open MeasureTheory Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The blocks of the diagrams of Definition A.1: the elements `(v, w)` with `1 ≤ w ≤ k v`. -/
@[expose] public def diagramBlock (k : ι → ℕ) (v : ι) : Finset (ι × ℕ) := {v} ×ˢ Icc 1 (k v)

omit [Fintype ι] [DecidableEq ι] in
/-- The blocks of a diagram are disjoint. -/
public theorem diagramBlock_disjoint (k : ι → ℕ) :
    Pairwise fun i j => Disjoint (diagramBlock k i) (diagramBlock k j) :=
  fun _ _ hij => disjoint_product.2 (Or.inl (disjoint_singleton.2 hij))

omit [Fintype ι] [DecidableEq ι] in
private theorem prod_diagramBlock (k : ι → ℕ) (z : ι → ℝ) (v : ι) : ∏ a ∈ diagramBlock k v, z a.1 = z v ^ k v := by
  rw [diagramBlock, prod_product, prod_singleton]
  change ∏ _y ∈ Icc 1 (k v), z v = _
  rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel]

open Classical in
/-- **Theorem S.2.1, with coefficients.** For real random variables `Z_i`, positions `j_v` (which may repeat) over a nonempty finite
type, and a polynomial `φ_v` for each position, the joint cumulant of the `φ_v(Z_{j_v})` is the sum over the exponents `k` of
`Π_v coeff(φ_v, k_v)` times the sum, over the connected diagrams on `k`, of the products of the joint cumulants of the `Z_{j_v}` over
the parts. The only moments asked for are those of `Π_v Z_{j_v}^{k_v}` with `k_v` at most the degree of `φ_v`. -/
public theorem jointCumulant_eval [IsProbabilityMeasure μ] [Nonempty ι] (Z : I → Ω → ℝ) (j : ι → I) (φ : ι → ℝ[X])
    (hint : ∀ k : ι → ℕ, (∀ v, k v ≤ (φ v).natDegree) → Integrable (fun ω => ∏ v, Z (j v) ω ^ k v) μ) :
    jointCumulant μ (fun v ω => (φ v).eval (Z (j v) ω)) univ =
      ∑ k ∈ Fintype.piFinset fun v => range ((φ v).natDegree + 1), (∏ v, (φ v).coeff (k v)) *
        ∑ Q ∈ (partitionsOf (univ.biUnion (diagramBlock k))).filter (IsConnected (diagramBlock k) univ),
          ∏ B ∈ Q, jointCumulant μ (fun a ω => Z (j a.1) ω) B := by
  set K : ι → Finset ℕ := fun v => range ((φ v).natDegree + 1) with hK
  set n : (ι → ℕ) → Finset ι → ℝ := fun k => moment μ (fun v ω => Z (j v) ω ^ k v) with hn
  have hbox : box K univ = Fintype.piFinset K := by simp [box]
  have hloc : ∀ k k' U, (∀ v ∈ U, k v = k' v) → n k U = n k' U := fun k k' U h => by
    simp only [hn, moment]
    congr 1
    funext ω
    exact prod_congr rfl fun v hv => by rw [h v hv]
  have hM : ∀ U, moment μ (fun v ω => (φ v).eval (Z (j v) ω)) U =
      ∑ k ∈ box K U, (∏ v ∈ U, (φ v).coeff (k v)) * n k U := by
    intro U
    have hexp : ∀ ω, ∏ v ∈ U, (φ v).eval (Z (j v) ω) =
        ∑ k ∈ box K U, (∏ v ∈ U, (φ v).coeff (k v)) * ∏ v ∈ U, Z (j v) ω ^ k v := by
      intro ω
      simp only [eval_eq_sum_range]
      rw [prod_sum_eq_sum_box K U fun v i => (φ v).coeff i * Z (j v) ω ^ i]
      exact sum_congr rfl fun k _ => prod_mul_distrib
    simp only [moment, hexp]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun k _ => integral_const_mul _ _
    · intro k hk
      refine Integrable.const_mul ?_ _
      have hk' := (mem_box.1 hk)
      have := hint (restrict U k) fun v => by
        by_cases hv : v ∈ U
        · simpa [restrict, hv, hK, Nat.lt_succ_iff] using hk'.1 v hv
        · simp [restrict, hv]
      refine this.congr (ae_of_all _ fun ω => ?_)
      simp only
      rw [← univ_inter U, ← prod_ite_mem]
      exact prod_congr rfl fun v _ => by by_cases hv : v ∈ U <;> simp [restrict, hv]
  rw [jointCumulant, cumulant_multilinear _ n (fun k => moment_empty _) hloc K (fun v i => (φ v).coeff i) hM univ_nonempty,
    hbox]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [← jointCumulant_prod (fun a ω => Z (j a.1) ω) (diagramBlock_disjoint k) univ_nonempty, jointCumulant]
  congr 1
  funext U
  simp only [hn, moment]
  congr 1
  funext ω
  exact prod_congr rfl fun v _ => (prod_diagramBlock k (fun v => Z (j v) ω) v).symm

open Classical in
/-- **Theorem S.2.1 as printed**: the same with `φ_v^{(k_v)}(0) / k_v!` and a sum over all `k ∈ ℕ^r`. -/
public theorem jointCumulant_eval_deriv [IsProbabilityMeasure μ] [Nonempty ι] (Z : I → Ω → ℝ) (j : ι → I) (φ : ι → ℝ[X])
    (hint : ∀ k : ι → ℕ, (∀ v, k v ≤ (φ v).natDegree) → Integrable (fun ω => ∏ v, Z (j v) ω ^ k v) μ) :
    jointCumulant μ (fun v ω => (φ v).eval (Z (j v) ω)) univ =
      ∑' k : ι → ℕ, (∏ v, 1 / ((k v).factorial : ℝ) * (derivative^[k v] (φ v)).eval 0) *
        ∑ Q ∈ (partitionsOf (univ.biUnion (diagramBlock k))).filter (IsConnected (diagramBlock k) univ),
          ∏ B ∈ Q, jointCumulant μ (fun a ω => Z (j a.1) ω) B := by
  have hc : ∀ (p : ℝ[X]) (m : ℕ), 1 / (m.factorial : ℝ) * (derivative^[m] p).eval 0 = p.coeff m := fun p m => by
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]
    field_simp
  simp only [hc]
  rw [jointCumulant_eval Z j φ hint, tsum_eq_sum fun k hk => ?_]
  obtain ⟨v, hv⟩ : ∃ v, k v ∉ range ((φ v).natDegree + 1) := by
    by_contra h
    push Not at h
    exact hk (Fintype.mem_piFinset.2 h)
  rw [prod_eq_zero (mem_univ v) (coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hv)), zero_mul]

end Polynomial

end AISafetyAtlas.Learning.DiagramSummation
