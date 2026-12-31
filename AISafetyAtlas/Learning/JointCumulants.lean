module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Basic

import AISafetyAtlas.Learning.Isserlis
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic

/-!
# Joint cumulants, from moments over set partitions

The joint cumulants `κ(X₁, …, X_n)` of random variables are defined by equation (4) of Christiano, Neyman and Xu (2022), Appendix D.5:
the moment `E[X₁ ⋯ X_n]` is the sum, over the partitions of `{1, …, n}`, of the products of the cumulants of the parts. This file works
with any moment function `m` on the finite sets of positions, with `m ∅ = 1`, and its cumulants.

* `cumulant` -- the cumulants of `m`, by solving equation (4) one part at a time.
* `partitionsOf`, `moment_eq_sum_partitions`, `moment_eq_sum_finpartition` -- **equation (4)**: `m S` is the sum over the partitions of
  `S` of the products of the cumulants of the parts.
* `cumulant_unique` -- equation (4) determines the cumulants.
* `moment_eq_sum_powerset` -- the recursion at any chosen position.
* `cumulant_union_eq_zero`, `cumulant_insert_const` -- a cumulant across two groups whose moments factor is `0`, and so is one with a
  constant.
* `moment_union_eq_mul` -- the converse: if no cumulant crosses two groups, their moments factor.
* `cumulant_add`, `cumulant_mul` -- the cumulants of a sum and of a product of two variables, the update rules of cumulant propagation.
* `jointCumulant` -- the joint cumulant of random variables at positions, so one variable may appear more than once.
* `jointCumulant_singleton`, `jointCumulant_pair`, `jointCumulant_triple` -- `κ(X) = E[X]`, `κ(X, Y) = Cov(X, Y)` and **equation (5)**.
* `jointCumulant_union_eq_zero` -- **a cumulant mixing independent groups is `0`**, with no moment assumption.
* `jointCumulant_gaussian_eq_zero` -- **a Gaussian vector has no cumulant past the second**, with any means and covariances.

## Scope

Print's converse, that for bounded variables vanishing mixed cumulants give independence, is in
`AISafetyAtlas.Learning.CumulantIndependence`. Its description of cumulants as the coefficients of the logarithm of the moment generating
function is not formalized. `Causalean.Stat.MomentProblems.jointCumulant` is a
cumulant of two variables at a bidegree; this file has the cumulant of any finite family.
-/

namespace AISafetyAtlas.Learning.JointCumulants

open Finset

variable {P : Type*} [DecidableEq P]

/-! ## Cumulants of a moment function -/

/-- The cumulants of a moment function `m` on finite sets of positions: for a nonempty `S` and a chosen `a ∈ S`, `m S` minus the terms of
equation (4) whose part containing `a` is not all of `S`. That the choice does not matter is `moment_eq_sum_powerset`. -/
@[expose] public noncomputable def cumulant (m : Finset P → ℝ) (S : Finset P) : ℝ :=
  if h : S.Nonempty then
    m S - ∑ T ∈ ((S.erase h.choose).powerset.erase (S.erase h.choose)).attach,
      cumulant m (insert h.choose T.1) * m ((S.erase h.choose) \ T.1)
  else 0
termination_by S.card
decreasing_by
  have hT := T.2
  rw [mem_erase, mem_powerset] at hT
  have h1 := card_lt_card (ssubset_of_subset_of_ne hT.2 hT.1)
  have h2 := card_erase_add_one h.choose_spec
  have h3 := card_insert_le h.choose T.1
  omega

/-- The defining recursion, with the chosen position. -/
private theorem cumulant_choose (m : Finset P → ℝ) (h0 : m ∅ = 1) {S : Finset P} (h : S.Nonempty) :
    m S = ∑ T ∈ (S.erase h.choose).powerset, cumulant m (insert h.choose T) * m ((S.erase h.choose) \ T) := by
  rw [← add_sum_erase _ _ (mem_powerset_self _), sdiff_self, bot_eq_empty, h0, mul_one, insert_erase h.choose_spec]
  conv_rhs => rw [cumulant, dif_pos h]
  rw [sum_attach ((S.erase h.choose).powerset.erase (S.erase h.choose)) (fun T => cumulant m (insert h.choose T) * m ((S.erase h.choose) \ T))]
  ring

/-- The cumulant of `S` depends only on the moments of the subsets of `S`. -/
public theorem cumulant_congr {m m' : Finset P → ℝ} {S : Finset P} (h : ∀ U ⊆ S, m U = m' U) : cumulant m S = cumulant m' S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rw [cumulant, cumulant]
    split_ifs with hS
    · rw [h S subset_rfl]
      congr 1
      refine sum_congr rfl fun T _ => ?_
      have hT := T.2
      rw [mem_erase, mem_powerset] at hT
      have hTS : T.1 ⊆ S := hT.2.trans (erase_subset _ S)
      have haT : hS.choose ∉ T.1 := fun h => notMem_erase _ S (hT.2 h)
      have hlt : insert hS.choose T.1 ⊂ S := ssubset_of_subset_of_ne (insert_subset hS.choose_spec hTS) fun e => by
        have := congrArg (fun U => U.erase hS.choose) e
        simp only [erase_insert haT] at this
        exact hT.1 this
      rw [ih _ hlt fun U hU => h U (hU.trans hlt.subset), h _ (sdiff_subset.trans (erase_subset _ S))]
    · rfl

/-! ## Partitions -/

/-- Partitions of `S`: sets of nonempty, pairwise disjoint parts whose union is `S`. -/
@[expose] public def partitionsOf (S : Finset P) : Finset (Finset (Finset P)) :=
  S.powerset.powerset.filter fun Q => ∅ ∉ Q ∧ (∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C) ∧ Q.biUnion id = S

public theorem mem_partitionsOf {S : Finset P} {Q : Finset (Finset P)} :
    Q ∈ partitionsOf S ↔ ∅ ∉ Q ∧ (∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C) ∧ Q.biUnion id = S := by
  simp only [partitionsOf, mem_filter, mem_powerset, and_iff_right_iff_imp]
  rintro ⟨-, -, rfl⟩ B hB
  exact mem_powerset.2 (subset_biUnion_of_mem id hB)

private theorem partitionsOf_empty : partitionsOf (∅ : Finset P) = {∅} := by
  ext Q
  simp only [mem_partitionsOf, mem_singleton]
  constructor
  · rintro ⟨h0, -, hU⟩
    refine eq_empty_of_forall_notMem fun B hB => h0 ?_
    have := subset_biUnion_of_mem id hB
    rw [hU] at this
    rwa [show B = ∅ from subset_empty.1 this] at hB
  · rintro rfl; simp

/-- The part of `Q` that contains `a`. -/
private def block (a : P) (Q : Finset (Finset P)) : Finset P := (Q.filter (a ∈ ·)).biUnion id

private theorem block_eq {a : P} {Q : Finset (Finset P)} (hQ : ∀ B ∈ Q, ∀ C ∈ Q, B ≠ C → Disjoint B C) {B : Finset P} (hB : B ∈ Q)
    (ha : a ∈ B) : block a Q = B := by
  have : Q.filter (a ∈ ·) = {B} := by
    ext C
    simp only [mem_filter, mem_singleton]
    refine ⟨fun ⟨hC, haC⟩ => ?_, fun h => h ▸ ⟨hB, ha⟩⟩
    by_contra hne
    exact disjoint_left.1 (hQ C hC B hB hne) haC ha
  simp [block, this]

private theorem block_mem {S : Finset P} {a : P} (ha : a ∈ S) {Q : Finset (Finset P)} (hQ : Q ∈ partitionsOf S) :
    block a Q ∈ Q ∧ a ∈ block a Q := by
  rw [mem_partitionsOf] at hQ
  obtain ⟨-, hd, hU⟩ := hQ
  rw [← hU, mem_biUnion] at ha
  obtain ⟨B, hB, haB⟩ := ha
  rw [block_eq hd hB haB]
  exact ⟨hB, haB⟩

/-- **Splitting off the part of a chosen position.** A sum over the partitions of `S` is a sum over the sets `T` that join `a` in its part,
and over the partitions of the rest. -/
public theorem sum_partitionsOf {S : Finset P} {a : P} (ha : a ∈ S) (F : Finset (Finset P) → ℝ) :
    ∑ Q ∈ partitionsOf S, F Q =
      ∑ T ∈ (S.erase a).powerset, ∑ Q ∈ partitionsOf ((S.erase a) \ T), F (insert (insert a T) Q) := by
  rw [sum_sigma']
  symm
  refine sum_bij' (fun x _ => insert (insert a x.1) x.2) (fun Q _ => ⟨(block a Q).erase a, Q.erase (block a Q)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, Q⟩ hx
    simp only [mem_sigma, mem_powerset, mem_partitionsOf] at hx ⊢
    obtain ⟨hT, h0, hd, hU⟩ := hx
    have hQ : ∀ B ∈ Q, B ⊆ (S.erase a) \ T := fun B hB => hU ▸ subset_biUnion_of_mem id hB
    have haQ : ∀ B ∈ Q, a ∉ B := fun B hB haB => by simpa using (hQ B hB haB)
    refine ⟨?_, ?_, ?_⟩
    · simp only [mem_insert, not_or]
      exact ⟨(insert_nonempty a T).ne_empty.symm, h0⟩
    · intro B hB C hC hBC
      simp only [mem_insert] at hB hC
      have key : ∀ D ∈ Q, Disjoint (insert a T) D := fun D hD => by
        rw [disjoint_insert_left]
        refine ⟨haQ D hD, disjoint_of_subset_right (hQ D hD) disjoint_sdiff⟩
      rcases hB with rfl | hB <;> rcases hC with rfl | hC
      · exact absurd rfl hBC
      · exact key C hC
      · exact (key B hB).symm
      · exact hd B hB C hC hBC
    · rw [biUnion_insert, id, hU, insert_union, union_sdiff_of_subset hT, insert_erase ha]
  · intro Q hQ
    obtain ⟨hB, haB⟩ := block_mem ha hQ
    have hQ' := (mem_partitionsOf.1 hQ)
    obtain ⟨h0, hd, hU⟩ := hQ'
    have hBS : block a Q ⊆ S := hU ▸ subset_biUnion_of_mem id hB
    simp only [mem_sigma, mem_powerset, mem_partitionsOf]
    refine ⟨erase_subset_erase a hBS, fun h => h0 (mem_of_mem_erase h), fun B hB' C hC' => hd B (mem_of_mem_erase hB') C (mem_of_mem_erase hC'), ?_⟩
    ext x
    simp only [mem_biUnion, mem_erase, id, mem_sdiff, not_and]
    constructor
    · rintro ⟨C, ⟨hCB, hC⟩, hx⟩
      have hxB : x ∉ block a Q := disjoint_left.1 (hd C hC _ hB hCB) hx
      exact ⟨⟨fun h => hxB (h ▸ haB), hU ▸ mem_biUnion.2 ⟨C, hC, hx⟩⟩, fun _ h => hxB h⟩
    · rintro ⟨⟨hxa, hxS⟩, hxB⟩
      rw [← hU, mem_biUnion] at hxS
      obtain ⟨C, hC, hx⟩ := hxS
      exact ⟨C, ⟨fun h => hxB hxa (h ▸ hx), hC⟩, hx⟩
  · rintro ⟨T, Q⟩ hx
    simp only [mem_sigma, mem_powerset, mem_partitionsOf] at hx
    obtain ⟨hT, -, -, hU⟩ := hx
    have haQ : ∀ B ∈ Q, a ∉ B := fun B hB haB => by
      have := (hU ▸ subset_biUnion_of_mem id hB : B ⊆ _) haB
      simp at this
    have haT : a ∉ T := fun h => by simpa using hT h
    have hnot : insert a T ∉ Q := fun h => haQ _ h (mem_insert_self a T)
    have hblock : block a (insert (insert a T) Q) = insert a T := by
      have : (insert (insert a T) Q).filter (a ∈ ·) = {insert a T} := by
        rw [filter_insert, if_pos (mem_insert_self a T), filter_false_of_mem fun B hB => haQ B hB]
        rfl
      simp [block, this]
    simp only [hblock, erase_insert haT, erase_insert hnot]
  · intro Q hQ
    obtain ⟨hB, haB⟩ := block_mem ha hQ
    simp only [insert_erase haB, insert_erase hB]
  · intro _ _; rfl

/-- The sum, over the partitions of `S`, of the products of `g` over the parts. -/
@[expose] public noncomputable def partitionSum (g : Finset P → ℝ) (S : Finset P) : ℝ := ∑ Q ∈ partitionsOf S, ∏ B ∈ Q, g B

public theorem partitionSum_empty (g : Finset P → ℝ) : partitionSum g ∅ = 1 := by
  simp [partitionSum, partitionsOf_empty]

/-- The sum over partitions, by the part that contains `a`. -/
public theorem partitionSum_eq (g : Finset P → ℝ) {S : Finset P} {a : P} (ha : a ∈ S) :
    partitionSum g S = ∑ T ∈ (S.erase a).powerset, g (insert a T) * partitionSum g ((S.erase a) \ T) := by
  rw [partitionSum, sum_partitionsOf ha]
  refine sum_congr rfl fun T _ => ?_
  rw [partitionSum, mul_sum]
  refine sum_congr rfl fun Q hQ => prod_insert fun h => ?_
  have := ((mem_partitionsOf.1 hQ).2.2 ▸ subset_biUnion_of_mem id h : insert a T ⊆ _) (mem_insert_self a T)
  simp at this

/-! ## Equation (4) -/

/-- **Equation (4).** For a moment function with `m ∅ = 1`, the moment of `S` is the sum over the partitions of `S` of the products of the
cumulants of the parts. -/
public theorem moment_eq_sum_partitions (m : Finset P → ℝ) (h0 : m ∅ = 1) (S : Finset P) : m S = partitionSum (cumulant m) S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · rw [h0, partitionSum_empty]
    · rw [partitionSum_eq _ h.choose_spec, cumulant_choose m h0 h]
      refine sum_congr rfl fun T _ => ?_
      rw [ih _ (sdiff_subset.trans_ssubset (erase_ssubset h.choose_spec))]

/-- **The recursion at any position**: `m S` is the sum, over the sets `T` that join `a`, of the cumulant of `T ∪ {a}` times the moment
of the rest. -/
public theorem moment_eq_sum_powerset (m : Finset P → ℝ) (h0 : m ∅ = 1) {S : Finset P} {a : P} (ha : a ∈ S) :
    m S = ∑ T ∈ (S.erase a).powerset, cumulant m (insert a T) * m ((S.erase a) \ T) := by
  rw [moment_eq_sum_partitions m h0 S, partitionSum_eq _ ha]
  simp_rw [← moment_eq_sum_partitions m h0]

/-- A function `D` with `∑_{T ⊆ S} D T m(S \ T) = 0` for every `S ⊆ R` is `0` on the subsets of `R`. -/
private theorem eq_zero_of_sum_powerset (m : Finset P → ℝ) (h0 : m ∅ = 1) {R : Finset P} {D : Finset P → ℝ}
    (h : ∀ S ⊆ R, ∑ T ∈ S.powerset, D T * m (S \ T) = 0) : ∀ S ⊆ R, D S = 0 := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    have hs := h S hS
    have hz : ∑ T ∈ S.powerset.erase S, D T * m (S \ T) = 0 := sum_eq_zero fun T hT => by
      rw [mem_erase, mem_powerset] at hT
      rw [ih T (ssubset_of_subset_of_ne hT.2 hT.1) (hT.2.trans hS), zero_mul]
    rwa [← add_sum_erase _ _ (mem_powerset_self S), hz, sdiff_self, bot_eq_empty, h0, mul_one, add_zero] at hs

/-- **Equation (4) determines the cumulants**: a function `g` whose partition sums are the moments is the cumulant function on nonempty
sets. -/
public theorem cumulant_unique (m : Finset P → ℝ) {g : Finset P → ℝ} (hg : ∀ S, m S = partitionSum g S) {S : Finset P}
    (hS : S.Nonempty) : g S = cumulant m S := by
  have h0 : m ∅ = 1 := (hg ∅).trans (partitionSum_empty g)
  induction S using Finset.strongInduction with
  | H S ih =>
    obtain ⟨a, ha⟩ := hS
    have e : ∑ T ∈ (S.erase a).powerset, g (insert a T) * m ((S.erase a) \ T) =
        ∑ T ∈ (S.erase a).powerset, cumulant m (insert a T) * m ((S.erase a) \ T) := by
      rw [← moment_eq_sum_powerset m h0 ha, hg S, partitionSum_eq g ha]
      simp_rw [← hg]
    have hrest : ∑ T ∈ (S.erase a).powerset.erase (S.erase a), g (insert a T) * m ((S.erase a) \ T) =
        ∑ T ∈ (S.erase a).powerset.erase (S.erase a), cumulant m (insert a T) * m ((S.erase a) \ T) := by
      refine sum_congr rfl fun T hT => ?_
      rw [mem_erase, mem_powerset] at hT
      have haT : a ∉ T := fun h => by simpa using hT.2 h
      have hlt : insert a T ⊂ S := ssubset_of_subset_of_ne (insert_subset ha (hT.2.trans (erase_subset a S))) fun h =>
        hT.1 (by rw [← h, erase_insert haT])
      rw [ih _ hlt (insert_nonempty a T)]
    rw [← add_sum_erase _ _ (mem_powerset_self _), ← add_sum_erase _ _ (mem_powerset_self _), hrest, sdiff_self, bot_eq_empty, h0,
      insert_erase ha] at e
    linarith

/-- Mathlib's partitions of `S` are those of `partitionsOf`. -/
public theorem sum_finpartition (S : Finset P) (F : Finset (Finset P) → ℝ) :
    ∑ Q : Finpartition S, F Q.parts = ∑ Q ∈ partitionsOf S, F Q := by
  refine sum_bij (fun Q _ => Q.parts) (fun Q _ => ?_) (fun Q _ Q' _ h => Finpartition.ext h) (fun Q hQ => ?_) fun _ _ => rfl
  · rw [mem_partitionsOf]
    refine ⟨by simp, fun B hB C hC hBC => Q.disjoint hB hC hBC, ?_⟩
    rw [← sup_eq_biUnion, Q.sup_parts]
  · obtain ⟨h0, hd, hU⟩ := mem_partitionsOf.1 hQ
    exact ⟨⟨Q, supIndep_iff_pairwiseDisjoint.2 fun B hB C hC hBC => hd B hB C hC hBC, by rw [sup_eq_biUnion, hU],
      by simpa using h0⟩, mem_univ _, rfl⟩

/-- **Equation (4) with Mathlib's partitions.** -/
public theorem moment_eq_sum_finpartition (m : Finset P → ℝ) (h0 : m ∅ = 1) (S : Finset P) :
    m S = ∑ Q : Finpartition S, ∏ B ∈ Q.parts, cumulant m B := by
  rw [sum_finpartition S fun Q => ∏ B ∈ Q, cumulant m B, moment_eq_sum_partitions m h0 S, partitionSum]

/-! ## Independent groups -/

/-- **A cumulant across two groups whose moments factor is zero**: if `m (U ∪ V) = m U * m V` for `U ⊆ A` and `V ⊆ B`, every cumulant of a
set that meets both `A` and `B` and lies in `A ∪ B` is `0`. -/
public theorem cumulant_union_eq_zero (m : Finset P → ℝ) (h0 : m ∅ = 1) {A B : Finset P} (hAB : Disjoint A B)
    (hfac : ∀ U ⊆ A, ∀ V ⊆ B, m (U ∪ V) = m U * m V) {A' B' : Finset P} (hA' : A' ⊆ A) (hB' : B' ⊆ B) (hA : A'.Nonempty)
    (hB : B'.Nonempty) : cumulant m (A' ∪ B') = 0 := by
  suffices H : ∀ n, ∀ A' B', A' ⊆ A → B' ⊆ B → A'.Nonempty → B'.Nonempty → #(A' ∪ B') = n → cumulant m (A' ∪ B') = 0 from
    H _ A' B' hA' hB' hA hB rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A' B' hA' hB' hA hB hn
  obtain ⟨a, ha⟩ := hA
  have haB : a ∉ B' := fun h => disjoint_left.1 hAB (hA' ha) (hB' h)
  have hdis : Disjoint A' B' := disjoint_of_subset_left hA' (disjoint_of_subset_right hB' hAB)
  have haS : a ∈ A' ∪ B' := mem_union_left _ ha
  have hX : (A' ∪ B').erase a = A'.erase a ∪ B' := by rw [erase_union_distrib, erase_eq_of_notMem haB]
  have hrec := moment_eq_sum_powerset m h0 haS
  rw [← sum_filter_add_sum_filter_not _ (· ⊆ A'.erase a)] at hrec
  have hf : ((A' ∪ B').erase a).powerset.filter (· ⊆ A'.erase a) = (A'.erase a).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (hX ▸ subset_union_left), h⟩⟩
  have p1 : ∑ T ∈ (A'.erase a).powerset, cumulant m (insert a T) * m (((A' ∪ B').erase a) \ T) = m A' * m B' := by
    rw [moment_eq_sum_powerset m h0 ha, sum_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    have hTB : Disjoint T B' := disjoint_of_subset_left (hT.trans (erase_subset a A')) hdis
    have : ((A' ∪ B').erase a) \ T = ((A'.erase a) \ T) ∪ B' := by
      rw [hX, union_sdiff_distrib, sdiff_eq_self_of_disjoint hTB.symm]
    rw [this, hfac _ (sdiff_subset.trans ((erase_subset a A').trans hA')) _ hB', mul_assoc]
  have p2 : ∑ T ∈ ((A' ∪ B').erase a).powerset.filter (fun T => ¬ T ⊆ A'.erase a), cumulant m (insert a T) * m (((A' ∪ B').erase a) \ T) =
      cumulant m (A' ∪ B') := by
    obtain ⟨b₀, hb₀⟩ := hB
    rw [sum_eq_single_of_mem ((A' ∪ B').erase a) ?_ ?_]
    · rw [insert_erase haS, sdiff_self, bot_eq_empty, h0, mul_one]
    · rw [mem_filter]
      refine ⟨mem_powerset_self _, fun h => ?_⟩
      have := h (mem_erase.2 ⟨fun e => haB (e ▸ hb₀), mem_union_right _ hb₀⟩)
      exact disjoint_left.1 hdis (mem_of_mem_erase this) hb₀
    · intro T hT hne
      rw [mem_filter, mem_powerset] at hT
      obtain ⟨b, hbT, hbA⟩ := not_subset.1 hT.2
      have hbX := hT.1 hbT
      rw [mem_erase] at hbX
      have hbB : b ∈ B' := by
        rcases mem_union.1 hbX.2 with h | h
        · exact absurd (mem_erase.2 ⟨hbX.1, h⟩) hbA
        · exact h
      have hsub : insert a T ⊆ A ∪ B := insert_subset (mem_union_left _ (hA' ha)) fun z hz => by
        rcases mem_union.1 (mem_of_mem_erase (hT.1 hz)) with h | h
        · exact mem_union_left _ (hA' h)
        · exact mem_union_right _ (hB' h)
      have huni : (insert a T ∩ A) ∪ (insert a T ∩ B) = insert a T := by rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
      have hlt : #(insert a T) < n := by
        have h1 := card_lt_card (ssubset_of_subset_of_ne hT.1 hne)
        have h2 := card_erase_add_one haS
        have h3 := card_insert_le a T
        omega
      have := ih _ hlt (insert a T ∩ A) (insert a T ∩ B) inter_subset_right inter_subset_right
        ⟨a, mem_inter.2 ⟨mem_insert_self a T, hA' ha⟩⟩ ⟨b, mem_inter.2 ⟨mem_insert_of_mem hbT, hB' hbB⟩⟩ (by rw [huni])
      rw [huni] at this
      rw [this, zero_mul]
  rw [hf, p1, p2, hfac A' hA' B' hB'] at hrec
  linarith

/-- **The converse: moments factor when no cumulant crosses**. If every cumulant of a set that meets both `A` and `B` and lies in `A ∪ B` is
`0`, then `m (U ∪ V) = m U * m V` for `U ⊆ A` and `V ⊆ B`. With `cumulant_union_eq_zero`, the two conditions are equivalent. -/
public theorem moment_union_eq_mul (m : Finset P → ℝ) (h0 : m ∅ = 1) {A B : Finset P} (hAB : Disjoint A B)
    (hκ : ∀ A' ⊆ A, ∀ B' ⊆ B, A'.Nonempty → B'.Nonempty → cumulant m (A' ∪ B') = 0) {U V : Finset P} (hU : U ⊆ A) (hV : V ⊆ B) :
    m (U ∪ V) = m U * m V := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · rw [empty_union, h0, one_mul]
  have haV : a ∉ V := fun h => disjoint_left.1 hAB (hU ha) (hV h)
  have hdis : Disjoint U V := disjoint_of_subset_left hU (disjoint_of_subset_right hV hAB)
  have haS : a ∈ U ∪ V := mem_union_left _ ha
  have hX : (U ∪ V).erase a = U.erase a ∪ V := by rw [erase_union_distrib, erase_eq_of_notMem haV]
  rw [moment_eq_sum_powerset m h0 haS, ← sum_filter_add_sum_filter_not _ (· ⊆ U.erase a)]
  have hf : ((U ∪ V).erase a).powerset.filter (· ⊆ U.erase a) = (U.erase a).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (hX ▸ subset_union_left), h⟩⟩
  have p2 : ∑ T ∈ ((U ∪ V).erase a).powerset.filter (fun T => ¬ T ⊆ U.erase a),
      cumulant m (insert a T) * m (((U ∪ V).erase a) \ T) = 0 := by
    refine sum_eq_zero fun T hT => ?_
    rw [mem_filter, mem_powerset] at hT
    obtain ⟨b, hbT, hbA⟩ := not_subset.1 hT.2
    have hbX := hT.1 hbT
    rw [mem_erase] at hbX
    have hbV : b ∈ V := by
      rcases mem_union.1 hbX.2 with h | h
      · exact absurd (mem_erase.2 ⟨hbX.1, h⟩) hbA
      · exact h
    have hsub : insert a T ⊆ A ∪ B := insert_subset (mem_union_left _ (hU ha)) fun z hz => by
      rcases mem_union.1 (mem_of_mem_erase (hT.1 hz)) with h | h
      · exact mem_union_left _ (hU h)
      · exact mem_union_right _ (hV h)
    have huni : (insert a T ∩ A) ∪ (insert a T ∩ B) = insert a T := by rw [← inter_union_distrib_left, inter_eq_left.2 hsub]
    have := hκ (insert a T ∩ A) inter_subset_right (insert a T ∩ B) inter_subset_right
      ⟨a, mem_inter.2 ⟨mem_insert_self a T, hU ha⟩⟩ ⟨b, mem_inter.2 ⟨mem_insert_of_mem hbT, hV hbV⟩⟩
    rw [huni] at this
    rw [this, zero_mul]
  rw [p2, add_zero, hf, moment_eq_sum_powerset m h0 ha, sum_mul]
  refine sum_congr rfl fun T hT => ?_
  rw [mem_powerset] at hT
  have hTV : Disjoint T V := disjoint_of_subset_left (hT.trans (erase_subset a U)) hdis
  have hsd : ((U ∪ V).erase a) \ T = ((U.erase a) \ T) ∪ V := by
    rw [hX, union_sdiff_distrib, sdiff_eq_self_of_disjoint hTV.symm]
  have hlt : (U.erase a) \ T ⊂ U := sdiff_subset.trans_ssubset (erase_ssubset ha)
  rw [hsd, ih _ hlt (hlt.subset.trans hU), mul_assoc]

/-- **A cumulant with a constant is zero**: if the moments of `w` are `c` times those without it, as when `X_w = c`, every cumulant of `w`
with a nonempty set of other positions is `0`. -/
public theorem cumulant_insert_const (m : Finset P → ℝ) (h0 : m ∅ = 1) {R : Finset P} {w : P} (hw : w ∉ R) {c : ℝ}
    (h : ∀ U ⊆ R, m (insert w U) = c * m U) (hR : R.Nonempty) : cumulant m (insert w R) = 0 := by
  have hdis : Disjoint {w} R := disjoint_singleton_left.2 hw
  have := cumulant_union_eq_zero m h0 hdis (fun U hU V hV => ?_) subset_rfl subset_rfl (singleton_nonempty w) hR
  · rwa [singleton_union] at this
  rcases subset_singleton_iff.1 hU with rfl | rfl
  · rw [empty_union, h0, one_mul]
  · rw [singleton_union, h V hV, ← insert_empty, h ∅ (empty_subset R), h0, mul_one]

/-! ## Sums and products of variables -/

/-- **Cumulants are additive in each variable**: if the moments of `w` are those of `x` plus those of `y`, as when `X_w = X_x + X_y`, the
same holds for the cumulants. -/
public theorem cumulant_add (m : Finset P → ℝ) (h0 : m ∅ = 1) {R : Finset P} {w x y : P} (hw : w ∉ R) (hx : x ∉ R) (hy : y ∉ R)
    (h : ∀ U ⊆ R, m (insert w U) = m (insert x U) + m (insert y U)) {S : Finset P} (hS : S ⊆ R) :
    cumulant m (insert w S) = cumulant m (insert x S) + cumulant m (insert y S) := by
  have key := eq_zero_of_sum_powerset m h0 (R := R)
    (D := fun T => cumulant m (insert w T) - cumulant m (insert x T) - cumulant m (insert y T)) (fun S hS => ?_) S hS
  · linarith
  have er : ∀ z ∉ R, m (insert z S) = ∑ T ∈ S.powerset, cumulant m (insert z T) * m (S \ T) := fun z hz => by
    rw [moment_eq_sum_powerset m h0 (mem_insert_self z S), erase_insert (fun h => hz (hS h))]
  simp only [sub_mul, sum_sub_distrib, ← er w hw, ← er x hx, ← er y hy, h S hS]
  ring

private theorem sum_powerset_regroup (S : Finset P) (G : Finset P → Finset P → ℝ) :
    ∑ T ∈ S.powerset, ∑ U ∈ (S \ T).powerset, G T U = ∑ V ∈ S.powerset, ∑ T ∈ V.powerset, G T (V \ T) := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.1 ∪ x.2, x.1⟩) (fun x _ => ⟨x.2, x.1 \ x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, U⟩ hx
    simp only [mem_sigma, mem_powerset, subset_sdiff] at hx ⊢
    exact ⟨union_subset hx.1 hx.2.1, subset_union_left⟩
  · rintro ⟨V, T⟩ hx
    simp only [mem_sigma, mem_powerset] at hx ⊢
    exact ⟨hx.2.trans hx.1, sdiff_subset_sdiff hx.1 le_rfl⟩
  · rintro ⟨T, U⟩ hx
    simp only [mem_sigma, mem_powerset, subset_sdiff] at hx
    simp only [union_sdiff_cancel_left hx.2.2.symm]
  · rintro ⟨V, T⟩ hx
    simp only [mem_sigma, mem_powerset] at hx
    simp only [union_sdiff_of_subset hx.2]
  · rintro ⟨T, U⟩ hx
    simp only [mem_sigma, mem_powerset, subset_sdiff] at hx
    simp only [union_sdiff_cancel_left hx.2.2.symm]

/-- **The cumulants of a product**: if the moments of `w` are those of `x` and `y` together, as when `X_w = X_x X_y`, then
`κ(w, S) = κ(x, y, S) + ∑_{T ⊆ S} κ(x, T) κ(y, S \ T)`. This is the update of cumulant propagation at a product gate. -/
public theorem cumulant_mul (m : Finset P → ℝ) (h0 : m ∅ = 1) {R : Finset P} {w x y : P} (hw : w ∉ R) (hx : x ∉ R) (hy : y ∉ R)
    (hxy : x ≠ y) (h : ∀ U ⊆ R, m (insert w U) = m (insert x (insert y U))) {S : Finset P} (hS : S ⊆ R) :
    cumulant m (insert w S) =
      cumulant m (insert x (insert y S)) + ∑ T ∈ S.powerset, cumulant m (insert x T) * cumulant m (insert y (S \ T)) := by
  have key := eq_zero_of_sum_powerset m h0 (R := R)
    (D := fun T => cumulant m (insert w T) - cumulant m (insert x (insert y T)) -
      ∑ T' ∈ T.powerset, cumulant m (insert x T') * cumulant m (insert y (T \ T'))) (fun S hS => ?_) S hS
  · linarith
  have hyS : y ∉ S := fun h => hy (hS h)
  have hxS : x ∉ insert y S := by
    have : x ∉ S := fun h => hx (hS h)
    simp [hxy, this]
  have ex : m (insert x (insert y S)) = ∑ T ∈ (insert y S).powerset, cumulant m (insert x T) * m ((insert y S) \ T) := by
    rw [moment_eq_sum_powerset m h0 (mem_insert_self x _), erase_insert hxS]
  have ew : m (insert w S) = ∑ T ∈ S.powerset, cumulant m (insert w T) * m (S \ T) := by
    rw [moment_eq_sum_powerset m h0 (mem_insert_self w S), erase_insert (fun h => hw (hS h))]
  rw [sum_powerset_insert hyS] at ex
  have e1 : ∑ T ∈ S.powerset, cumulant m (insert x T) * m ((insert y S) \ T) =
      ∑ V ∈ S.powerset, (∑ T ∈ V.powerset, cumulant m (insert x T) * cumulant m (insert y (V \ T))) * m (S \ V) := by
    have : ∀ T ∈ S.powerset, cumulant m (insert x T) * m ((insert y S) \ T) =
        ∑ U ∈ (S \ T).powerset, cumulant m (insert x T) * cumulant m (insert y U) * m ((S \ T) \ U) := fun T hT => by
      rw [mem_powerset] at hT
      rw [insert_sdiff_of_notMem _ (fun h => hyS (hT h)), moment_eq_sum_powerset m h0 (mem_insert_self y _),
        erase_insert (fun h => hyS (mem_sdiff.1 h).1), mul_sum]
      simp only [mul_assoc]
    rw [sum_congr rfl this, sum_powerset_regroup S fun T U => cumulant m (insert x T) * cumulant m (insert y U) * m ((S \ T) \ U)]
    refine sum_congr rfl fun V hV => ?_
    rw [sum_mul]
    refine sum_congr rfl fun T hT => ?_
    rw [mem_powerset] at hT
    congr 2
    ext z
    simp only [mem_sdiff]
    have := @hT z
    tauto
  have e2 : ∑ T ∈ S.powerset, cumulant m (insert x (insert y T)) * m ((insert y S) \ insert y T) =
      ∑ T ∈ S.powerset, cumulant m (insert x (insert y T)) * m (S \ T) := by
    refine sum_congr rfl fun T _ => ?_
    rw [insert_sdiff_insert, sdiff_insert_of_notMem hyS]
  rw [e1, e2] at ex
  simp only [sub_mul, sum_sub_distrib, ← ew, h S hS, ex]
  ring

/-! ## Joint cumulants of random variables -/

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The mixed moments `E[∏_{p ∈ S} Y_p]` of a family of real random variables, one at each position. -/
@[expose] public noncomputable def moment (μ : Measure Ω) (Y : P → Ω → ℝ) (S : Finset P) : ℝ := ∫ ω, ∏ p ∈ S, Y p ω ∂μ

/-- **The joint cumulant** `κ(Y_p : p ∈ S)`. Two positions may carry the same variable, so `κ(X, X)` is the variance of `X`. -/
@[expose] public noncomputable def jointCumulant (μ : Measure Ω) (Y : P → Ω → ℝ) : Finset P → ℝ := cumulant (moment μ Y)

private theorem sum_powerset_singleton (b : P) (F : Finset P → ℝ) : ∑ T ∈ ({b} : Finset P).powerset, F T = F ∅ + F {b} := by
  rw [← insert_empty, sum_powerset_insert (notMem_empty b), powerset_empty, sum_singleton, sum_singleton]

omit [DecidableEq P] in
public theorem moment_empty [IsProbabilityMeasure μ] (Y : P → Ω → ℝ) : moment μ Y ∅ = 1 := by
  simp [moment]

/-- A joint cumulant depends only on the variables at its own positions. -/
public theorem jointCumulant_congr {Y Y' : P → Ω → ℝ} {S : Finset P} (h : ∀ p ∈ S, Y p = Y' p) :
    jointCumulant μ Y S = jointCumulant μ Y' S :=
  cumulant_congr fun U hU => by
    simp only [moment]
    congr 1
    funext ω
    exact prod_congr rfl fun p hp => congrFun (h p (hU hp)) ω

/-- `κ(X) = E[X]`. -/
public theorem jointCumulant_singleton [IsProbabilityMeasure μ] (Y : P → Ω → ℝ) (a : P) : jointCumulant μ Y {a} = ∫ ω, Y a ω ∂μ := by
  have := moment_eq_sum_powerset (moment μ Y) (moment_empty Y) (mem_singleton_self a)
  rw [erase_singleton, powerset_empty, sum_singleton, insert_empty, sdiff_self, bot_eq_empty, moment_empty, mul_one] at this
  rw [jointCumulant, ← this]
  simp only [moment, prod_singleton]

/-- `Cov(X, Y) = E[XY] − E[X] E[Y]` as soon as the three means are finite. -/
private theorem covariance_eq [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : Integrable (X * Y) μ) :
    cov[X, Y; μ] = ∫ ω, (X * Y) ω ∂μ - (∫ ω, X ω ∂μ) * ∫ ω, Y ω ∂μ := by
  unfold covariance
  set a := ∫ x, X x ∂μ
  set b := ∫ x, Y x ∂μ
  have e : (fun ω => (X ω - a) * (Y ω - b)) = fun ω => ((X * Y) ω - b * X ω) - (a * Y ω - a * b) := by funext ω; simp only [Pi.mul_apply]; ring
  rw [e, integral_sub (f := fun ω => (X * Y) ω - b * X ω) (g := fun ω => a * Y ω - a * b) (hXY.sub (hX.const_mul _)) ((hY.const_mul _).sub (integrable_const _)), integral_sub hXY (hX.const_mul _),
    integral_sub (hY.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- `κ(X, Y) = Cov(X, Y)`, for any two variables for which `E[X]`, `E[Y]` and `E[XY]` are finite. -/
public theorem jointCumulant_pair [IsProbabilityMeasure μ] {Y : P → Ω → ℝ} {a b : P} (hab : a ≠ b) (ha : Integrable (Y a) μ)
    (hb : Integrable (Y b) μ) (h : Integrable (Y a * Y b) μ) : jointCumulant μ Y {a, b} = cov[Y a, Y b; μ] := by
  have := moment_eq_sum_powerset (moment μ Y) (moment_empty Y) (mem_insert_self a {b})
  rw [erase_insert (by simpa using hab), sum_powerset_singleton] at this
  simp only [insert_empty, sdiff_empty, sdiff_self, bot_eq_empty, moment_empty, mul_one] at this
  rw [covariance_eq ha hb h, jointCumulant]
  have h1 := jointCumulant_singleton (μ := μ) Y a
  rw [jointCumulant] at h1
  simp only [moment, prod_pair hab, prod_singleton] at this
  rw [h1] at this
  simp only [Pi.mul_apply]
  linarith

/-- **Equation (5)**: `κ(X, Y, Z) = E[XYZ] − E[X]E[Y]E[Z] − Cov(X, Y)E[Z] − Cov(X, Z)E[Y] − Cov(Y, Z)E[X]`, for any three positions for
which the means of the single variables and of the products of two are finite. -/
public theorem jointCumulant_triple [IsProbabilityMeasure μ] {Y : P → Ω → ℝ} {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : Integrable (Y a) μ) (hb : Integrable (Y b) μ) (hc : Integrable (Y c) μ) (ab : Integrable (Y a * Y b) μ) (ac : Integrable (Y a * Y c) μ) (bc : Integrable (Y b * Y c) μ) :
    jointCumulant μ Y {a, b, c} = ∫ ω, Y a ω * Y b ω * Y c ω ∂μ - (∫ ω, Y a ω ∂μ) * (∫ ω, Y b ω ∂μ) * (∫ ω, Y c ω ∂μ) -
      cov[Y a, Y b; μ] * (∫ ω, Y c ω ∂μ) - cov[Y a, Y c; μ] * (∫ ω, Y b ω ∂μ) - cov[Y b, Y c; μ] * (∫ ω, Y a ω ∂μ) := by
  have := moment_eq_sum_powerset (moment μ Y) (moment_empty Y) (mem_insert_self a {b, c})
  have hb' : b ∉ ({c} : Finset P) := by simpa using hbc
  rw [erase_insert (by simp [hab, hac]), sum_powerset_insert hb', sum_powerset_singleton, sum_powerset_singleton] at this
  simp only [insert_empty, sdiff_empty, sdiff_self, bot_eq_empty, moment_empty, mul_one] at this
  have e1 : insert b {c} \ {c} = ({b} : Finset P) := by
    rw [insert_sdiff_of_notMem _ hb', sdiff_self, bot_eq_empty, insert_empty]
  have e2 : insert b {c} \ {b} = ({c} : Finset P) := by
    rw [insert_sdiff_of_mem _ (mem_singleton_self b), sdiff_eq_self_of_disjoint (disjoint_singleton.2 hbc.symm)]
  rw [e1, e2] at this
  rw [jointCumulant, show insert a {b, c} = ({a, b, c} : Finset P) from rfl] at *
  have h1 := jointCumulant_singleton (μ := μ) Y a
  have hab' := jointCumulant_pair hab ha hb ab
  have hac' := jointCumulant_pair hac ha hc ac
  rw [jointCumulant] at h1 hab' hac'
  rw [h1, hab', hac'] at this
  simp only [moment, prod_insert (show a ∉ ({b, c} : Finset P) by simp [hab, hac]), prod_pair hbc, prod_singleton] at this
  rw [covariance_eq hb hc bc]
  simp only [Pi.mul_apply]
  have : ∫ ω, Y a ω * Y b ω * Y c ω ∂μ = ∫ ω, Y a ω * (Y b ω * Y c ω) ∂μ := by simp only [mul_assoc]
  linarith

/-! ## Independence and Gaussians -/

/-- **A cumulant across independent groups is zero**: if the variables at the positions in `A` are independent of those in `B`, every
joint cumulant of a set that meets both and lies in `A ∪ B` is `0`. No moment needs to be finite. -/
public theorem jointCumulant_union_eq_zero [IsProbabilityMeasure μ] {Y : P → Ω → ℝ} (hY : ∀ p, AEMeasurable (Y p) μ) {A B : Finset P}
    (hAB : Disjoint A B) (hind : IndepFun (fun ω (i : A) => Y i ω) (fun ω (j : B) => Y j ω) μ) {A' B' : Finset P} (hA' : A' ⊆ A)
    (hB' : B' ⊆ B) (hA : A'.Nonempty) (hB : B'.Nonempty) : jointCumulant μ Y (A' ∪ B') = 0 := by
  refine cumulant_union_eq_zero _ (moment_empty Y) hAB (fun U hU V hV => ?_) hA' hB' hA hB
  have hUV : Disjoint U V := disjoint_of_subset_left hU (disjoint_of_subset_right hV hAB)
  have hc := hind.comp (φ := fun z : A → ℝ => ∏ u : U, z ⟨u.1, hU u.2⟩) (ψ := fun z : B → ℝ => ∏ v : V, z ⟨v.1, hV v.2⟩)
    (by fun_prop) (by fun_prop)
  have hfU : (fun z : A → ℝ => ∏ u : U, z ⟨u.1, hU u.2⟩) ∘ (fun ω (i : A) => Y i ω) = fun ω => ∏ p ∈ U, Y p ω := by
    funext ω
    exact prod_coe_sort U (fun p => Y p ω)
  have hfV : (fun z : B → ℝ => ∏ v : V, z ⟨v.1, hV v.2⟩) ∘ (fun ω (j : B) => Y j ω) = fun ω => ∏ p ∈ V, Y p ω := by
    funext ω
    exact prod_coe_sort V (fun p => Y p ω)
  rw [hfU, hfV] at hc
  simp only [moment, prod_union hUV]
  exact hc.integral_mul_eq_mul_integral (Finset.aemeasurable_fun_prod _ fun p _ => hY p).aestronglyMeasurable
    (Finset.aemeasurable_fun_prod _ fun p _ => hY p).aestronglyMeasurable

private theorem sum_powerset_split (s : Finset P) (G : Finset P → ℝ) :
    ∑ T ∈ s.powerset, G T = G ∅ + ∑ b ∈ s, G {b} + ∑ T ∈ s.powerset.filter (fun T => 2 ≤ #T), G T := by
  rw [← sum_filter_not_add_sum_filter _ (fun T => 2 ≤ #T)]
  congr 1
  have : s.powerset.filter (fun T => ¬ 2 ≤ #T) = insert ∅ (s.map ⟨singleton, singleton_injective⟩) := by
    ext T
    simp only [mem_filter, mem_powerset, mem_insert, mem_map, Function.Embedding.coeFn_mk, not_le]
    constructor
    · rintro ⟨hT, hc⟩
      obtain h | h : #T = 0 ∨ #T = 1 := by omega
      · exact Or.inl (card_eq_zero.1 h)
      · obtain ⟨b, rfl⟩ := card_eq_one.1 h
        exact Or.inr ⟨b, singleton_subset_iff.1 hT, rfl⟩
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · simp
      · exact ⟨singleton_subset_iff.2 hb, by simp⟩
  rw [this, sum_insert (by simp), sum_map]
  rfl

private theorem sum_powerset_sum_mem (s : Finset P) (F : P → Finset P → ℝ) :
    ∑ t ∈ s.powerset, ∑ b ∈ t, F b t = ∑ b ∈ s, ∑ u ∈ (s.erase b).powerset, F b (insert b u) := by
  have h1 : ∀ t ∈ s.powerset, ∑ b ∈ t, F b t = ∑ b ∈ s, if b ∈ t then F b t else 0 := fun t ht => by
    rw [sum_ite_mem, inter_eq_right.2 (mem_powerset.1 ht)]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun b hb => ?_
  have hb' : b ∉ s.erase b := notMem_erase b s
  have : ∑ t ∈ s.powerset, (if b ∈ t then F b t else 0) = ∑ t ∈ (insert b (s.erase b)).powerset, (if b ∈ t then F b t else 0) := by
    rw [insert_erase hb]
  rw [this, sum_powerset_insert hb', sum_eq_zero fun t ht => if_neg fun h => hb' (mem_powerset.1 ht h), zero_add]
  exact sum_congr rfl fun u _ => if_pos (mem_insert_self b u)

section Gaussian

variable {I : Type*} [Finite I] {X : Ω → I → ℝ}

/-- For a Gaussian vector, the moment recursion at the least position stops at pairs: `E[x_a ∏_s x] = E[x_a] E[∏_s x] +
∑_{b ∈ s} Cov(x_a, x_b) E[∏_{s ∖ b} x]`. -/
private theorem gaussian_moment_insert {Q : Type*} [LinearOrder Q] (h : HasGaussianLaw X μ) (f : Q → I) {s : Finset Q} {a : Q}
    (hlt : ∀ b ∈ s, a < b) :
    moment μ (fun p ω => X ω (f p)) (insert a s) = (∫ ω, X ω (f a) ∂μ) * moment μ (fun p ω => X ω (f p)) s +
      ∑ b ∈ s, cov[fun ω => X ω (f a), fun ω => X ω (f b); μ] * moment μ (fun p ω => X ω (f p)) (s.erase b) := by
  have hM : ∀ s, moment μ (fun p ω => X ω (f p)) s = ∑ t ∈ s.powerset,
      ELU.pairingSum (fun j k => cov[fun ω => X ω (f j), fun ω => X ω (f k); μ]) t * ∏ j ∈ s \ t, ∫ ω, X ω (f j) ∂μ :=
    fun s => Isserlis.integral_prod_eq_sum_powerset h s f
  have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
  rw [hM, hM, sum_powerset_insert has, mul_sum]
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have hat : a ∉ t := fun h => has (mem_powerset.1 ht h)
    rw [insert_sdiff_of_notMem _ hat, prod_insert (fun h => has (mem_sdiff.1 h).1)]
    ring
  · have e : ∀ t ∈ s.powerset, ELU.pairingSum (fun j k => cov[fun ω => X ω (f j), fun ω => X ω (f k); μ]) (insert a t) *
        ∏ j ∈ insert a s \ insert a t, ∫ ω, X ω (f j) ∂μ = ∑ b ∈ t, cov[fun ω => X ω (f a), fun ω => X ω (f b); μ] *
          ELU.pairingSum (fun j k => cov[fun ω => X ω (f j), fun ω => X ω (f k); μ]) (t.erase b) * ∏ j ∈ s \ t, ∫ ω, X ω (f j) ∂μ :=
        fun t ht => by
      rw [Isserlis.pairingSum_insert_of_lt _ fun b hb => hlt b (mem_powerset.1 ht hb), insert_sdiff_insert,
        sdiff_insert_of_notMem has, sum_mul]
    rw [sum_congr rfl e, sum_powerset_sum_mem]
    refine sum_congr rfl fun b hb => ?_
    rw [hM, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hbu : b ∉ u := fun h => notMem_erase b s (mem_powerset.1 hu h)
    rw [erase_insert hbu, sdiff_insert, ← erase_sdiff_comm, mul_assoc]

private theorem jointCumulant_gaussian_eq_zero_of_linearOrder {Q : Type*} [LinearOrder Q] (h : HasGaussianLaw X μ) (f : Q → I)
    {S : Finset Q} (hS : 3 ≤ #S) :
    jointCumulant μ (fun p ω => X ω (f p)) S = 0 := by
  have := h.isProbabilityMeasure
  have hL2 : ∀ p, MemLp (fun ω => X ω (f p)) 2 μ := fun p => (h.eval (f p)).memLp_two
  induction S using Finset.strongInduction with
  | H S ih =>
  have hne : S.Nonempty := card_pos.1 (by omega)
  have ha : S.min' hne ∈ S := min'_mem S hne
  have hlt : ∀ b ∈ S.erase (S.min' hne), S.min' hne < b := fun b hb =>
    lt_of_le_of_ne (min'_le S b (mem_of_mem_erase hb)) (ne_of_mem_erase hb).symm
  have hrec : moment μ (fun p ω => X ω (f p)) S = ∑ T ∈ (S.erase (S.min' hne)).powerset,
      jointCumulant μ (fun p ω => X ω (f p)) (insert (S.min' hne) T) * moment μ (fun p ω => X ω (f p)) ((S.erase (S.min' hne)) \ T) :=
    moment_eq_sum_powerset _ (moment_empty _) ha
  rw [sum_powerset_split] at hrec
  have hS' : 2 ≤ #(S.erase (S.min' hne)) := by rw [card_erase_of_mem ha]; omega
  have p3 : ∑ T ∈ (S.erase (S.min' hne)).powerset.filter (fun T => 2 ≤ #T), jointCumulant μ (fun p ω => X ω (f p)) (insert (S.min' hne) T) *
      moment μ (fun p ω => X ω (f p)) ((S.erase (S.min' hne)) \ T) = jointCumulant μ (fun p ω => X ω (f p)) S := by
    rw [sum_eq_single_of_mem (S.erase (S.min' hne)) (mem_filter.2 ⟨mem_powerset_self _, hS'⟩), insert_erase ha, sdiff_self,
      bot_eq_empty, moment_empty, mul_one]
    intro T hT hTne
    rw [mem_filter, mem_powerset] at hT
    have haT : S.min' hne ∉ T := fun h => notMem_erase _ S (hT.1 h)
    have hlt' : insert (S.min' hne) T ⊂ S := ssubset_of_subset_of_ne (insert_subset ha (hT.1.trans (erase_subset _ S))) fun e => by
      have := congrArg (fun U => U.erase (S.min' hne)) e
      simp only [erase_insert haT] at this
      exact hTne this
    rw [ih _ hlt' (by rw [card_insert_of_notMem haT]; omega), zero_mul]
  have p2 : ∑ b ∈ S.erase (S.min' hne), jointCumulant μ (fun p ω => X ω (f p)) (insert (S.min' hne) {b}) *
      moment μ (fun p ω => X ω (f p)) ((S.erase (S.min' hne)) \ {b}) = ∑ b ∈ S.erase (S.min' hne),
        cov[fun ω => X ω (f (S.min' hne)), fun ω => X ω (f b); μ] * moment μ (fun p ω => X ω (f p)) ((S.erase (S.min' hne)).erase b) := by
    refine sum_congr rfl fun b hb => ?_
    rw [jointCumulant_pair (hlt b hb).ne ((hL2 _).integrable one_le_two) ((hL2 _).integrable one_le_two) ((hL2 _).integrable_mul (hL2 _)), sdiff_singleton_eq_erase]
  rw [insert_empty, sdiff_empty, jointCumulant_singleton, p2, p3] at hrec
  have stein := gaussian_moment_insert h f hlt
  rw [insert_erase ha] at stein
  linarith

/-- **A Gaussian vector has no cumulant past the second**: for jointly Gaussian variables, with any means and covariances, at any
positions, every joint cumulant of three or more positions is `0`. -/
public theorem jointCumulant_gaussian_eq_zero (h : HasGaussianLaw X μ) (f : P → I) {S : Finset P} (hS : 3 ≤ #S) :
    jointCumulant μ (fun p ω => X ω (f p)) S = 0 := by
  classical
  let _ : LinearOrder P := linearOrderOfSTO WellOrderingRel
  convert jointCumulant_gaussian_eq_zero_of_linearOrder h f hS

end Gaussian

end AISafetyAtlas.Learning.JointCumulants
