module

public import PaperLib.Combinatorics.Digraph.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Extension.Linear

/-!
# Acyclic digraphs, sources and sinks

Excerpt of PaperLib.Combinatorics.Digraph.Acyclic: the definition of an acyclic digraph, its
reachability order, sources and sinks, and the characterisation by a topological ordering. The
rest of the module is left out.
-/

public section

open Function Relation

namespace Digraph

section Acyclicity

variable {V : Type*}

/-- A digraph `D` is acyclic if its positive-length reachability relation `Relation.TransGen D.Adj`
is irreflexive, i.e., no vertex reaches itself in one or more directed steps. -/
@[expose] def IsAcyclic (D : Digraph V) : Prop := ∀ v : V, ¬ TransGen D.Adj v v

/-- In an acyclic digraph, no vertex reaches itself in one or more directed steps. -/
theorem IsAcyclic.not_transGen_self {D : Digraph V} (h : D.IsAcyclic) (v : V) :
    ¬ TransGen D.Adj v v := h v

/-- In an acyclic digraph, mutual reachability (`ReflTransGen D.Adj`) implies equality. -/
theorem IsAcyclic.eq_of_reflTransGen {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (huv : ReflTransGen D.Adj u v) (hvu : ReflTransGen D.Adj v u) : u = v := by
  rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | huv'
  · rfl
  rcases reflTransGen_iff_eq_or_transGen.mp hvu with rfl | hvu'
  · rfl
  exact (h u (huv'.trans hvu')).elim

/-- On an acyclic digraph `D`, reflexive-transitive reachability `ReflTransGen D.Adj` is a partial
order on `V`. -/
theorem IsAcyclic.isPartialOrder_reflTransGen {D : Digraph V} (h : D.IsAcyclic) :
    IsPartialOrder V (ReflTransGen D.Adj) where
  refl _ := ReflTransGen.refl
  trans _ _ _ := ReflTransGen.trans
  antisymm _ _ huv hvu := h.eq_of_reflTransGen huv hvu

/-- Every acyclic digraph is asymmetric (`IsOriented`). -/
theorem IsAcyclic.isOriented {D : Digraph V} (h : D.IsAcyclic) : D.IsOriented :=
  isOriented_iff.mpr fun u _ huv hvu ↦ h u ((TransGen.single huv).tail hvu)

/-- Every acyclic digraph is loopless (`IsLoopless`). -/
theorem IsAcyclic.isLoopless {D : Digraph V} (h : D.IsAcyclic) : D.IsLoopless :=
  h.isOriented.isLoopless

end Acyclicity

section SourcesAndSinks

variable {V : Type*}

/-- A vertex `v` is a source of a digraph `D` if no directed arc enters `v`. -/
@[expose] def IsSource (D : Digraph V) (v : V) : Prop := ∀ u : V, ¬ D.Adj u v

/-- A vertex `v` is a source of `D` if and only if no arc enters `v`. -/
@[grind =] theorem isSource_iff {D : Digraph V} {v : V} :
    D.IsSource v ↔ ∀ u : V, ¬ D.Adj u v := .rfl

/-- Only `v` itself can reach a source `v` in zero or more steps. -/
theorem IsSource.eq_of_reflTransGen {D : Digraph V} {v : V} (h : D.IsSource v) {u : V}
    (huv : ReflTransGen D.Adj u v) : u = v := by
  cases huv with
  | refl => rfl
  | tail _ hadj => exact (h _ hadj).elim

/-- A vertex `v` is a sink of a digraph `D` if no directed arc leaves `v`. -/
@[expose] def IsSink (D : Digraph V) (v : V) : Prop := ∀ w : V, ¬ D.Adj v w

/-- A vertex `v` is a sink of `D` if and only if no arc leaves `v`. -/
@[grind =] theorem isSink_iff {D : Digraph V} {v : V} :
    D.IsSink v ↔ ∀ w : V, ¬ D.Adj v w := .rfl

/-- A sink `v` reaches only itself in zero or more steps. -/
theorem IsSink.eq_of_reflTransGen {D : Digraph V} {v : V} (h : D.IsSink v) {w : V}
    (hvw : ReflTransGen D.Adj v w) : w = v := by
  induction hvw with
  | refl => rfl
  | tail _ hadj ih => exact (h _ (ih ▸ hadj)).elim

end SourcesAndSinks

section TopologicalExtension

variable {V : Type*}

/-- Package an `IsLinearOrder` relation into a `LinearOrder` structure via `Classical.decRel`. -/
@[instance_reducible]
private noncomputable def linearOrderOfIsLinearOrder (s : V → V → Prop) (hs : IsLinearOrder V s) :
    LinearOrder V where
  le := s
  le_refl := hs.toIsPartialOrder.toIsPreorder.toRefl.refl
  le_trans := hs.toIsPartialOrder.toIsPreorder.toIsTrans.trans
  le_antisymm := hs.toIsPartialOrder.toAntisymm.antisymm
  le_total := hs.toTotal.total
  toDecidableLE := Classical.decRel s

/-- **Universal topological extension**: a digraph `D` on an arbitrary (possibly infinite) vertex
type `V` is acyclic if and only if `V` admits a `LinearOrder` making every directed arc of `D`
strictly increasing. -/
theorem isAcyclic_iff_exists_linearOrder {D : Digraph V} :
    D.IsAcyclic ↔ ∃ l : LinearOrder V, ∀ ⦃u v : V⦄, D.Adj u v → @LT.lt V l.toLT u v := by
  constructor
  · intro h
    have hr : IsPartialOrder V (ReflTransGen D.Adj) := h.isPartialOrder_reflTransGen
    obtain ⟨s, hs, hrs⟩ := @extend_partialOrder V (ReflTransGen D.Adj) hr
    let l : LinearOrder V := linearOrderOfIsLinearOrder s hs
    refine ⟨l, fun u v huv ↦ ?_⟩
    exact @lt_of_le_of_ne V l.toPartialOrder u v (hrs u v (.single huv))
      (h.isLoopless.ne_of_adj huv)
  · rintro ⟨l, hl⟩
    have hlt : ∀ {u v : V}, TransGen D.Adj u v → @LT.lt V l.toLT u v := by
      intro u v ht
      induction ht with
      | single huv => exact hl huv
      | tail _ hxy ih => exact @lt_trans V l.toPreorder _ _ _ ih (hl hxy)
    exact fun v hv ↦ @lt_irrefl V l.toPreorder v (hlt hv)

/-- **Finite topological numbering**: a digraph `D` on a finite vertex type `V` is acyclic if and
only if there exists a bijection `σ : V ≃ Fin (Fintype.card V)` such that `σ u < σ v` for every arc
`D.Adj u v`. -/
theorem isAcyclic_iff_exists_equiv_fin [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ σ : V ≃ Fin (Fintype.card V), ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := isAcyclic_iff_exists_linearOrder.mp h
    let e := (@Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl).symm
    refine ⟨e.toEquiv, fun u v huv ↦ ?_⟩
    have hlt := hl huv
    have hle : e u ≤ e v := e.map_rel_iff.mpr (@le_of_lt V l.toPreorder u v hlt)
    exact lt_of_le_of_ne hle (e.injective.ne (@ne_of_lt V l.toPreorder u v hlt))
  · rintro ⟨σ, hσ⟩
    have hlt : ∀ {u v : V}, TransGen D.Adj u v → σ u < σ v := by
      intro u v ht
      induction ht with
      | single huv => exact hσ huv
      | tail _ hxy ih => exact ih.trans (hσ hxy)
    exact fun v hv ↦ lt_irrefl (σ v) (hlt hv)

end TopologicalExtension

end Digraph
