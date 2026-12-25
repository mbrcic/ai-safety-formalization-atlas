module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card

/-!
# Neighbours, degrees, and loopless and oriented digraphs

Excerpt of PaperLib.Combinatorics.Digraph.Basic: only the notions that the acyclicity and boundary
files and the papers vendored here use.
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section ConverseAndSymmetry

variable {V : Type*}

/-- A digraph is loopless (irreflexive) if no vertex has a self-loop. -/
def IsLoopless (D : Digraph V) : Prop := ∀ v : V, ¬ D.Adj v v

/-- Adjacent vertices in a loopless digraph are distinct. -/
theorem IsLoopless.ne_of_adj {D : Digraph V} (h : D.IsLoopless) {u v : V} (huv : D.Adj u v) :
    u ≠ v := fun heq ↦ h u (heq ▸ huv)

/-- A digraph is oriented (asymmetric) if it never contains both `(u, v)` and `(v, u)`. -/
def IsOriented (D : Digraph V) : Prop := ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u

/-- A digraph is oriented if and only if `D.Adj u v` implies `¬ D.Adj v u`. -/
@[grind =] theorem isOriented_iff {D : Digraph V} :
    D.IsOriented ↔ ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u := .rfl

/-- Every oriented (asymmetric) digraph is loopless. -/
theorem IsOriented.isLoopless {D : Digraph V} (h : D.IsOriented) : D.IsLoopless :=
  fun _ hv ↦ h hv hv

end ConverseAndSymmetry

end Digraph

namespace Digraph

section NeighborhoodsAndDegrees

variable {V : Type*}

/-- The in-neighborhood `{u | D.Adj u v}` of a vertex `v` in a digraph `D`. -/
def inNeighborSet (D : Digraph V) (v : V) : Set V := {u | D.Adj u v}

/-- Definitional unfolding of `Digraph.inNeighborSet`. -/
lemma inNeighborSet_def (D : Digraph V) (v : V) : D.inNeighborSet v = {u | D.Adj u v} := rfl

/-- The outdegree of a vertex `v` in a digraph `D` on a finite vertex type `V`, counting all
outgoing arcs `(v, w)` (including a self-loop `(v, v)` once when present). -/
noncomputable def outDegree [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact #{w : V | D.Adj v w}

/-- On a decidable adjacency relation, `D.outDegree v` is the cardinality of `{w | D.Adj v w}`. -/
theorem outDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.outDegree v = #{w : V | D.Adj v w} := by rw [outDegree]; congr

/-- The indegree of a vertex `v` in a digraph `D` on a finite vertex type `V`, counting all
incoming arcs `(u, v)` (including a self-loop `(v, v)` once when present). -/
noncomputable def inDegree [Fintype V] (D : Digraph V) (v : V) : ℕ := by
  classical exact #{u : V | D.Adj u v}

/-- On a decidable adjacency relation, `D.inDegree v` is the cardinality of `{u | D.Adj u v}`. -/
theorem inDegree_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) :
    D.inDegree v = #{u : V | D.Adj u v} := by rw [inDegree]; congr

end NeighborhoodsAndDegrees

end Digraph
