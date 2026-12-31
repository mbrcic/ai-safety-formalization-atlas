module

public import AISafetyAtlas.Learning.HeavyQueries

import Mathlib.Tactic

/-!
# Examples: ask where many paths meet

* `random_graph` -- each vertex of a graph sends all points that reach it to a random one of its children, and each end vertex has the value `1` or `-1`.
* `one_percent` -- one run: at most `100` questions in each layer, and a mean squared error of at most `0.06`, for any number of points, vertices and layers.
* `random_functions` -- a chain of random functions on a finite set.
* `capped_stage` -- one stage for such a chain, with a cap on the number of questions: the cap is hit with a chance of at most one percent, and the mean squared error is at most `0.07`.
-/

namespace AISafetyAtlas.Examples.Learning.HeavyQueries

open AISafetyAtlas.Learning.HeavyQueries Finset

variable {V S : Type*} [Fintype V] [DecidableEq V] [Fintype S] {k : ℕ}

/-- The next vertex is an evenly drawn child. At level `k` a point stays where it is. -/
@[expose] public noncomputable def evenChild (k : ℕ) (level : V → ℕ) (children : V → Finset V) (v u : V) : ℝ := if level v < k then (if u ∈ children v then (#(children v) : ℝ)⁻¹ else 0) else if u = v then 1 else 0

/-- **A random map on any graph.** Each vertex below level `k` has at least one child, and the children have higher levels. The map sends each such vertex to an evenly drawn child. The end vertices have values `1` and `-1`. The mean value at the
ends of the paths from all sources is estimated with at most `m k` questions in every run, and the mean squared errors over all budgets add up to at most `17`. -/
public theorem random_graph {level : V → ℕ} {children : V → Finset V} (some_child : ∀ v, level v < k → (children v).Nonempty) (up : ∀ v, ∀ u ∈ children v, level v < level u) {s : V → ℝ} (hs : ∀ v, s v = 1 ∨ s v = -1) (x : S → V) :
    ∃ (estimate : ℕ → (V → V) → ℝ) (asked : ℕ → (V → V) → Finset V),
      (∀ m f f', (∀ v ∈ asked m f, f' v = f v) → estimate m f' = estimate m f ∧ asked m f' = asked m f) ∧
      (∀ m f f' (i : ℕ), (∀ v ∈ asked m f, level v < i → f' v = f v) → ∀ v, level v = i → (v ∈ asked m f' ↔ v ∈ asked m f)) ∧
      (∀ m f, #(asked m f) ≤ m * k) ∧
      ∀ M, ∑ m ∈ range M, mapMean (evenChild k level children) (fun f => (average s (fun i => f^[k] (x i)) - estimate (m + 1) f) ^ 2) ≤ 17 := by
  refine exists_graph_estimates (level := level) ⟨fun v u => ?_, fun v => ?_, fun v u hv hu => ?_, fun v hv => ?_⟩ (fun v => by rcases hs v with h | h <;> simp [h]) x
  · simp only [evenChild]; split_ifs <;> positivity
  · by_cases c : level v < k
    · have : (#(children v) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (some_child v c).card_pos.ne'
      simp [evenChild, c, this]
    · simp [evenChild, c]
  · simp only [evenChild, hv, if_true, ne_eq, ite_eq_right_iff, not_forall] at hu
    exact up v u hu.1
  · simp [evenChild, not_lt.2 hv]

/-- **One percent.** The true maps are asked where more than one percent of the `100 c` points are. Then at most `100` questions are asked in each layer, the estimate uses nothing else of the true maps, and the mean squared error is at most
`0.06`. The numbers of points, vertices and layers do not matter. -/
public theorem one_percent {q : Fin k → V → V → ℝ} (hq : IsLaw q) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) {c : ℕ} (hc : 0 < c) (x : Fin (100 * c) → V) :
    (∀ (f g : Fin k → V → V) i, #(queried c f g x i) ≤ 100) ∧ (∀ f f' g : Fin k → V → V, (∀ i, ∀ v ∈ queried c f g x i, f' i v = f i v) → average s (mix c f' g x) = average s (mix c f g x)) ∧ error q c s x ≤ 0.06 := by
  refine ⟨fun f g i => ?_, fun f f' g e => by rw [(mix_congr c e).1], (error_le hq c hs x).trans (le_of_eq ?_)⟩
  · have := card_queried_le c f g x i
    exact Nat.le_of_mul_le_mul_left (this.trans (by rw [Fintype.card_fin, mul_comm])) hc
  · have : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    rw [Fintype.card_fin]; push_cast; field_simp; norm_num

/-- **A chain of random functions.** All `k` functions are drawn evenly from all functions of a finite set to itself. The mean of `s` after all of them is estimated. -/
public theorem random_functions [Nonempty V] (k : ℕ) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) :
    ∃ a : ℕ → ℕ, (∀ m, questions (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) (a m) (id : V → V) ≤ m * k) ∧
      ∀ M, ∑ m ∈ range M, error (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) (a (m + 1)) s (id : V → V) ≤ 6 := by
  have hq : IsLaw fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹ := fun _ _ => ⟨fun _ => by positivity, by simp⟩
  obtain ⟨a, h1, -, h3⟩ := exists_thresholds hq hs (id : V → V)
  exact ⟨a, h1, h3⟩

/-- **One stage with a cap.** All `k` functions are drawn evenly from all functions of a finite set to itself. Vertices with more than one percent of the sources are asked, and a run that would ask more than `b` questions answers `0`. If `b` is at least
`3 (μ + k log (100 e))`, where `μ` is the mean number of questions, the cap is hit with a chance of at most one percent. The mean squared error is at most `0.06` without the cap and at most `0.07` with it. -/
public theorem capped_stage [Nonempty V] {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) (h : S → V) {b : ℕ}
    (hb : 3 * (questions (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) ⌊(0.01 : ℝ) * Fintype.card S⌋₊ h + k * Real.log (Real.exp 1 / 0.01)) ≤ b) :
    expect (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) (fun f => expect (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) fun g => if b < ∑ i, #(queried ⌊(0.01 : ℝ) * Fintype.card S⌋₊ f g h i) then (1 : ℝ) else 0) ≤ 0.01 ∧
      error (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) ⌊(0.01 : ℝ) * Fintype.card S⌋₊ s h ≤ 0.06 ∧
      expect (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) (fun f => expect (fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹) fun g => (average s (fun x => follow f (h x)) -
        if ∑ i, #(queried ⌊(0.01 : ℝ) * Fintype.card S⌋₊ f g h i) ≤ b then average s (mix ⌊(0.01 : ℝ) * Fintype.card S⌋₊ f g h) else 0) ^ 2) ≤ 0.07 := by
  have hq : IsLaw fun (_ : Fin k) (_ _ : V) => (Fintype.card V : ℝ)⁻¹ := fun _ _ => ⟨fun _ => by positivity, by simp⟩
  obtain ⟨e1, e2⟩ := stage_error_le hq hs h (α := 0.01) (by norm_num) (by norm_num) hb
  have c := chance_over_le hq _ h (by norm_num) (by norm_num) hb
  simp only [Nat.cast_lt] at c
  refine ⟨c, by linarith, by linarith⟩

end AISafetyAtlas.Examples.Learning.HeavyQueries
