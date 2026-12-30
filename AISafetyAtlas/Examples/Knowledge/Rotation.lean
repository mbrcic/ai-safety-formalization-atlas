module

public import AISafetyAtlas.Knowledge.Rotation
public import Mathlib.MeasureTheory.Measure.Dirac
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Fin

/-!
# Rotating monitors, in numbers

* `three_monitors` -- three monitors, and a trick for each that fools only this one. Each monitor alone can be fooled every time. Picking
  evenly catches 2 of 3, and no rotation does better.
* `two_probes` -- numbers from published training runs: one AI was trained against each of two probes. Each probe misses more than 99.9% of
  the cheats of one of them. A rotation catches at least 14% of each.
* `strong_judge` -- a judge that catches 9 of 10, whose blind spot the others share. No rotation is better than the judge alone.
* `drawn_once` -- two monitors and a trick that fools the first. If one is drawn and kept, the AI gets past for ever half of the time. With
  a new draw each time it gets past `n` outputs with the chance `(1 / 2) ^ n`.
* `twice_the_same` -- both monitors flag the same outputs. To send half of the outputs to both catches half as much as to send each output
  to one.
* `cheap_and_dear` -- a monitor for 1 and one for 4, and 2.5 to spend for each output.
-/

namespace AISafetyAtlas.Examples.Knowledge.Rotation

open AISafetyAtlas.Knowledge.Rotation Finset MeasureTheory Filter
open scoped Topology

/-- Trick `x` fools monitor `x` and no other. -/
@[expose] public def own (i x : Fin 3) : ℝ := if i = x then 0 else 1

public theorem three_monitors :
    (∀ i, ∃ x, own i x = 0) ∧ (∀ x, 2 / 3 ≤ caught even own x) ∧ (∀ p ∈ stdSimplex ℝ (Fin 3), ∃ x, caught p own x ≤ 2 / 3) ∧
      ∃ p ∈ stdSimplex ℝ (Fin 3), ∀ x, 3 / 5 < caught p own x := by
  have h (x : Fin 3) : 2 / 3 ≤ caught even own x := by
    have := even_rotation_ge (s := own) (x := x) (c := 1) (e := 1) zero_le_one (fun i y => by unfold own; split_ifs <;> norm_num) (by
      refine (card_le_card (t := {x}) fun i hi => ?_).trans (by simp)
      by_contra a
      have a : i ≠ x := fun e => a (mem_singleton.2 e)
      have b := (mem_filter.1 hi).2
      rw [own, if_neg a] at b
      exact lt_irrefl _ b)
    norm_num at this ⊢; linarith
  refine ⟨fun i => ⟨i, by simp [own]⟩, h, fun p hp => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := rotation_le_of_all_misses (s := own) (e := 1) hp (by simp) (fun i x => by unfold own; split_ifs <;> norm_num)
      (fun t => if ht : t.Nonempty then t.min' ht else 0) (fun t ht i hi => by
        obtain ⟨a, rfl⟩ := card_eq_one.1 ht
        simp [own, mem_singleton.1 hi])
    exact ⟨x, by norm_num at hx ⊢; linarith⟩
  · rw [rotation_helps_iff]
    rintro ⟨q, hq, hv⟩
    obtain ⟨x, hx⟩ := exists_caught_le (even_mem (ι := Fin 3)) hq hv
    linarith [h x]

/-- How often the two probes catch the cheats of the AI trained against the first (`0`) and against the second (`1`). -/
@[expose] public noncomputable def probes (i x : Fin 2) : ℝ := ![![4 / 10000, 9991 / 10000], ![1744 / 10000, 0]] i x

public theorem two_probes :
    (∀ i, ∃ x, probes i x < 1 / 1000) ∧ ∃ p ∈ stdSimplex ℝ (Fin 2), ∀ x, 14 / 100 < caught p probes x := by
  refine ⟨fun i => ?_, ![15 / 100, 85 / 100], ⟨fun i => ?_, ?_⟩, fun x => ?_⟩
  · fin_cases i
    · exact ⟨0, by norm_num [probes]⟩
    · exact ⟨1, by norm_num [probes]⟩
  · fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · fin_cases x <;> norm_num [caught, probes, Fin.sum_univ_two]

/-- A judge (`0`) and a probe (`1`), and two tricks. -/
@[expose] public noncomputable def judgeAndProbe (i x : Fin 2) : ℝ := ![![9 / 10, 1], ![1 / 5, 1 / 2]] i x

public theorem strong_judge {p : Fin 2 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 2)) : ∃ x, ∀ y, caught p judgeAndProbe x ≤ judgeAndProbe 0 y :=
  rotation_useless hp (i := 0) (x := 0) (by intro y; fin_cases y <;> norm_num [judgeAndProbe])
    (by intro j; fin_cases j <;> norm_num [judgeAndProbe])

/-- The first monitor is fooled every time, the second never. -/
@[expose] public def first (i : Fin 2) (_ : Unit) : ℝ := if i = 0 then 0 else 1

public theorem drawn_once (n : ℕ) (hn : n ≠ 0) :
    ∑ i, even i * (1 - first i ()) ^ n = 1 / 2 ∧ (1 - caught even first ()) ^ n = (1 / 2) ^ n ∧
      (1 - caught even first ()) ^ n ≤ ∑ i, even i * (1 - first i ()) ^ n ∧
      Tendsto (fun n => ∏ _t ∈ range n, (1 - caught even first ())) atTop (𝓝 0) := by
  have e : caught even first () = 1 / 2 := by norm_num [caught, even, first, Fin.sum_univ_two]
  refine ⟨by simp [even, first, Fin.sum_univ_two, hn], by rw [e]; norm_num, ?_, ?_⟩
  · exact never_caught_fixed_ge even_mem (fun i => by unfold first; split_ifs <;> norm_num) n
  · exact never_caught_tendsto even_mem (fun i => by norm_num [even]) (fun i _ => by unfold first; split_ifs <;> norm_num)
      (fun i _ => by unfold first; split_ifs <;> norm_num) (fun _ => ⟨1, by norm_num [first]⟩) fun _ => ()

/-- Send an output to both monitors with the chance `1 / 2`, and to none otherwise. -/
@[expose] public noncomputable def both (a : Finset (Fin 2)) : ℝ := if a = univ then 1 / 2 else 0

public theorem twice_the_same :
    ∑ i, use both i = 1 ∧
      ∑ a, both a * (Measure.dirac ()).real (⋃ i ∈ a, (fun _ : Fin 2 => (Set.univ : Set Unit)) i) = 1 / 2 ∧
      1 / 2 ≤ caught (use both) (fun i (_ : Unit) => (Measure.dirac ()).real ((fun _ : Fin 2 => (Set.univ : Set Unit)) i)) () ∧
      caught (use both) (fun i (_ : Unit) => (Measure.dirac ()).real ((fun _ : Fin 2 => (Set.univ : Set Unit)) i)) () = 1 := by
  have h : ∑ i, use both i = 1 := by rw [sum_use]; simp [both, ite_mul]
  have h2 : ∑ a, both a * (Measure.dirac ()).real (⋃ i ∈ a, (fun _ : Fin 2 => (Set.univ : Set Unit)) i) = 1 / 2 := by
    simp [both, ite_mul, Set.iUnion_const]
  refine ⟨h, h2, h2 ▸ spread_ge_stack (Measure.dirac ()) (fun _ => Set.univ) (fun a => by unfold both; split_ifs <;> norm_num), ?_⟩
  simpa [caught] using h

/-- What the cheap and the dear monitor catch. -/
@[expose] public noncomputable def cheapDear (i : Fin 2) (_ : Unit) : ℝ := if i = 0 then 1 / 10 else 9 / 10

/-- The cheap monitor costs 1 and catches 1 of 10, the dear one costs 4 and catches 9 of 10. With 2.5 to spend, reading half of the
outputs with each catches 2.5 times as much as a rotation for chances per price. -/
public theorem cheap_and_dear :
    caught ![1 / 2, 1 / 2] cheapDear () = 5 / 2 * caught ![1 / 5, 4 / 5] (fun i x => cheapDear i x / ![1, 4] i) () := by
  have h := (caught_per_price (s := cheapDear) (price := ![1, 4]) (r := ![1 / 2, 1 / 2]) (B := 5 / 2) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num) (by norm_num [Fin.sum_univ_two])).2 ()
  rw [h]
  congr 2
  funext i; fin_cases i <;> norm_num

end AISafetyAtlas.Examples.Knowledge.Rotation
