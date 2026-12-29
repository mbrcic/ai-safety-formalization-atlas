module

public import AISafetyAtlas.Knowledge.MeasuredRates
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

import Mathlib.Tactic

/-!
# What two failure rates show, in numbers

Two layers fail at 10 and 20 percent. A case says which of them fail.

* `both_at_most` -- both fail together in at most 10 percent of cases: a price list with the price 1 for the first layer.
* `both_with_limits` -- the same if the rates are known up to limits.
* `a_price_list` -- there is a price list for each larger number, by the general theorem.
* `the_worst_law` -- some law with these rates has the greatest chance.
* `either_is_settled` -- if the rate of both is measured too, the chance that any fails is settled.
* `both_is_not_settled` -- from the two rates alone, the chance that both fail is not.
-/

namespace AISafetyAtlas.Examples.Knowledge.MeasuredRates

open AISafetyAtlas.Knowledge.MeasuredRates

/-- Layer `i` fails. -/
@[expose] public def layer (i : Bool) (ω : Bool × Bool) : ℝ := if (if i then ω.1 else ω.2) then 1 else 0

/-- Both fail. -/
@[expose] public def both (ω : Bool × Bool) : ℝ := if ω.1 && ω.2 then 1 else 0

/-- The rates: 10 percent for the first layer and 20 for the second. -/
@[expose] public noncomputable def rates (i : Bool) : ℝ := if i then 1 / 10 else 1 / 5

/-- **Both fail in at most 10 percent of cases.** -/
public theorem both_at_most {w : Bool × Bool → ℝ} (h : Fits w layer rates) : mean w both ≤ 1 / 10 := by
  have := mean_le_price h (g := both) (a := 0) (b := fun i => if i then 1 else 0) (by rintro ⟨_ | _, _ | _⟩ <;> simp [both, layer])
  simpa [rates] using this

/-- **The same with limits.** If the first layer fails in 8 to 12 percent of cases and the second in at most 25, both fail in at most 12. -/
public theorem both_with_limits {w : Bool × Bool → ℝ} (w0 : ∀ ω, 0 ≤ w ω) (w1 : ∑ ω, w ω = 1) (low : 2 / 25 ≤ mean w (layer true)) (low' : 0 ≤ mean w (layer false))
    (high : mean w (layer true) ≤ 3 / 25) (high' : mean w (layer false) ≤ 1 / 4) : mean w both ≤ 3 / 25 := by
  have := mean_le_price_between (g := both) (f := layer) w0 w1 (lo := fun i => if i then 2 / 25 else 0) (hi := fun i => if i then 3 / 25 else 1 / 4) (a := 0)
    (up := fun i => if i then 1 else 0) (down := fun _ => 0) (by intro i; cases i <;> simp only [if_true, Bool.false_eq_true, if_false] <;> assumption)
    (by intro i; cases i <;> simp only [if_true, Bool.false_eq_true, if_false] <;> assumption) (by intro i; cases i <;> simp) (by simp)
    (by rintro ⟨_ | _, _ | _⟩ <;> simp [both, layer])
  simpa using this

private theorem fits : ∃ w, Fits w layer rates := by
  refine ⟨fun ω => (if ω.1 then 1 / 10 else 9 / 10) * if ω.2 then 1 / 5 else 4 / 5, ?_, ?_, ?_⟩
  · rintro ⟨_ | _, _ | _⟩ <;> norm_num
  · simp [Fintype.sum_prod_type]; norm_num
  · intro i; cases i <;> simp [mean, layer, rates, Fintype.sum_prod_type] <;> norm_num

/-- **A price list for 11 percent,** from the general theorem. -/
public theorem a_price_list : ∃ (a : ℝ) (b : Bool → ℝ), (∀ ω, both ω ≤ a + ∑ i, b i * layer i ω) ∧ a + ∑ i, b i * rates i < 11 / 100 :=
  exists_price fits fun _ h => (both_at_most h).trans_lt (by norm_num)

/-- **Some law is the worst.** -/
public theorem the_worst_law : ∃ w, Fits w layer rates ∧ ∀ w', Fits w' layer rates → mean w' both ≤ mean w both := exists_greatest both fits

/-- **Whether any layer fails is settled** by the two rates and the rate of both. -/
public theorem either_is_settled {w w' : Bool × Bool → ℝ} (p : ∀ ω, 0 < w ω) (p' : ∀ ω, 0 < w' ω) (h : ∑ ω, w ω = 1) (h' : ∑ ω, w' ω = 1)
    (rates : ∀ o : Option Bool, mean w (o.elim both layer) = mean w' (o.elim both layer)) :
    mean w (fun ω => if ω.1 || ω.2 then 1 else 0) = mean w' fun ω => if ω.1 || ω.2 then 1 else 0 :=
  (determined_iff _ fun o : Option Bool => o.elim both layer).2 ⟨0, fun o => o.elim (-1) fun _ => 1, by
    rintro ⟨_ | _, _ | _⟩ <;> norm_num [both, layer, Fintype.sum_option]⟩ w w' p p' h h' rates

/-- **Whether both fail is not settled** by the two rates. -/
public theorem both_is_not_settled : ∃ w w' : Bool × Bool → ℝ, (∀ ω, 0 < w ω) ∧ (∀ ω, 0 < w' ω) ∧ ∑ ω, w ω = 1 ∧ ∑ ω, w' ω = 1 ∧
    (∀ i, mean w (layer i) = mean w' (layer i)) ∧ mean w both ≠ mean w' both := by
  by_contra no
  push Not at no
  obtain ⟨a, b, e⟩ := (determined_iff both layer).1 fun w w' p p' h h' r => no w w' p p' h h' r
  have h1 := e (true, true)
  have h2 := e (true, false)
  have h3 := e (false, true)
  have h4 := e (false, false)
  simp [both, layer] at h1 h2 h3 h4
  linarith

end AISafetyAtlas.Examples.Knowledge.MeasuredRates
