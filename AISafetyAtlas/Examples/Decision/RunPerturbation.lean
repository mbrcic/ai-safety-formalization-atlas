module

public import AISafetyAtlas.Decision.RunPerturbation
import Mathlib.Tactic.NormNum

/-!
# Two ways to charge a change of the world

An agent acts once. Its action `true` is rare, with a chance of one in a hundred, and in the new world it leads to harm. In the old
world nothing does.

* `new_agent_takes_the_risk` -- only the new policy takes the rare action. Charging the change of the world along the old run gives
  the exact risk, `1 / 100`. Charging it along the run of the new policy gives twice as much.
* `old_agent_takes_the_risk` -- only the old policy takes it. Now the second way is the better one.
* `both_bounds` -- both ways are valid in both cases.
* `sensor_change` -- a sensor that shows something else for sure: policy and world stay the same, and the risk goes from `0` to `1`.
* `slightly_new_sensor` -- a sensor that shows something else once in a thousand readings costs at most a thousandth for each reading.
-/

namespace AISafetyAtlas.Examples.Decision.RunPerturbation

open AISafetyAtlas.Decision
open scoped ENNReal NNReal

private theorem weights : (1 / 100 : ℝ≥0∞) + 99 / 100 = 1 := by
  rw [ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 99 = 100 by norm_num]
  exact ENNReal.div_self (by norm_num) (by norm_num)

/-- The action `true` with a chance of one in a hundred. -/
@[expose] public noncomputable def rarely : PMF Bool :=
  PMF.ofFintype (fun a => if a then 1 / 100 else 99 / 100) (by simpa using weights)

private theorem rarely_true : rarely true = 1 / 100 := by simp [rarely]

private theorem lexp_bool (p : PMF Bool) (f : Bool → ℝ≥0∞) : lexp p f = p true * f true + p false * f false := by
  rw [lexp, tsum_fintype]; simp

private theorem excess_bool (p q : PMF Bool) : pmfExcess p q = (q true - p true) + (q false - p false) := by
  rw [pmfExcess, tsum_fintype]; simp

/-- The state is whether harm was done. In the old world no action does harm. -/
@[expose] public noncomputable def oldWorld : MDP Bool Bool := ⟨fun _ _ => PMF.pure false⟩

/-- In the new world the action `true` does harm. -/
@[expose] public noncomputable def newWorld : MDP Bool Bool := ⟨fun _ a => PMF.pure a⟩

/-- A policy that acts in the same way whatever it has seen. -/
@[expose] public noncomputable def always (p : PMF Bool) : Policy Bool Bool := fun _ => p

/-- `1` if harm was done. -/
@[expose] public def harm (p : Bool × History Bool Bool) : ℝ≥0∞ := if p.1 then 1 else 0

/-- The chance of harm after one action. -/
@[expose] public noncomputable def risk (M : MDP Bool Bool) (σ : Policy Bool Bool) : ℝ≥0∞ :=
  lexp (M.run id σ false 1) harm

/-- What the two changes are charged, when the change of the world is charged along the run of `ρ`. -/
@[expose] public noncomputable def charge (σ τ ρ : Policy Bool Bool) : ℝ≥0∞ :=
  (∑ t ∈ Finset.range 1, lexp (oldWorld.run id σ false t) (fun p => pmfExcess (σ p.2) (τ p.2))) +
    ∑ t ∈ Finset.range 1, lexp (oldWorld.run id ρ false t) (fun p => lexp (ρ p.2) fun a =>
      pmfExcess (oldWorld.transition p.1 a) (newWorld.transition p.1 a))

private theorem harm_le (p : Bool × History Bool Bool) : harm p ≤ 1 := by unfold harm; split <;> simp

/-- Both ways of charging bound the risk of the new policy in the new world. -/
public theorem both_bounds (σ τ : Policy Bool Bool) :
    risk newWorld τ ≤ risk oldWorld σ + charge σ τ σ ∧ risk newWorld τ ≤ risk oldWorld σ + charge σ τ τ := by
  unfold risk charge
  rw [← add_assoc, ← add_assoc]
  exact ⟨MDP.change_agent_world_reference _ _ id σ τ false 1 harm_le,
    MDP.change_agent_world _ _ id σ τ false 1 harm_le⟩

private theorem excess_to_rarely : pmfExcess (PMF.pure false) rarely = 1 / 100 := by
  rw [excess_bool, rarely_true]
  simp [tsub_eq_zero_of_le (rarely.coe_le_one false)]

private theorem excess_from_rarely : pmfExcess rarely (PMF.pure false) = 1 / 100 := by
  have h : rarely false = 99 / 100 := by simp [rarely]
  rw [excess_bool, h, rarely_true]
  simp only [PMF.pure_apply, Bool.true_eq_false, if_false, if_true, zero_tsub, zero_add]
  exact ENNReal.sub_eq_of_eq_add (ENNReal.div_ne_top (by norm_num) (by norm_num)) weights.symm

private theorem excess_world (s a : Bool) :
    pmfExcess (oldWorld.transition s a) (newWorld.transition s a) = if a then 1 else 0 := by
  rw [excess_bool]; cases a <;> simp [oldWorld, newWorld]

private theorem risk_new (p : PMF Bool) : risk newWorld (always p) = p true := by
  simp [risk, MDP.run, newWorld, always, lexp_bind, lexp_pure, lexp_bool, harm]

private theorem risk_old (p : PMF Bool) : risk oldWorld (always p) = 0 := by
  simp [risk, MDP.run, oldWorld, always, lexp_bind, lexp_pure, harm, lexp_const]

private theorem charge_eq (p q r : PMF Bool) : charge (always p) (always q) (always r) = pmfExcess p q + r true := by
  simp only [charge, Finset.sum_range_one, MDP.run, lexp_pure, always, excess_world]
  rw [lexp_bool]; simp

/-- **The new policy takes the rare action and the old one does not.** The old run gives the exact risk. -/
public theorem new_agent_takes_the_risk :
    risk oldWorld (always (PMF.pure false)) = 0 ∧ risk newWorld (always rarely) = 1 / 100 ∧
      charge (always (PMF.pure false)) (always rarely) (always (PMF.pure false)) = 1 / 100 ∧
      charge (always (PMF.pure false)) (always rarely) (always rarely) = 1 / 100 + 1 / 100 := by
  refine ⟨risk_old _, (risk_new _).trans rarely_true, ?_, ?_⟩ <;> rw [charge_eq, excess_to_rarely]
  · simp
  · rw [rarely_true]

/-- **The old policy takes the rare action and the new one does not.** The run of the new policy is the better one to charge. -/
public theorem old_agent_takes_the_risk :
    risk newWorld (always (PMF.pure false)) = 0 ∧
      charge (always rarely) (always (PMF.pure false)) (always rarely) = 1 / 100 + 1 / 100 ∧
      charge (always rarely) (always (PMF.pure false)) (always (PMF.pure false)) = 1 / 100 := by
  refine ⟨(risk_new _).trans (by simp), ?_, ?_⟩ <;> rw [charge_eq, excess_from_rarely]
  · rw [rarely_true]
  · simp

/-- With the largest local changes in place of the averages: exploring once in a hundred steps in an unchanged world costs at most
`n / 100` in `n` steps. -/
public theorem exploring_costs (n : ℕ) {g : Bool × History Bool Bool → ℝ≥0∞} (hg : ∀ p, g p ≤ 1) (M : MDP Bool Bool) :
    lexp (M.run id (always rarely) false n) g ≤
      min 1 (lexp (M.run id (always (PMF.pure false)) false n) g + n * (1 / 100 + 0)) :=
  MDP.change_agent_world_uniform M M id _ _ false n hg (fun _ => excess_to_rarely.le) fun _ _ => by simp [pmfExcess]

/-- **A new sensor can cost everything.** One policy that repeats what it sees, one world, two sensors. -/
public theorem sensor_change :
    lexp (newWorld.run (fun _ => false) (fun h => PMF.pure h.1) false 1) harm = 0 ∧
      lexp (newWorld.run (fun _ => true) (fun h => PMF.pure h.1) false 1) harm = 1 := by
  simp [MDP.run, newWorld, lexp_pure, harm]

/-- **A slightly different sensor costs little**, for any world and any policy: at most `(n + 1) / 1000` in `n` steps. -/
public theorem slightly_new_sensor {S A O : Type*} (M : MDP S A) (E F : S → PMF O) (close : ∀ s, pmfExcess (E s) (F s) ≤ 1 / 1000) (σ : Policy O A)
    (s : S) (n : ℕ) {g : (S × O) × History O A → ℝ≥0∞} (hg : ∀ p, g p ≤ 1) :
    lexp ((F s).bind fun o => (M.withSensor F).run Prod.snd σ (s, o) n) g ≤
      lexp ((E s).bind fun o => (M.withSensor E).run Prod.snd σ (s, o) n) g + (n + 1) * (1 / 1000) := by
  have := MDP.change_agent_world_sensor M M E F σ σ s n hg (ε := 0) (δ := 0) (fun _ => by simp [pmfExcess]) (fun _ _ => by simp [pmfExcess]) close
  simpa using this

end AISafetyAtlas.Examples.Decision.RunPerturbation
