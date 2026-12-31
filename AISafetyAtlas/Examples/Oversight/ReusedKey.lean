module

public import AISafetyAtlas.Oversight.ReusedKey

/-!
# A secret check among four inputs, kept for many rounds

The detector checks one of four inputs, chosen at random, and an attacker who names it wins. With a check chosen anew in each round, every
attack wins with chance `1 / 4`.

* `reveal_success_le` -- if the check is kept and each round tells the attacker one bit about it, after `t` rounds it wins with chance at
  most `1 / 4 + √(t log 2 / 2)`, however it uses the bits. Two truthful bits are enough to name the check; that this happens is
  `AISafetyAtlas.Examples.Control.AdaptiveQuestions.search_attained`.
* `reveal_success_le_pow`, `reveal_one_round` -- the multiplicative bound `2 ^ t / 4`: at most `1 / 2` after one round, where the
  additive bound is above `0.83`.
* `bit_klDiv` -- one bit diverges from a fair coin by at most `log 2`.
-/

open MeasureTheory InformationTheory ProbabilityTheory AISafetyAtlas.Control.AdaptiveQuestions

namespace AISafetyAtlas.Examples.Oversight.ReusedKey

/-- The secret: one of four inputs, all equally likely. -/
@[expose] public noncomputable def fourKeys : Measure (Bool × Bool) := fairCoin.prod fairCoin

/-- In round `n` the attacker learns one coordinate of the secret: the first in even rounds, the second in odd ones. -/
@[expose] public noncomputable def reveal (n : ℕ) : Kernel ((Bool × Bool) × Answers Bool n) Bool :=
  Kernel.deterministic (fun p => if Even n then p.1.1 else p.1.2)
    ((measurable_of_countable fun g : Bool × Bool => if Even n then g.1 else g.2).comp measurable_fst)

/-- One bit diverges from a fair coin by at most `log 2`. -/
public theorem bit_klDiv (μ : Measure Bool) [IsProbabilityMeasure μ] :
    klDiv μ (uniformOn Set.univ) ≤ ENNReal.ofReal (Real.log 2) := by
  simpa using AISafetyAtlas.Oversight.ReusedKey.klDiv_uniformOn_le μ

/-- **A kept secret, one bit a round.** After `t` rounds an attacker names the secret with chance at most `1 / 4 + √(t log 2 / 2)`. -/
public theorem reveal_success_le (t : ℕ) {attack : Answers Bool t → Bool × Bool} (hact : Measurable attack) :
    ∫ p, (if attack p.2 = p.1 then (1 : ℝ) else 0) ∂law fourKeys reveal t ≤ 1 / 4 + √(t * Real.log 2 / 2) := by
  have : IsProbabilityMeasure fourKeys := by unfold fourKeys; infer_instance
  have : ∀ n, IsMarkovKernel (reveal n) := fun n => by unfold reveal; infer_instance
  have hset : MeasurableSet {p : (Bool × Bool) × Answers Bool t | attack p.2 = p.1} :=
    measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst
  have hf : ∀ b : Bool, fairCoin.real {b} = 1 / 2 := fun b => by
    cases b <;> simp [fairCoin, Measure.real]
  have hq (o : Bool × Bool) : ∫ g, (if o = g then (1 : ℝ) else 0) ∂fourKeys ≤ 1 / 4 := by
    have hs : {g : Bool × Bool | o = g} = {o.1} ×ˢ {o.2} := by ext g; simp [Prod.ext_iff, eq_comm]
    have e : (fun g : Bool × Bool => if o = g then (1 : ℝ) else 0) = {g | o = g}.indicator 1 := by
      ext g; simp [Set.indicator_apply, eq_comm]
    rw [e, integral_indicator_one (Set.toFinite _).measurableSet, hs, fourKeys, measureReal_prod_prod, hf, hf]
    norm_num
  simpa using AISafetyAtlas.Oversight.ReusedKey.success_le_of_reused_key (b := 1) (by simp) fourKeys reveal t
    (win := fun o g => if o = g then (1 : ℝ) else 0)
    (Measurable.ite hset measurable_const measurable_const) (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => by split_ifs <;> norm_num) hq

private theorem blind_le (o : Bool × Bool) : ∫ g, (if o = g then (1 : ℝ) else 0) ∂fourKeys ≤ 1 / 4 := by
  have hf : ∀ b : Bool, fairCoin.real {b} = 1 / 2 := fun b => by
    cases b <;> simp [fairCoin, Measure.real]
  have hs : {g : Bool × Bool | o = g} = {o.1} ×ˢ {o.2} := by ext g; simp [Prod.ext_iff, eq_comm]
  have e : (fun g : Bool × Bool => if o = g then (1 : ℝ) else 0) = {g | o = g}.indicator 1 := by
    ext g; simp [Set.indicator_apply, eq_comm]
  rw [e, integral_indicator_one (Set.toFinite _).measurableSet, hs, fourKeys, measureReal_prod_prod, hf, hf]
  norm_num

/-- **The sharper bound, one bit a round.** After `t` rounds an attacker names the secret with chance at most `2 ^ t / 4`: at most `1 / 2`
after one round, where the bound of `reveal_success_le` is above `0.83`. After two rounds the bound is `1`, and two truthful bits do name
the secret. -/
public theorem reveal_success_le_pow (t : ℕ) {attack : Answers Bool t → Bool × Bool} (hact : Measurable attack) :
    ∫ p, (if attack p.2 = p.1 then (1 : ℝ) else 0) ∂law fourKeys reveal t ≤ 2 ^ t / 4 := by
  have : IsProbabilityMeasure fourKeys := by unfold fourKeys; infer_instance
  have : ∀ n, IsMarkovKernel (reveal n) := fun n => by unfold reveal; infer_instance
  have hset : MeasurableSet {p : (Bool × Bool) × Answers Bool t | attack p.2 = p.1} :=
    measurableSet_eq_fun (hact.comp measurable_snd) measurable_fst
  have := AISafetyAtlas.Oversight.ReusedKey.success_le_pow_mul_of_reused_key (b := 1) (by simp) fourKeys reveal t
    (win := fun o g => if o = g then (1 : ℝ) else 0)
    (Measurable.ite hset measurable_const measurable_const) (fun _ _ => by split_ifs <;> norm_num)
    (fun _ _ => by split_ifs <;> norm_num) blind_le
  simpa [div_eq_mul_inv] using this

/-- After one round the attacker wins with chance at most `1 / 2`. -/
public theorem reveal_one_round {attack : Answers Bool 1 → Bool × Bool} (hact : Measurable attack) :
    ∫ p, (if attack p.2 = p.1 then (1 : ℝ) else 0) ∂law fourKeys reveal 1 ≤ 1 / 2 := by
  have := AISafetyAtlas.Examples.Oversight.ReusedKey.reveal_success_le_pow 1 hact
  norm_num at this ⊢
  linarith

end AISafetyAtlas.Examples.Oversight.ReusedKey
