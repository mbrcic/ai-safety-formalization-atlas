module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# What a proved limit is worth when you decide what to pay for

A limit theorem says that some quantity cannot go below `L`. You hold something that achieves `U`.
Then `U - L` caps what further work can gain. This module says what that settles about paying for
more work, and what it leaves open.

**One purchase.** Its net gain `g` is unknown but lies in an interval `[a, b]`. `regret q g` is what
buying with probability `q` loses against the better choice.

* `saving_le_price` -- work that costs at least the gap `U - L` cannot pay for itself.
* `regret_zero_eq`, `regret_one_eq` -- if `b ≤ 0`, declining is right whatever the truth; if `0 ≤ a`,
  buying is.
* `min_le_max_regret` -- between the two, the interval does not decide: a plain yes or no is wrong by
  at least `min a⁻ b⁺` in one of the extreme cases. `regret_le_min` gives a choice that is never
  worse, and `next_step_minimax` is the case of one more step at price `c`: pay when the gap is above
  `2 * c`.
* `regret_mix_le`, `le_max_regret` -- choosing by a coin lowers this to `d * u / (d + u)` on
  `[-d, u]`, and no choice does better.

**When to stop.** Work goes on in steps at price `c`, at most `N` of them, and after each step you
see the current value and the proved limit.

* `timing_lower` -- every rule that decides from what it has seen loses at least
  `min (N * c) (U - L - c)⁺` against the best moment to stop, on some run.
* `timing_upper` -- the better of "stop now" and "go on to the end" never loses more.

So limits can rule a purchase out, but no rule that reads only values and limits can time the exit.

**What a test is worth.** Before a yes-or-no choice whose gain `Z` lies in `[-d, u]`, you may run a
test and choose after seeing the result.

* `setIntegral_sub_posPart_le` -- no test is worth more than `d * u / (d + u)`, for every
  probability law and every use of the result. A dearer test does not pay.

## Scope

The gain, the price and the limit are in one unit, and the work serves only this decision: a limit
may also be wanted for its own sake. `timing_lower` is about deterministic rules and compares with
the best moment seen afterwards. With a model of how progress comes, a rule can do better on average.
Nothing here says what `U` or `L` is for a real system.

## Provenance

The regret of one purchase is C. F. Manski, *Adaptive partial policy innovation: coping with
ambiguity through diversification*, cemmap working paper CWP10/08, 2008, equations (5), (6a) and
(6b), pages 9 and 10; his allocation `δ` is `q`, his `M(a)` is `a⁻` and his `M(b)` is `b⁺`.

The bound under `setIntegral_sub_posPart_le` integrates the chord of `z ↦ z⁺`, a case of
I. Klebanov, *Graph convex hull bounds as generalized Jensen inequalities*, Theorem 3.4. The largest
value of perfect information over all laws is the subject of Z. Drezner, *The Maximum Possible EVPI*,
INFORMS Transactions on Education 1(3), 2001, known here from its abstract only.

The module is adapted from the author's library `mbrcic/algodesign`, files `Bracket.lean`,
`Timing.lean` and `TestValue.lean`, there over the rationals and, for tests, for perfect tests with
finitely many outcomes. No printed source is cited for the statements about timing.
-/

open MeasureTheory Set

namespace AISafetyAtlas.Decision.BoundsAndBudgets

section Purchase

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a b g c d u q U L : K}

/-- What buying with probability `q` loses on average, against the better of buying and declining,
when buying would gain `g`. `q = 1` buys and `q = 0` declines. -/
@[expose] public def regret (q g : K) : K := q * g⁻ + (1 - q) * g⁺

/-- **The gap test.** If nothing can be better than `L`, then going from `U` to any reachable value
saves at most `U - L`, so work that costs at least that much cannot pay for itself. -/
public theorem saving_le_price {after : K} (h : L ≤ after) (hc : U - L ≤ c) : U - after ≤ c := by
  linarith

omit [IsStrictOrderedRing K] in
/-- If the gain cannot be positive, declining is right whatever the truth. -/
public theorem regret_zero_eq (hg : g ≤ b) (hb : b ≤ 0) : regret 0 g = 0 := by
  simp [regret, posPart_eq_zero.2 (hg.trans hb)]

/-- If the gain cannot be negative, buying is right whatever the truth. -/
public theorem regret_one_eq (hg : a ≤ g) (ha : 0 ≤ a) : regret 1 g = 0 := by
  simp [regret, negPart_eq_zero.2 (ha.trans hg)]

/-- On `[a, b]` the regret of `q` is at most the larger of `q * a⁻` and `(1 - q) * b⁺`: Manski's (6a)
and (6b). -/
public theorem regret_le (h0 : 0 ≤ q) (h1 : q ≤ 1) (hg : g ∈ Icc a b) :
    regret q g ≤ max (q * a⁻) ((1 - q) * b⁺) := by
  have h1' : 0 ≤ 1 - q := sub_nonneg.2 h1
  rcases le_total 0 g with h | h
  · refine le_max_of_le_right ?_
    rw [regret, negPart_eq_zero.2 h, mul_zero, zero_add]
    exact mul_le_mul_of_nonneg_left (posPart_mono hg.2) h1'
  · refine le_max_of_le_left ?_
    rw [regret, posPart_eq_zero.2 h, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (negPart_anti hg.1) h0

omit [IsStrictOrderedRing K] in
/-- **An interval that contains both signs does not decide.** A plain yes or no loses at least
`min a⁻ b⁺` when the gain is `a` or when it is `b`. -/
public theorem min_le_max_regret (hq : q = 0 ∨ q = 1) (a b : K) :
    min a⁻ b⁺ ≤ max (regret q a) (regret q b) := by
  rcases hq with rfl | rfl
  · exact (min_le_right _ _).trans (le_max_of_le_right (by simp [regret]))
  · exact (min_le_left _ _).trans (le_max_of_le_left (by simp [regret]))

/-- Buying exactly when the largest gain exceeds the largest loss never loses more than
`min a⁻ b⁺`. -/
public theorem regret_le_min (hg : g ∈ Icc a b) :
    regret (if -a < b then 1 else 0) g ≤ min a⁻ b⁺ := by
  have hneg : a⁻ = (-a)⁺ := rfl
  split_ifs with h
  · have : regret 1 g ≤ a⁻ := by simpa [regret] using negPart_anti hg.1
    exact le_min this (this.trans (hneg ▸ posPart_mono h.le))
  · have : regret 0 g ≤ b⁺ := by simpa [regret] using posPart_mono hg.2
    exact le_min (this.trans (hneg ▸ posPart_mono (not_lt.1 h))) this

/-- **One more step at price `c`, with current value `U` and limit `L`.** Every plain yes or no can
be wrong by `min c⁺ (U - L - c)⁺`, and paying exactly when the gap exceeds `2 * c` is never wrong by
more. -/
public theorem next_step_minimax (h : L ≤ U) (c : K) :
    (∀ q : K, q = 0 ∨ q = 1 → ∃ after ∈ Icc L U,
        min c⁺ (U - L - c)⁺ ≤ regret q (U - after - c)) ∧
      ∀ after ∈ Icc L U,
        regret (if 2 * c < U - L then 1 else 0) (U - after - c) ≤ min c⁺ (U - L - c)⁺ := by
  have hc : (-c)⁻ = c⁺ := by rw [negPart_neg]
  refine ⟨fun q hq => ?_, fun after ha => ?_⟩
  · have := min_le_max_regret hq (-c) (U - L - c)
    rw [hc] at this
    rcases le_total (regret q (-c)) (regret q (U - L - c)) with hle | hle
    · exact ⟨L, ⟨le_rfl, h⟩, this.trans (max_le hle le_rfl)⟩
    · exact ⟨U, ⟨h, le_rfl⟩, by simpa using this.trans (max_le le_rfl hle)⟩
  · have := regret_le_min (a := -c) (b := U - L - c) (g := U - after - c)
      ⟨by linarith [ha.2], by linarith [ha.1]⟩
    rw [hc] at this
    have hiff : (- -c < U - L - c) = (2 * c < U - L) :=
      propext ⟨fun h => by linarith, fun h => by linarith⟩
    simpa only [hiff] using this

/-- **Choosing by a coin.** On `[-d, u]`, buying with probability `u / (d + u)` never loses more than
`d * u / (d + u)` on average: Manski's (5). -/
public theorem regret_mix_le (hd : 0 < d) (hu : 0 < u) (hg : g ∈ Icc (-d) u) :
    regret (u / (d + u)) g ≤ d * u / (d + u) := by
  have hdu : 0 < d + u := add_pos hd hu
  refine (regret_le (by positivity) ((div_le_one hdu).2 (by linarith)) hg).trans (le_of_eq ?_)
  rw [negPart_neg, posPart_eq_self.2 hd.le, posPart_eq_self.2 hu.le,
    show (1 - u / (d + u)) * u = u / (d + u) * d by field_simp; ring, max_self]
  field_simp

/-- No probability of buying does better than `d * u / (d + u)` at both ends of `[-d, u]`. -/
public theorem le_max_regret (hd : 0 < d) (hu : 0 < u) (q : K) :
    d * u / (d + u) ≤ max (regret q (-d)) (regret q u) := by
  have e1 : regret q (-d) = q * d := by
    simp [regret, posPart_eq_self.2 hd.le, posPart_eq_zero.2 (neg_nonpos.2 hd.le)]
  have e2 : regret q u = (1 - q) * u := by
    simp [regret, posPart_eq_self.2 hu.le, negPart_eq_zero.2 hu.le]
  rw [e1, e2, div_le_iff₀ (add_pos hd hu)]
  rcases le_total (q * d) ((1 - q) * u) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end Purchase

section Timing

variable {K : Type*}

/-- A run of the work: the value `U t` in hand and the proved limit `L t` after `t` steps. -/
public structure Run (K : Type*) where
  /-- The value in hand after `t` steps. -/
  U : ℕ → K
  /-- The limit proved by then. -/
  L : ℕ → K

/-- What is seen after `t` steps: values and limits so far. -/
@[expose] public def Run.seen (r : Run K) (t : ℕ) : List (K × K) :=
  (List.range (t + 1)).map fun s => (r.U s, r.L s)

/-- A rule says, from what has been seen, whether to stop. -/
public abbrev Rule (K : Type*) := List (K × K) → Bool

/-- The rule may stop after `t` steps: it says so, or the `N` steps are used up. -/
@[expose] public def StopAt (N : ℕ) (rule : Rule K) (r : Run K) (t : ℕ) : Prop :=
  t = N ∨ rule (r.seen t) = true

/-- Whether a rule may stop can be decided. -/
public instance (N : ℕ) (rule : Rule K) (r : Run K) : DecidablePred (StopAt N rule r) := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

/-- The number of steps after which the rule stops. -/
@[expose] public def stopTime (N : ℕ) (rule : Rule K) (r : Run K) : ℕ :=
  Nat.find (⟨N, Or.inl rfl⟩ : ∃ t, StopAt N rule r t)

/-- A rule stops after at most `N` steps. -/
public theorem stopTime_le (N : ℕ) (rule : Rule K) (r : Run K) : stopTime N rule r ≤ N :=
  Nat.find_min' _ (Or.inl rfl)

/-- Two runs that look the same until the rule stops on one make it stop at the same step. -/
public theorem stopTime_congr {N : ℕ} {rule : Rule K} {r r' : Run K}
    (h : ∀ s ≤ stopTime N rule r, r'.U s = r.U s ∧ r'.L s = r.L s) :
    stopTime N rule r' = stopTime N rule r := by
  have key : ∀ m ≤ stopTime N rule r, (StopAt N rule r' m ↔ StopAt N rule r m) := by
    intro m hm
    have : r'.seen m = r.seen m := List.map_congr_left fun s hs => by
      obtain ⟨h1, h2⟩ := h s ((Nat.lt_succ_iff.1 (List.mem_range.1 hs)).trans hm)
      rw [h1, h2]
    simp only [StopAt, this]
  refine le_antisymm (Nat.find_min' _ ((key _ le_rfl).2 (Nat.find_spec _))) ?_
  by_contra hlt
  exact Nat.find_min _ (not_le.1 hlt) ((key _ (not_le.1 hlt).le).1 (Nat.find_spec _))

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {c : K}

/-- The value in hand never gets worse, and no value beats the limit known at the start. -/
public structure Run.Sound (r : Run K) : Prop where
  /-- The value in hand never gets worse. -/
  antitone : Antitone r.U
  /-- No value beats the limit known at the start. -/
  limit_le : ∀ t, r.L 0 ≤ r.U t

/-- The value in hand after `t` steps plus what they cost. -/
@[expose] public def totalCost (c : K) (r : Run K) (t : ℕ) : K := r.U t + t * c

/-- The better of stopping now and going on to the end, chosen from the horizon, the price and the
gap `G` at the start. -/
@[expose] public def bestFixedRule (N : ℕ) (c G : K) : Rule K := fun _ => decide ((G - c)⁺ < N * c)

/-- Stopping at once or going on to the end, whichever risks less, loses at most
`min (N * c) (U - L - c)⁺` against every other moment to stop. -/
public theorem timing_upper (hc : 0 ≤ c) {r : Run K} (h : r.Sound) {N s : ℕ} (hs : s ≤ N) :
    totalCost c r (stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r) - totalCost c r s
      ≤ min (N * c) (r.U 0 - r.L 0 - c)⁺ := by
  by_cases hlt : (r.U 0 - r.L 0 - c)⁺ < N * c
  · have h0 : stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r = 0 :=
      (Nat.find_eq_zero _).2 (Or.inr (by simp [bestFixedRule, hlt]))
    rw [h0, min_eq_right hlt.le]
    rcases s.eq_zero_or_pos with rfl | hs0
    · simp [posPart_nonneg]
    · have h2 : c ≤ s * c := le_mul_of_one_le_left hc (by exact_mod_cast hs0)
      have := le_posPart (r.U 0 - r.L 0 - c)
      have := h.limit_le s
      simp only [totalCost, Nat.cast_zero, zero_mul, add_zero]
      linarith
  · have hN : stopTime N (bestFixedRule N c (r.U 0 - r.L 0)) r = N :=
      (Nat.find_eq_iff _).2 ⟨Or.inl rfl, fun m hm hstop => by
        rcases hstop with he | ht
        · exact hm.ne he
        · simp [bestFixedRule, hlt] at ht⟩
    rw [hN, min_eq_left (not_lt.1 hlt)]
    have := h.antitone hs
    have : 0 ≤ (s : K) * c := mul_nonneg (Nat.cast_nonneg s) hc
    simp only [totalCost]
    linarith

/-- **Limits do not tell you when to stop.** For every rule that decides from the values and limits
seen so far, there is a run that starts at value `U`, with the same true limit `L` at every step,
on which the rule loses at least `min (N * c) (U - L - c)⁺` against the best moment to stop: either
nothing ever improves and the rule goes on to the end, or it stops one step before the whole gap
closes. -/
public theorem timing_lower {U L : K} (h : L ≤ U) (N : ℕ) (rule : Rule K) :
    ∃ r : Run K, r.Sound ∧ r.U 0 = U ∧ (∀ t, r.L t = L) ∧ ∃ s ≤ N,
      min (N * c) (U - L - c)⁺ ≤ totalCost c r (stopTime N rule r) - totalCost c r s := by
  let flat : Run K := ⟨fun _ => U, fun _ => L⟩
  rcases (stopTime_le N rule flat).lt_or_eq with hlt | heq
  · let τ := stopTime N rule flat
    let jump : Run K := ⟨fun t => if t ≤ τ then U else L, fun _ => L⟩
    have hsame : stopTime N rule jump = τ :=
      stopTime_congr fun s hs => ⟨if_pos hs, rfl⟩
    refine ⟨jump, ⟨fun i j hij => ?_, fun t => ?_⟩, by simp [jump], fun _ => rfl, ?_⟩
    · simp only [jump]
      split_ifs <;> first | exact le_rfl | exact h | omega
    · simp only [jump]; split_ifs <;> simp [h]
    rw [hsame]
    rcases le_total 0 (U - L - c) with hg | hg
    · refine ⟨τ + 1, hlt, (min_le_right _ _).trans ?_⟩
      rw [posPart_eq_self.2 hg]
      simp only [totalCost, jump, le_refl, if_true, Nat.cast_add, Nat.cast_one,
        if_neg (Nat.not_succ_le_self τ)]
      linarith
    · refine ⟨τ, hlt.le, (min_le_right _ _).trans ?_⟩
      simp [posPart_eq_zero.2 hg]
  · refine ⟨flat, ⟨fun _ _ _ => le_rfl, fun _ => h⟩, rfl, fun _ => rfl, 0, N.zero_le,
      (min_le_left _ _).trans ?_⟩
    rw [heq]
    simp [totalCost, flat]

end Timing

section Test

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ}
  {d u : ℝ}

/-- Knowing the gain `Z` before a yes-or-no choice is worth at most `d * u / (d + u)` when `Z` lies
in `[-d, u]`, whatever its law. -/
public theorem integral_posPart_sub_le (hd : 0 < d) (hu : 0 < u) (hZ : AEStronglyMeasurable Z μ)
    (hb : ∀ᵐ ω ∂μ, Z ω ∈ Icc (-d) u) :
    ∫ ω, (Z ω)⁺ ∂μ - (∫ ω, Z ω ∂μ)⁺ ≤ d * u / (d + u) := by
  have hdu : 0 < d + u := add_pos hd hu
  have hi : Integrable Z μ := Integrable.of_mem_Icc _ _ hZ.aemeasurable hb
  have hchord : ∫ ω, (Z ω)⁺ ∂μ ≤ ∫ ω, u / (d + u) * (Z ω + d) ∂μ := by
    refine integral_mono_ae hi.pos_part ((hi.add (integrable_const d)).const_mul _) ?_
    filter_upwards [hb] with ω hω
    change (Z ω)⁺ ≤ u / (d + u) * (Z ω + d)
    rw [div_mul_eq_mul_div, le_div_iff₀ hdu]
    rcases le_total 0 (Z ω) with h | h
    · rw [posPart_eq_self.2 h]; nlinarith [hω.2]
    · rw [posPart_eq_zero.2 h]; nlinarith [hω.1]
  rw [integral_const_mul, integral_add hi (integrable_const d), integral_const] at hchord
  simp only [probReal_univ, one_smul] at hchord
  rw [div_mul_eq_mul_div, le_div_iff₀ hdu] at hchord
  rw [le_div_iff₀ hdu]
  rcases le_total 0 (∫ ω, Z ω ∂μ) with h | h
  · rw [posPart_eq_self.2 h]; nlinarith
  · rw [posPart_eq_zero.2 h]; nlinarith

/-- **No test is worth more than `d * u / (d + u)` before a yes-or-no choice.** `s` is the event on
which you say yes after the test, however good the test and however you use it. Without the test you
get `(∫ Z)⁺`, by saying yes or no once and for all. -/
public theorem setIntegral_sub_posPart_le (hd : 0 < d) (hu : 0 < u)
    (hZ : AEStronglyMeasurable Z μ) (hb : ∀ᵐ ω ∂μ, Z ω ∈ Icc (-d) u) (s : Set Ω) :
    ∫ ω in s, Z ω ∂μ - (∫ ω, Z ω ∂μ)⁺ ≤ d * u / (d + u) := by
  have hi : Integrable Z μ := Integrable.of_mem_Icc _ _ hZ.aemeasurable hb
  have h1 : ∫ ω in s, Z ω ∂μ ≤ ∫ ω in s, (Z ω)⁺ ∂μ :=
    integral_mono hi.integrableOn hi.pos_part.integrableOn fun ω => le_posPart _
  have h2 : ∫ ω in s, (Z ω)⁺ ∂μ ≤ ∫ ω, (Z ω)⁺ ∂μ :=
    setIntegral_le_integral hi.pos_part (ae_of_all _ fun ω => posPart_nonneg _)
  linarith [integral_posPart_sub_le hd hu hZ hb]

end Test

end AISafetyAtlas.Decision.BoundsAndBudgets
