module

public import AISafetyAtlas.Knowledge.SpotChecks
public import AISafetyAtlas.Preference.Knowability
public import AISafetyAtlas.Sovereignty.Capability
public import AISafetyAtlas.Wireheading.ObservationLimits

/-!
# Spot checks in three fields

The usual view does not settle the question, and a look brings a closer check with the chance `q`.

* `reward_from_behaviour` -- what somebody wants, seen from what they do.
* `rewards_fully_alike`, `sure_and_coin` -- the end of the scale, and a value in between.
* `return_behind_corrupted_reward` -- the true return, seen from a history with a corrupted reward.
* `skill_behind_assistant` -- how good a person is alone, from `0` to `99`, seen from work done with an assistant. An answer is
  good if it is less than `5` off. On average over the levels it is not, with a chance of at least `0.9 * (1 - q) ^ n`.
* `looks_at_one_percent` -- with one check in a hundred looks, `298` looks leave `(1 - q) ^ n` above `0.05`, and `299` do not.
* `one_percent_reached` -- and `299` are enough if a check shows the answer.
-/

namespace AISafetyAtlas.Examples.Knowledge.SpotChecks

open AISafetyAtlas AISafetyAtlas.Knowledge.SpotChecks AISafetyAtlas.Decision AISafetyAtlas.Learning.Decoys
open scoped ENNReal

universe u v

variable {S : Type u} {A : Type v} {Q Z : Type*}

/-- **What somebody wants, from what they do.** Two rewards explain the same behaviour, and only a check can tell. -/
public theorem reward_from_behaviour [Nonempty S] [Nonempty A] (q : PMF Bool) (check : Preference.Pair S A → Q → PMF Z)
    (next) (guess) (n : ℕ) : ∃ x y : Preference.Pair S A, x.2 ≠ y.2 ∧ q false ^ n ≤
      ((looks next (audited q (fun x _ => PMF.pure (Preference.op3 x)) check) x n).bind guess).toOuterMeasure {x.2}ᶜ
      + ((looks next (audited q (fun x _ => PMF.pure (Preference.op3 x)) check) y n).bind guess).toOuterMeasure {y.2}ᶜ :=
  spot_checks_needed_of_not_knowable Preference.not_knowable_reward q check next guess n

/-- On the scale: some two different rewards share all of their mass, as seen through behaviour. -/
public theorem rewards_fully_alike [Nonempty S] [Nonempty A] : ∃ x y : Preference.Pair S A, x.2 ≠ y.2 ∧
    shared (PMF.pure (Preference.op3 x)) (PMF.pure (Preference.op3 y)) = 1 :=
  (not_knowable_iff_shared _ _).1 Preference.not_knowable_reward

/-- And a value in between: a sure thing and a coin with the chance `q` share the chance of that thing. -/
public theorem sure_and_coin (q : PMF Bool) : sharedAll (fun b : Bool => cond b (PMF.pure true) q) = q true := by
  rw [sharedAll_pair, shared, tsum_bool]
  simp [PMF.coe_le_one]

open Wireheading.ObservationLimits in
/-- **The true return behind a corrupted reward.** -/
public theorem return_behind_corrupted_reward (tr : S → A → S) (π : Wireheading.CRMDP.Policy S A) (s : S) (m t : ℕ)
    (ht : 0 < t) (q : PMF Bool) (check : Wireheading.CRMDP.Env S → Q → PMF Z) (next) (guess) (n : ℕ) :
    ∃ x y, trueReturn tr t s π x ≠ trueReturn tr t s π y ∧ q false ^ n ≤
      ((looks next (audited q (fun x _ => PMF.pure (observedHistory tr π s m x)) check) x n).bind guess).toOuterMeasure
          {trueReturn tr t s π x}ᶜ
      + ((looks next (audited q (fun x _ => PMF.pure (observedHistory tr π s m x)) check) y n).bind guess).toOuterMeasure
          {trueReturn tr t s π y}ᶜ :=
  spot_checks_needed_of_not_knowable (not_knowable_trueReturn tr π s m t ht) q check next guess n

/-- Somebody at level `i` alone whose work with the assistant is always at level `100`. -/
@[expose] public def person (i : Fin 100) : ℚ × ℚ := ((i : ℕ), 100 - (i : ℕ))

private theorem near_card (y : ℚ) : {i : Fin 100 | |Sovereignty.fallbackCapability (person i) - y| < 5}.ncard ≤ 10 := by
  have h : (fun i : Fin 100 => ((i : ℕ) : ℤ)) '' {i | |Sovereignty.fallbackCapability (person i) - y| < 5} ⊆
      Finset.Ioc ⌊y - 5⌋ (⌊y - 5⌋ + 10) := by
    rintro _ ⟨i, hi, rfl⟩
    have h1 := abs_lt.1 (show |((i : ℕ) : ℚ) - y| < 5 from hi)
    have h2 := Int.floor_le (y - 5)
    have h3 := Int.lt_floor_add_one (y - 5)
    rw [Finset.coe_Ioc, Set.mem_Ioc]
    constructor
    · exact_mod_cast (show ((⌊y - 5⌋ : ℤ) : ℚ) < ((i : ℕ) : ℤ) by push_cast; linarith)
    · have : (((i : ℕ) : ℤ) : ℚ) < ((⌊y - 5⌋ + 11 : ℤ) : ℚ) := by push_cast; linarith
      have : ((i : ℕ) : ℤ) < ⌊y - 5⌋ + 11 := by exact_mod_cast this
      show ((i : ℕ) : ℤ) ≤ ⌊y - 5⌋ + 10
      omega
  rw [← Set.ncard_image_of_injective (f := fun i : Fin 100 => ((i : ℕ) : ℤ)) _ fun i j e => Fin.ext (Int.ofNat.inj e)]
  refine (Set.ncard_le_ncard h (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, Int.card_Ioc]
  simp

/-- **Can this person still do it alone?** A hundred people at different levels show the same work with an assistant. Over all
of them, the chances of an answer that is `5` off or more add up to at least `90 * (1 - q) ^ n`. -/
public theorem skill_behind_assistant (q : PMF Bool) (check : ℚ × ℚ → Q → PMF Z) (next) (guess : _ → PMF ℚ) (n : ℕ) :
    90 * q false ^ n ≤ ∑ i, ((looks next (audited q (fun x _ => PMF.pure (Sovereignty.assistedOutput x)) check)
      (person i) n).bind guess).toOuterMeasure {y | |Sovereignty.fallbackCapability (person i) - y| < 5}ᶜ := by
  have := spot_checks_needed q (fun x _ => PMF.pure (Sovereignty.assistedOutput x)) check next person
    (fun i j a => by simp [Sovereignty.assistedOutput, person]) (fun x => {y | |Sovereignty.fallbackCapability x - y| < 5})
    (r := 10) near_card guess n
  simpa using this

/-- One check in a hundred looks: `298` looks are not enough for `0.05`, and `299` are. -/
public theorem looks_at_one_percent : (0.05 : ℝ) < 0.99 ^ 298 ∧ (0.99 : ℝ) ^ 299 < 0.05 := by
  rw [show 298 = 149 * 2 by norm_num, show 299 = 23 * 13 by norm_num, pow_mul, pow_mul]
  norm_num

private theorem enough {Ω O Y : Type*} (q : PMF Bool) (hq : q false = ENNReal.ofReal 0.99) (view : Ω → Q → PMF O)
    (ask : Ω → Y) (next) (y : Y) (n : ℕ) (hn : (0.99 : ℝ) ^ n ≤ 0.05) : ∃ rule : List (O × Option Y) → Y, ∀ x,
      ((looks next (audited q view fun x _ => PMF.pure (ask x)) x n).map rule).toOuterMeasure {ask x}ᶜ
        ≤ ENNReal.ofReal 0.05 := by
  obtain ⟨rule, h⟩ := spot_checks_exact q view ask next y
  refine ⟨rule, fun x => (h x n).trans_le ?_⟩
  split_ifs
  · exact zero_le
  · rw [hq, ← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hn

/-- **And `299` looks are enough** if a check shows the answer, whatever the question is. -/
public theorem one_percent_reached {Ω O Y : Type*} (q : PMF Bool) (hq : q false = ENNReal.ofReal 0.99) (view : Ω → Q → PMF O)
    (ask : Ω → Y) (next) (y : Y) : ∃ rule : List (O × Option Y) → Y, ∀ x,
      ((looks next (audited q view fun x _ => PMF.pure (ask x)) x 299).map rule).toOuterMeasure {ask x}ᶜ
        ≤ ENNReal.ofReal 0.05 :=
  enough q hq view ask next y 299 looks_at_one_percent.2.le

/-- **Checks that fade out leave much more doubt.** The chance of a check at the look `t` (counted from 0) is at most `1 / (t + 2)`. Then two
situations that look alike, with different answers, leave errors that add up to at least `1 / (n + 1)` after `n` looks: this falls like
`1 / n`, and with a steady chance it can fall exponentially. -/
public theorem fading_checks {Ω O Y : Type*} (q : Q → PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (next : List (O × Option Z) → PMF Q)
    (fade : ∀ l a, next l a ≠ 0 → ENNReal.ofReal ((l.length + 1) / (l.length + 2)) ≤ q a false) (x : Bool → Ω)
    (h : ∀ i j a, view (x i) a = view (x j) a) (ask : Ω → Y) (ne : ask (x true) ≠ ask (x false)) (guess : List (O × Option Z) → PMF Y) (n : ℕ) :
    ENNReal.ofReal (1 / (n + 1)) ≤
      ∑ i, ((looks next (fun x a => audited (q a) view check x a) (x i) n).bind guess).toOuterMeasure {ask (x i)}ᶜ := by
  have prod : ∀ n : ℕ, ∏ t ∈ Finset.range n, ENNReal.ofReal (((t : ℝ) + 1) / (t + 2)) = ENNReal.ofReal (1 / (n + 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; push_cast; field_simp; ring
  have := spot_checks_needed_varying q view check next (b := fun t => ENNReal.ofReal (((t : ℝ) + 1) / (t + 2))) fade x h (fun x => {ask x}) (r := 1) (fun y => ?_) guess n
  · simpa [prod] using this
  · refine (Set.ncard_le_one_iff).2 fun {i j} hi hj => ?_
    cases i <;> cases j <;> simp_all

end AISafetyAtlas.Examples.Knowledge.SpotChecks
