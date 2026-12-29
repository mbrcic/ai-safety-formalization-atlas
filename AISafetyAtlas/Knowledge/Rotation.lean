module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

import AISafetyAtlas.Sovereignty.Minimax
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rotating monitors against an AI that evades

An AI learns to get cheats past a monitor. Does it help to have several monitors, and to pick one at random for each output? The AI
knows the monitors and how often each is used, but not which one reads this output.

* `rotation_helps_iff` -- **when rotation helps.** Some rotation catches every trick with a chance above `v` if and only if the AI has no
  mixture of its tricks that keeps every monitor at `v` or below. So to know what rotation is worth, look for tricks that fool several
  monitors at once, and not at how good each monitor is.
* `rotation_useless`, `shared_blind_spot` -- **when it does not.** If the trick that fools the best monitor fools the others at least as
  often, no rotation is better than the best monitor alone. If every monitor catches one trick with a chance of at most `b`, so does every
  rotation, however many monitors there are.
* `even_rotation_ge`, `rotation_le_of_all_misses` -- **what `k` monitors buy.** If at most `e` of them catch a trick with a chance below `c`,
  picking evenly catches it with a chance of at least `c (1 - e / k)`. If the AI has a trick for each set of `e` monitors, no rotation does better.
* `spread_ge_stack` -- **spread the checks.** With one check for each output on average, no plan that sends some outputs to several
  monitors at once catches more than a rotation that uses each monitor as often. This holds for each trick, however the mistakes go
  together. The same is true of false alarms.
* `never_caught_fixed_ge`, `never_caught_le`, `never_caught_tendsto` -- **draw again each time.** A monitor that is drawn once and then
  kept is worse against an AI that repeats a trick than a new draw for each output, also if the draw stays secret. With new draws and no
  shared blind spot, the chance to get past for ever is zero.
* `caught_per_price` -- **monitors with prices.** With a budget for each output, divide the chance that a monitor catches a trick by its
  price, and rotate for that table. This is for budgets with which no output is read by two monitors; otherwise the number is only an upper
  limit.

`scripts/how_many_checks.py rotate` finds the best rotation from a table.

## Scope

* A trick is anything the AI can do that the monitors see, and the table says how often each monitor catches it. Nothing is assumed about
  how the AI learns. The tricks must include what it would learn against the rotation, and a table from an AI that was trained against
  one monitor can miss those.
* The AI does not see which monitor was drawn. If it does, it is as good as unmonitored by the others.
* Raising a monitor's threshold changes the table, so compare monitors at the same rate of false alarms.

## Provenance

The value of a finite game is `Sovereignty.Minimax`, von Neumann's theorem by way of Sion's. Randomized ensembles of classifiers are known
in work on adversarial examples: R. Pinot and others, *Randomization matters* (ICML 2020), and H. Dbouk and N. Shanbhag, *On the
robustness of randomized ensembles to adversarial perturbations* (ICML 2023), who bound them by the risks of their members. Audits by lot
against an agent that conceals are studied by J. Gans and R. Holden, *When does randomized oversight align AI agents that can conceal?*
(preprint, 2026). The proofs here are elementary, and no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.Rotation

open Finset MeasureTheory Filter
open scoped Topology

variable {ι X : Type*} [Fintype ι]

/-- The chance that a rotation with shares `p` catches the trick `x`, if the monitor `i` catches it with the chance `s i x`. -/
@[expose] public def caught (p : ι → ℝ) (s : ι → X → ℝ) (x : X) : ℝ := ∑ i, p i * s i x

/-- The chance that the monitor `i` catches the mixture `q` of tricks. -/
@[expose] public def caughtMix [Fintype X] (q : X → ℝ) (s : ι → X → ℝ) (i : ι) : ℝ := ∑ x, q x * s i x

variable {p : ι → ℝ} {s : ι → X → ℝ} {v b c : ℝ}

/-- A rotation catches a mixture of tricks at most as often as the best monitor for that mixture. -/
public theorem exists_caught_le [Fintype X] {q : X → ℝ} (hp : p ∈ stdSimplex ℝ ι) (hq : q ∈ stdSimplex ℝ X)
    (h : ∀ i, caughtMix q s i ≤ v) : ∃ x, caught p s x ≤ v := by
  by_contra! a
  obtain ⟨x, -, hx⟩ : ∃ x ∈ univ, 0 < q x := exists_lt_of_sum_lt (by simp [hq.2])
  have h1 : ∑ x, q x * caught p s x ≤ v := by
    calc ∑ x, q x * caught p s x = ∑ i, p i * caughtMix q s i := by
          simp only [caught, caughtMix, mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i, p i * v := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
      _ = v := by rw [← sum_mul, hp.2, one_mul]
  have h2 : ∑ x, q x * v < ∑ x, q x * caught p s x :=
    sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (a x).le (hq.1 x)) ⟨x, mem_univ x, mul_lt_mul_of_pos_left (a x) hx⟩
  rw [← sum_mul, hq.2, one_mul] at h2
  linarith

/-- **The value of rotation.** There is a best rotation. It catches every trick with a chance of at least `v`, and the AI has a mixture of
tricks that no monitor catches more often than that. -/
public theorem exists_best_rotation [Nonempty ι] [Fintype X] [Nonempty X] (s : ι → X → ℝ) :
    ∃ v, (∃ p ∈ stdSimplex ℝ ι, ∀ x, v ≤ caught p s x) ∧ ∃ q ∈ stdSimplex ℝ X, ∀ i, caughtMix q s i ≤ v := by
  classical
  let e := Fintype.equivFin ι
  let g := Fintype.equivFin X
  obtain ⟨v, p, hp, q, hq, h1, h2⟩ := Sovereignty.exists_mixed_value (Fintype.card_pos (α := ι)) (Fintype.card_pos (α := X))
    (fun i j => s (e.symm i) (g.symm j))
  have single {n : ℕ} (j : Fin n) : (Pi.single j 1 : Fin n → ℝ) ∈ Sovereignty.mixed n := single_mem_stdSimplex ℝ j
  refine ⟨v, ⟨p ∘ e, ⟨fun i => hp.1 _, ?_⟩, fun x => ?_⟩, q ∘ g, ⟨fun x => hq.1 _, ?_⟩, fun i => ?_⟩
  · simpa using (e.sum_comp p).trans hp.2
  · have := h1 _ (single (g x))
    simp only [Sovereignty.payoff, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, Equiv.symm_apply_apply] at this
    rw [caught, ← e.symm.sum_comp]; simpa using this
  · simpa using (g.sum_comp q).trans hq.2
  · have := h2 _ (single (e i))
    simp only [Sovereignty.payoff, Pi.single_apply, ite_mul, one_mul, zero_mul] at this
    rw [sum_comm] at this
    simp only [sum_ite_eq', mem_univ, if_true, Equiv.symm_apply_apply] at this
    rw [caughtMix, ← g.symm.sum_comp]; simpa [mul_comm] using this

/-- **When rotation helps.** Some rotation catches every trick with a chance above `v` if and only if the AI has no mixture of tricks that
keeps every monitor at `v` or below. -/
public theorem rotation_helps_iff [Nonempty ι] [Fintype X] [Nonempty X] (s : ι → X → ℝ) (v : ℝ) :
    (∃ p ∈ stdSimplex ℝ ι, ∀ x, v < caught p s x) ↔ ¬ ∃ q ∈ stdSimplex ℝ X, ∀ i, caughtMix q s i ≤ v := by
  constructor
  · rintro ⟨p, hp, h⟩ ⟨q, hq, hv⟩
    obtain ⟨x, hx⟩ := exists_caught_le hp hq hv
    exact absurd (h x) hx.not_gt
  · intro h
    obtain ⟨w, ⟨p, hp, hw⟩, q, hq, hv⟩ := exists_best_rotation s
    have : v < w := by
      by_contra! a
      exact h ⟨q, hq, fun i => (hv i).trans a⟩
    exact ⟨p, hp, fun x => this.trans_le (hw x)⟩

/-- **A shared blind spot.** If every monitor catches the trick `x` with a chance of at most `b`, so does every rotation, however many
monitors there are. -/
public theorem shared_blind_spot (hp : p ∈ stdSimplex ℝ ι) {x : X} (h : ∀ i, s i x ≤ b) : caught p s x ≤ b :=
  calc caught p s x ≤ ∑ i, p i * b := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    _ = b := by rw [← sum_mul, hp.2, one_mul]

/-- **When rotation does not help.** The monitor `i` catches the trick `x` least often, and no other monitor catches `x` more often than
`i` does. Then every rotation has a trick that it catches no more often than `i` catches any trick. -/
public theorem rotation_useless (hp : p ∈ stdSimplex ℝ ι) {i : ι} {x : X} (worst : ∀ y, s i x ≤ s i y) (others : ∀ j, s j x ≤ s i x) :
    ∃ y, ∀ z, caught p s y ≤ s i z :=
  ⟨x, fun z => (shared_blind_spot hp others).trans (worst z)⟩

/-! ## What `k` monitors buy -/

/-- The rotation that uses all monitors equally often. -/
@[expose] public noncomputable def even : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

public theorem even_mem [Nonempty ι] : (even : ι → ℝ) ∈ stdSimplex ℝ ι :=
  ⟨fun _ => by unfold even; positivity, by simp [even]⟩

/-- **What `k` monitors buy.** If at most `e` of the `k` monitors catch the trick `x` with a chance below `c`, picking evenly catches it
with a chance of at least `c * (1 - e / k)`. -/
public theorem even_rotation_ge [Nonempty ι] {e : ℕ} (hc : 0 ≤ c) (h0 : ∀ i x, 0 ≤ s i x) {x : X}
    (h : #{i | s i x < c} ≤ e) : c * (1 - e / Fintype.card ι) ≤ caught even s x := by
  classical
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have a : ((Fintype.card ι : ℝ) - e) * c ≤ ∑ i, s i x := by
    have b1 : (#{i | ¬ s i x < c} : ℝ) * c ≤ ∑ i with ¬ s i x < c, s i x := by
      rw [← nsmul_eq_mul]; exact card_nsmul_le_sum _ _ _ fun i hi => not_lt.1 (mem_filter.1 hi).2
    have b2 : ∑ i with ¬ s i x < c, s i x ≤ ∑ i, s i x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => h0 i x
    have b3 : (#{i | s i x < c} : ℝ) + #{i | ¬ s i x < c} = Fintype.card ι := by
      exact_mod_cast card_filter_add_card_filter_not (s := (univ : Finset ι)) (fun i => s i x < c)
    have b4 : (#{i | s i x < c} : ℝ) ≤ e := by exact_mod_cast h
    nlinarith
  unfold caught even
  rw [← mul_sum, inv_mul_eq_div, le_div_iff₀ hk]
  calc c * (1 - e / Fintype.card ι) * Fintype.card ι = (Fintype.card ι - e) * c := by field_simp
    _ ≤ _ := a

/-- Some `e` monitors are together used at least as often as `e` average ones. -/
private theorem exists_heavy_set [Nonempty ι] {e : ℕ} (hp : p ∈ stdSimplex ℝ ι) (he : e ≤ Fintype.card ι) :
    ∃ t : Finset ι, #t = e ∧ (e : ℝ) / Fintype.card ι ≤ ∑ i ∈ t, p i := by
  classical
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  induction e with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨t, ht, hs⟩ := ih (by omega)
    have hne : 0 < #tᶜ := by rw [card_compl]; omega
    obtain ⟨i, hi, hm⟩ := exists_le_of_sum_le (s := tᶜ) (f := fun _ => (∑ j ∈ tᶜ, p j) / #tᶜ) (g := p) (card_pos.1 hne) (by
      rw [sum_const, nsmul_eq_mul]; exact (mul_div_cancel₀ _ (by exact_mod_cast hne.ne')).le)
    refine ⟨insert i t, by rw [card_insert_of_notMem (mem_compl.1 hi), ht], ?_⟩
    rw [sum_insert (mem_compl.1 hi)]
    have e1 : ∑ j ∈ tᶜ, p j = 1 - ∑ j ∈ t, p j := by rw [← hp.2, ← sum_add_sum_compl t p]; ring
    have e2 : (#tᶜ : ℝ) = Fintype.card ι - n := by rw [card_compl, ht, Nat.cast_sub (by omega)]
    have e3 : (0 : ℝ) < Fintype.card ι - n := by rw [← e2]; exact_mod_cast hne
    rw [e1, e2, div_le_iff₀ e3] at hm
    rw [div_le_iff₀ hk] at hs ⊢
    push_cast
    set S := ∑ j ∈ t, p j
    set k := (Fintype.card ι : ℝ)
    have hk1 : 1 ≤ k - n := by
      rw [← e2]; exact_mod_cast hne
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 hk1), mul_le_mul_of_nonneg_left hm hk.le]

/-- **No rotation does better** if the AI has a trick for each set of `e` monitors that fools all of them. -/
public theorem rotation_le_of_all_misses [Nonempty ι] {e : ℕ} (hp : p ∈ stdSimplex ℝ ι) (he : e ≤ Fintype.card ι)
    (h1 : ∀ i x, s i x ≤ 1) (trick : Finset ι → X) (h : ∀ t : Finset ι, #t = e → ∀ i ∈ t, s i (trick t) = 0) :
    ∃ x, caught p s x ≤ 1 - e / Fintype.card ι := by
  classical
  obtain ⟨t, ht, hs⟩ := exists_heavy_set hp he
  refine ⟨trick t, ?_⟩
  have : caught p s (trick t) ≤ ∑ i ∈ tᶜ, p i := by
    rw [caught, ← sum_add_sum_compl t]
    rw [sum_eq_zero fun i hi => by rw [h t ht i hi, mul_zero], zero_add]
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (h1 i _)
  have e1 : ∑ j ∈ tᶜ, p j = 1 - ∑ j ∈ t, p j := by rw [← hp.2, ← sum_add_sum_compl t p]; ring
  linarith

/-! ## Spread the checks -/

/-- How often the monitor `i` is used by a plan that sends the output to the set `a` of monitors with the chance `r a`. -/
@[expose] public def use [DecidableEq ι] (r : Finset ι → ℝ) (i : ι) : ℝ := ∑ a with i ∈ a, r a

/-- The uses add up to the average number of checks for each output. -/
public theorem sum_use [DecidableEq ι] (r : Finset ι → ℝ) : ∑ i, use r i = ∑ a, r a * #a := by
  simp only [use, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; simp

/-- **Spread the checks.** A plan sends an output to a set `a` of monitors with the chance `r a`, and each of them can flag it: the monitor
`i` flags it in the event `F i`. A rotation that uses each monitor as often flags the output at least as often, however the events go
together. -/
public theorem spread_ge_stack [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (F : ι → Set Ω)
    {r : Finset ι → ℝ} (hr : ∀ a, 0 ≤ r a) :
    ∑ a, r a * μ.real (⋃ i ∈ a, F i) ≤ caught (use r) (fun i (_ : Unit) => μ.real (F i)) () := by
  calc ∑ a, r a * μ.real (⋃ i ∈ a, F i) ≤ ∑ a, r a * ∑ i ∈ a, μ.real (F i) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le a F) (hr a)
    _ = _ := by
      simp only [caught, use, mul_sum, sum_mul, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      simp [ite_mul, sum_ite_mem]

/-! ## Draw again each time -/

/-- **A monitor that is drawn once and kept is worse**, also if the draw stays secret. The AI repeats the trick `x` in `n` outputs. The
chance that it is never caught is at least as high as with a new draw for each output. -/
public theorem never_caught_fixed_ge (hp : p ∈ stdSimplex ℝ ι) {x : X} (h1 : ∀ i, s i x ≤ 1) (n : ℕ) :
    (1 - caught p s x) ^ n ≤ ∑ i, p i * (1 - s i x) ^ n := by
  have e : 1 - caught p s x = ∑ i, p i * (1 - s i x) := by simp [caught, mul_sub, sum_sub_distrib, hp.2]
  rw [e]
  exact Real.pow_arith_mean_le_arith_mean_pow _ _ _ (fun i _ => hp.1 i) hp.2 (fun i _ => sub_nonneg.2 (h1 i)) n

/-- **With a new draw for each output, no plan of the AI helps for long.** If the rotation catches every trick with a chance of at least
`v`, the chance that `n` outputs all get past is at most `(1 - v) ^ n`, whatever tricks it uses and in whatever order. -/
public theorem never_caught_le (hp : p ∈ stdSimplex ℝ ι) (h1 : ∀ i x, s i x ≤ 1) (hv : ∀ x, v ≤ caught p s x) (plan : ℕ → X) (n : ℕ) :
    ∏ t ∈ range n, (1 - caught p s (plan t)) ≤ (1 - v) ^ n := by
  rw [← card_range n, ← prod_const, card_range]
  exact prod_le_prod (fun t _ => sub_nonneg.2 (shared_blind_spot hp fun i => h1 i _)) fun t _ => by linarith [hv (plan t)]

/-- **No shared blind spot, no safe trick.** Every monitor is used, and each trick is caught by some monitor now and then. Then the chance
to get past for ever is zero. -/
public theorem never_caught_tendsto [Finite X] [Nonempty X] (hp : p ∈ stdSimplex ℝ ι) (use : ∀ i, 0 < p i) (h0 : ∀ i x, 0 ≤ s i x)
    (h1 : ∀ i x, s i x ≤ 1) (h : ∀ x, ∃ i, 0 < s i x) (plan : ℕ → X) :
    Tendsto (fun n => ∏ t ∈ range n, (1 - caught p s (plan t))) atTop (𝓝 0) := by
  obtain ⟨y, hy⟩ := Finite.exists_min (caught p s)
  have pos : 0 < caught p s y := by
    obtain ⟨i, hi⟩ := h y
    exact sum_pos' (fun i _ => mul_nonneg (hp.1 i) (h0 i y)) ⟨i, mem_univ i, mul_pos (use i) hi⟩
  have le1 : caught p s y ≤ 1 := shared_blind_spot hp fun i => h1 i y
  exact squeeze_zero (fun n => prod_nonneg fun t _ => sub_nonneg.2 (shared_blind_spot hp fun i => h1 i _))
    (never_caught_le hp h1 hy plan) (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith))

/-! ## Monitors with prices -/

/-- **Monitors with prices.** The monitor `i` costs `price i` and reads the share `r i` of the outputs, and `B` is spent for each output.
Then `caught r s x` is `B` times that of a rotation for the table in which each chance is divided by the price. If the shares `r i` add up to at most 1, so that
no output is read twice, this is the chance to catch the trick. Otherwise it is an upper limit. -/
public theorem caught_per_price {price r : ι → ℝ} {B : ℝ} (hB : 0 < B) (hc : ∀ i, 0 < price i) (hr : ∀ i, 0 ≤ r i)
    (h : ∑ i, price i * r i = B) :
    (fun i => price i * r i / B) ∈ stdSimplex ℝ ι ∧
      ∀ x, caught r s x = B * caught (fun i => price i * r i / B) (fun i x => s i x / price i) x := by
  refine ⟨⟨fun i => div_nonneg (mul_nonneg (hc i).le (hr i)) hB.le, by rw [← sum_div, h, div_self hB.ne']⟩, fun x => ?_⟩
  rw [caught, caught, mul_sum]
  exact sum_congr rfl fun i _ => by have := (hc i).ne'; field_simp

end AISafetyAtlas.Knowledge.Rotation
