module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# What measured rates show

Some rates are measured: how often a monitor flags, how often two layers fail together, how often two delegates disagree. The question is about another rate
that nobody measured: how much cheating is hidden, how often all layers fail, how often the human decides. What follows from the measured rates alone, if
nothing is known about how the events go together?

There are finitely many cases `ω`. The measured rates are the means of functions `f i`, with the values `c i`, and the question is the mean of `g`.

* `mean_le_price` -- **a price list is a proof.** If `g ω ≤ a + ∑ i, b i * f i ω` in each case, then the mean of `g` is at most `a + ∑ i, b i * c i`.
* `mean_le_price_between` -- the same if the rates are only known up to limits.
* `exists_price` -- **each true bound has such a proof.** If the mean of `g` is below `v` under all laws with the measured rates, then some price list shows it.
  So no cleverer argument from the same rates gives more, and a linear program finds the list.
* `exists_greatest` -- the largest mean is reached by a law with the measured rates.
* `determined_iff` -- **the rates settle the question, whatever their values are, exactly if `g` is a sum of a constant and multiples of the `f i`.** Otherwise there are two laws
  with the same rates and different means of `g`, both with a positive chance of every case. At extreme values, such as a rate of 0, rates can settle more.

`scripts/how_many_checks.py rates` finds the prices, and checks them case by case.

So before a safety argument uses rates, there are three outcomes to tell apart: the question is a sum of what was measured, a price list bounds it, or it needs
another measurement.

The bounds in `Oversight.LayerFailures`, `Oversight.WorstRisk`, `Knowledge.HumanVote` and `Knowledge.SecondMonitor` answer questions of this kind.

## Scope

* The rates, or their limits, are true. Limits from a sample hold only with the chance for which they were made.
* The cases are finitely many, and they are the possible patterns of all events in question, so their number can be exponential in the number of events.
* `exists_price` is strict: it gives a list for each `v` above the largest mean. That one list reaches the largest mean is not proved here.

## Provenance

This is the duality of linear programs, here from the separation of a point and a convex set. For chances of events the question is G. Boole's, T. Hailperin
(1965) writes it as a linear program, and B. de Finetti's fundamental theorem of probability is the same statement for bets. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.MeasuredRates

open Finset
open scoped Pointwise

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]

/-- The mean of `g` if case `ω` has the chance `w ω`. -/
@[expose] public def mean (w g : Ω → ℝ) : ℝ := ∑ ω, w ω * g ω

/-- `w` is a law of the cases, and gives each `f i` the measured mean `c i`. -/
public structure Fits (w : Ω → ℝ) (f : ι → Ω → ℝ) (c : ι → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1
  rate : ∀ i, mean w (f i) = c i

private theorem mean_price (w : Ω → ℝ) (f : ι → Ω → ℝ) (a : ℝ) (b : ι → ℝ) :
    mean w (fun ω => a + ∑ i, b i * f i ω) = a * ∑ ω, w ω + ∑ i, b i * mean w (f i) := by
  simp only [mean, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  congr 1
  · exact sum_congr rfl fun ω _ => mul_comm _ _
  · exact sum_congr rfl fun i _ => sum_congr rfl fun ω _ => by ring

/-- **A price list is a proof.** -/
public theorem mean_le_price {w g : Ω → ℝ} {f : ι → Ω → ℝ} {c : ι → ℝ} (h : Fits w f c) {a : ℝ} {b : ι → ℝ} (cover : ∀ ω, g ω ≤ a + ∑ i, b i * f i ω) :
    mean w g ≤ a + ∑ i, b i * c i := by
  calc mean w g ≤ mean w fun ω => a + ∑ i, b i * f i ω := sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (cover ω) (h.nonneg ω)
    _ = _ := by rw [mean_price, h.total, mul_one]; simp only [h.rate]

/-- **Rates with limits.** If each rate is only known to lie between `lo i` and `hi i`, use its upper limit for a price that is added and its lower limit for one that is taken off. -/
public theorem mean_le_price_between {w g : Ω → ℝ} {f : ι → Ω → ℝ} (w0 : ∀ ω, 0 ≤ w ω) (w1 : ∑ ω, w ω = 1) {lo hi : ι → ℝ} (low : ∀ i, lo i ≤ mean w (f i))
    (high : ∀ i, mean w (f i) ≤ hi i) {a : ℝ} {up down : ι → ℝ} (up0 : ∀ i, 0 ≤ up i) (down0 : ∀ i, 0 ≤ down i) (cover : ∀ ω, g ω ≤ a + ∑ i, (up i - down i) * f i ω) :
    mean w g ≤ a + ∑ i, (up i * hi i - down i * lo i) := by
  refine (mean_le_price ⟨w0, w1, fun i => rfl⟩ cover).trans (add_le_add le_rfl (sum_le_sum fun i _ => ?_))
  have h1 := mul_le_mul_of_nonneg_left (high i) (up0 i)
  have h2 := mul_le_mul_of_nonneg_left (low i) (down0 i)
  linarith

omit [Fintype ι] in
private theorem fits_iff (w : Ω → ℝ) (f : ι → Ω → ℝ) (c : ι → ℝ) : Fits w f c ↔ w ∈ stdSimplex ℝ Ω ∧ ∀ i, mean w (f i) = c i :=
  ⟨fun h => ⟨⟨h.nonneg, h.total⟩, h.rate⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

private theorem continuous_mean (g : Ω → ℝ) : Continuous fun w : Ω → ℝ => mean w g := by unfold mean; fun_prop

omit [Fintype ι] in
/-- **The largest mean is reached.** -/
public theorem exists_greatest (g : Ω → ℝ) {f : ι → Ω → ℝ} {c : ι → ℝ} (h : ∃ w, Fits w f c) :
    ∃ w, Fits w f c ∧ ∀ w', Fits w' f c → mean w' g ≤ mean w g := by
  have cpt : IsCompact {w | Fits w f c} := by
    have : {w | Fits w f c} = stdSimplex ℝ Ω ∩ ⋂ i, {w | mean w (f i) = c i} := by ext w; simp [fits_iff]
    rw [this]
    exact (isCompact_stdSimplex ℝ Ω).inter_right (isClosed_iInter fun i => isClosed_eq (continuous_mean _) continuous_const)
  obtain ⟨w, hw, m⟩ := cpt.exists_isMaxOn h (continuous_mean g).continuousOn
  exact ⟨w, hw, fun w' h' => m h'⟩

/-- **Each true bound has a price list.** If all laws with the measured rates give `g` a mean below `v`, some prices `a, b` show it. -/
public theorem exists_price {g : Ω → ℝ} {f : ι → Ω → ℝ} {c : ι → ℝ} (h : ∃ w, Fits w f c) {v : ℝ} (below : ∀ w, Fits w f c → mean w g < v) :
    ∃ (a : ℝ) (b : ι → ℝ), (∀ ω, g ω ≤ a + ∑ i, b i * f i ω) ∧ a + ∑ i, b i * c i < v := by
  classical
  -- the pairs of rates and means that some law has, and everything below them
  let T : (Ω → ℝ) → (ι → ℝ) × ℝ := fun w => (fun i => mean w (f i), mean w g)
  have lin : IsLinearMap ℝ T :=
    ⟨fun x y => by ext <;> simp [T, mean, add_mul, sum_add_distrib], fun r x => by ext <;> simp [T, mean, mul_sum, mul_assoc]⟩
  let K : Set ((ι → ℝ) × ℝ) := T '' stdSimplex ℝ Ω
  let D : Set ((ι → ℝ) × ℝ) := {p | p.1 = 0 ∧ p.2 ≤ 0}
  have cK : IsCompact K := (isCompact_stdSimplex ℝ Ω).image ((continuous_pi fun i => continuous_mean _).prodMk (continuous_mean g))
  have cD : IsClosed D := (isClosed_eq continuous_fst continuous_const).inter (isClosed_le continuous_snd continuous_const)
  have vK : Convex ℝ K := (convex_stdSimplex ℝ Ω).is_linear_image lin
  have vD : Convex ℝ D := by
    rintro x ⟨x1, x2⟩ y ⟨y1, y2⟩ a b ha hb _
    exact ⟨by simp [x1, y1], by simpa using add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha x2) (mul_nonpos_of_nonneg_of_nonpos hb y2)⟩
  have out : (c, v) ∉ K + D := by
    rintro ⟨_, ⟨w, hw, rfl⟩, d, ⟨d1, d2⟩, e⟩
    have e1 : ∀ i, mean w (f i) = c i := fun i => by have := congrFun (congrArg Prod.fst e) i; simpa [T, d1] using this
    have e2 : mean w g + d.2 = v := congrArg Prod.snd e
    linarith [below w ((fits_iff w f c).2 ⟨hw, e1⟩)]
  obtain ⟨φ, u, lt, gt⟩ := geometric_hahn_banach_closed_point (vK.add vD) (cD.add_left_of_isCompact cK) out
  let l : ι → ℝ := fun i => φ (Pi.single i 1, 0)
  let μ := φ (0, 1)
  have split (p : ι → ℝ) (t : ℝ) : φ (p, t) = ∑ i, p i * l i + t * μ := by
    have : ((p, t) : (ι → ℝ) × ℝ) = ∑ i, p i • ((Pi.single i 1 : ι → ℝ), (0 : ℝ)) + t • ((0 : ι → ℝ), (1 : ℝ)) := by
      ext j
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [this, map_add, map_sum, map_smul]; simp only [map_smul, smul_eq_mul]; rfl
  have pt (ω : Ω) (t : ℝ) (ht : t ≤ 0) : ∑ i, f i ω * l i + (g ω + t) * μ < u := by
    rw [← split]
    refine lt _ ⟨T (Pi.single ω 1), ⟨_, single_mem_stdSimplex ℝ ω, rfl⟩, (0, t), ⟨rfl, ht⟩, ?_⟩
    ext <;> simp [T, mean, Pi.single_apply]
  obtain ⟨w, hw⟩ := h
  have hv := below w hw
  have at_w : ∑ i, c i * l i + mean w g * μ < u := by
    rw [← split]
    refine lt _ ⟨T w, ⟨w, ((fits_iff w f c).1 hw).1, rfl⟩, 0, ⟨rfl, le_rfl⟩, ?_⟩
    ext <;> simp [T, hw.rate]
  rw [split] at gt
  have μ0 : 0 < μ := by nlinarith
  refine ⟨u / μ, fun i => -(l i / μ), fun ω => ?_, ?_⟩
  · have := pt ω 0 le_rfl
    have e : u / μ + ∑ i, -(l i / μ) * f i ω = (u - ∑ i, f i ω * l i) / μ := by
      rw [sub_div, sum_div, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1; exact sum_congr rfl fun i _ => by ring
    rw [e, le_div_iff₀ μ0]; linarith
  · have e : u / μ + ∑ i, -(l i / μ) * c i = (u - ∑ i, c i * l i) / μ := by
      rw [sub_div, sum_div, sub_eq_add_neg, ← sum_neg_distrib]
      congr 1; exact sum_congr rfl fun i _ => by ring
    rw [e, div_lt_iff₀ μ0]; linarith

/-- **When the rates settle the question.** Laws with the same means of all `f i` have the same mean of `g`, exactly if `g` is a constant plus multiples of
the `f i`. It is enough to ask this for laws that give every case a positive chance. -/
public theorem determined_iff [Nonempty Ω] (g : Ω → ℝ) (f : ι → Ω → ℝ) :
    (∀ w w' : Ω → ℝ, (∀ ω, 0 < w ω) → (∀ ω, 0 < w' ω) → ∑ ω, w ω = 1 → ∑ ω, w' ω = 1 → (∀ i, mean w (f i) = mean w' (f i)) → mean w g = mean w' g) ↔
      ∃ (a : ℝ) (b : ι → ℝ), ∀ ω, g ω = a + ∑ i, b i * f i ω := by
  classical
  constructor
  · intro same
    let S : Submodule ℝ (Ω → ℝ) := Submodule.span ℝ (Set.range fun o : Option ι => o.elim (fun _ => 1) f)
    have mem : g ∈ S := by
      by_contra no
      obtain ⟨φ, hφ, ker⟩ := Submodule.exists_le_ker_of_notMem no
      let d : Ω → ℝ := fun ω => φ (Pi.single ω 1)
      have φd (x : Ω → ℝ) : φ x = ∑ ω, d ω * x ω := by
        conv_lhs => rw [← Finset.univ_sum_single x]
        rw [map_sum]
        refine sum_congr rfl fun ω _ => ?_
        rw [show Pi.single ω (x ω) = x ω • (Pi.single ω 1 : Ω → ℝ) by rw [← Pi.single_smul]; simp, map_smul, smul_eq_mul, mul_comm]
      have d1 : ∑ ω, d ω = 0 := by
        have := ker (Submodule.subset_span ⟨none, rfl⟩)
        rw [LinearMap.mem_ker, φd] at this; simpa using this
      have df (i : ι) : ∑ ω, d ω * f i ω = 0 := by
        have := ker (Submodule.subset_span ⟨some i, rfl⟩)
        rw [LinearMap.mem_ker, φd] at this; simpa using this
      have n0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
      -- the even law, and the even law with a small push along `d`
      let s : ℝ := 1 + ∑ ω, |d ω|
      have s0 : 0 < s := by have : 0 ≤ ∑ ω, |d ω| := sum_nonneg fun ω _ => abs_nonneg _; simp only [s]; linarith
      let ε : ℝ := 1 / (Fintype.card Ω * s)
      have ε0 : 0 < ε := by positivity
      have small (ω : Ω) : 0 < 1 / (Fintype.card Ω : ℝ) + ε * d ω := by
        have a1 : |d ω| < s := by have := single_le_sum (fun ω _ => abs_nonneg (d ω)) (mem_univ ω); simp only [s]; linarith
        have a2 : ε * |d ω| < ε * s := mul_lt_mul_of_pos_left a1 ε0
        have a3 : ε * s = 1 / (Fintype.card Ω : ℝ) := by simp only [ε]; field_simp
        have a4 := neg_abs_le (d ω)
        nlinarith
      have push (x : Ω → ℝ) : mean (fun ω => 1 / (Fintype.card Ω : ℝ) + ε * d ω) x = mean (fun _ => 1 / (Fintype.card Ω : ℝ)) x + ε * ∑ ω, d ω * x ω := by
        simp only [mean, add_mul, sum_add_distrib, mul_sum, mul_assoc]
      have := same (fun ω => 1 / (Fintype.card Ω : ℝ) + ε * d ω) (fun _ => 1 / (Fintype.card Ω : ℝ)) small (fun _ => by positivity)
        (by rw [sum_add_distrib, ← mul_sum, d1]; simp [n0.ne']) (by simp [n0.ne']) fun i => by rw [push, df, mul_zero, add_zero]
      rw [push, add_eq_left, mul_eq_zero, ← φd] at this
      exact this.elim ε0.ne' hφ
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 mem
    refine ⟨b none, fun i => b (some i), fun ω => ?_⟩
    rw [← hb, Fintype.sum_option]; simp
  · rintro ⟨a, b, e⟩ w w' _ _ h h' rates
    have : g = fun ω => a + ∑ i, b i * f i ω := funext e
    rw [this, mean_price, mean_price, h, h']; simp only [rates]

end AISafetyAtlas.Knowledge.MeasuredRates
