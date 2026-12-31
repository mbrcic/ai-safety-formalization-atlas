module

public import AISafetyAtlas.Learning.CovariancePropagation
public import AISafetyAtlas.Learning.JointCumulants
public import Mathlib.Probability.Distributions.Gaussian.Real

import ELU.Probability.Moments.AllMoments
import Mathlib.Tactic

/-!
# Cumulant propagation

Algorithm 1 of Christiano, Neyman and Xu (2022), Appendix D.6. It estimates the joint cumulants of the wires of an arithmetic circuit on
Gaussian inputs, keeping only the tuples of wires in an argument `π` and taking every other cumulant as `0`. A tuple is a set of positions
`(k, j)`, wire `k` and copy `j`, so that one wire can appear several times; its tuple of wires is `wires`. At a new tuple the algorithm
expands its largest wire by the rule of its gate:

* a constant `c`: the cumulant is `c` alone and `0` with anything else;
* an input `z_i`: its mean is `0`, `κ(z_i, z_i) = 1`, and nothing else is kept;
* a sum `x_a + x_b`: `κ(x_a, rest) + κ(x_b, rest)`;
* a product `x_a x_b`: `κ(x_a, x_b, rest) + ∑ κ(x_a, part) κ(x_b, other part)` over the ways to split the rest in two.

Print's pseudocode writes `N = 1` and `N = 2` where the tuple's length `r` is meant, and `x_a` for the second factor of the product rule
where `x_b` is meant; the rules here are those of the text and of equation (4).

* `estimate` -- Algorithm 1 on a set of positions.
* `estimate_eq` -- **the update rules are those of the true cumulants**: for independent standard normal inputs, each read by one gate,
  the estimate of every tuple is its joint cumulant once every cumulant outside `π` is `0`.
* `estimate_univ` -- with every tuple kept, the estimate of a wire is its mean.
-/

namespace AISafetyAtlas.Learning.CumulantPropagation

open Finset MeasureTheory ProbabilityTheory
open AISafetyAtlas.Learning.CovariancePropagation AISafetyAtlas.Learning.JointCumulants

/-! ## Positions -/

/-- A measure of size that each rule of the algorithm lowers: `3` to the power of the wire, summed over the positions. -/
@[expose] public def weight (S : Finset (ℕ × ℕ)) : ℕ := ∑ p ∈ S, 3 ^ p.1

/-- The tuple of wires at a set of positions. -/
@[expose] public def wires (S : Finset (ℕ × ℕ)) : Multiset ℕ := S.val.map Prod.fst

/-- The largest wire at a set of positions. -/
@[expose] public def top (S : Finset (ℕ × ℕ)) : ℕ := S.sup Prod.fst

/-- A position of the largest wire. -/
@[expose] public noncomputable def topPos (S : Finset (ℕ × ℕ)) : ℕ × ℕ := by
  classical exact if h : ∃ p ∈ S, p.1 = top S then h.choose else (0, 0)

/-- A copy index not used in `R`. -/
@[expose] public def fresh (R : Finset (ℕ × ℕ)) : ℕ := R.sup Prod.snd + 1

private theorem topPos_spec {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) : topPos S ∈ S ∧ (topPos S).1 = top S := by
  have h : ∃ p ∈ S, p.1 = top S := by
    obtain ⟨p, hp, e⟩ := exists_mem_eq_sup S hS Prod.fst
    exact ⟨p, hp, e.symm⟩
  simp only [topPos, dif_pos h]
  exact h.choose_spec

private theorem le_top {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ S) : p.1 ≤ top S := le_sup (f := Prod.fst) hp

private theorem notMem_of_fresh_le {R : Finset (ℕ × ℕ)} (a : ℕ) {j : ℕ} (hj : fresh R ≤ j) : (a, j) ∉ R := fun h => by
  have := le_sup (f := Prod.snd) h
  simp only [fresh] at hj
  omega

private theorem weight_lt {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) {a : ℕ} (ha : a < top S) {T : Finset (ℕ × ℕ)}
    (hT : T ⊆ S.erase (topPos S)) {j : ℕ} (hj : fresh (S.erase (topPos S)) ≤ j) : weight (insert (a, j) T) < weight S := by
  have hx : (a, j) ∉ T := fun h => notMem_of_fresh_le a hj (hT h)
  have h1 : weight (insert (a, j) T) = 3 ^ a + weight T := sum_insert hx
  have h2 : weight T ≤ weight (S.erase (topPos S)) := sum_le_sum_of_subset hT
  have h3 : weight S = 3 ^ (topPos S).1 + weight (S.erase (topPos S)) := (add_sum_erase _ _ (topPos_spec hS).1).symm
  have h4 : 3 ^ a < 3 ^ (topPos S).1 := Nat.pow_lt_pow_right (by norm_num) ((topPos_spec hS).2 ▸ ha)
  omega

private theorem weight_lt₂ {S : Finset (ℕ × ℕ)} (hS : S.Nonempty) {a b : ℕ} (ha : a < top S) (hb : b < top S) :
    weight (insert (a, fresh (S.erase (topPos S))) (insert (b, fresh (S.erase (topPos S)) + 1) (S.erase (topPos S)))) < weight S := by
  set R := S.erase (topPos S)
  have hy : (b, fresh R + 1) ∉ R := notMem_of_fresh_le b (by omega)
  have hx : (a, fresh R) ∉ insert (b, fresh R + 1) R := by
    rw [mem_insert, not_or]
    exact ⟨fun h => by simp at h, notMem_of_fresh_le a le_rfl⟩
  have h1 : weight (insert (a, fresh R) (insert (b, fresh R + 1) R)) = 3 ^ a + (3 ^ b + weight R) := by
    rw [weight, sum_insert hx, sum_insert hy]
    rfl
  have h3 : weight S = 3 ^ (topPos S).1 + weight R := (add_sum_erase _ _ (topPos_spec hS).1).symm
  rw [(topPos_spec hS).2] at h3
  obtain ⟨t, ht⟩ : ∃ t, top S = t + 1 := ⟨top S - 1, by omega⟩
  rw [ht, pow_succ] at h3
  have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show a ≤ t by omega)
  have := Nat.pow_le_pow_right (show 0 < 3 by norm_num) (show b ≤ t by omega)
  have : 0 < 3 ^ t := by positivity
  omega

/-! ## Algorithm 1 -/

open Classical in
/-- **Cumulant propagation** (Algorithm 1) on the tuple at the positions `S`, keeping the tuples of wires in `π`. -/
@[expose] public noncomputable def estimate (π : Set (Multiset ℕ)) (C : List Wire) (S : Finset (ℕ × ℕ)) : ℝ :=
  if _hS : S.Nonempty ∧ wires S ∈ π then
    match Wire.at C (top S) with
    | .const c => if S.erase (topPos S) = ∅ then c else 0
    | .input i => if ∃ q, S.erase (topPos S) = {q} ∧ Wire.at C q.1 = .input i then 1 else 0
    | .add a b =>
      if _hab : a < top S ∧ b < top S then
        estimate π C (insert (a, fresh (S.erase (topPos S))) (S.erase (topPos S))) +
          estimate π C (insert (b, fresh (S.erase (topPos S))) (S.erase (topPos S)))
      else 0
    | .mul a b =>
      if _hab : a < top S ∧ b < top S then
        estimate π C (insert (a, fresh (S.erase (topPos S))) (insert (b, fresh (S.erase (topPos S)) + 1) (S.erase (topPos S)))) +
          ∑ T ∈ (S.erase (topPos S)).powerset.attach,
            estimate π C (insert (a, fresh (S.erase (topPos S))) T.1) *
              estimate π C (insert (b, fresh (S.erase (topPos S)) + 1) ((S.erase (topPos S)) \ T.1))
      else 0
  else 0
termination_by weight S
decreasing_by
  · exact weight_lt _hS.1 _hab.1 subset_rfl le_rfl
  · exact weight_lt _hS.1 _hab.2 subset_rfl le_rfl
  · exact weight_lt₂ _hS.1 _hab.1 _hab.2
  · exact weight_lt _hS.1 _hab.1 (mem_powerset.1 T.2) le_rfl
  · exact weight_lt _hS.1 _hab.2 sdiff_subset (by omega)

/-! ## The wires on Gaussian inputs -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The value of the wire at a position, on the inputs `Z ω`. -/
@[expose] public def wireValue (C : List Wire) (Z : Ω → ℕ → ℝ) (p : ℕ × ℕ) (ω : Ω) : ℝ := value C (Z ω) (p.1 + 1) p.1

private theorem value_succ_self (C : List Wire) (z : ℕ → ℝ) (k : ℕ) : value C z (k + 1) k = (Wire.at C k).eval z (value C z k) := by
  rw [value, Function.update_self]

/-- The inputs that the gates before `n` read. -/
private def readBefore (C : List Wire) (n : ℕ) : Finset ℕ :=
  (range n).biUnion fun g => match Wire.at C g with
    | .input i => {i}
    | _ => ∅

private theorem mem_readBefore {C : List Wire} {n g i : ℕ} (hg : g < n) (hw : Wire.at C g = .input i) : i ∈ readBefore C n :=
  mem_biUnion.2 ⟨g, mem_range.2 hg, by simp [hw]⟩

private theorem readBefore_input {C : List Wire} {n i : ℕ} (h : i ∈ readBefore C n) : ∃ g < n, Wire.at C g = .input i := by
  obtain ⟨g, hg, h⟩ := mem_biUnion.1 h
  refine ⟨g, mem_range.1 hg, ?_⟩
  revert h
  cases Wire.at C g <;> simp_all

private theorem readBefore_mono {C : List Wire} {m n : ℕ} (h : m ≤ n) : readBefore C m ⊆ readBefore C n :=
  biUnion_subset_biUnion_of_subset_left _ (range_subset_range.2 h)

/-- The first `n` wires depend only on the inputs that they read. -/
private theorem value_congr (C : List Wire) {z z' : ℕ → ℝ} {n : ℕ} (h : ∀ i ∈ readBefore C n, z i = z' i) :
    value C z n = value C z' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value, value, ih fun i hi => h i (readBefore_mono (Nat.le_succ n) hi)]
    congr 1
    cases hw : Wire.at C n <;> simp only [Wire.eval]
    exact h _ (mem_readBefore (Nat.lt_succ_self n) hw)

private theorem measurable_value (C : List Wire) (n k : ℕ) : Measurable fun z : ℕ → ℝ => value C z n k := by
  induction n generalizing k with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases hk : k = n
    · subst hk
      simp only [value_succ_self]
      cases Wire.at C k with
      | input i => exact measurable_pi_apply i
      | const c => exact measurable_const
      | add a b => exact (ih a).add (ih b)
      | mul a b => exact (ih a).mul (ih b)
    · simp only [value, Function.update_of_ne hk]
      exact ih k

/-- On Gaussian inputs every wire has finite moments of every order. -/
private theorem allMoments_value [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ} {C : List Wire}
    (hZ : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) μ)
    (hord : ∀ k a b, Wire.at C k = .add a b ∨ Wire.at C k = .mul a b → a < k ∧ b < k) (k : ℕ) :
    ELU.AllMoments μ fun ω => value C (Z ω) (k + 1) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  simp only [value_succ_self]
  cases hw : Wire.at C k with
  | input i => exact ELU.allMoments_gaussian (hZ i).hasGaussianLaw
  | const c => exact ELU.allMoments_const c
  | add a b =>
    obtain ⟨ha, hb⟩ := hord k a b (Or.inl hw)
    simp only [Wire.eval, value_stable C _ ha, value_stable C _ hb]
    exact (ih a ha).add (ih b hb)
  | mul a b =>
    obtain ⟨ha, hb⟩ := hord k a b (Or.inr hw)
    simp only [Wire.eval, value_stable C _ ha, value_stable C _ hb]
    exact (ih a ha).mul (ih b hb)

omit [MeasurableSpace Ω] in
private theorem wireValue_input {C : List Wire} {Z : Ω → ℕ → ℝ} {p : ℕ × ℕ} {i : ℕ} (hp : Wire.at C p.1 = .input i) :
    wireValue C Z p = fun ω => Z ω i := by
  funext ω
  rw [wireValue, value_succ_self, hp]
  rfl

/-- An input read by one gate `k` is independent of the wires before `k`, so a cumulant that mixes them is `0`. -/
private theorem cumulant_input_mixed [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ} {C : List Wire}
    (hZ : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) μ) (hind : iIndepFun (fun i ω => Z ω i) μ)
    (hord : ∀ k a b, Wire.at C k = .add a b ∨ Wire.at C k = .mul a b → a < k ∧ b < k)
    (hinj : ∀ k k' i, Wire.at C k = .input i → Wire.at C k' = .input i → k = k') {k i : ℕ} (hk : Wire.at C k = .input i)
    {S : Finset (ℕ × ℕ)} (hle : ∀ p ∈ S, p.1 ≤ k) {w q : ℕ × ℕ} (hw : w ∈ S) (hwk : w.1 = k) (hq : q ∈ S) (hqk : q.1 ≠ k) :
    jointCumulant μ (wireValue C Z) S = 0 := by
  have hiT : i ∉ readBefore C k := fun h => by
    obtain ⟨g, hg, hgw⟩ := readBefore_input h
    have := hinj g k i hgw hk
    omega
  have hI := hind.indepFun_finset₀ {i} (readBefore C k) (disjoint_singleton_left.2 hiT) fun j => (hZ j).aemeasurable
  let A := S.filter (fun p => p.1 = k)
  let B := S.filter (fun p => ¬ p.1 = k)
  let φ : (({i} : Finset ℕ) → ℝ) → (A → ℝ) := fun y _ => y ⟨i, mem_singleton_self i⟩
  let ext : (readBefore C k → ℝ) → ℕ → ℝ := fun y j => if h : j ∈ readBefore C k then y ⟨j, h⟩ else 0
  let ψ : (readBefore C k → ℝ) → (B → ℝ) := fun y p => value C (ext y) (p.1.1 + 1) p.1.1
  have hφ : Measurable φ := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hext : Measurable ext := measurable_pi_lambda _ fun j => by
    by_cases h : j ∈ readBefore C k
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have hψ : Measurable ψ := measurable_pi_lambda _ fun p => (measurable_value C (p.1.1 + 1) p.1.1).comp hext
  have hc := hI.comp hφ hψ
  have e1 : φ ∘ (fun ω (j : ({i} : Finset ℕ)) => Z ω j) = fun ω (p : A) => wireValue C Z p ω := by
    funext ω p
    have hp : Wire.at C p.1.1 = .input i := (mem_filter.1 p.2).2 ▸ hk
    rw [wireValue_input hp]
    rfl
  have e2 : ψ ∘ (fun ω (j : readBefore C k) => Z ω j) = fun ω (p : B) => wireValue C Z p ω := by
    funext ω p
    have hp := mem_filter.1 p.2
    have hlt : p.1.1 < k := lt_of_le_of_ne (hle _ hp.1) hp.2
    simp only [Function.comp, ψ, wireValue]
    refine congrFun (value_congr C fun j hj => ?_) _
    have : j ∈ readBefore C k := readBefore_mono (by omega) hj
    simp [ext, this]
  rw [e1, e2] at hc
  rw [← filter_union_filter_not_eq (p := fun p : ℕ × ℕ => p.1 = k) S]
  exact jointCumulant_union_eq_zero (fun p => (allMoments_value hZ hord p.1).integrable.aemeasurable)
    (disjoint_filter_filter_not S S _) hc subset_rfl subset_rfl ⟨w, mem_filter.2 ⟨hw, hwk⟩⟩ ⟨q, mem_filter.2 ⟨hq, hqk⟩⟩

/-- Three or more copies of one standard normal input have cumulant `0`. -/
private theorem cumulant_input_copies {Z : Ω → ℕ → ℝ} {C : List Wire} (hZ : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) μ)
    {k i : ℕ} (hk : Wire.at C k = .input i) {S : Finset (ℕ × ℕ)} (hS : ∀ p ∈ S, p.1 = k) (h3 : 3 ≤ #S) :
    jointCumulant μ (wireValue C Z) S = 0 := by
  have hX : HasGaussianLaw (fun ω (_ : Unit) => Z ω i) μ :=
    (hZ i).hasGaussianLaw.map_fun (ContinuousLinearMap.pi fun _ : Unit => ContinuousLinearMap.id ℝ ℝ)
  rw [jointCumulant_congr (Y' := fun (_ : ℕ × ℕ) ω => (fun ω (_ : Unit) => Z ω i) ω ()) fun p hp => wireValue_input ((hS p hp) ▸ hk)]
  exact jointCumulant_gaussian_eq_zero hX (fun _ => ()) h3

/-! ## The update rules are those of the true cumulants -/

/-- **Cumulant propagation follows the true cumulants.** Take independent standard normal inputs, each read by at most one gate, and a
circuit whose gates read earlier wires. If every joint cumulant of a tuple outside `π` is `0`, then Algorithm 1 gives every tuple its joint
cumulant. -/
public theorem estimate_eq [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ} {C : List Wire} {π : Set (Multiset ℕ)}
    (hZ : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) μ) (hind : iIndepFun (fun i ω => Z ω i) μ)
    (hord : ∀ k a b, Wire.at C k = .add a b ∨ Wire.at C k = .mul a b → a < k ∧ b < k)
    (hinj : ∀ k k' i, Wire.at C k = .input i → Wire.at C k' = .input i → k = k')
    (hπ : ∀ S, wires S ∉ π → jointCumulant μ (wireValue C Z) S = 0) (S : Finset (ℕ × ℕ)) :
    estimate π C S = jointCumulant μ (wireValue C Z) S := by
  have h0 : moment μ (wireValue C Z) ∅ = 1 := moment_empty _
  have hmom : ∀ p, ELU.AllMoments μ (wireValue C Z p) := fun p => allMoments_value hZ hord p.1
  have hprod : ∀ U : Finset (ℕ × ℕ), ELU.AllMoments μ fun ω => ∏ p ∈ U, wireValue C Z p ω := fun U => ELU.allMoments_prod U hmom
  induction hn : weight S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
  have IH : ∀ T, weight T < weight S → estimate π C T = jointCumulant μ (wireValue C Z) T := fun T hT => ih _ (hn ▸ hT) T rfl
  rw [estimate]
  by_cases hS : S.Nonempty ∧ wires S ∈ π
  swap
  · rw [dif_neg hS]
    by_cases hne : S.Nonempty
    · exact (hπ S fun h => hS ⟨hne, h⟩).symm
    · rw [not_nonempty_iff_eq_empty.1 hne, jointCumulant, cumulant, dif_neg (by simp)]
  rw [dif_pos hS]
  obtain ⟨hw, hk⟩ := topPos_spec hS.1
  have hwR : topPos S ∉ S.erase (topPos S) := notMem_erase _ S
  have hκ : jointCumulant μ (wireValue C Z) S = jointCumulant μ (wireValue C Z) (insert (topPos S) (S.erase (topPos S))) := by
    rw [insert_erase hw]
  have hle : ∀ p ∈ S, p.1 ≤ top S := fun p hp => le_top hp
  split
  · -- a constant
    rename_i c heq
    have hY : ∀ ω, wireValue C Z (topPos S) ω = c := fun ω => by
      rw [wireValue, value_succ_self, hk, heq]
      rfl
    split_ifs with hR
    · rw [hκ, hR, insert_empty, jointCumulant_singleton]
      simp [hY]
    · rw [hκ]
      refine (cumulant_insert_const _ h0 hwR (c := c) (fun U hU => ?_) (nonempty_iff_ne_empty.2 hR)).symm
      have hwU : topPos S ∉ U := fun h => hwR (hU h)
      simp only [JointCumulants.moment, prod_insert hwU, hY, integral_const_mul]
  · -- an input
    rename_i i heq
    have hwi : Wire.at C (topPos S).1 = .input i := hk ▸ heq
    by_cases hR0 : S.erase (topPos S) = ∅
    · rw [if_neg (by rintro ⟨q, hq, -⟩; rw [hR0] at hq; exact singleton_ne_empty q hq.symm), hκ, hR0, insert_empty,
        jointCumulant_singleton, wireValue_input hwi, (hZ i).integral_eq, integral_id_gaussianReal]
    by_cases hmix : ∃ q ∈ S.erase (topPos S), q.1 ≠ top S
    · obtain ⟨q, hq, hqk⟩ := hmix
      rw [cumulant_input_mixed hZ hind hord hinj heq hle hw hk (mem_of_mem_erase hq) hqk, if_neg]
      rintro ⟨q', hq', hin⟩
      rw [hq', mem_singleton] at hq
      subst hq
      exact hqk (hinj _ _ i hin heq)
    · push Not at hmix
      by_cases h1 : #(S.erase (topPos S)) = 1
      · obtain ⟨q, hq⟩ := card_eq_one.1 h1
        have hqk : q.1 = top S := hmix q (hq ▸ mem_singleton_self q)
        have hqi : Wire.at C q.1 = .input i := hqk ▸ heq
        have hwq : topPos S ≠ q := fun h => hwR (by rw [hq, h]; exact mem_singleton_self q)
        rw [if_pos ⟨q, hq, hqi⟩, hκ, hq, show insert (topPos S) {q} = ({topPos S, q} : Finset (ℕ × ℕ)) from rfl,
          jointCumulant_pair hwq (((hmom _) 2 (by simp)).integrable one_le_two) (((hmom _) 2 (by simp)).integrable one_le_two) (((hmom _) 2 (by simp)).integrable_mul ((hmom _) 2 (by simp))), wireValue_input hwi, wireValue_input hqi,
          covariance_self (hZ i).aemeasurable, (hZ i).variance_eq, variance_id_gaussianReal]
        simp
      · rw [if_neg (by rintro ⟨q, hq, -⟩; exact h1 (by rw [hq, card_singleton]))]
        refine (cumulant_input_copies hZ heq (fun p hp => ?_) ?_).symm
        · by_cases hpw : p = topPos S
          · rw [hpw, hk]
          · exact hmix p (mem_erase.2 ⟨hpw, hp⟩)
        · have h2 := card_erase_add_one hw
          have h3 : #(S.erase (topPos S)) ≠ 0 := fun h => hR0 (card_eq_zero.1 h)
          omega
  · -- a sum
    rename_i a b heq
    have hab := hord _ a b (Or.inl heq)
    rw [dif_pos hab, IH _ (weight_lt hS.1 hab.1 subset_rfl le_rfl), IH _ (weight_lt hS.1 hab.2 subset_rfl le_rfl), hκ]
    have hx : (a, fresh (S.erase (topPos S))) ∉ S.erase (topPos S) := notMem_of_fresh_le a le_rfl
    have hy : (b, fresh (S.erase (topPos S))) ∉ S.erase (topPos S) := notMem_of_fresh_le b le_rfl
    have hY : ∀ ω, wireValue C Z (topPos S) ω =
        wireValue C Z (a, fresh (S.erase (topPos S))) ω + wireValue C Z (b, fresh (S.erase (topPos S))) ω := fun ω => by
      rw [wireValue, value_succ_self, hk, heq]
      simp only [Wire.eval, wireValue]
      rw [value_stable C _ hab.1, value_stable C _ hab.2]
    refine (cumulant_add _ h0 hwR hx hy (fun U hU => ?_) subset_rfl).symm
    simp only [JointCumulants.moment, prod_insert (fun h => hwR (hU h)), prod_insert (fun h => hx (hU h)), prod_insert (fun h => hy (hU h)), hY,
      add_mul]
    exact integral_add ((hmom _).mul (hprod U)).integrable ((hmom _).mul (hprod U)).integrable
  · -- a product
    rename_i a b heq
    have hab := hord _ a b (Or.inr heq)
    have hx : (a, fresh (S.erase (topPos S))) ∉ S.erase (topPos S) := notMem_of_fresh_le a le_rfl
    have hy : (b, fresh (S.erase (topPos S)) + 1) ∉ S.erase (topPos S) := notMem_of_fresh_le b (by omega)
    have hxy : (a, fresh (S.erase (topPos S))) ≠ (b, fresh (S.erase (topPos S)) + 1) := fun h => by
      rw [Prod.mk.injEq] at h
      omega
    rw [dif_pos hab, IH _ (weight_lt₂ hS.1 hab.1 hab.2), sum_attach (S.erase (topPos S)).powerset (fun T =>
      estimate π C (insert (a, fresh (S.erase (topPos S))) T) * estimate π C (insert (b, fresh (S.erase (topPos S)) + 1) (S.erase (topPos S) \ T)))]
    rw [sum_congr rfl fun T hT => by rw [IH _ (weight_lt hS.1 hab.1 (mem_powerset.1 hT) le_rfl),
      IH _ (weight_lt hS.1 hab.2 sdiff_subset (by omega))], hκ]
    have hY : ∀ ω, wireValue C Z (topPos S) ω =
        wireValue C Z (a, fresh (S.erase (topPos S))) ω * wireValue C Z (b, fresh (S.erase (topPos S)) + 1) ω := fun ω => by
      rw [wireValue, value_succ_self, hk, heq]
      simp only [Wire.eval, wireValue]
      rw [value_stable C _ hab.1, value_stable C _ hab.2]
    refine (cumulant_mul _ h0 hwR hx hy hxy (fun U hU => ?_) subset_rfl).symm
    have hyU : (b, fresh (S.erase (topPos S)) + 1) ∉ U := fun h => hy (hU h)
    have hxU : (a, fresh (S.erase (topPos S))) ∉ insert (b, fresh (S.erase (topPos S)) + 1) U := by
      rw [mem_insert, not_or]
      exact ⟨hxy, fun h => hx (hU h)⟩
    simp only [JointCumulants.moment, prod_insert (fun h => hwR (hU h)), prod_insert hxU, prod_insert hyU, hY, mul_assoc]

/-- **With every tuple kept, cumulant propagation is exact**: it gives each wire its mean. -/
public theorem estimate_univ [IsProbabilityMeasure μ] {Z : Ω → ℕ → ℝ} {C : List Wire}
    (hZ : ∀ i, HasLaw (fun ω => Z ω i) (gaussianReal 0 1) μ) (hind : iIndepFun (fun i ω => Z ω i) μ)
    (hord : ∀ k a b, Wire.at C k = .add a b ∨ Wire.at C k = .mul a b → a < k ∧ b < k)
    (hinj : ∀ k k' i, Wire.at C k = .input i → Wire.at C k' = .input i → k = k') (k : ℕ) :
    estimate Set.univ C {(k, 0)} = ∫ ω, value C (Z ω) (k + 1) k ∂μ := by
  rw [estimate_eq hZ hind hord hinj (fun S h => absurd (Set.mem_univ _) h), jointCumulant_singleton]
  rfl

end AISafetyAtlas.Learning.CumulantPropagation
