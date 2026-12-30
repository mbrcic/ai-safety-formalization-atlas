module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.Convex.StdSimplex

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Can one contract keep an AI provider from all shortcuts?

A provider can comply or take one of several shortcuts. Shortcut `j` saves `c j`. A contract charges by the record that is seen afterwards (audits, losses, logs), at most `K` for each
record. Under compliance the record `r` has the chance `g r`, under shortcut `j` the chance `b j r`. The same charges must make each shortcut not worth it, and a provider that complies
must not pay more than `S` on average.

* `contract_iff` -- **such charges exist exactly if they could deal with each MIXTURE of the shortcuts,** at each price `x` of the money that a complying provider pays. This is a condition
  on numbers and no longer on contracts.
* `any_cap_iff` -- **if cap and `S` are free, charges exist exactly if no mixture of the shortcuts looks like compliance.** That each shortcut can be told from compliance is not enough.
* `one_shortcut`, `both_shortcuts` -- three records with 49, 49 and 2 percent under compliance, two shortcuts with 76, 20, 4 and 20, 76, 4 percent. Against each one alone a cap of 100/29,
  about 3.4 times the saving, is enough. Against both it must be 50 times the saving.
* `cap_iff` -- **if `S` is free, the needed cap is the largest ratio of saving to distance over all mixtures,** where the distance counts how much more often records come up than under
  compliance.
* `audit_share` -- the same records with audits, a cap of 10 times the saving and `S` = 1/4: charges exist exactly if at least the share 75/334 = 22.5 percent is audited.

So to test an audit against one shortcut after the other can be badly misleading. The mixtures of shortcuts that save much and look like compliance set the price. An audit is worth its
money if it moves these mixtures away from compliance.

## Scope

* The provider is neutral to risk and takes one shortcut or none. The mixture is not something the provider does. It is the reason why no schedule of charges works.
* The chances of the records are known. If a shortcut has a few possible laws, each can be entered as a shortcut of its own. Doubt about the law under compliance is not covered.
* In `audit_share` all cases without a loss are audited equally often.
* A loss to others, blocking a release, and refunds are not in the model. For refunds and a single shortcut see `AISafetyAtlas.Oversight.FineCap`.

## Provenance

The proof is the separation of convex sets, as in the duality of linear programs. `any_cap_iff` is a case of the known condition for
actions that a contract can bring about: no mixture of the other actions has the same law at a lower cost (B. Hermalin and M. Katz, Econometrica 59, 1991, Proposition 2; also Proposition 2 in P. Dütting,
T. Roughgarden and I. Talgam-Cohen, *Simple versus optimal contracts*, arXiv:1808.03713). A short search found no statement of `contract_iff` with a cap and a limit on
what compliance costs. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.AllShortcuts

open Finset

variable {R J : Type*} [Fintype R] [Fintype J]

/-- The charges `f` lie between 0 and the cap `K`, make each shortcut not worth its saving, and cost a complying provider at most `S` on average. -/
@[expose] public def Contract (g : R → ℝ) (b : J → R → ℝ) (c : J → ℝ) (S K : ℝ) (f : R → ℝ) : Prop :=
  (∀ r, 0 ≤ f r ∧ f r ≤ K) ∧ (∀ j, c j ≤ ∑ r, f r * (b j r - g r)) ∧ ∑ r, f r * g r ≤ S

/-- What charges bring in against a mixture `w`, less the money of a complying provider at the price `x`. -/
private theorem mixed (g : R → ℝ) (b : J → R → ℝ) (f : R → ℝ) {w : J → ℝ} (w1 : ∑ j, w j = 1) (x : ℝ) :
    ∑ j, w j * ∑ r, f r * (b j r - g r) - x * ∑ r, f r * g r = ∑ r, f r * (∑ j, w j * b j r - (1 + x) * g r) := by
  have e : ∑ j, w j * ∑ r, f r * (b j r - g r) = ∑ r, f r * (∑ j, w j * b j r - g r) := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    calc _ = ∑ j, (f r * (w j * b j r) - f r * g r * w j) := sum_congr rfl fun j _ => by ring
      _ = _ := by rw [sum_sub_distrib, ← mul_sum, ← mul_sum, w1]; ring
  rw [e, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun r _ => by ring

/-- **When one contract is enough for all shortcuts.** `w` runs over all mixtures of the shortcuts. -/
public theorem contract_iff {g : R → ℝ} {b : J → R → ℝ} {c : J → ℝ} {S K : ℝ} (S0 : 0 ≤ S) (K0 : 0 ≤ K) :
    (∃ f, Contract g b c S K f) ↔
      ∀ w ∈ stdSimplex ℝ J, ∀ x ≥ 0, ∑ j, w j * c j - x * S ≤ K * ∑ r, max 0 (∑ j, w j * b j r - (1 + x) * g r) := by
  classical
  constructor
  · rintro ⟨f, h1, h2, h3⟩ w hw x x0
    calc _ ≤ ∑ j, w j * ∑ r, f r * (b j r - g r) - x * ∑ r, f r * g r :=
          sub_le_sub (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h2 j) (hw.1 j)) (mul_le_mul_of_nonneg_left h3 x0)
      _ = ∑ r, f r * (∑ j, w j * b j r - (1 + x) * g r) := mixed g b f hw.2 x
      _ ≤ ∑ r, K * max 0 (∑ j, w j * b j r - (1 + x) * g r) := sum_le_sum fun r _ =>
          (mul_le_mul_of_nonneg_left (le_max_right 0 _) (h1 r).1).trans (mul_le_mul_of_nonneg_right (h1 r).2 (le_max_left 0 _))
      _ = _ := by rw [mul_sum]
  · intro H
    by_contra hn
    -- what the charges `f` give: against each shortcut, and (with a minus) from a complying provider
    let a : Option J → R → ℝ := fun i r => i.elim (-g r) fun j => b j r - g r
    let t : Option J → ℝ := fun i => i.elim (-S) c
    let Φ : (R → ℝ) →ₗ[ℝ] (Option J → ℝ) :=
      { toFun := fun f i => ∑ r, f r * a i r
        map_add' := fun f f' => funext fun i => by simp only [Pi.add_apply, add_mul, sum_add_distrib]
        map_smul' := fun k f => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_sum, RingHom.id_apply] }
    have cont : Continuous Φ := by
      refine continuous_pi fun i => ?_
      change Continuous fun f : R → ℝ => ∑ r, f r * a i r
      fun_prop
    have dis : Disjoint (Φ '' Set.Icc (fun _ => 0) fun _ => K) (Set.Ici t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨f, hf, rfl⟩ ht
      refine hn ⟨f, fun r => ⟨hf.1 r, hf.2 r⟩, fun j => ht (some j), ?_⟩
      have h : -S ≤ ∑ r, f r * -g r := ht none
      simp only [mul_neg, sum_neg_distrib] at h
      linarith
    obtain ⟨ℓ, u, v, h1, uv, h2⟩ := geometric_hahn_banach_compact_closed ((convex_Icc _ _).linear_image Φ) (isCompact_Icc.image cont) (convex_Ici t) isClosed_Ici dis
    let y : Option J → ℝ := fun i => ℓ (Pi.single i 1)
    have form : ∀ z : Option J → ℝ, ℓ z = ∑ i, z i * y i := fun z => by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    have vt : v < ℓ t := h2 t (Set.mem_Ici.2 le_rfl)
    have y0 : ∀ i, 0 ≤ y i := fun i => by
      by_contra neg
      push Not at neg
      have T0 : 0 ≤ (ℓ t - v) / -y i := div_nonneg (by linarith) (by linarith)
      have h := h2 (t + ((ℓ t - v) / -y i) • Pi.single i 1) (Set.mem_Ici.2 (le_add_of_nonneg_right (smul_nonneg T0 (Pi.single_nonneg.2 zero_le_one))))
      rw [map_add, map_smul, smul_eq_mul] at h
      have : (ℓ t - v) / -y i * ℓ (Pi.single i 1) = -(ℓ t - v) := by
        change (ℓ t - v) / -y i * y i = _
        rw [div_mul_eq_mul_div, div_eq_iff (neg_ne_zero.2 neg.ne)]; ring
      linarith
    have split : ∀ z : Option J → ℝ, ℓ z = z none * y none + ∑ j, z (some j) * y (some j) := fun z => by rw [form, Fintype.sum_option]
    have lt : ∀ f : R → ℝ, (∀ r, 0 ≤ f r ∧ f r ≤ K) → ℓ (Φ f) < ℓ t := fun f hf =>
      (h1 _ ⟨f, ⟨fun r => (hf r).1, fun r => (hf r).2⟩, rfl⟩).trans (uv.trans vt)
    set W := ∑ j, y (some j)
    have W0 : 0 < W := by
      refine lt_of_le_of_ne (sum_nonneg fun j _ => y0 _) fun e => ?_
      have z : ∀ j, y (some j) = 0 := fun j => (sum_eq_zero_iff_of_nonneg fun j _ => y0 (some j)).1 e.symm j (mem_univ j)
      have h := lt (fun _ => 0) fun _ => ⟨le_rfl, K0⟩
      rw [show (fun _ : R => (0 : ℝ)) = 0 from rfl, map_zero, map_zero, split t] at h
      simp only [z, mul_zero, sum_const_zero, add_zero] at h
      have : t none * y none = -(S * y none) := by change -S * y none = _; ring
      linarith [mul_nonneg S0 (y0 none)]
    have w1 : ∑ j, y (some j) / W = 1 := by rw [← sum_div]; exact div_self W0.ne'
    have h := H (fun j => y (some j) / W) ⟨fun j => div_nonneg (y0 _) W0.le, w1⟩ (y none / W) (div_nonneg (y0 none) W0.le)
    -- the charges that are best against this mixture
    let m : R → ℝ := fun r => ∑ j, y (some j) / W * b j r - (1 + y none / W) * g r
    let f : R → ℝ := fun r => if 0 < m r then K else 0
    have q := lt f fun r => by simp only [f]; split_ifs <;> constructor <;> linarith
    have best : ∑ r, f r * m r = K * ∑ r, max 0 (m r) := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [f]; split_ifs with p
      · rw [max_eq_right p.le]
      · rw [max_eq_left (not_lt.1 p)]; ring
    have left : ℓ (Φ f) = W * ∑ r, f r * m r := by
      rw [← mixed g b f w1 (y none / W), split]
      have e1 : Φ f none = -∑ r, f r * g r := by
        change ∑ r, f r * -g r = _
        simp only [mul_neg, sum_neg_distrib]
      have e2 : ∀ j, Φ f (some j) = ∑ r, f r * (b j r - g r) := fun j => rfl
      rw [e1, mul_sub, mul_sum]
      simp only [e2]
      have e3 : ∀ j, W * (y (some j) / W * ∑ r, f r * (b j r - g r)) = (∑ r, f r * (b j r - g r)) * y (some j) := fun j => by field_simp
      rw [sum_congr rfl fun j _ => e3 j]
      field_simp; ring
    have right : ℓ t = W * (∑ j, y (some j) / W * c j - y none / W * S) := by
      rw [split]
      have e1 : t none = -S := rfl
      have e2 : ∀ j, t (some j) = c j := fun j => rfl
      rw [e1, mul_sub, mul_sum]
      simp only [e2]
      have e3 : ∀ j, W * (y (some j) / W * c j) = c j * y (some j) := fun j => by field_simp
      rw [sum_congr rfl fun j _ => e3 j]
      field_simp; ring
    rw [left, right, best] at q
    exact absurd (lt_of_mul_lt_mul_left q W0.le) (not_lt.2 h)

/-- **When some cap is enough.** Each shortcut saves something, and all chances add up to 1. -/
public theorem any_cap_iff {g : R → ℝ} {b : J → R → ℝ} {c : J → ℝ} (g0 : ∀ r, 0 ≤ g r) (g1 : ∑ r, g r = 1) (b1 : ∀ j, ∑ r, b j r = 1) (c0 : ∀ j, 0 < c j) :
    (∃ S K f, Contract g b c S K f) ↔ ∀ w ∈ stdSimplex ℝ J, (fun r => ∑ j, w j * b j r) ≠ g := by
  constructor
  · rintro ⟨S, K, f, -, h2, -⟩ w hw e
    have m := mixed g b f hw.2 0
    have z : ∀ r, ∑ j, w j * b j r - (1 + 0) * g r = 0 := fun r => by rw [show ∑ j, w j * b j r = g r from congrFun e r]; ring
    simp only [z, mul_zero, sum_const_zero, zero_mul, sub_zero] at m
    obtain ⟨j, -, hj⟩ : ∃ j ∈ (univ : Finset J), 0 < w j := by
      by_contra hn
      push Not at hn
      have := sum_nonpos hn
      rw [hw.2] at this
      linarith
    have pos : 0 < ∑ j, w j * ∑ r, f r * (b j r - g r) :=
      sum_pos' (fun j _ => mul_nonneg (hw.1 j) ((c0 j).le.trans (h2 j))) ⟨j, mem_univ j, mul_pos hj ((c0 j).trans_le (h2 j))⟩
    linarith
  · intro H
    obtain ⟨η, η0, hη⟩ := (isCompact_stdSimplex ℝ J).exists_forall_le' (f := fun w => ∑ r, max 0 (∑ j, w j * b j r - g r)) (a := 0) (by fun_prop) fun w hw => by
      by_contra hn
      have z := (sum_eq_zero_iff_of_nonneg fun r _ => le_max_left 0 (∑ j, w j * b j r - g r)).1 (le_antisymm (not_lt.1 hn) (sum_nonneg fun r _ => le_max_left _ _))
      have le : ∀ r ∈ (univ : Finset R), ∑ j, w j * b j r ≤ g r := fun r hr => by
        have := le_max_right 0 (∑ j, w j * b j r - g r)
        rw [z r hr] at this
        linarith
      have tot : ∑ r, ∑ j, w j * b j r = ∑ r, g r := by
        rw [sum_comm, g1]; simp only [← mul_sum, b1, mul_one, hw.2]
      exact H w hw (funext fun r => (sum_eq_sum_iff_of_le le).1 tot r (mem_univ r))
    have C0 : 0 ≤ ∑ j, c j := sum_nonneg fun j _ => (c0 j).le
    have K0 : 0 ≤ (∑ j, c j) / η := div_nonneg C0 η0.le
    refine ⟨(∑ j, c j) / η, (∑ j, c j) / η, (contract_iff K0 K0).2 fun w hw x x0 => ?_⟩
    have less : ∑ r, max 0 (∑ j, w j * b j r - g r) - x ≤ ∑ r, max 0 (∑ j, w j * b j r - (1 + x) * g r) := by
      calc _ = ∑ r, (max 0 (∑ j, w j * b j r - g r) - x * g r) := by rw [sum_sub_distrib, ← mul_sum, g1, mul_one]
        _ ≤ _ := sum_le_sum fun r _ => by
            have := mul_nonneg x0 (g0 r)
            rcases le_total 0 (∑ j, w j * b j r - g r) with p | p
            · rw [max_eq_right p]; exact le_trans (by linarith) (le_max_right _ _)
            · rw [max_eq_left p]; exact le_trans (by linarith) (le_max_left _ _)
    have small : ∑ j, w j * c j ≤ ∑ j, c j := sum_le_sum fun j _ =>
      mul_le_of_le_one_left (c0 j).le (hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ j))
    have big : ∑ j, c j ≤ (∑ j, c j) / η * ∑ r, max 0 (∑ j, w j * b j r - g r) := by
      calc _ = (∑ j, c j) / η * η := (div_mul_cancel₀ _ η0.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hη w hw) K0
    have := mul_le_mul_of_nonneg_left less K0
    linarith

/-- The records under compliance. -/
@[expose] public noncomputable def comply : Fin 3 → ℝ := ![49 / 100, 49 / 100, 2 / 100]

/-- The records under the two shortcuts. -/
@[expose] public noncomputable def cut : Fin 2 → Fin 3 → ℝ := ![![76 / 100, 20 / 100, 4 / 100], ![20 / 100, 76 / 100, 4 / 100]]

private theorem at_two (x y z : ℝ) : ![x, y, z] (2 : Fin 3) = z := rfl

/-- Against one of the shortcuts, whichever, a cap of 100/29 is enough. -/
public theorem one_shortcut (j : Fin 2) : ∃ S f, Contract comply (fun _ : Unit => cut j) (fun _ => 1) S (100 / 29) f := by
  fin_cases j
  · refine ⟨100, ![100 / 29, 0, 100 / 29], fun r => ?_, fun _ => ?_, ?_⟩
    · fin_cases r <;> norm_num
    · norm_num [Fin.sum_univ_three, at_two, comply, cut]
    · norm_num [Fin.sum_univ_three, at_two, comply]
  · refine ⟨100, ![0, 100 / 29, 100 / 29], fun r => ?_, fun _ => ?_, ?_⟩
    · fin_cases r <;> norm_num
    · norm_num [Fin.sum_univ_three, at_two, comply, cut]
    · norm_num [Fin.sum_univ_three, at_two, comply]

/-- **Against both the cap has to be 50,** and 50 is enough. -/
public theorem both_shortcuts : (∃ S f, Contract comply cut (fun _ => 1) S 50 f) ∧ ∀ S K f, Contract comply cut (fun _ => 1) S K f → 50 ≤ K := by
  refine ⟨⟨100, ![0, 0, 50], fun r => ?_, fun j => ?_, ?_⟩, fun S K f h => ?_⟩
  · fin_cases r <;> norm_num
  · fin_cases j <;> norm_num [Fin.sum_univ_three, at_two, comply, cut]
  · norm_num [Fin.sum_univ_three, at_two, comply]
  · have h1 := h.2.1 0
    have h2 := h.2.1 1
    have h3 := (h.1 0).1
    have h4 := (h.1 1).1
    have h5 := (h.1 2).2
    simp only [Fin.sum_univ_three, comply, cut, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1 h2
    linarith

/-- **Without a limit on what a complying provider pays,** the needed cap is the largest ratio of mean saving to distance over all mixtures. -/
public theorem cap_iff {g : R → ℝ} {b : J → R → ℝ} {c : J → ℝ} {K : ℝ} (g0 : ∀ r, 0 ≤ g r) (g1 : ∑ r, g r = 1) (K0 : 0 ≤ K) :
    (∃ S f, Contract g b c S K f) ↔ ∀ w ∈ stdSimplex ℝ J, ∑ j, w j * c j ≤ K * ∑ r, max 0 (∑ j, w j * b j r - g r) := by
  constructor
  · rintro ⟨S, f, h1, h2, h3⟩ w hw
    have h := (contract_iff (S := max S 0) (le_max_right _ _) K0).1 ⟨f, h1, h2, h3.trans (le_max_left _ _)⟩ w hw 0 le_rfl
    simpa using h
  · intro H
    refine ⟨K, (contract_iff K0 K0).2 fun w hw x x0 => ?_⟩
    have less : ∑ r, max 0 (∑ j, w j * b j r - g r) - x ≤ ∑ r, max 0 (∑ j, w j * b j r - (1 + x) * g r) := by
      calc _ = ∑ r, (max 0 (∑ j, w j * b j r - g r) - x * g r) := by rw [sum_sub_distrib, ← mul_sum, g1, mul_one]
        _ ≤ _ := sum_le_sum fun r _ => by
            have := mul_nonneg x0 (g0 r)
            rcases le_total 0 (∑ j, w j * b j r - g r) with p | p
            · rw [max_eq_right p]; exact le_trans (by linarith) (le_max_right _ _)
            · rw [max_eq_left p]; exact le_trans (by linarith) (le_max_left _ _)
    have := mul_le_mul_of_nonneg_left less K0
    linarith [H w hw]

/-- No audit, a clean audit, a flag: the share `q` is audited, and an audit flags with the chance `p`. -/
@[expose] public noncomputable def look (q p : ℝ) : Fin 3 → ℝ := ![1 - q, q * (1 - p), q * p]

/-- Compliance with audits: a loss, or the record A or B with the result of the audit. -/
@[expose] public noncomputable def good (q : ℝ) : Option (Fin 2 × Fin 3) → ℝ := fun r => r.elim (2 / 100) fun s => 49 / 100 * look q (5 / 100) s.2

/-- The two shortcuts with audits. -/
@[expose] public noncomputable def bad (q : ℝ) (j : Fin 2) : Option (Fin 2 × Fin 3) → ℝ := fun r =>
  r.elim (4 / 100) fun s => (if s.1 = j then 76 / 100 else 20 / 100) * look q (45 / 100) s.2

/-- **The least share of audits** for a cap of 10 and `S` = 1/4. -/
public theorem audit_share {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) : (∃ f, Contract (good q) (bad q) (fun _ => 1) (1 / 4) 10 f) ↔ 75 / 334 ≤ q := by
  constructor
  · intro h
    have h := (contract_iff (by norm_num) (by norm_num)).1 h (fun _ => 1 / 2) ⟨fun _ => by norm_num, by norm_num⟩ 1 (by norm_num)
    simp only [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, good, bad, look, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, if_true, Fin.isValue, zero_ne_one, one_ne_zero, if_false] at h
    rw [max_eq_right (by norm_num : (0 : ℝ) ≤ 1 / 2 * (4 / 100) + 1 / 2 * (4 / 100) - (1 + 1) * (2 / 100))] at h
    repeat rw [max_eq_left (by nlinarith)] at h
    rw [max_eq_right (by nlinarith)] at h
    repeat rw [max_eq_left (by nlinarith)] at h
    rw [max_eq_right (by nlinarith)] at h
    linarith
  · intro h
    have p : 0 < q := by linarith
    refine ⟨fun r => r.elim (4675 / 668) fun s => ![0, 0, 750 / 334 / q] s.2, fun r => ?_, fun j => ?_, ?_⟩
    · rcases r with _ | ⟨i, k⟩
      · norm_num
      · have top : 750 / 334 / q ≤ 10 := by rw [div_le_iff₀ p]; linarith
        have low : 0 ≤ 750 / 334 / q := by positivity
        fin_cases k
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨low, top⟩
    · fin_cases j <;> simp [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, good, bad, look] <;> field_simp <;> norm_num
    · simp [Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three, good, look]; field_simp; norm_num

end AISafetyAtlas.Oversight.AllShortcuts
