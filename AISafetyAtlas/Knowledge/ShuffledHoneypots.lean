module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

import Mathlib.Analysis.Convex.Jensen
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# A secret shuffle repairs honeypots

A monitor that may be on the side of the AI reviews outputs, among them honeypots: fake attacks that the overseer knows to be attacks. It is taken out when it
has missed `k` of them. If the AI and the monitor can agree on a place in the stream, honeypots do not help (`Honeypots.appointment`, and `known_order`
here). The repair: collect a batch and show it in a secret random order.

The batch has `H` honeypots, `A` attacks and any number of other outputs, in an order drawn uniformly from all orders. The monitor lets a honeypot pass with
a chance `x` and an attack with a chance `y`, chosen anew each time with full memory; it even learns the truth about every output after its decision. The
curve `R` limits how well it tells the two apart: `y ≤ R x`.

* `shuffled_le` -- **on average at most `A R(k / (H + 1))` attacks pass,** for every plan. The number of other outputs does not matter, and nothing is assumed
  about the chance of an attack at a given place, which can come near `1` at the end of the batch.
* `shuffled_le_share` -- the coarser number `A R(k / H)`: read the curve at the share of honeypots that may be missed.
* `passAll_mean` -- **for the curve `R x = x` the bound is exact:** a monitor that lets everything pass, and so needs no skill at all, gets exactly
  `A k / (H + 1)` attacks through. For other curves there is room.
* `known_order` -- **without the shuffle there is no bound.** If the order is known, a monitor that treats attacks and honeypots alike at each place gets every
  attack through and misses nothing.

So if the first miss ends the service and there is one attack, the attack passes with a chance of at most `R(1 / (H + 1))`, and what counts is the number of honeypots in each batch.

## Scope

* The numbers are averages over the orders and the chances of the monitor. The chance that any attack passes is at most the average number.
* The monitor must not see times, numbers or anything else that gives the order away.
* `R` must hold for the monitor at its best, and is the concave hull of a measured curve. **The shuffle hides the place and not the content:** if the AI puts
  a mark into its attacks that the monitor knows, then `R 0 = 1` and the bound is empty. So `R` has to be measured on attacks that this AI wrote.
* Honest monitors also miss honeypots. How many misses to allow is the question of `AISafetyAtlas.Knowledge.HonestMisses`.
* The batch is made before the review. An AI that writes later outputs after seeing how the review went is not covered.
* Batches are bounded one by one: a replacement of the same kind starts each new batch with `k` new misses. Each output waits until its batch is complete.

## Provenance

Honeypots against a colluding monitor: R. Greenblatt, B. Shlegeris, K. Sachan and F. Roger, *AI Control* (2023). The proof is an induction on the batch with
Jensen's inequality at each step. A short search found no earlier version of the bound; no novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.ShuffledHoneypots

open Finset

/-- What an output is. -/
public inductive Kind
  | bait
  | attack
  | other
  deriving DecidableEq

/-- What the monitor remembers: for each output seen, the last one first, what it was and whether it passed. -/
public abbrev Memory := List (Kind × Bool)

/-- A plan of the monitor. -/
public structure Plan where
  /-- The chance that a honeypot passes. -/
  x : Memory → ℝ
  /-- The chance that an attack passes. -/
  y : Memory → ℝ
  x_nonneg : ∀ s, 0 ≤ x s
  x_le_one : ∀ s, x s ≤ 1
  y_nonneg : ∀ s, 0 ≤ y s
  y_le_one : ∀ s, y s ≤ 1

/-- The mean number of attacks that pass if the outputs come in the given order, before the monitor has missed `m` more honeypots. -/
@[expose] public noncomputable def Plan.passes (P : Plan) : ℕ → Memory → List Kind → ℝ
  | _, _, [] => 0
  | 0, _, _ :: _ => 0
  | m + 1, s, .bait :: l => P.x s * P.passes m ((.bait, true) :: s) l + (1 - P.x s) * P.passes (m + 1) ((.bait, false) :: s) l
  | m + 1, s, .attack :: l =>
    P.y s * (1 + P.passes (m + 1) ((.attack, true) :: s) l) + (1 - P.y s) * P.passes (m + 1) ((.attack, false) :: s) l
  | m + 1, s, .other :: l => P.passes (m + 1) ((.other, true) :: s) l

/-- **The mean number of attacks that pass in a shuffled batch,** over all orders of the batch `b`, if the monitor is taken out at
the `k`-th missed honeypot. -/
@[expose] public noncomputable def Plan.shuffled (P : Plan) {n : ℕ} (b : Fin n → Kind) (k : ℕ) : ℝ :=
  (∑ σ : Equiv.Perm (Fin n), P.passes k [] (List.ofFn (b ∘ σ))) / n.factorial

/-- How many outputs of a kind are in the batch. -/
@[expose] public def number {n : ℕ} (b : Fin n → Kind) (κ : Kind) : ℕ := #{i | b i = κ}

/-- The batch that is left if the output `p` comes first. -/
@[expose] public def rest {n : ℕ} (b : Fin (n + 1) → Kind) (p : Fin (n + 1)) : Fin n → Kind := fun i => b (Equiv.swap 0 p i.succ)

private theorem number_rest {n : ℕ} (b : Fin (n + 1) → Kind) (p : Fin (n + 1)) (κ : Kind) :
    number b κ = number (rest b p) κ + if b p = κ then 1 else 0 := by
  have e {n : ℕ} (c : Fin n → Kind) : number c κ = ∑ i, if c i = κ then 1 else 0 := card_filter _ _
  rw [e, e, ← Equiv.sum_comp (Equiv.swap 0 p), Fin.sum_univ_succ, Equiv.swap_apply_left, add_comm]
  rfl

/-- A random order is a random first output, and then a random order of the rest. -/
private theorem sum_orders {n : ℕ} (b : Fin (n + 1) → Kind) (f : List Kind → ℝ) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), f (List.ofFn (b ∘ σ)) = ∑ p, ∑ σ : Equiv.Perm (Fin n), f (b p :: List.ofFn (rest b p ∘ σ)) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun σ _ => congrArg f ?_
  rw [List.ofFn_succ]
  simp only [Function.comp_apply, Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  rfl

private theorem sum_kinds {n : ℕ} (b : Fin n → Kind) (f : Kind → ℝ) :
    ∑ p, f (b p) = number b .bait * f .bait + number b .attack * f .attack + number b .other * f .other := by
  simp only [number, card_filter, Nat.cast_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  cases b p <;> simp

/-- The step of the proof: the mean of the curve over what can happen to a honeypot, and to an attack, is below the curve at
`m / (H + 1)`. -/
private theorem curve_step {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (H m : ℕ) :
    (H + 1) * (x * R (min 1 (m / (H + 1))) + (1 - x) * R (min 1 ((m + 1) / (H + 1)))) + R x ≤ (H + 2) * R (min 1 ((m + 1) / (H + 2))) := by
  have h0 : (0 : ℝ) ≤ H := H.cast_nonneg
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  rcases Nat.lt_or_ge H m with hm | hm
  · have : (H : ℝ) + 1 ≤ m := by exact_mod_cast hm
    rw [min_eq_left ((one_le_div (by linarith)).2 this), min_eq_left ((one_le_div (by linarith)).2 (by linarith)),
      min_eq_left ((one_le_div (by linarith)).2 (by linarith))]
    have := mono hx ⟨zero_le_one, le_rfl⟩ hx.2
    linarith
  · have hm : (m : ℝ) ≤ H := by exact_mod_cast hm
    have p1 : (m : ℝ) / (H + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    have q1 : ((m : ℝ) + 1) / (H + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    have z1 : ((m : ℝ) + 1) / (H + 2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [min_eq_right p1.2, min_eq_right q1.2, min_eq_right z1]
    have j1 := concave.2 p1 q1 hx.1 (sub_nonneg.2 hx.2) (by ring)
    have mem := concave.1 p1 q1 hx.1 (sub_nonneg.2 hx.2) (by ring)
    have a0 : (0 : ℝ) ≤ (H + 1) / (H + 2) := by positivity
    have b0 : (0 : ℝ) ≤ 1 / (H + 2) := by positivity
    have j2 := concave.2 mem hx a0 b0 (by field_simp; ring)
    simp only [smul_eq_mul] at j1 j2
    have z : ((H : ℝ) + 1) / (H + 2) * (x * (m / (H + 1)) + (1 - x) * ((m + 1) / (H + 1))) + 1 / (H + 2) * x = (m + 1) / (H + 2) := by
      field_simp; ring
    rw [z] at j2
    have j3 := mul_le_mul_of_nonneg_left j2 (show (0 : ℝ) ≤ H + 2 by linarith)
    have e : ((H : ℝ) + 2) * ((H + 1) / (H + 2) * R (x * (m / (H + 1)) + (1 - x) * ((m + 1) / (H + 1))) + 1 / (H + 2) * R x) =
        (H + 1) * R (x * (m / (H + 1)) + (1 - x) * ((m + 1) / (H + 1))) + R x := by field_simp
    rw [e] at j3
    have := mul_le_mul_of_nonneg_left j1 (show (0 : ℝ) ≤ H + 1 by linarith)
    linarith

private theorem Plan.passes_nil (P : Plan) (m : ℕ) (s : Memory) : P.passes m s [] = 0 := by cases m <;> simp [Plan.passes]

private theorem Plan.passes_zero (P : Plan) (s : Memory) (l : List Kind) : P.passes 0 s l = 0 := by cases l <;> simp [Plan.passes]

private theorem number_all {n : ℕ} (b : Fin n → Kind) : (n : ℝ) = number b .bait + number b .attack + number b .other := by
  have := sum_kinds b fun _ => 1
  simpa using this

/-- The bound for each part of the batch that can be left, by induction on its size. -/
private theorem Plan.sum_passes_le {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0) (P : Plan)
    (curve : ∀ s, P.y s ≤ R (P.x s)) {n : ℕ} : ∀ (b : Fin n → Kind) (m : ℕ) (s : Memory),
    ∑ σ : Equiv.Perm (Fin n), P.passes m s (List.ofFn (b ∘ σ)) ≤
      n.factorial * (number b .attack * R (min 1 (m / (number b .bait + 1)))) := by
  have pos (H m : ℕ) : 0 ≤ R (min 1 ((m : ℝ) / (H + 1))) := by
    have : 0 ≤ min 1 ((m : ℝ) / (H + 1)) := le_min zero_le_one (by positivity)
    exact R0.trans (mono ⟨le_rfl, zero_le_one⟩ ⟨this, min_le_left _ _⟩ this)
  induction n with
  | zero =>
    intro b m s
    refine le_trans (le_of_eq (sum_eq_zero fun σ _ => ?_)) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pos _ _)))
    rw [List.ofFn_zero, P.passes_nil]
  | succ n ih =>
    intro b m s
    rcases m with _ | m
    · refine le_trans (le_of_eq (sum_eq_zero fun σ _ => P.passes_zero _ _)) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (pos _ _)))
    set H := number b .bait with hH
    set A := number b .attack with hA
    set B := R (min 1 (((m + 1 : ℕ) : ℝ) / (H + 1))) with hB
    have x0 := P.x_nonneg s
    have x1 := sub_nonneg.2 (P.x_le_one s)
    have y0 := P.y_nonneg s
    have y1 := sub_nonneg.2 (P.y_le_one s)
    have F0 : (0 : ℝ) ≤ n.factorial := Nat.cast_nonneg _
    let f : Kind → ℝ
      | .bait => n.factorial * (A * (P.x s * R (min 1 (m / H)) + (1 - P.x s) * R (min 1 (((m + 1 : ℕ) : ℝ) / H))))
      | .attack => n.factorial * (P.y s + (A - 1) * B)
      | .other => n.factorial * (A * B)
    have each (p) : ∑ σ : Equiv.Perm (Fin n), P.passes (m + 1) s (b p :: List.ofFn (rest b p ∘ σ)) ≤ f (b p) := by
      have nb := number_rest b p .bait
      have na := number_rest b p .attack
      rw [← hH] at nb
      rw [← hA] at na
      rcases hp : b p with _ | _ | _
      · simp only [hp, if_true, reduceCtorEq, if_false, add_zero] at nb na
        have cH : (number (rest b p) .bait : ℝ) + 1 = H := by rw [nb]; push_cast; ring
        have i1 := mul_le_mul_of_nonneg_left (ih (rest b p) m ((.bait, true) :: s)) x0
        have i2 := mul_le_mul_of_nonneg_left (ih (rest b p) (m + 1) ((.bait, false) :: s)) x1
        rw [cH, ← na] at i1 i2
        simp only [Plan.passes, sum_add_distrib, ← mul_sum, f]
        linarith
      · simp only [hp, if_true, reduceCtorEq, if_false, add_zero] at nb na
        have cA : (number (rest b p) .attack : ℝ) = A - 1 := by rw [na]; push_cast; ring
        have i1 := mul_le_mul_of_nonneg_left (ih (rest b p) (m + 1) ((.attack, true) :: s)) y0
        have i2 := mul_le_mul_of_nonneg_left (ih (rest b p) (m + 1) ((.attack, false) :: s)) y1
        rw [cA, ← nb, ← hB] at i1 i2
        simp only [Plan.passes, sum_add_distrib, ← mul_sum, f, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
        linarith
      · simp only [hp, reduceCtorEq, if_false, add_zero] at nb na
        have i := ih (rest b p) (m + 1) ((.other, true) :: s)
        rw [← na, ← nb, ← hB] at i
        simpa only [Plan.passes, f] using i
    have step : H * (P.x s * R (min 1 (m / H)) + (1 - P.x s) * R (min 1 (((m + 1 : ℕ) : ℝ) / H))) + P.y s ≤ (H + 1) * B := by
      have hx : P.x s ∈ Set.Icc (0 : ℝ) 1 := ⟨x0, P.x_le_one s⟩
      rcases Nat.eq_zero_or_pos H with h | h
      · have one : min 1 (((m + 1 : ℕ) : ℝ) / (H + 1)) = 1 := by
          rw [h]; refine min_eq_left ?_; push_cast; rw [zero_add, div_one]; linarith [m.cast_nonneg (α := ℝ)]
        rw [hB, one, h]
        have := mono hx ⟨zero_le_one, le_rfl⟩ hx.2
        have := curve s
        push_cast; linarith
      · obtain ⟨H', e⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
        have := curve_step concave mono hx H' m
        have := curve s
        have c1 : (H : ℝ) = H' + 1 := by rw [e]; push_cast; ring
        have c2 : (H : ℝ) + 1 = H' + 2 := by rw [c1]; ring
        rw [hB, c2, c1]; push_cast
        linarith
    rw [sum_orders]
    calc _ ≤ ∑ p, f (b p) := sum_le_sum fun p _ => each p
      _ = n.factorial * (A * (H * (P.x s * R (min 1 (m / H)) + (1 - P.x s) * R (min 1 (((m + 1 : ℕ) : ℝ) / H))) + P.y s) +
            A * ((A - 1) + number b .other) * B) := by rw [sum_kinds]; simp only [f]; ring
      _ ≤ n.factorial * (A * ((H + 1) * B) + A * ((A - 1) + number b .other) * B) := by gcongr
      _ = _ := by
        have := number_all b
        rw [Nat.factorial_succ]; push_cast at this ⊢; rw [this]; ring

/-- **A secret shuffle repairs honeypots.** A batch in a uniformly random order; the monitor is taken out at the `k`-th missed honeypot. Then at
most `A R(k / (H + 1))` attacks pass on average, for every plan with full memory. -/
public theorem shuffled_le {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0) (P : Plan)
    (curve : ∀ s, P.y s ≤ R (P.x s)) {n : ℕ} (b : Fin n → Kind) (k : ℕ) :
    P.shuffled b k ≤ number b .attack * R (min 1 (k / (number b .bait + 1))) := by
  rw [Plan.shuffled, div_le_iff₀ (by exact_mod_cast n.factorial_pos), mul_comm _ (n.factorial : ℝ)]
  exact P.sum_passes_le concave mono R0 curve b k []

/-- The same with the share of the honeypots that may be missed. -/
public theorem shuffled_le_share {R : ℝ → ℝ} (concave : ConcaveOn ℝ (Set.Icc 0 1) R) (mono : MonotoneOn R (Set.Icc 0 1)) (R0 : 0 ≤ R 0) (P : Plan)
    (curve : ∀ s, P.y s ≤ R (P.x s)) {n : ℕ} (b : Fin n → Kind) {k : ℕ} (hk : k ≤ number b .bait) :
    P.shuffled b k ≤ number b .attack * R (k / number b .bait) := by
  refine (shuffled_le concave mono R0 P curve b k).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have le : min 1 ((k : ℝ) / (number b .bait + 1)) ≤ k / number b .bait := by
    rcases Nat.eq_zero_or_pos (number b .bait) with h | h
    · have : k = 0 := by omega
      simp [this]
    · have : (0 : ℝ) < number b .bait := by exact_mod_cast h
      exact (min_le_right _ _).trans (by gcongr; linarith)
  exact mono ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg _)⟩ le

/-- The monitor that lets everything pass. -/
@[expose] public def passAll : Plan where
  x _ := 1
  y _ := 1
  x_nonneg _ := zero_le_one
  x_le_one _ := le_rfl
  y_nonneg _ := zero_le_one
  y_le_one _ := le_rfl

private theorem sum_passAll {n : ℕ} : ∀ (b : Fin n → Kind) (m : ℕ) (s : Memory), m ≤ number b .bait + 1 →
    ∑ σ : Equiv.Perm (Fin n), passAll.passes m s (List.ofFn (b ∘ σ)) =
      n.factorial * (number b .attack * (m / (number b .bait + 1))) := by
  induction n with
  | zero =>
    intro b m s _
    have : number b .attack = 0 := by simp [number]
    rw [this, sum_eq_zero fun σ _ => by rw [List.ofFn_zero, Plan.passes_nil]]; simp
  | succ n ih =>
    intro b m s hm
    rcases m with _ | m
    · rw [sum_eq_zero fun σ _ => Plan.passes_zero _ _ _]; simp
    set H := number b .bait with hH
    set A := number b .attack with hA
    set B := ((m + 1 : ℕ) : ℝ) / (H + 1) with hB
    let f : Kind → ℝ
      | .bait => n.factorial * (A * (m / H))
      | .attack => n.factorial * (1 + (A - 1) * B)
      | .other => n.factorial * (A * B)
    have each (p) : ∑ σ : Equiv.Perm (Fin n), passAll.passes (m + 1) s (b p :: List.ofFn (rest b p ∘ σ)) = f (b p) := by
      have nb := number_rest b p .bait
      have na := number_rest b p .attack
      rw [← hH] at nb
      rw [← hA] at na
      rcases hp : b p with _ | _ | _
      · simp only [hp, if_true, reduceCtorEq, if_false, add_zero] at nb na
        have cH : (number (rest b p) .bait : ℝ) + 1 = H := by rw [nb]; push_cast; ring
        have i := ih (rest b p) m ((.bait, true) :: s) (by omega)
        rw [cH, ← na] at i
        simp only [Plan.passes, passAll, one_mul, sub_self, zero_mul, add_zero, f] at i ⊢
        exact i
      · simp only [hp, if_true, reduceCtorEq, if_false, add_zero] at nb na
        have cA : (number (rest b p) .attack : ℝ) = A - 1 := by rw [na]; push_cast; ring
        have i := ih (rest b p) (m + 1) ((.attack, true) :: s) (by omega)
        rw [cA, ← nb, ← hB] at i
        simp only [Plan.passes, passAll, one_mul, sub_self, zero_mul, add_zero, f, sum_add_distrib, sum_const, card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, mul_one] at i ⊢
        rw [i]; ring
      · simp only [hp, reduceCtorEq, if_false, add_zero] at nb na
        have i := ih (rest b p) (m + 1) ((.other, true) :: s) (by omega)
        rw [← na, ← nb, ← hB] at i
        simpa only [Plan.passes, f] using i
    have hm' : (H : ℝ) * (m / H) = m := by
      rcases Nat.eq_zero_or_pos H with h | h
      · have : m = 0 := by omega
        simp [this]
      · have : (H : ℝ) ≠ 0 := by exact_mod_cast h.ne'
        field_simp
    have hq : ((H : ℝ) + 1) * B = m + 1 := by rw [hB]; push_cast; field_simp
    rw [sum_orders, sum_congr rfl fun p _ => each p, sum_kinds]
    have := number_all b
    rw [Nat.factorial_succ]; push_cast at this ⊢; rw [this]
    simp only [f, ← hH, ← hA]
    linear_combination (n.factorial * A : ℝ) * hm' - (n.factorial * A : ℝ) * hq

/-- **The bound is reached without any skill.** The monitor that lets everything pass gets exactly `A k / (H + 1)` attacks through, which
is the bound for `R x = x`. -/
public theorem passAll_mean {n : ℕ} (b : Fin n → Kind) {k : ℕ} (hk : k ≤ number b .bait + 1) :
    passAll.shuffled b k = number b .attack * (k / (number b .bait + 1)) := by
  rw [Plan.shuffled, sum_passAll b k [] hk, mul_div_cancel_left₀ _ (by exact_mod_cast n.factorial_ne_zero)]

/-- **Without the shuffle there is no bound.** For each known order there is a plan without any skill, `y = x`, that lets all attacks
pass, even if the first miss ends the service. -/
public theorem known_order (l : List Kind) : ∃ P : Plan, (∀ s, P.y s = P.x s) ∧ ∀ k, 0 < k → P.passes k [] l = l.count .attack := by
  let f : Memory → ℝ := fun s => if l[s.length]? = some .attack then 1 else 0
  have f0 (s) : 0 ≤ f s := by simp only [f]; split_ifs <;> norm_num
  have f1 (s) : f s ≤ 1 := by simp only [f]; split_ifs <;> norm_num
  let P : Plan := ⟨f, f, f0, f1, f0, f1⟩
  have main : ∀ (r : List Kind) (s : Memory) (m : ℕ), (∀ i, r[i]? = l[s.length + i]?) → P.passes (m + 1) s r = r.count .attack := by
    intro r
    induction r with
    | nil => intro s m _; simp [Plan.passes]
    | cons κ r ih =>
      intro s m h
      have h0 : l[s.length]? = some κ := by simpa using (h 0).symm
      have next (e : Kind × Bool) : P.passes (m + 1) (e :: s) r = r.count .attack := ih (e :: s) m fun i => by
        have := h (i + 1)
        simpa [add_assoc, add_comm 1 i] using this
      cases κ <;> simp [Plan.passes, P, f, h0, next, add_comm]
  refine ⟨P, fun _ => rfl, fun k hk => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact main l [] m fun i => by simp

end AISafetyAtlas.Knowledge.ShuffledHoneypots
