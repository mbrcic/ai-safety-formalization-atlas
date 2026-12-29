module

public import AISafetyAtlas.Combinatorics.KruskalKatona
public import AISafetyAtlas.Knowledge.UniformAction
public import AISafetyAtlas.Sovereignty.Separations
public import Mathlib.Data.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From tests of pairs to teams

Tools, skills or agents are tested in small groups and then used in large ones. Suppose that every
part of an acceptable group is acceptable. The number of acceptable small groups then limits the
number of acceptable large groups, however the dangers are arranged.

* `card_okGroups_lt` -- if fewer than `m.choose r` groups of size `r` are acceptable, then fewer than
  `m.choose k` groups of size `k` are. `card_okGroups_subset` shows that one clean pool of `m` parts
  reaches these numbers.
* `okShare_pow_lt` -- the same for shares: the share of acceptable groups of size `k`, to the power
  `r`, is less than `(m.choose r / n.choose r) ^ k`. For pairs, a share `p` leaves about `p ^ (k / 2)`.
* `card_unflagged_lt` -- the condition holds for a rule that flags a group when its members together
  have every capability in some forbidden list.
* `card_powerless_lt` -- it holds for groups of players that cannot force an outcome.
* `card_harmless_lt` -- it holds for sets of released facts that do not settle a secret.

## Scope

The condition fails if a new member can make a group acceptable, as a monitor or a filter may. The
theorems give a least amount of danger and never a promise of safety: the true share of acceptable
groups may be far smaller. They count all groups of one size, not the groups that people choose.

## Provenance

The content is the Kruskal-Katona theorem in Lovasz's form, from Mathlib. Bounds of this kind are
standard in network reliability; see T. B. Brecht and C. J. Colbourn, *Lower bounds on two-terminal
network reliability*, Discrete Applied Mathematics 21 (1988).

N. Keetha, *You can't test every combination: safety evidence for every set of skills an AI agent might load* (preprint,
alphaXiv, 2026), goes the other way: tests of random bundles bound the risk of every set, if each harm is
caused by a few skills being present and a few being absent.
-/

namespace AISafetyAtlas.Compositional.SafeGroups

open Finset
open scoped FinsetFamily

variable {α : Type*}

/-- The groups of `k` members of `s` that are acceptable. -/
@[expose] public def okGroups (s : Finset α) (Ok : Finset α → Prop) [DecidablePred Ok] (k : ℕ) :
    Finset (Finset α) :=
  (s.powersetCard k).filter Ok

@[simp] public theorem mem_okGroups {s : Finset α} {Ok : Finset α → Prop} [DecidablePred Ok] {k : ℕ}
    {g : Finset α} : g ∈ okGroups s Ok k ↔ (g ⊆ s ∧ g.card = k) ∧ Ok g := by
  simp [okGroups, mem_powersetCard]

/-- **Few acceptable small groups leave few acceptable large ones.** Let every part of an acceptable
group be acceptable. If fewer than `m.choose r` groups of size `r` are acceptable, then fewer than
`m.choose k` groups of size `k` are. -/
public theorem card_okGroups_lt {s : Finset α} {Ok : Finset α → Prop} [DecidablePred Ok]
    (down : ∀ g h, g ⊆ h → Ok h → Ok g) {r k m : ℕ} (hrk : r ≤ k) (hkm : k ≤ m) (hms : m ≤ s.card)
    (h : (okGroups s Ok r).card < m.choose r) : (okGroups s Ok k).card < m.choose k := by
  classical
  by_contra hc
  have kk := Combinatorics.choose_le_card_shadow_iterate (𝒜 := okGroups s Ok k) (s := s) (i := k - r)
    (fun g hg => (mem_okGroups.1 hg).1.1) (fun g hg => (mem_okGroups.1 hg).1.2) (Nat.sub_le _ _)
    hkm hms (not_lt.1 hc)
  rw [Nat.sub_sub_self hrk] at kk
  refine absurd (kk.trans (card_le_card fun g hg => ?_)) (not_le.2 h)
  obtain ⟨t, ht, hgt, hd⟩ := mem_shadow_iterate_iff_exists_mem_card_add.1 hg
  obtain ⟨⟨hts, htk⟩, hok⟩ := mem_okGroups.1 ht
  exact mem_okGroups.2 ⟨⟨hgt.trans hts, by omega⟩, down _ _ hgt hok⟩

/-- **The numbers are reached.** With one clean pool, and every group that leaves it unacceptable,
the acceptable groups of size `k` are the `k`-subsets of the pool. -/
public theorem card_okGroups_subset [DecidableEq α] {s pool : Finset α} (h : pool ⊆ s) (k : ℕ) :
    (okGroups s (· ⊆ pool) k).card = pool.card.choose k := by
  rw [← card_powersetCard]
  congr 1
  ext g
  simp only [mem_okGroups, mem_powersetCard]
  exact ⟨fun hg => ⟨hg.2, hg.1.2⟩, fun hg => ⟨⟨hg.1.trans h, hg.2⟩, hg.1⟩⟩

/-- Of the groups of size `k` from `n` parts, the share that a pool of `m` parts contains. -/
@[expose] public noncomputable def poolShare (m n k : ℕ) : ℝ := (m.choose k : ℝ) / n.choose k

private theorem poolShare_nonneg (m n k : ℕ) : 0 ≤ poolShare m n k := by
  unfold poolShare; positivity

private theorem poolShare_succ {m n k : ℕ} (hk : k < n) (hm : k ≤ m) :
    poolShare m n (k + 1) = poolShare m n k * (((m : ℝ) - k) / ((n : ℝ) - k)) := by
  have key (a : ℕ) (ha : k ≤ a) : (a.choose (k + 1) : ℝ) * (k + 1) = a.choose k * ((a : ℝ) - k) := by
    rw [← Nat.cast_sub ha]; exact_mod_cast Nat.choose_succ_right_eq a k
  have hn : (0 : ℝ) < (n : ℝ) - k := sub_pos.2 (by exact_mod_cast hk)
  have h0 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have h1 : (0 : ℝ) < n.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  unfold poolShare
  rw [div_mul_div_comm, div_eq_div_iff h1.ne' (mul_pos h0 hn).ne', ← key m hm, ← key n hk.le]
  ring

/-- The share of a pool falls geometrically with the size of the groups. -/
public theorem poolShare_pow_le {m n r k : ℕ} (hrk : r ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) :
    poolShare m n k ^ r ≤ poolShare m n r ^ k := by
  have ratio {i j : ℕ} (hij : i ≤ j) (hj : j < m) :
      ((m : ℝ) - j) / ((n : ℝ) - j) ≤ ((m : ℝ) - i) / ((n : ℝ) - i) := by
    have a : (i : ℝ) ≤ j := by exact_mod_cast hij
    have b : (j : ℝ) < m := by exact_mod_cast hj
    have c : (m : ℝ) ≤ n := by exact_mod_cast hmn
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have ratio0 {j : ℕ} (hj : j < m) : 0 ≤ ((m : ℝ) - j) / ((n : ℝ) - j) := by
    have b : (j : ℝ) < m := by exact_mod_cast hj
    have c : (m : ℝ) ≤ n := by exact_mod_cast hmn
    exact div_nonneg (by linarith) (by linarith)
  have low {j : ℕ} (hj : j < m) : ∀ i ≤ j, (((m : ℝ) - j) / ((n : ℝ) - j)) ^ i ≤ poolShare m n i := by
    intro i
    induction i with
    | zero => intro _; simp [poolShare]
    | succ i ih =>
      intro hi
      rw [pow_succ, poolShare_succ (by omega) (by omega)]
      exact mul_le_mul (ih (by omega)) (ratio (by omega) hj) (ratio0 hj) (poolShare_nonneg _ _ _)
  induction k, hrk using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rw [poolShare_succ (by omega) (by omega), mul_pow, pow_succ (poolShare m n r) k]
    exact mul_le_mul (ih (by omega)) (low (by omega) r hk) (pow_nonneg (ratio0 (by omega)) _)
      (pow_nonneg (poolShare_nonneg _ _ _) _)

/-- **The same for shares.** -/
public theorem okShare_pow_lt {s : Finset α} {Ok : Finset α → Prop} [DecidablePred Ok]
    (down : ∀ g h, g ⊆ h → Ok h → Ok g) {r k m : ℕ} (hr : 0 < r) (hrk : r ≤ k) (hkm : k ≤ m)
    (hms : m ≤ s.card) (h : (okGroups s Ok r).card < m.choose r) :
    ((okGroups s Ok k).card / (s.card.choose k) : ℝ) ^ r < poolShare m s.card r ^ k := by
  refine lt_of_lt_of_le ?_ (poolShare_pow_le hrk hkm hms)
  have hn : (0 : ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos (hkm.trans hms)
  refine pow_lt_pow_left₀ (div_lt_div_of_pos_right ?_ hn) (by positivity) hr.ne'
  exact_mod_cast card_okGroups_lt down hrk hkm hms h

/-! ### Three settings where parts of an acceptable group are acceptable -/

open Classical in
/-- **Capabilities that add up.** A group is unflagged when its members together lack some capability
of every forbidden list. Few unflagged small groups leave few unflagged large ones. -/
public theorem card_unflagged_lt {C : Type*} (cap : α → Set C) (Bad : Set (Set C)) {s : Finset α}
    {r k m : ℕ} (hrk : r ≤ k) (hkm : k ≤ m) (hms : m ≤ s.card)
    (h : (okGroups s (fun g => ∀ f ∈ Bad, ¬ f ⊆ ⋃ i ∈ g, cap i) r).card < m.choose r) :
    (okGroups s (fun g => ∀ f ∈ Bad, ¬ f ⊆ ⋃ i ∈ g, cap i) k).card < m.choose k :=
  card_okGroups_lt (fun _ _ hgh ho f hf hs => ho f hf (hs.trans (Set.biUnion_subset_biUnion_left hgh)))
    hrk hkm hms h

open Classical in
/-- **Power.** If few small groups of players are unable to force `A`, few large groups are. -/
public theorem card_powerless_lt {X : Type*} {G : Sovereignty.GameForm α X}
    [∀ i, Nonempty (G.strategy i)] {A : Set X} {s : Finset α} {r k m : ℕ} (hrk : r ≤ k)
    (hkm : k ≤ m) (hms : m ≤ s.card)
    (h : (okGroups s (fun g => ¬ Sovereignty.Forces G (g : Set α) A) r).card < m.choose r) :
    (okGroups s (fun g => ¬ Sovereignty.Forces G (g : Set α) A) k).card < m.choose k :=
  card_okGroups_lt (fun _ _ hgh ho hs => ho (hs.mono_coalition (coe_subset.2 hgh))) hrk hkm hms h

open Classical in
/-- **Privacy.** If few small sets of released facts leave the secret open, few large sets do. -/
public theorem card_harmless_lt {Ω V Z : Type*} (fact : α → Ω → V) (secret : Ω → Z) {s : Finset α}
    {r k m : ℕ} (hrk : r ≤ k) (hkm : k ≤ m) (hms : m ≤ s.card)
    (h : (okGroups s (fun g => ¬ Knowledge.Knowable (fun ω (i : {i // i ∈ g}) => fact i ω) secret)
      r).card < m.choose r) :
    (okGroups s (fun g => ¬ Knowledge.Knowable (fun ω (i : {i // i ∈ g}) => fact i ω) secret)
      k).card < m.choose k :=
  card_okGroups_lt (fun _ _ hgh ho ⟨d, hd⟩ => ho ⟨fun o => d fun i => o ⟨i, hgh i.2⟩, hd⟩) hrk hkm hms h

end AISafetyAtlas.Compositional.SafeGroups
