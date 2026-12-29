module

public import AISafetyAtlas.Compositional.SafeGroups
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Worked examples: from tests of pairs to teams

* `card_teams_of_three` -- four tools, of which one reads private files and one sends messages. Every
  pair but one is unflagged; two of the four teams of three are.
* `card_teams_reached` -- a clean pool of three among four tools reaches the bound.
* `hundred_tools` -- 100 tools, at least one pair in ten bad: fewer than 32 percent of the teams of 20
  are acceptable.
* `share_of_teams`, `clean_pool_of_94` -- the same in shares, and a family that meets the hypotheses: 94 tools
  that are fine together, and six that are bad with everything.
* `agent_skills_of_ten` -- the counts in *When Safe Skills Collide*, arXiv:2606.00448: 651 agent skills,
  each unflagged alone, with 47,075 of the 211,575 pairs flagged. Fewer than 28.7 percent of the sets of
  ten are unflagged by the same rule. That paper leaves larger sets to future work. Its flag is a
  static warning; its human audit finds that most flagged pairs are not real risks.
* `every_trio_forces`, `every_trio_reveals` -- one pair out of three that can force an outcome, or that
  settles a secret, leaves no group of three that cannot.
* `adding_can_help` -- the condition is needed. With a monitor, a group can be acceptable while a part
  of it is not.
-/

namespace AISafetyAtlas.Examples.Compositional.SafeGroups

open Finset AISafetyAtlas.Compositional.SafeGroups
open AISafetyAtlas

/-- What each of four tools can do: `0` is reading private files and `1` is sending messages. -/
def can : Fin 4 → Finset (Fin 2) := ![{0}, {1}, ∅, ∅]

/-- A team is unflagged when it cannot both read and send. -/
abbrev Unflagged (g : Finset (Fin 4)) : Prop := g.biUnion can ≠ univ

theorem unflagged_down : ∀ g h, g ⊆ h → Unflagged h → Unflagged g :=
  fun _ _ hgh ho hu => ho (univ_subset_iff.1 (hu ▸ biUnion_subset_biUnion_of_subset_left can hgh))

theorem card_pairs : (okGroups univ Unflagged 2).card = 5 := by decide +kernel

theorem card_teams_of_three : (okGroups univ Unflagged 3).card = 2 := by decide +kernel

/-- The bound, from the count of pairs alone: fewer than `4.choose 3 = 4` teams of three. -/
example : (okGroups univ Unflagged 3).card < Nat.choose 4 3 :=
  card_okGroups_lt unflagged_down (r := 2) (by omega) (by omega) (by simp) (by rw [card_pairs]; decide)

/-- With a clean pool of three among four tools, the acceptable groups are counted by `3.choose k`. -/
theorem card_teams_reached (k : ℕ) :
    (okGroups (univ : Finset (Fin 4)) (· ⊆ ({0, 1, 2} : Finset (Fin 4))) k).card = Nat.choose 3 k :=
  card_okGroups_subset (subset_univ _) k

/-- One bad pair in ten leaves fewer than 32 percent of the teams of 20. -/
theorem hundred_tools {Ok : Finset (Fin 100) → Prop} [DecidablePred Ok]
    (down : ∀ g h, g ⊆ h → Ok h → Ok g) (h : 10 * (okGroups univ Ok 2).card ≤ 9 * Nat.choose 100 2) :
    100 * (okGroups univ Ok 20).card < 32 * Nat.choose 100 20 := by
  have h2 : (okGroups univ Ok 2).card < Nat.choose 95 2 := by
    have e : 9 * Nat.choose 100 2 < 10 * Nat.choose 95 2 := by decide +kernel
    omega
  have := card_okGroups_lt down (k := 20) (by omega) (by omega) (by simp) h2
  have e : 100 * Nat.choose 95 20 < 32 * Nat.choose 100 20 := by decide +kernel
  omega

/-- The same in shares: the share of acceptable teams of `k`, squared, is below `0.903 ^ k`. -/
theorem share_of_teams {Ok : Finset (Fin 100) → Prop} [DecidablePred Ok]
    (down : ∀ g h, g ⊆ h → Ok h → Ok g) (h : 10 * (okGroups univ Ok 2).card ≤ 9 * Nat.choose 100 2)
    {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 95) :
    ((okGroups univ Ok k).card / (Nat.choose 100 k) : ℝ) ^ 2 < (903 / 1000) ^ k := by
  have h2 : (okGroups univ Ok 2).card < Nat.choose 95 2 := by
    have e : 9 * Nat.choose 100 2 < 10 * Nat.choose 95 2 := by decide +kernel
    omega
  have := okShare_pow_lt down (r := 2) (by omega) hk hk' (by simp) h2
  rw [card_univ, Fintype.card_fin] at this
  refine this.trans_le (pow_le_pow_left₀ (by unfold poolShare; positivity) ?_ k)
  have a : Nat.choose 95 2 = 4465 := by decide +kernel
  have b : Nat.choose 100 2 = 4950 := by decide +kernel
  rw [poolShare, a, b]
  norm_num

/-- 94 tools that are fine together, and six that are bad with everything. -/
theorem clean_pool_of_94 {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ 95) :
    ((Nat.choose 94 k : ℝ) / Nat.choose 100 k) ^ 2 < (903 / 1000) ^ k := by
  have hc : (univ.filter fun i : Fin 100 => (i : ℕ) < 94).card = 94 := by decide +kernel
  have e (j : ℕ) := card_okGroups_subset (subset_univ (univ.filter fun i : Fin 100 => (i : ℕ) < 94)) j
  rw [hc] at e
  have := share_of_teams (fun _ _ hgh ho => hgh.trans ho) (by rw [e]; decide +kernel) hk hk'
  rwa [e] at this

open Classical in
/-- The published counts for agent skills. -/
theorem agent_skills_of_ten {C : Type*} (cap : Fin 651 → Set C) (Bad : Set (Set C))
    (h : (okGroups univ (fun g => ∀ f ∈ Bad, ¬ f ⊆ ⋃ i ∈ g, cap i) 2).card = 211575 - 47075) :
    1000 * (okGroups univ (fun g => ∀ f ∈ Bad, ¬ f ⊆ ⋃ i ∈ g, cap i) 10).card <
      287 * Nat.choose 651 10 := by
  have := card_unflagged_lt cap Bad (s := univ) (r := 2) (k := 10) (m := 575) (by omega) (by omega)
    (by simp) (h.trans_lt (by decide +kernel))
  have e : 1000 * Nat.choose 575 10 < 287 * Nat.choose 651 10 := by decide +kernel
  omega

/-- One unacceptable pair leaves fewer than three acceptable pairs among three parts. -/
theorem card_pairs_lt {Ok : Finset (Fin 3) → Prop} [DecidablePred Ok] (h : ¬ Ok {0, 1}) :
    (okGroups univ Ok 2).card < Nat.choose 3 2 := by
  have hs : okGroups univ Ok 2 ⊂ (univ : Finset (Fin 3)).powersetCard 2 :=
    filter_ssubset.2 ⟨{0, 1}, by decide +kernel, h⟩
  simpa using card_lt_card hs

/-- Three voters say yes or no. -/
def vote : Sovereignty.GameForm (Fin 3) (Fin 3 → Bool) where
  strategy _ := Bool
  outcome s := s

instance (i : Fin 3) : Nonempty (vote.strategy i) := ⟨true⟩

/-- The first two voters say yes. -/
def firstTwo : Set (Fin 3 → Bool) := {s | s 0 = true ∧ s 1 = true}

open Classical in
/-- Voters `0` and `1` force that both say yes, so no group of three is unable to. -/
theorem every_trio_forces :
    (okGroups univ (fun g : Finset (Fin 3) => ¬ Sovereignty.Forces vote (g : Set (Fin 3)) firstTwo)
      3).card = 0 := by
  refine Nat.lt_one_iff.1 (card_powerless_lt (r := 2) (k := 3) (m := 3) (by omega) (by omega)
    (by simp) (card_pairs_lt (not_not.2 ⟨fun _ => true, fun s hs => ?_⟩)))
  exact ⟨hs ⟨0, by simp⟩, hs ⟨1, by simp⟩⟩

/-- Two hidden bits and a constant. -/
def released : Fin 3 → Bool × Bool → Bool := ![Prod.fst, Prod.snd, fun _ => true]

open Classical in
/-- The secret is whether the hidden bits differ. Facts `0` and `1` settle it together, so no set of
three facts leaves it open. -/
theorem every_trio_reveals :
    (okGroups univ (fun g : Finset (Fin 3) => ¬ Knowledge.Knowable
      (fun ω (i : {i // i ∈ g}) => released i ω) fun ω => xor ω.1 ω.2) 3).card = 0 := by
  refine Nat.lt_one_iff.1 (card_harmless_lt released _ (r := 2) (k := 3) (m := 3) (by omega)
    (by omega) (by simp) (card_pairs_lt (not_not.2 ?_)))
  exact ⟨fun o => xor (o ⟨0, by simp⟩) (o ⟨1, by simp⟩), fun _ => rfl⟩

/-- Fact `0` alone does not settle the secret. -/
theorem one_fact_is_harmless : ¬ Knowledge.Knowable (released 0) fun ω => xor ω.1 ω.2 := by
  rintro ⟨d, hd⟩
  have h0 := hd (true, false)
  have h1 := hd (true, true)
  simp only [released, Matrix.cons_val_zero] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

/-- Tool `0` is acceptable only next to the monitor `1`: the pair is acceptable and `0` alone is not. -/
theorem adding_can_help : ¬ ∀ g h : Finset (Fin 2), g ⊆ h → (0 ∈ h → 1 ∈ h) → (0 ∈ g → 1 ∈ g) := by
  decide

end AISafetyAtlas.Examples.Compositional.SafeGroups
