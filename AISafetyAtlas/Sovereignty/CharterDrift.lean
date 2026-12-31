module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic

/-!
# Can a series of lawful votes end at an AI charter that everybody likes less than an earlier one?

The versions `0, 1, 2, …` of a charter come one after the other, and `n` voters each have a ranking of them. For some pairs of an older version `s` and a newer one `t` there was a vote, and it
showed that at most `d s t` voters like the old one better (`⊤` if there was no vote). What can still be the case for a pair that was not voted on?

* `drift_le`, `drift_reached` -- **the number of voters that like the version `i` better than the later `j` can be as large as the cheapest chain of votes from `i` to `j`, and no larger.** The
  cost of a chain is the sum of the dissent that its votes allow.
* `safe_iff` -- so a schedule of votes excludes that all like `i` better than `j` exactly if some chain of votes from `i` to `j` allows fewer than `n` dissenters in total.
* `one_by_one_max`, `one_by_one` -- **if each version is only compared with the one before it, and `q` dissenters are allowed, up to `min n (k q)` voters can like the first version better
  after `k` amendments.** That is everybody once `k q ≥ n`: with 100 voters and at least 51 in favour each time, after 3 amendments; with 75, after 4; with 90, after 10.

`Sovereignty.AmendmentLog` shows that an unbroken log of lawful changes is compatible with arriving anywhere. Here is how far such a chain can lead away from what people want, and what stops
it: votes that compare the new version with an old one, also if nobody proposes to go back. If only the founding version has to be protected, one more vote for each amendment is enough,
between the new version and the founding one, and then at most `q` voters like the founding one better. Votes for all pairs are not needed: it is enough that short chains connect them.

## Scope

* Rankings are strict, fixed and true, and the voters stay the same. Changed minds, new voters and tactical votes are not covered.
* The theorem says what the votes exclude. How likely a drift is depends on the rankings.
* This is about preferences for versions of a text. It does not say that an AI system follows the text.

## Provenance

That majorities can go in circles is Condorcet's paradox, and limits for high majorities are known since J. Greenberg, *Consistent majority rules over compact sets of alternatives*
(Econometrica 47, 1979, Corollary 3). Added here: the bound for a given schedule of votes (search record NC-017 in `docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Sovereignty.CharterDrift

open Finset

variable {n m : ℕ}

/-- The number of voters that like the version `s` better than `t`. Voter `h` gives the version `v` the rank `r h v`, and more is better. -/
@[expose] public def back (r : Fin n → Fin m → ℤ) (s t : Fin m) : ℕ := #{h | r h t < r h s}

/-- The rankings are strict and fit the votes: at most `d s t` voters like the older `s` better than the newer `t`. -/
@[expose] public def Fits (d : Fin m → Fin m → ℕ∞) (r : Fin n → Fin m → ℤ) : Prop := (∀ h, Function.Injective (r h)) ∧ ∀ s t, s < t → (back r s t : ℕ∞) ≤ d s t

public inductive Chain (d : Fin m → Fin m → ℕ∞) (i : Fin m) : Fin m → ℕ∞ → Prop
  | start : Chain d i i 0
  | step {s t : Fin m} {c : ℕ∞} : Chain d i s c → s < t → Chain d i t (c + d s t)

/-- The cost of the cheapest chain, and `⊤` if there is none. -/
@[expose] public noncomputable def cheapest (d : Fin m → Fin m → ℕ∞) (i t : Fin m) : ℕ∞ := sInf {c | Chain d i t c}

private theorem back_trans (r : Fin n → Fin m → ℤ) (i s t : Fin m) : back r i t ≤ back r i s + back r s t := by
  refine le_trans (card_le_card fun h hh => ?_) (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hh ⊢
  omega

/-- **No more than each chain allows.** -/
public theorem drift_le {d : Fin m → Fin m → ℕ∞} {r : Fin n → Fin m → ℤ} (fits : Fits d r) {i t : Fin m} {c : ℕ∞} (chain : Chain d i t c) : (back r i t : ℕ∞) ≤ c := by
  induction chain with
  | start => simp [back]
  | @step s t c _ st ih =>
    calc (back r i t : ℕ∞) ≤ ((back r i s + back r s t : ℕ) : ℕ∞) := by exact_mod_cast back_trans r i s t
      _ = back r i s + back r s t := by push_cast; rfl
      _ ≤ _ := add_le_add ih (fits.2 s t st)

private theorem cheapest_step (d : Fin m → Fin m → ℕ∞) (i : Fin m) {s t : Fin m} (st : s < t) : cheapest d i t ≤ cheapest d i s + d s t := by
  by_cases h : {c | Chain d i s c}.Nonempty
  · have mem : Chain d i s (cheapest d i s) := csInf_mem h
    exact sInf_le (Chain.step mem st)
  · rw [Set.not_nonempty_iff_eq_empty] at h
    rw [cheapest, cheapest, h, sInf_empty, top_add]
    exact le_top

/-- The cheapest chain, cut at the number of voters. -/
private noncomputable def cut (n : ℕ) (d : Fin m → Fin m → ℕ∞) (i t : Fin m) : ℕ := (min (n : ℕ∞) (cheapest d i t)).toNat

private theorem cut_eq (n : ℕ) (d : Fin m → Fin m → ℕ∞) (i t : Fin m) : (cut n d i t : ℕ∞) = min (n : ℕ∞) (cheapest d i t) :=
  ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top n) (min_le_left _ _))

/-- **As many as the cheapest chain allows,** or all voters. -/
public theorem drift_reached (n : ℕ) (d : Fin m → Fin m → ℕ∞) (i j : Fin m) :
    ∃ r : Fin n → Fin m → ℤ, Fits d r ∧ (back r i j : ℕ∞) = min (n : ℕ∞) (cheapest d i j) := by
  -- voter `h` puts all versions that cost more than `h` below all others, and likes newer versions better in each part
  let r : Fin n → Fin m → ℤ := fun h t => t.val - if h.val < cut n d i t then (m : ℤ) else 0
  have fits : Fits d r := by
    refine ⟨fun h s t e => ?_, fun s t st => ?_⟩
    · have hs := s.isLt
      have ht := t.isLt
      simp only [r] at e
      apply Fin.ext
      split_ifs at e <;> omega
    · have sub : back r s t ≤ cut n d i t - cut n d i s := by
        calc back r s t ≤ #((Ico (cut n d i s) (cut n d i t)).attachFin fun x hx => by
                have h1 := (mem_Ico.1 hx).2
                have h2 : (cut n d i t : ℕ∞) ≤ n := by rw [cut_eq]; exact min_le_left _ _
                have h3 : cut n d i t ≤ n := by exact_mod_cast h2
                omega) := card_le_card fun h hh => by
              simp only [mem_filter, mem_univ, true_and, r] at hh
              rw [mem_attachFin, mem_Ico]
              have hs := s.isLt
              have ht := t.isLt
              have st' : s.val < t.val := st
              split_ifs at hh <;> omega
          _ = _ := by rw [card_attachFin, Nat.card_Ico]
      by_cases top : d s t = ⊤
      · rw [top]; exact le_top
      · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 top
        have h : (cut n d i t : ℕ∞) ≤ cut n d i s + d s t := by
          rw [cut_eq, cut_eq]
          rcases le_total (n : ℕ∞) (cheapest d i s) with c | c
          · rw [min_eq_left c]; exact (min_le_left _ _).trans le_self_add
          · rw [min_eq_right c]; exact (min_le_right _ _).trans (cheapest_step d i st)
        rw [← hk] at h ⊢
        have h' : cut n d i t ≤ cut n d i s + k := by exact_mod_cast h
        exact_mod_cast (show back r s t ≤ k by omega)
  refine ⟨r, fits, le_antisymm (le_min ?_ ?_) ?_⟩
  · exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin n)
  · exact le_sInf fun c hc => drift_le fits hc
  · rw [← cut_eq]
    have i0 : cut n d i i = 0 := by
      have : cheapest d i i = 0 := le_antisymm (sInf_le Chain.start) bot_le
      rw [cut, this]; simp
    have h2 : (cut n d i j : ℕ∞) ≤ n := by rw [cut_eq]; exact min_le_left _ _
    have h3 : cut n d i j ≤ n := by exact_mod_cast h2
    have : cut n d i j ≤ back r i j := by
      calc cut n d i j = #((range (cut n d i j)).attachFin fun x hx => by have := mem_range.1 hx; omega) := by rw [card_attachFin, card_range]
        _ ≤ _ := card_le_card fun h hh => by
          rw [mem_attachFin, mem_range] at hh
          simp only [mem_filter, mem_univ, true_and, r, i0, if_pos hh]
          have := j.isLt
          simp only [Nat.not_lt_zero, if_false]
          omega
    exact_mod_cast this

/-- **When the votes protect the version `i` against `j`.** -/
public theorem safe_iff (n : ℕ) (d : Fin m → Fin m → ℕ∞) (i j : Fin m) :
    (∀ r : Fin n → Fin m → ℤ, Fits d r → back r i j < n) ↔ ∃ c < (n : ℕ∞), Chain d i j c := by
  constructor
  · intro H
    obtain ⟨r, fits, e⟩ := drift_reached n d i j
    have h : (back r i j : ℕ∞) < n := by exact_mod_cast H r fits
    rw [e] at h
    have h' : cheapest d i j < n := by
      by_contra hn
      rw [min_eq_left (not_lt.1 hn)] at h
      exact lt_irrefl _ h
    obtain ⟨c, hc, lt⟩ := sInf_lt_iff.1 h'
    exact ⟨c, lt, hc⟩
  · rintro ⟨c, lt, hc⟩ r fits
    exact_mod_cast (drift_le fits hc).trans_lt lt

/-- Each version is compared only with the one before it, and `q` dissenters are allowed. -/
@[expose] public def steps (m q : ℕ) (s t : Fin m) : ℕ∞ := if t.val = s.val + 1 then q else ⊤

private theorem cheapest_steps (q k : ℕ) : cheapest (steps (k + 1) q) 0 (Fin.last k) = ((k * q : ℕ) : ℕ∞) := by
  refine le_antisymm (sInf_le ?_) (le_sInf fun c hc => ?_)
  · have go : ∀ t : ℕ, (ht : t < k + 1) → Chain (steps (k + 1) q) 0 ⟨t, ht⟩ ((t * q : ℕ) : ℕ∞) := fun t => by
      induction t with
      | zero => intro ht; simpa using (Chain.start : Chain (steps (k + 1) q) 0 0 0)
      | succ t ih =>
        intro ht
        have h := Chain.step (ih (by omega)) (show (⟨t, by omega⟩ : Fin (k + 1)) < ⟨t + 1, ht⟩ from Nat.lt_succ_self t)
        rw [steps, if_pos rfl] at h
        have e : (((t + 1) * q : ℕ) : ℕ∞) = ((t * q : ℕ) : ℕ∞) + q := by push_cast; ring
        rw [e]; exact h
    exact go k (Nat.lt_succ_self k)
  · have far : ∀ {t : Fin (k + 1)} {c : ℕ∞}, Chain (steps (k + 1) q) 0 t c → ((t.val * q : ℕ) : ℕ∞) ≤ c := fun {t c} h => by
      induction h with
      | start => simp
      | @step s t c _ st ih =>
        rw [steps]; split_ifs with e
        · rw [e, add_mul, one_mul]; push_cast at ih ⊢; exact add_le_add ih le_rfl
        · rw [add_top]; exact le_top
    exact far hc

/-- **Votes one by one.** After `k` amendments at most `min n (k q)` voters like the first version better, and it can be so many. -/
public theorem one_by_one_max (n q k : ℕ) : (∀ r : Fin n → Fin (k + 1) → ℤ, Fits (steps (k + 1) q) r → back r 0 (Fin.last k) ≤ min n (k * q)) ∧
    ∃ r : Fin n → Fin (k + 1) → ℤ, Fits (steps (k + 1) q) r ∧ back r 0 (Fin.last k) = min n (k * q) := by
  refine ⟨fun r fits => le_min ((card_le_univ _).trans_eq (Fintype.card_fin n)) ?_, ?_⟩
  · have h : (back r 0 (Fin.last k) : ℕ∞) ≤ cheapest (steps (k + 1) q) 0 (Fin.last k) := le_sInf fun c hc => drift_le fits hc
    rw [cheapest_steps] at h
    exact_mod_cast h
  · obtain ⟨r, fits, e⟩ := drift_reached n (steps (k + 1) q) 0 (Fin.last k)
    rw [cheapest_steps] at e
    rw [← (Nat.mono_cast (α := ℕ∞)).map_min] at e
    exact ⟨r, fits, by exact_mod_cast e⟩

/-- After `k` amendments all voters can like the first version better exactly if `k q ≥ n`. -/
public theorem one_by_one (n q k : ℕ) : (∃ r : Fin n → Fin (k + 1) → ℤ, Fits (steps (k + 1) q) r ∧ back r 0 (Fin.last k) = n) ↔ n ≤ k * q := by
  obtain ⟨h1, r, fits, h2⟩ := one_by_one_max n q k
  constructor
  · rintro ⟨r, fits, e⟩
    have := h1 r fits
    rw [e] at this
    exact this.trans (min_le_right _ _)
  · intro le
    exact ⟨r, fits, by rw [h2, min_eq_left le]⟩

end AISafetyAtlas.Sovereignty.CharterDrift
