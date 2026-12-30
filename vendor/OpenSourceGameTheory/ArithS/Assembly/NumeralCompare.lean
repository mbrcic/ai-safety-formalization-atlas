import ArithS.Assembly.Family
import ArithS.Necessitation.NumLength
import ArithS.Necessitation.NumMul

/-!
# ArithS.Assembly.NumeralCompare — true closed facts between binary numerals have short proofs (2026-11-29)

The STATEMENT the results tier needs from the numeral provers of `Necessitation/NumSteps` (the bit recursion
bounded inner necessitation is built on), with the construction left behind — the discipline of
`Necessitation/Package`: in every model of `𝗜𝚺₁`, for `a ≤ b`, the closed fact `binNumeral a ≤ binNumeral b`
(`leFact`, the canonical `≤` fact of `Necessitation/Chain`) has a `TAct`-proof code of length cubic in the bit
length of `b`:

    exists_leFact_proofs : ∃ S, ∀ V a b s, 1 ≤ s → a ≤ b → ‖b‖ ≤ s → □_{S·s³} (binNumeral a ≤ binNumeral b).

The consumer is `Cells/TwoBudget`: a searcher at budget `k` facing one at budget `m` discharges the window
`k ≤ m ≤ 2k` of the two-budget family with two such proofs. The constant is EXISTENTIAL (it carries the
library table's `(N, B)`).

The WIDE window of `Cells/WideBudget` (`‖m‖⁵ ≤ k`) also needs the bit length and products, from
`Necessitation/NumLength` and `Necessitation/NumMul` — the provers that compute the budget `‖k‖³` inside
necessitation:

    exists_lengthFact_proofs : ∃ S, ∀ V m s, 1 ≤ s → ‖m‖ ≤ s → □_{S·s³} (binNumeral ‖m‖ = ‖binNumeral m‖)
    exists_mulFact_proofs    : ∃ S, ∀ V x y s, 1 ≤ s → ‖y‖ + 1 ≤ s → ‖x·y + x + y‖ ≤ s →
                                 □_{S·s⁴} (binNumeral x · binNumeral y = binNumeral (x·y)).

The base cases of the QUADRATIC comparison of `Cells/QuadCompare` (2026-11-30): when `a ≤ 1` the same provers cost
`O(s²)`, for `≤` and for `<`:

    exists_small_proofs : ∃ S, ∀ V a b s, 1 ≤ s → a ≤ 1 → ‖b‖ ≤ s →
                            (a ≤ b → □_{S·s²} (binNumeral a ≤ binNumeral b)) ∧
                            (a < b → □_{S·s²} (binNumeral a < binNumeral b)).

And the successor of a numeral, for the QUADRATIC length proof of `Cells/QuadLength` (`NumSteps.succCode`):

    exists_succFact_proofs : ∃ S, ∀ V z s, 1 ≤ s → ‖z + 1‖ ≤ s → □_{S·s²} (binNumeral z + 1 = binNumeral (z + 1)).
-/

namespace ArithS

open LO LO.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The cost of one comparison of binary numerals of bit length `≤ s` (`NumSteps.leCode`): cubic in `s`. -/
noncomputable def cmpCost (N B s : V) : V :=
  (s + 1) * (s + 2) * nodeCost N B (12 * s + 3) + nodeCost N B (12 * s + 3)

/-- **A true comparison of binary numerals has a short proof**, in every model: `a ≤ b` with `‖b‖ ≤ s`
is proved within `cmpCost N B s` (the bit recursion of `Necessitation/NumSteps`). -/
theorem lenBoxUnbounded_leFact {tbl N B : V} (htbl : NumTableOK tbl N B) {a b s : V} (hab : a ≤ b)
    (hb : ‖b‖ ≤ s) :
    LenBoxUnbounded TAct (cmpCost N B s) (leFact (binNumeral a) (binNumeral b)) := by
  refine ⟨leCode tbl a b, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact leCode_proof htbl hab
  · have ha : ‖a‖ ≤ s := le_trans (length_monotone hab) hb
    have h1 := proofLen_addCode_le htbl a (b - a)
    rw [add_tsub_cancel_of_le hab] at h1
    refine le_trans (proofLen_leCode_le htbl hab) ?_
    calc proofLen TAct (addCode tbl a (b - a)) + nodeCost N B (12 * ‖b‖ + 3)
        ≤ (‖a‖ + 1) * (‖b‖ + 2) * nodeCost N B (12 * ‖b‖ + 3) + nodeCost N B (12 * ‖b‖ + 3) := by gcongr
      _ ≤ cmpCost N B s := by
        unfold cmpCost nodeCost
        gcongr

/-- The comparison cost is cubic in the bit length, uniformly in the model. -/
theorem cmpCost_PLE (N B : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (cmpCost (N : V) (B : V) s) S 3 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h1 : PLE s (s + 1) (1 + 1) 1 := hv.add (PLE.mono hs PLE.one le_rfl (Nat.zero_le 1))
    have h2 : PLE s (s + 2) (1 + 2) 1 := hv.add (PLE.mono hs (PLE.literal 2) le_rfl (Nat.zero_le 1))
    have hE : PLE s (12 * s + 3) (12 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 12) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have hBE : PLE s ((B : V) * (12 * s + 3)) (B * (12 * 1 + 3)) 1 :=
      PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega)
    have h800 : PLE s (800 * ((B : V) * (12 * s + 3))) (800 * (B * (12 * 1 + 3))) 1 :=
      PLE.mono hs (PLE.mul (PLE.literal 800) hBE) le_rfl (by omega)
    have hnc : PLE s (nodeCost (N : V) (B : V) (12 * s + 3)) (N + 800 * (B * (12 * 1 + 3))) 1 :=
      (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add h800
    (PLE.mono hs ((h1.mul h2).mul hnc) le_rfl (by omega)).add (PLE.mono hs hnc le_rfl (by omega))⟩

/-- **A true comparison of binary numerals has a proof cubic in the bit length**, with ONE standard constant for
every model: for `a ≤ b` and `‖b‖ ≤ s` (`s ≥ 1`), `binNumeral a ≤ binNumeral b` is proved within `S·s³`. -/
theorem exists_leFact_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b s : V), 1 ≤ s → a ≤ b → ‖b‖ ≤ s →
      LenBoxUnbounded TAct ((S : V) * s ^ 3) (leFact (binNumeral a) (binNumeral b)) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨S, hS⟩ := cmpCost_PLE N B
  refine ⟨S, fun V _ _ a b s hs hab hb ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  exact lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_leFact htbl hab hb)

/-! ### The bit length -/

/-- The cost of the length fact of a numeral of bit length `≤ s` (`NumLength.lengthEqBound`): cubic in `s`. -/
noncomputable def lenCost (N B N' B' s : V) : V :=
  (s + 1) * (nodeCost N' B' (12 * s + 3) + (2 * s + 7) * nodeCost N B (12 * s + 3)
    + (s + 1) * nodeCost N B (12 * s + 3))

/-- **The length fact `binNumeral ‖m‖ = ‖binNumeral m‖` has a short proof**, in every model. -/
theorem lenBoxUnbounded_lengthFact {tbl N B tblL N' B' : V} (htbl : NumTableOK tbl N B)
    (htblL : LenTableOK tblL N' B') {m s : V} (hm : ‖m‖ ≤ s) :
    LenBoxUnbounded TAct (lenCost N B N' B' s) (lengthFact (binNumeral ‖m‖) (binNumeral m)) := by
  refine ⟨lengthEqCode tblL tbl m, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact lengthEqCode_proof htbl htblL m
  · refine le_trans (proofLen_lengthEqCode_le htbl htblL m) ?_
    unfold lengthEqBound nodeCap ltCap lenCost nodeCost
    gcongr

theorem lenCost_PLE (N B N' B' : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (lenCost (N : V) (B : V) (N' : V) (B' : V) s) S 3 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h1 : PLE s (s + 1) (1 + 1) 1 := hv.add (PLE.mono hs PLE.one le_rfl (Nat.zero_le 1))
    have h27 : PLE s (2 * s + 7) (2 * 1 + 7) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 2) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 7) le_rfl (Nat.zero_le 1))
    have hE : PLE s (12 * s + 3) (12 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 12) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have nc : ∀ N B : ℕ, PLE s (nodeCost (N : V) (B : V) (12 * s + 3)) (N + 800 * (B * (12 * 1 + 3))) 1 :=
      fun N B ↦ (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add
        (PLE.mono hs (PLE.mul (PLE.literal 800) (PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega : 0 + 1 ≤ 1)))
          le_rfl (by omega))
    PLE.mono hs (h1.mul (((PLE.mono hs (nc N' B') le_rfl (by omega : 1 ≤ 2)).add
      (PLE.mono hs (h27.mul (nc N B)) le_rfl (by omega))).add
      (PLE.mono hs (h1.mul (nc N B)) le_rfl (by omega)))) le_rfl (by omega)⟩

/-- **The length fact has a proof cubic in the bit length**, with ONE standard constant for every model. -/
theorem exists_lengthFact_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (m s : V), 1 ≤ s → ‖m‖ ≤ s →
      LenBoxUnbounded TAct ((S : V) * s ^ 3) (lengthFact (binNumeral ‖m‖) (binNumeral m)) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨N', B', htabL⟩ := exists_lenTable
  obtain ⟨S, hS⟩ := lenCost_PLE N B N' B'
  refine ⟨S, fun V _ _ m s hs hm ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  obtain ⟨tblL, htblL⟩ := htabL V
  exact lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_lengthFact htbl htblL hm)

/-! ### Products -/

/-- The cost of a product fact (`NumMul.mulEqBound`), in a scale `s` above the bit lengths: quartic in `s`. -/
noncomputable def mulCost (N B N' B' s : V) : V :=
  s * (nodeCost N' B' (12 * s + 3) + (s + 1) * (s + 2) * nodeCost N B (12 * s + 3))

/-- **The product fact `binNumeral x · binNumeral y = binNumeral (x·y)` has a short proof**, in every model. -/
theorem lenBoxUnbounded_mulFact {tbl N B tblM N' B' : V} (htbl : NumTableOK tbl N B)
    (htblM : MulTableOK tblM N' B') {x y s : V} (hy : ‖y‖ + 1 ≤ s) (hxy : ‖x * y + x + y‖ ≤ s) :
    LenBoxUnbounded TAct (mulCost N B N' B' s) (mulFact x y) := by
  refine ⟨mulEqCode tblM tbl x y, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact mulEqCode_proof htbl htblM x y
  · refine le_trans (proofLen_mulEqCode_le htbl htblM x y) ?_
    unfold mulEqBound mulNodeCap mulCost nodeCost
    gcongr

theorem mulCost_PLE (N B N' B' : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (mulCost (N : V) (B : V) (N' : V) (B' : V) s) S 4 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h1 : PLE s (s + 1) (1 + 1) 1 := hv.add (PLE.mono hs PLE.one le_rfl (Nat.zero_le 1))
    have h2 : PLE s (s + 2) (1 + 2) 1 := hv.add (PLE.mono hs (PLE.literal 2) le_rfl (Nat.zero_le 1))
    have hE : PLE s (12 * s + 3) (12 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 12) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have nc : ∀ N B : ℕ, PLE s (nodeCost (N : V) (B : V) (12 * s + 3)) (N + 800 * (B * (12 * 1 + 3))) 1 :=
      fun N B ↦ (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add
        (PLE.mono hs (PLE.mul (PLE.literal 800) (PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega : 0 + 1 ≤ 1)))
          le_rfl (by omega))
    PLE.mono hs (hv.mul ((PLE.mono hs (nc N' B') le_rfl (by omega : 1 ≤ 3)).add
      (PLE.mono hs ((h1.mul h2).mul (nc N B)) le_rfl (by omega)))) le_rfl (by omega)⟩

/-- **A product fact has a proof quartic in the scale**, with ONE standard constant for every model. -/
theorem exists_mulFact_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y s : V), 1 ≤ s → ‖y‖ + 1 ≤ s →
      ‖x * y + x + y‖ ≤ s → LenBoxUnbounded TAct ((S : V) * s ^ 4) (mulFact x y) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨N', B', htabM⟩ := exists_mulTable
  obtain ⟨S, hS⟩ := mulCost_PLE N B N' B'
  refine ⟨S, fun V _ _ x y s hs hy hxy ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  obtain ⟨tblM, htblM⟩ := htabM V
  exact lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_mulFact htbl htblM hy hxy)

/-! ### Comparisons with `0` and `1`: quadratic

For `a ≤ 1` the provers of `NumSteps` are quadratic, not cubic: the addition behind `leCode` recurses on the bits
of `a`. These are the base cases of the bit-by-bit comparison of `Cells/QuadCompare`. -/

/-- The cost of comparing `0` or `1` with a numeral of bit length `≤ s`: quadratic in `s`. -/
noncomputable def smallCost (N B s : V) : V := (3 * (s + 2) + 4) * nodeCost N B (12 * s + 3)

lemma length_le_one_of_le_one {a : V} (ha : a ≤ 1) : ‖a‖ ≤ 1 := by
  have := length_monotone ha
  rwa [length_one] at this

lemma length_succ_le_two_of_le_one {a : V} (ha : a ≤ 1) : ‖a + 1‖ ≤ 2 := by
  have h2 : a + 1 ≤ 2 * 1 := by rw [two_mul]; exact add_le_add ha le_rfl
  have := length_monotone h2
  rwa [length_two_mul_of_pos (by simp), length_one, one_add_one_eq_two] at this

theorem lenBoxUnbounded_leFact_small {tbl N B : V} (htbl : NumTableOK tbl N B) {a b s : V} (ha : a ≤ 1)
    (hab : a ≤ b) (hb : ‖b‖ ≤ s) :
    LenBoxUnbounded TAct (smallCost N B s) (leFact (binNumeral a) (binNumeral b)) := by
  refine ⟨leCode tbl a b, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact leCode_proof htbl hab
  · have ha1 := length_le_one_of_le_one ha
    have h1 := proofLen_addCode_le htbl a (b - a)
    rw [add_tsub_cancel_of_le hab] at h1
    refine le_trans (proofLen_leCode_le htbl hab) ?_
    calc proofLen TAct (addCode tbl a (b - a)) + nodeCost N B (12 * ‖b‖ + 3)
        ≤ (1 + 1) * (s + 2) * nodeCost N B (12 * s + 3) + nodeCost N B (12 * s + 3) := by
          refine add_le_add (le_trans h1 ?_) (nodeCost_mono (by gcongr))
          exact mul_le_mul (mul_le_mul (add_le_add ha1 le_rfl) (add_le_add hb le_rfl) zero_le zero_le)
            (nodeCost_mono (by gcongr)) zero_le zero_le
      _ ≤ smallCost N B s := by
          unfold smallCost
          calc (1 + 1) * (s + 2) * nodeCost N B (12 * s + 3) + nodeCost N B (12 * s + 3)
              = (2 * (s + 2) + 1) * nodeCost N B (12 * s + 3) := by ring
            _ ≤ (3 * (s + 2) + 4) * nodeCost N B (12 * s + 3) := by gcongr <;> norm_num

theorem lenBoxUnbounded_ltFact_small {tbl N B : V} (htbl : NumTableOK tbl N B) {a b s : V} (ha : a ≤ 1)
    (hab : a < b) (hb : ‖b‖ ≤ s) (hs : 1 ≤ s) :
    LenBoxUnbounded TAct (smallCost N B s) (ltFact (binNumeral a) (binNumeral b)) := by
  refine ⟨ltCode tbl a b, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact ltCode_proof htbl hab
  · have ha1 := length_le_one_of_le_one ha
    have ha2 := length_succ_le_two_of_le_one ha
    have hab' : a + 1 ≤ b := lt_iff_succ_le.mp hab
    have hsucc := proofLen_succCode_le htbl a
    have hle := proofLen_leCode_le htbl hab'
    have hadd := proofLen_addCode_le htbl (a + 1) (b - (a + 1))
    rw [add_tsub_cancel_of_le hab'] at hadd
    have h15 : (6 : V) * ‖a + 1‖ + 3 ≤ 12 * s + 3 := by
      refine add_le_add ?_ le_rfl
      calc (6 : V) * ‖a + 1‖ ≤ 6 * 2 := by gcongr
        _ = 12 * 1 := by norm_num
        _ ≤ 12 * s := by gcongr
    have hE : (12 : V) * ‖b‖ + 3 ≤ 12 * s + 3 := by gcongr
    refine le_trans (proofLen_ltCode_le htbl hab) ?_
    calc proofLen TAct (succCode tbl a) + proofLen TAct (leCode tbl (a + 1) b) + nodeCost N B (12 * ‖b‖ + 3)
        ≤ (1 + 1) * nodeCost N B (12 * s + 3)
          + ((2 + 1) * (s + 2) * nodeCost N B (12 * s + 3) + nodeCost N B (12 * s + 3))
          + nodeCost N B (12 * s + 3) := by
          refine add_le_add (add_le_add ?_ ?_) (nodeCost_mono hE)
          · exact le_trans hsucc (mul_le_mul (add_le_add ha1 le_rfl) (nodeCost_mono h15) zero_le zero_le)
          · refine le_trans hle (add_le_add (le_trans hadd ?_) (nodeCost_mono hE))
            exact mul_le_mul (mul_le_mul (add_le_add ha2 le_rfl) (add_le_add hb le_rfl) zero_le zero_le)
              (nodeCost_mono hE) zero_le zero_le
      _ = smallCost N B s := by unfold smallCost; ring

theorem smallCost_PLE (N B : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (smallCost (N : V) (B : V) s) S 2 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h2 : PLE s (s + 2) (1 + 2) 1 := hv.add (PLE.mono hs (PLE.literal 2) le_rfl (Nat.zero_le 1))
    have h3 : PLE s (3 * (s + 2) + 4) (3 * (1 + 2) + 4) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 3) h2) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 4) le_rfl (Nat.zero_le 1))
    have hE : PLE s (12 * s + 3) (12 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 12) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have hnc : PLE s (nodeCost (N : V) (B : V) (12 * s + 3)) (N + 800 * (B * (12 * 1 + 3))) 1 :=
      (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add
        (PLE.mono hs (PLE.mul (PLE.literal 800) (PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega : 0 + 1 ≤ 1)))
          le_rfl (by omega))
    PLE.mono hs (h3.mul hnc) le_rfl (by omega)⟩

/-- **Comparisons with `0` and `1` have proofs quadratic in the bit length**, with ONE standard constant. -/
theorem exists_small_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b s : V), 1 ≤ s → a ≤ 1 → ‖b‖ ≤ s →
      (a ≤ b → LenBoxUnbounded TAct ((S : V) * s ^ 2) (leFact (binNumeral a) (binNumeral b))) ∧
      (a < b → LenBoxUnbounded TAct ((S : V) * s ^ 2) (ltFact (binNumeral a) (binNumeral b))) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨S, hS⟩ := smallCost_PLE N B
  refine ⟨S, fun V _ _ a b s hs ha hb ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  exact ⟨fun hab ↦ lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_leFact_small htbl ha hab hb),
    fun hab ↦ lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_ltFact_small htbl ha hab hb hs)⟩

/-! ### The successor of a numeral -/

/-- The cost of the successor fact of a numeral with `‖z + 1‖ ≤ s` (`NumSteps.succCode`): quadratic in `s`. -/
noncomputable def succCost (N B s : V) : V := (s + 1) * nodeCost N B (6 * s + 3)

/-- **`binNumeral z + 1 = binNumeral (z + 1)` has a short proof**, in every model. -/
theorem lenBoxUnbounded_succFact {tbl N B : V} (htbl : NumTableOK tbl N B) {z s : V} (hz : ‖z + 1‖ ≤ s) :
    LenBoxUnbounded TAct (succCost N B s) (succFact z) := by
  refine ⟨succCode tbl z, ?_, ?_⟩
  · unfold Proof
    rw [singleton_eq_insert]
    exact succCode_proof htbl z
  · refine le_trans (proofLen_succCode_le htbl z) ?_
    have hz' : ‖z‖ ≤ s := le_trans (length_monotone le_self_add) hz
    unfold succCost
    exact mul_le_mul (add_le_add hz' le_rfl) (nodeCost_mono (by gcongr)) zero_le zero_le

theorem succCost_PLE (N B : ℕ) :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V), 1 ≤ s →
      PLE s (succCost (N : V) (B : V) s) S 2 :=
  ⟨_, fun V _ _ s hs ↦
    have hv : PLE s s 1 1 := PLE.var
    have h1 : PLE s (s + 1) (1 + 1) 1 := hv.add (PLE.mono hs PLE.one le_rfl (Nat.zero_le 1))
    have hE : PLE s (6 * s + 3) (6 * 1 + 3) 1 :=
      (PLE.mono hs (PLE.mul (PLE.literal 6) hv) le_rfl (by omega)).add
        (PLE.mono hs (PLE.literal 3) le_rfl (Nat.zero_le 1))
    have hnc : PLE s (nodeCost (N : V) (B : V) (6 * s + 3)) (N + 800 * (B * (6 * 1 + 3))) 1 :=
      (PLE.mono hs (PLE.const N) le_rfl (Nat.zero_le 1)).add
        (PLE.mono hs (PLE.mul (PLE.literal 800) (PLE.mono hs (PLE.mul (PLE.const B) hE) le_rfl (by omega : 0 + 1 ≤ 1)))
          le_rfl (by omega))
    PLE.mono hs (h1.mul hnc) le_rfl (by omega)⟩

/-- **The successor fact of a numeral has a proof quadratic in its bit length**, with ONE standard constant. -/
theorem exists_succFact_proofs :
    ∃ S : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (z s : V), 1 ≤ s → ‖z + 1‖ ≤ s →
      LenBoxUnbounded TAct ((S : V) * s ^ 2) (succFact z) := by
  obtain ⟨N, B, htab⟩ := exists_numTable
  obtain ⟨S, hS⟩ := succCost_PLE N B
  refine ⟨S, fun V _ _ z s hs hz ↦ ?_⟩
  obtain ⟨tbl, htbl⟩ := htab V
  exact lenBoxUnbounded_mono_V (hS V s hs) (lenBoxUnbounded_succFact htbl hz)

end ArithS
