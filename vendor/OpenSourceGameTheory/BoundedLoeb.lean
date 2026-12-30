import ArithS.PBLT

/-!
# Bounded Löb, from the open-source game theory project

Löb's theorem says: if a theory proves "if `p` has a proof, then `p`", it proves `p`. For programs that search for proofs up to a length `k`, the proofs
must be short. That is the bounded version, due to A. Critch.

Everything here is proved in `ColombanD/open-source-game-theory` by C. Duclaux, R. Formenti, P. Cobben, T. J. Zhang, B. Schölkopf and Z. Jin. This file only
puts their pieces together and restates the results.

* `bounded_loeb` -- for a family `p k` of sentences: if every short enough proof of `p k` makes `p k` true, then `p k` has a proof of a length below `k`, for
  all large `k`.
* `cooperates_with_itself` -- a program that cooperates if it finds a proof of length at most `k` that its opponent cooperates with it does
  cooperate with a copy of itself, for all large `k`.

The theory is Peano arithmetic with two constants for the two actions, and the length of a proof is its number of symbols.
-/

namespace BoundedLoeb

open ArithS LO LO.FirstOrder Arithmetic Bootstrapping

/-- **Bounded Löb.** `LoebSound p S₀ S₁` is the premise: in every model of Peano arithmetic, a proof of `p k` whose length leaves the slack
`S₀ + S₁ |p k|` below `k` makes `p k` true. Then for all large `k` such a proof exists. -/
theorem bounded_loeb (p : Semisentence LAct 1) {S₀ S₁ : ℕ} (h : LoebSound p S₀ S₁) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k → ∃ a : ℕ,
      a + S₀ + S₁ * formulaLen LAct (instB (⌜p⌝ : ℕ) k) ≤ k ∧ LenBoxUnbounded TAct a (instB (⌜p⌝ : ℕ) k) :=
  family_found p boundedInnerNec_sixteen h

/-- **Cooperation between copies** (Theorems 3.7 and 3.4 of A. Critch, M. Dennis and S. Russell, *Cooperative and uncooperative institution
designs*, 2022, arXiv:2208.07006). `0` stands for cooperation and `1` for defection. The first program cooperates if it finds
a proof that the other one cooperates; the second one defects if it finds a proof that the other one defects. -/
theorem cooperates_with_itself :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ < k →
      EvalGraph 2 (Dupoc k) (Dupoc k) (Dupoc k) 0 ∧ EvalGraph 2 (Cupod k) (Cupod k) (Cupod k) 1 :=
  dupoc_self_coop

end BoundedLoeb

/-- info: 'BoundedLoeb.bounded_loeb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedLoeb.bounded_loeb

/-- info: 'BoundedLoeb.cooperates_with_itself' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedLoeb.cooperates_with_itself
