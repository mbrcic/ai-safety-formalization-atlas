module

public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Card
public import TauCeti.Computability.DFAO

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Relation

/-!
# Nondeterministic Büchi Automata, Prefix Determinization, and Moore-Machine Reachability

This module develops nondeterministic Büchi automata (`NBA`) over infinite words `ℕ → α` directly
on top of Mathlib's `NFA` and `DFA` and TauCeti's `TauCeti.DFAO` (Moore machines):

- Nondeterministic Büchi automata (`NBA α σ`), infinite runs (`NBA.IsRunFrom`), Büchi acceptance
  (`NBA.IsAcceptingRun`, `NBA.AcceptsFrom`, `NBA.Accepts`), and recognized ω-languages
  (`NBA.languageFrom`, `NBA.language`).
- Per-state nonemptiness (`NBA.nonemptyStates`), together with the lasso characterization on
  finite state spaces (`NBA.mem_nonemptyStates_iff_exists_lasso`).
- The prefix NFA (`NBA.prefixNFA`) replacing accepting states by `A.nonemptyStates`, its
  determinization via the Rabin–Scott powerset construction (`NBA.prefixDFA := A.prefixNFA.toDFA`),
  and the exact characterization of accepted finite prefixes as prefixes extendable to an infinite
  word in `A.language` (`NBA.mem_accepts_prefixNFA_iff`, `NBA.mem_accepts_prefixDFA_iff`).
- Product Moore machines from pairs of DFAs (`DFA.prodDFAO`), state reachability on `TauCeti.DFAO`
  (`TauCeti.DFAO.Reachable`), finite-state backward-reachability fixpoint computation
  (`TauCeti.DFAO.backwardReachSet`) with exact iteration bound, and dead-end state reclassification
  (`TauCeti.DFAO.classifyByReachability`).

## Main declarations

- `NBA`, `NBA.IsRunFrom`, `NBA.IsAcceptingRun`, `NBA.AcceptsFrom`, `NBA.Accepts`,
  `NBA.languageFrom`, `NBA.language`, `NBA.nonemptyStates`.
- `NBA.Reachable`, `NBA.ReachablePlus`, `NBA.mem_nonemptyStates_iff_exists_lasso`.
- `NBA.prefixNFA`, `NBA.prefixDFA`, `NBA.mem_accepts_prefixNFA_iff`,
  `NBA.mem_accepts_prefixDFA_iff`.
- `DFA.prodDFAO`, `TauCeti.DFAO.Reachable`, `TauCeti.DFAO.reachable_iff_reflTransGen`,
  `TauCeti.DFAO.exists_evalFrom_length_lt_of_reachable`, `TauCeti.DFAO.backwardReachSet`,
  `TauCeti.DFAO.mem_backwardReachSet_card_iff`, `TauCeti.DFAO.backwardReachCounted`,
  `TauCeti.DFAO.backwardReachCounted_fst_eq_backwardReachSet`,
  `TauCeti.DFAO.backwardReachCounted_snd_eq`, `TauCeti.DFAO.classifyByReachability`,
  `TauCeti.DFAO.classifyByBackwardReach`, `TauCeti.DFAO.classifyByBackwardReach_eq`.

## References

* Angelo Ferrando, Rafael C. Cardoso, *Towards Partial Monitoring: It is Always too Soon to Give
  Up*, arXiv:2110.12585 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v w

/-! ### Nondeterministic Büchi Automata -/

/-- A nondeterministic Büchi automaton (NBA) over input alphabet `α` and state type `σ`.
Finiteness of `σ` is assumed explicitly on theorems that use it. -/
@[ext]
structure NBA (α : Type u) (σ : Type v) where
  /-- Nondeterministic transition relation mapping a state and input letter to successor states. -/
  step : σ → α → Set σ
  /-- Set of initial states. -/
  start : Set σ
  /-- Set of Büchi accepting states. -/
  accept : Set σ

namespace NBA

variable {α : Type u} {σ : Type v} (A : NBA α σ)

/-- An infinite state sequence `r : ℕ → σ` is a run of `A` on `w : ℕ → α` starting at `q`. -/
def IsRunFrom (q : σ) (w : ℕ → α) (r : ℕ → σ) : Prop :=
  r 0 = q ∧ ∀ i : ℕ, r (i + 1) ∈ A.step (r i) (w i)

/-- Definitional unfolding of `NBA.IsRunFrom`. -/
lemma isRunFrom_def (q : σ) (w : ℕ → α) (r : ℕ → σ) :
    A.IsRunFrom q w r = (r 0 = q ∧ ∀ i : ℕ, r (i + 1) ∈ A.step (r i) (w i)) := rfl

/-- Büchi acceptance condition on an infinite run `r`: `r` visits `A.accept` infinitely often. -/
def IsAcceptingRun (r : ℕ → σ) : Prop :=
  ∀ i : ℕ, ∃ j ≥ i, r j ∈ A.accept

/-- Definitional unfolding of `NBA.IsAcceptingRun`. -/
lemma isAcceptingRun_def (r : ℕ → σ) :
    A.IsAcceptingRun r = (∀ i : ℕ, ∃ j ≥ i, r j ∈ A.accept) := rfl

/-- `A` accepts infinite word `w` from state `q` if there exists an accepting run from `q`. -/
def AcceptsFrom (q : σ) (w : ℕ → α) : Prop :=
  ∃ r : ℕ → σ, A.IsRunFrom q w r ∧ A.IsAcceptingRun r

/-- Definitional unfolding of `NBA.AcceptsFrom`. -/
lemma acceptsFrom_def (q : σ) (w : ℕ → α) :
    A.AcceptsFrom q w = (∃ r : ℕ → σ, A.IsRunFrom q w r ∧ A.IsAcceptingRun r) := rfl

/-- Language of infinite words accepted by `A` when started at state `q`. -/
def languageFrom (q : σ) : Set (ℕ → α) :=
  {w | A.AcceptsFrom q w}

/-- Definitional unfolding of `NBA.languageFrom`. -/
lemma languageFrom_def (q : σ) : A.languageFrom q = {w | A.AcceptsFrom q w} := rfl

@[simp, grind =]
theorem mem_languageFrom_iff (q : σ) (w : ℕ → α) :
    w ∈ A.languageFrom q ↔ A.AcceptsFrom q w := Iff.rfl

/-- `A` accepts `w` if it accepts `w` from some initial state in `A.start`. -/
def Accepts (w : ℕ → α) : Prop :=
  ∃ q ∈ A.start, A.AcceptsFrom q w

/-- Definitional unfolding of `NBA.Accepts`. -/
lemma accepts_def (w : ℕ → α) : A.Accepts w = (∃ q ∈ A.start, A.AcceptsFrom q w) := rfl

/-- Language of infinite words accepted by `A`. -/
def language : Set (ℕ → α) :=
  {w | A.Accepts w}

/-- Definitional unfolding of `NBA.language`. -/
lemma language_def : A.language = {w | A.Accepts w} := rfl

@[simp, grind =]
theorem mem_language_iff (w : ℕ → α) : w ∈ A.language ↔ A.Accepts w := Iff.rfl

/-- Set of states `q` from which `A` accepts at least one infinite word. -/
def nonemptyStates : Set σ :=
  {q | (A.languageFrom q).Nonempty}

/-- Definitional unfolding of `NBA.nonemptyStates`. -/
lemma nonemptyStates_def : A.nonemptyStates = {q | (A.languageFrom q).Nonempty} := rfl

@[simp, grind =]
theorem mem_nonemptyStates_iff (q : σ) :
    q ∈ A.nonemptyStates ↔ ∃ w : ℕ → α, A.AcceptsFrom q w := Iff.rfl

/-! ### Finite-step transition reachability and lasso characterization -/

/-- Underlying NFA with the same transitions and initial states and arbitrary accepting set `S`. -/
def toNFA (S : Set σ) : NFA α σ where
  step := A.step
  start := A.start
  accept := S

@[simp, grind =]
theorem toNFA_step (S : Set σ) : (A.toNFA S).step = A.step := rfl

@[simp, grind =]
theorem toNFA_start (S : Set σ) : (A.toNFA S).start = A.start := rfl

@[simp, grind =]
theorem toNFA_accept (S : Set σ) : (A.toNFA S).accept = S := rfl

/-- Existence of a finite labeled run from `q` to `q'` along `x : List α`. -/
def HasFiniteRun (q q' : σ) (x : List α) : Prop :=
  q' ∈ (A.toNFA ∅).evalFrom {q} x

/-- Definitional unfolding of `NBA.HasFiniteRun`. -/
lemma hasFiniteRun_def (q q' : σ) (x : List α) :
    A.HasFiniteRun q q' x = (q' ∈ (A.toNFA ∅).evalFrom {q} x) := rfl

@[simp, grind =]
theorem hasFiniteRun_nil (q q' : σ) : A.HasFiniteRun q q' [] ↔ q' = q := by
  simp [HasFiniteRun]

/-- A finite run along `a :: x` steps from `q` to some intermediate state `s ∈ A.step q a`
followed by a finite run along `x` from `s` to `q'`. -/
theorem hasFiniteRun_cons (q q' : σ) (a : α) (x : List α) :
    A.HasFiniteRun q q' (a :: x) ↔ ∃ s ∈ A.step q a, A.HasFiniteRun s q' x := by
  simp only [HasFiniteRun, NFA.evalFrom_cons, NFA.stepSet_singleton, toNFA_step]
  exact NFA.mem_evalFrom_iff_exists

/-- A finite run along `x ++ y` decomposes at an intermediate state `s` into runs along `x` and
`y`. -/
theorem hasFiniteRun_append (q q' : σ) (x y : List α) :
    A.HasFiniteRun q q' (x ++ y) ↔ ∃ s : σ, A.HasFiniteRun q s x ∧ A.HasFiniteRun s q' y := by
  induction x generalizing q with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, hasFiniteRun_cons, ih]
    constructor
    · rintro ⟨t, ht, s, hts, hsq⟩
      exact ⟨s, ⟨t, ht, hts⟩, hsq⟩
    · rintro ⟨s, ⟨t, ht, hts⟩, hsq⟩
      exact ⟨t, ht, s, hts, hsq⟩

/-- Zero-or-more-step unlabeled reachability in `A`. -/
def Reachable (q q' : σ) : Prop :=
  ∃ x : List α, A.HasFiniteRun q q' x

/-- One-or-more-step unlabeled reachability in `A`. -/
def ReachablePlus (q q' : σ) : Prop :=
  ∃ x : List α, x ≠ [] ∧ A.HasFiniteRun q q' x

/-- Extract a finite indexed state sequence from a finite run `A.HasFiniteRun q q' x`. -/
private lemma hasFiniteRun_iff_exists_seq (q q' : σ) (x : List α) :
    A.HasFiniteRun q q' x ↔
      ∃ f : Fin (x.length + 1) → σ,
        f 0 = q ∧ f (Fin.last x.length) = q' ∧
        ∀ i : Fin x.length, f i.succ ∈ A.step (f i.castSucc) x[i] := by
  induction x generalizing q with
  | nil =>
    simp only [hasFiniteRun_nil, List.length_nil]
    constructor
    · intro h
      subst h
      exact ⟨fun _ => q', rfl, rfl, fun i => Fin.elim0 i⟩
    · rintro ⟨f, h0, hlast, _⟩
      exact hlast.symm.trans h0
  | cons a xs ih =>
    rw [hasFiniteRun_cons]
    constructor
    · rintro ⟨s, hs, hrun⟩
      obtain ⟨f, hf0, hflast, hfstep⟩ := (ih s).mp hrun
      refine ⟨Fin.cons (α := fun _ => σ) q f, rfl, ?_, ?_⟩
      · change Fin.cons (α := fun _ => σ) q f (Fin.last (xs.length + 1)) = q'
        rw [show Fin.last (xs.length + 1) = (Fin.last xs.length).succ from rfl, Fin.cons_succ]
        exact hflast
      · intro i
        refine Fin.cases ?_ ?_ i
        · simpa [hf0] using hs
        · intro j
          simpa using hfstep j
    · rintro ⟨f, h0, hlast, hstep⟩
      refine ⟨f ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩, ?_, (ih _).mpr ?_⟩
      · have := hstep ⟨0, Nat.zero_lt_succ _⟩
        simpa [h0] using this
      · refine ⟨fun i => f i.succ, rfl, ?_, ?_⟩
        · simpa [Fin.last] using hlast
        · intro j
          simpa using hstep j.succ

/-- An infinite run restricted to a finite prefix `x` yields a finite run. -/
theorem hasFiniteRun_of_isRunFrom {q : σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsRunFrom q w r) (n : ℕ) :
    A.HasFiniteRun q (r n) (List.ofFn (fun i : Fin n => w i)) := by
  rw [hasFiniteRun_iff_exists_seq]
  refine ⟨fun i => r i.val, ?_, ?_, ?_⟩
  · simpa using hr.1
  · simp
  · intro i
    have hstep := hr.2 i.val
    simpa using hstep

/-- Restricting an infinite run to `[m, n]` yields a finite run from `r m` to `r n`. -/
theorem hasFiniteRun_subsegment_of_isRunFrom {q : σ} {w : ℕ → α} {r : ℕ → σ}
    (hr : A.IsRunFrom q w r) {m n : ℕ} (hmn : m ≤ n) :
    A.HasFiniteRun (r m) (r n) (List.ofFn (fun i : Fin (n - m) => w (m + i))) := by
  rw [hasFiniteRun_iff_exists_seq]
  refine ⟨fun i => r (m + i.val), ?_, ?_, ?_⟩
  · simp
  · simp [Nat.add_sub_cancel' hmn]
  · intro i
    have hstep := hr.2 (m + i.val)
    simpa [Nat.add_assoc] using hstep

/-- Build a lasso infinite run from a stem `x` (leading from `q` to `qf`) and a nonempty cycle `y`
(leading from `qf` back to `qf`). -/
private lemma acceptsFrom_of_lasso {q qf : σ} (hqf : qf ∈ A.accept)
    {x y : List α} (hy : y ≠ []) (hx : A.HasFiniteRun q qf x) (hyrun : A.HasFiniteRun qf qf y) :
    A.AcceptsFrom q
      (fun i => if h : i < x.length then x[i] else y[(i - x.length) % y.length]'(
        Nat.mod_lt _ (List.length_pos_iff.mpr hy))) := by
  have hypos : 0 < y.length := List.length_pos_iff.mpr hy
  obtain ⟨fx, hfx0, hfxlast, hfxstep⟩ := (A.hasFiniteRun_iff_exists_seq q qf x).mp hx
  obtain ⟨fy, hfy0, hfylast, hfystep⟩ := (A.hasFiniteRun_iff_exists_seq qf qf y).mp hyrun
  let r : ℕ → σ := fun i =>
    if h : i < x.length then fx ⟨i, Nat.lt_succ_of_lt h⟩
    else fy ⟨(i - x.length) % y.length, Nat.lt_succ_of_lt (Nat.mod_lt _ hypos)⟩
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · by_cases h0 : 0 < x.length
    · simp only [r, h0, ↓reduceDIte]
      exact hfx0
    · have hx0 : x.length = 0 := Nat.eq_zero_of_not_pos h0
      have hqf_eq : q = qf := by
        rw [← hfx0, ← hfxlast]
        congr 1
        ext
        simp [hx0]
      simp only [r, h0, ↓reduceDIte, Nat.zero_sub, Nat.zero_mod]
      exact hfy0.trans hqf_eq.symm
  · intro i
    by_cases hi : i < x.length
    · by_cases hi1 : i + 1 < x.length
      · simp only [r, hi, hi1, ↓reduceDIte]
        exact hfxstep ⟨i, hi⟩
      · have heq : i + 1 = x.length := by omega
        simp only [r, hi, ↓reduceDIte, heq, lt_irrefl, Nat.sub_self, Nat.zero_mod]
        have hstep := hfxstep ⟨i, hi⟩
        have hlast_eq : fx (⟨i, hi⟩ : Fin x.length).succ = qf := by
          rw [← hfxlast]
          congr 1
          ext
          simpa using heq
        rw [hlast_eq] at hstep
        simpa [hfy0] using hstep
    · have hi1 : ¬ i + 1 < x.length := by omega
      simp only [r, hi, hi1, ↓reduceDIte]
      set k := i - x.length
      have hk1 : i + 1 - x.length = k + 1 := by omega
      rw [hk1]
      set m := k % y.length
      have hm : m < y.length := Nat.mod_lt k hypos
      by_cases hm1 : m + 1 < y.length
      · have hmod : (k + 1) % y.length = m + 1 := by
          have h1lt : 1 < y.length := by omega
          rw [Nat.add_mod, Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt hm1]
        simp only [hmod]
        exact hfystep ⟨m, hm⟩
      · have hmeq : m + 1 = y.length := by omega
        have hmod : (k + 1) % y.length = 0 := by
          have hadd : (k + 1) % y.length = (m + 1) % y.length := by
            rw [Nat.add_mod, Nat.add_mod m 1 y.length, Nat.mod_mod]
          rw [hadd, hmeq, Nat.mod_self]
        simp only [hmod]
        have hstep := hfystep ⟨m, hm⟩
        have hlast_eq : fy (⟨m, hm⟩ : Fin y.length).succ = qf := by
          rw [← hfylast]
          congr 1
          ext
          simpa using hmeq
        rw [hlast_eq] at hstep
        simpa [hfy0] using hstep
  · intro i
    let n := (i + y.length) / y.length + 1
    let j := x.length + n * y.length
    have hj_ge_x : x.length ≤ j := Nat.le_add_right _ _
    have hj_ge_i : i ≤ j := by
      have hdiv : i + y.length < n * y.length := by
        have hlt := Nat.lt_div_mul_add (a := i + y.length) hypos
        simpa [n, Nat.add_mul] using hlt
      omega
    refine ⟨j, hj_ge_i, ?_⟩
    have hj_not_lt : ¬ j < x.length := Nat.not_lt.mpr hj_ge_x
    simp only [r, hj_not_lt, ↓reduceDIte]
    have hmod : (j - x.length) % y.length = 0 := by
      simp [j, Nat.mul_mod_left]
    simp only [hmod]
    simpa [hfy0] using hqf

/-- Lasso characterization of nonemptiness for finite-state NBAs: `q` has a nonempty language iff
there is an accepting state `qf ∈ A.accept` reachable from `q` and lying on a nonempty cycle. -/
theorem mem_nonemptyStates_iff_exists_lasso [Finite σ] (q : σ) :
    q ∈ A.nonemptyStates ↔ ∃ qf ∈ A.accept, A.Reachable q qf ∧ A.ReachablePlus qf qf := by
  constructor
  · rintro ⟨w, r, hr, hacc⟩
    classical
    let idx : ℕ → ℕ := Nat.rec
      (Nat.find (hacc 0))
      (fun _ prev => Nat.find (hacc (prev + 1)))
    have hidx_acc : ∀ k, r (idx k) ∈ A.accept := by
      intro k
      cases k with
      | zero => exact (Nat.find_spec (hacc 0)).2
      | succ k => exact (Nat.find_spec (hacc (idx k + 1))).2
    have hidx_strict : StrictMono idx := by
      apply strictMono_nat_of_lt_succ
      intro k
      exact Nat.lt_of_succ_le (Nat.find_spec (hacc (idx k + 1))).1
    obtain ⟨k₁, k₂, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => r (idx k))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨r (idx k₁), hidx_acc k₁, ?_, ?_⟩
      · exact ⟨_, A.hasFiniteRun_of_isRunFrom hr (idx k₁)⟩
      · have hidx_lt : idx k₁ < idx k₂ := hidx_strict hlt
        refine ⟨List.ofFn (fun i : Fin (idx k₂ - idx k₁) => w (idx k₁ + i)), ?_, ?_⟩
        · intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen
          omega
        · have hsub := A.hasFiniteRun_subsegment_of_isRunFrom hr (le_of_lt hidx_lt)
          rwa [← heq] at hsub
    · refine ⟨r (idx k₂), hidx_acc k₂, ?_, ?_⟩
      · exact ⟨_, A.hasFiniteRun_of_isRunFrom hr (idx k₂)⟩
      · have hidx_lt : idx k₂ < idx k₁ := hidx_strict hlt
        refine ⟨List.ofFn (fun i : Fin (idx k₁ - idx k₂) => w (idx k₂ + i)), ?_, ?_⟩
        · intro hnil
          have hlen := congrArg List.length hnil
          simp at hlen
          omega
        · have hsub := A.hasFiniteRun_subsegment_of_isRunFrom hr (le_of_lt hidx_lt)
          rwa [heq] at hsub
  · rintro ⟨qf, hqf, ⟨x, hx⟩, ⟨y, hy, hyrun⟩⟩
    exact ⟨_, A.acceptsFrom_of_lasso hqf hy hx hyrun⟩

/-! ### Prefix NFA and determinized prefix DFA -/

/-- The prefix NFA obtained by replacing the accepting set of `A` with `A.nonemptyStates`. -/
def prefixNFA : NFA α σ :=
  A.toNFA A.nonemptyStates

/-- Definitional unfolding of `NBA.prefixNFA`. -/
lemma prefixNFA_def : A.prefixNFA = A.toNFA A.nonemptyStates := rfl

@[simp, grind =]
theorem prefixNFA_step : A.prefixNFA.step = A.step := rfl

@[simp, grind =]
theorem prefixNFA_start : A.prefixNFA.start = A.start := rfl

@[simp, grind =]
theorem prefixNFA_accept : A.prefixNFA.accept = A.nonemptyStates := rfl

/-- The determinized prefix DFA obtained from `A.prefixNFA` via the Rabin–Scott powerset
construction `NFA.toDFA`. -/
def prefixDFA : DFA α (Set σ) :=
  A.prefixNFA.toDFA

/-- Definitional unfolding of `NBA.prefixDFA`. -/
lemma prefixDFA_def : A.prefixDFA = A.prefixNFA.toDFA := rfl

/-- `A.prefixNFA` accepts a finite prefix `x` iff `x` extends to some infinite word in
`A.language`. -/
theorem mem_accepts_prefixNFA_iff (x : List α) :
    x ∈ A.prefixNFA.accepts ↔
      ∃ w ∈ A.language, ∀ (i : ℕ) (h : i < x.length), w i = x[i] := by
  constructor
  · intro hx
    rw [NFA.mem_accepts] at hx
    obtain ⟨q_end, h_nonempty, h_eval⟩ := hx
    rw [NFA.mem_evalFrom_iff_exists] at h_eval
    obtain ⟨q₀, hq₀, hrun_x⟩ := h_eval
    have hrun_x' : A.HasFiniteRun q₀ q_end x := hrun_x
    obtain ⟨f, hf0, hflast, hfstep⟩ := (A.hasFiniteRun_iff_exists_seq q₀ q_end x).mp hrun_x'
    obtain ⟨u, r_u, hr_u, hacc_u⟩ := h_nonempty
    let w : ℕ → α := fun i => if h : i < x.length then x[i] else u (i - x.length)
    let r : ℕ → σ := fun i =>
      if h : i < x.length then f ⟨i, Nat.lt_succ_of_lt h⟩ else r_u (i - x.length)
    refine ⟨w, ⟨q₀, hq₀, r, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · by_cases h0 : 0 < x.length
      · simp only [r, h0, ↓reduceDIte]
        exact hf0
      · have hx0 : x.length = 0 := Nat.eq_zero_of_not_pos h0
        have hqeq : q₀ = q_end := by
          rw [← hf0, ← hflast]
          congr 1; ext; simp [hx0]
        simp only [r, h0, ↓reduceDIte, Nat.zero_sub]
        exact hr_u.1.trans hqeq.symm
    · intro i
      by_cases hi : i < x.length
      · by_cases hi1 : i + 1 < x.length
        · simp only [r, w, hi, hi1, ↓reduceDIte]
          exact hfstep ⟨i, hi⟩
        · have heq : i + 1 = x.length := by omega
          simp only [r, w, hi, ↓reduceDIte, heq, lt_irrefl, Nat.sub_self]
          have hstep := hfstep ⟨i, hi⟩
          have hlast_eq : f (⟨i, hi⟩ : Fin x.length).succ = q_end := by
            rw [← hflast]
            congr 1; ext; simpa using heq
          rw [hlast_eq] at hstep
          simpa [hr_u.1] using hstep
      · have hi1 : ¬ i + 1 < x.length := by omega
        simp only [r, w, hi, hi1, ↓reduceDIte]
        have hsub : i + 1 - x.length = (i - x.length) + 1 := by omega
        rw [hsub]
        exact hr_u.2 (i - x.length)
    · intro i
      obtain ⟨j, hj, haccj⟩ := hacc_u i
      refine ⟨x.length + j, by omega, ?_⟩
      have hnotlt : ¬ x.length + j < x.length := by omega
      simp only [r, hnotlt, ↓reduceDIte, Nat.add_sub_cancel_left]
      exact haccj
    · intro i hi
      simp [w, hi]
  · rintro ⟨w, ⟨q₀, hq₀, r, hr, hacc⟩, hpref⟩
    rw [NFA.mem_accepts]
    refine ⟨r x.length, ?_, ?_⟩
    · refine ⟨fun i => w (i + x.length), fun i => r (i + x.length), ⟨?_, ?_⟩, ?_⟩
      · simp
      · intro i
        simpa [Nat.add_right_comm] using hr.2 (i + x.length)
      · intro i
        obtain ⟨j, hj, haccj⟩ := hacc (i + x.length)
        refine ⟨j - x.length, by omega, ?_⟩
        dsimp only
        rwa [Nat.sub_add_cancel (by omega)]
    · rw [NFA.mem_evalFrom_iff_exists]
      refine ⟨q₀, hq₀, ?_⟩
      have hrun : A.HasFiniteRun q₀ (r x.length) x := by
        have h1 := A.hasFiniteRun_of_isRunFrom hr x.length
        have hlist : List.ofFn (fun i : Fin x.length => w i) = x := by
          apply List.ext_getElem
          · simp
          · intro i h₁ h₂
            simpa using hpref i h₂
        rwa [hlist] at h1
      exact hrun

/-- `A.prefixDFA` accepts a finite prefix `x` iff `x` extends to some infinite word in
`A.language`. -/
theorem mem_accepts_prefixDFA_iff (x : List α) :
    x ∈ A.prefixDFA.accepts ↔
      ∃ w ∈ A.language, ∀ (i : ℕ) (h : i < x.length), w i = x[i] := by
  rw [prefixDFA, NFA.toDFA_correct]
  exact A.mem_accepts_prefixNFA_iff x

end NBA

/-! ### Product Moore machine from two DFAs -/

namespace DFA

/-- Construct a Moore machine (`TauCeti.DFAO`) as the synchronous product of two DFAs `D₁` and
`D₂` with state-output map `out : σ₁ → σ₂ → Δ`. -/
def prodDFAO {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) :
    TauCeti.DFAO α (σ₁ × σ₂) Δ where
  step q a := (D₁.step q.1 a, D₂.step q.2 a)
  start := (D₁.start, D₂.start)
  output q := out q.1 q.2

@[simp, grind =]
theorem prodDFAO_step {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) (q : σ₁ × σ₂) (a : α) :
    (D₁.prodDFAO D₂ out).step q a = (D₁.step q.1 a, D₂.step q.2 a) := rfl

@[simp, grind =]
theorem prodDFAO_start {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) :
    (D₁.prodDFAO D₂ out).start = (D₁.start, D₂.start) := rfl

@[simp, grind =]
theorem prodDFAO_output {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) (q : σ₁ × σ₂) :
    (D₁.prodDFAO D₂ out).output q = out q.1 q.2 := rfl

@[simp, grind =]
theorem evalFrom_prodDFAO {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) (q : σ₁ × σ₂) (x : List α) :
    (D₁.prodDFAO D₂ out).evalFrom q x = (D₁.evalFrom q.1 x, D₂.evalFrom q.2 x) := by
  induction x generalizing q with
  | nil => simp
  | cons a xs ih =>
    rw [TauCeti.DFAO.evalFrom_cons, prodDFAO_step, ih, DFA.evalFrom_cons, DFA.evalFrom_cons]

@[simp, grind =]
theorem eval_prodDFAO {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) (x : List α) :
    (D₁.prodDFAO D₂ out).eval x = (D₁.eval x, D₂.eval x) := by
  rw [TauCeti.DFAO.eval_eq_evalFrom, prodDFAO_start, evalFrom_prodDFAO]
  rfl

/-- Evaluating the synchronous product Moore machine `D₁.prodDFAO D₂ out` on `x` applies `out` to
the states reached by `D₁` and `D₂` on `x`. -/
theorem output_eval_prodDFAO {α : Type u} {σ₁ σ₂ : Type v} {Δ : Type w}
    (D₁ : DFA α σ₁) (D₂ : DFA α σ₂) (out : σ₁ → σ₂ → Δ) (x : List α) :
    (D₁.prodDFAO D₂ out).output ((D₁.prodDFAO D₂ out).eval x) = out (D₁.eval x) (D₂.eval x) := by
  simp

end DFA

/-! ### Reachability and dead-end reclassification on Moore machines (`TauCeti.DFAO`) -/

namespace TauCeti.DFAO

variable {α : Type u} {σ : Type v} {Δ : Type w}

/-- State `q'` is reachable from `q` in the Moore machine `M` if some finite input word drives
`q` to `q'`. -/
def Reachable (M : TauCeti.DFAO α σ Δ) (q q' : σ) : Prop :=
  ∃ w : List α, M.evalFrom q w = q'

/-- Definitional unfolding of `TauCeti.DFAO.Reachable`. -/
theorem reachable_iff_exists_evalFrom (M : TauCeti.DFAO α σ Δ) (q q' : σ) :
    M.Reachable q q' ↔ ∃ w : List α, M.evalFrom q w = q' := Iff.rfl

@[simp]
theorem reachable_refl (M : TauCeti.DFAO α σ Δ) (q : σ) : M.Reachable q q :=
  ⟨[], M.evalFrom_nil q⟩

/-- Every single-letter transition `M.step q a` is reachable from `q` in one step. -/
theorem reachable_step (M : TauCeti.DFAO α σ Δ) (q : σ) (a : α) : M.Reachable q (M.step q a) :=
  ⟨[a], M.evalFrom_singleton q a⟩

/-- Reachability in a Moore machine is transitive via word concatenation. -/
theorem Reachable.trans {M : TauCeti.DFAO α σ Δ} {q₁ q₂ q₃ : σ}
    (h₁ : M.Reachable q₁ q₂) (h₂ : M.Reachable q₂ q₃) :
    M.Reachable q₁ q₃ := by
  obtain ⟨w₁, rfl⟩ := h₁
  obtain ⟨w₂, rfl⟩ := h₂
  exact ⟨w₁ ++ w₂, M.evalFrom_append q₁ w₁ w₂⟩

/-- `M.Reachable` coincides with the reflexive-transitive closure of the one-step transition graph
`fun s t => ∃ a, M.step s a = t`. -/
theorem reachable_iff_reflTransGen (M : TauCeti.DFAO α σ Δ) (q q' : σ) :
    M.Reachable q q' ↔ Relation.ReflTransGen (fun s t => ∃ a, M.step s a = t) q q' := by
  constructor
  · rintro ⟨w, rfl⟩
    induction w generalizing q with
    | nil => rw [M.evalFrom_nil]
    | cons a xs ih =>
      rw [M.evalFrom_cons]
      exact Relation.ReflTransGen.head ⟨a, rfl⟩ (ih (M.step q a))
  · intro h
    induction h with
    | refl => exact M.reachable_refl q
    | tail _ hstep ih =>
      obtain ⟨a, ha⟩ := hstep
      exact ih.trans (ha ▸ M.reachable_step _ a)

/-- In a finite-state Moore machine, any reachable state is reachable via a simple path of length
strictly less than `Fintype.card σ`. -/
theorem exists_evalFrom_length_lt_of_reachable [Fintype σ] (M : TauCeti.DFAO α σ Δ)
    {q q' : σ} (h : M.Reachable q q') :
    ∃ w : List α, w.length < Fintype.card σ ∧ M.evalFrom q w = q' := by
  classical
  have hex : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ M.evalFrom q w = q' := by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.length, w, rfl, hw⟩
  let n := Nat.find hex
  obtain ⟨w, hwlen, hweval⟩ := Nat.find_spec hex
  refine ⟨w, ?_, hweval⟩
  by_contra hge
  have hle : Fintype.card σ ≤ w.length := by omega
  let visit : Fin (w.length + 1) → σ := fun i => M.evalFrom q (w.take i.val)
  have hcard : Fintype.card σ < Fintype.card (Fin (w.length + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt visit hcard
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hij) hne.symm)
  let w' := w.take i.val ++ w.drop j.val
  have hw'_len : w'.length < n := by
    have hi : i.val ≤ w.length := Nat.le_of_lt_succ i.isLt
    have hj : j.val ≤ w.length := Nat.le_of_lt_succ j.isLt
    have hij' : i.val < j.val := hij
    simp only [w', List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left hi]
    omega
  have hw'_eval : M.evalFrom q w' = q' := by
    rw [show w' = w.take i.val ++ w.drop j.val from rfl, M.evalFrom_append]
    change M.evalFrom (visit i) (w.drop j.val) = q'
    rw [heq]
    change M.evalFrom (M.evalFrom q (w.take j.val)) (w.drop j.val) = q'
    rw [← M.evalFrom_append, List.take_append_drop]
    exact hweval
  exact Nat.find_min hex hw'_len ⟨w', rfl, hw'_eval⟩

/-- Backward `k`-step reachability set toward a target state set `T`: states that can reach `T` in
at most `k` transitions. -/
def backwardReachSet [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (T : Finset σ) : ℕ → Finset σ
  | 0 => T
  | k + 1 =>
    let S := M.backwardReachSet T k
    S ∪ Finset.univ.filter (fun q => ∃ a : α, M.step q a ∈ S)

/-- Characterization of `M.backwardReachSet T k`: membership holds iff some word of length `≤ k`
drives `q` into `T`. -/
theorem mem_backwardReachSet_iff [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (T : Finset σ) (k : ℕ) (q : σ) :
    q ∈ M.backwardReachSet T k ↔ ∃ w : List α, w.length ≤ k ∧ M.evalFrom q w ∈ T := by
  induction k generalizing q with
  | zero =>
    simp only [backwardReachSet, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · intro hq
      exact ⟨[], rfl, by simpa using hq⟩
    · rintro ⟨w, rfl, hq⟩
      simpa using hq
  | succ k ih =>
    simp only [backwardReachSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (hq | ⟨a, ha⟩)
      · obtain ⟨w, hwlen, hwT⟩ := (ih q).mp hq
        exact ⟨w, Nat.le_succ_of_le hwlen, hwT⟩
      · obtain ⟨w, hwlen, hwT⟩ := (ih (M.step q a)).mp ha
        exact ⟨a :: w, Nat.succ_le_succ hwlen, by simpa using hwT⟩
    · rintro ⟨w, hwlen, hwT⟩
      cases w with
      | nil =>
        left
        exact (ih q).mpr ⟨[], Nat.zero_le k, hwT⟩
      | cons a xs =>
        right
        exact ⟨a, (ih (M.step q a)).mpr ⟨xs, Nat.le_of_succ_le_succ hwlen, by simpa using hwT⟩⟩

/-- After `Fintype.card σ` backward steps, `M.backwardReachSet T (Fintype.card σ)` captures exact
reachability to `T` in a finite-state Moore machine. -/
theorem mem_backwardReachSet_card_iff [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (T : Finset σ) (q : σ) :
    q ∈ M.backwardReachSet T (Fintype.card σ) ↔ ∃ q' ∈ T, M.Reachable q q' := by
  rw [mem_backwardReachSet_iff]
  constructor
  · rintro ⟨w, _, hwT⟩
    exact ⟨M.evalFrom q w, hwT, w, rfl⟩
  · rintro ⟨q', hq'T, hreach⟩
    obtain ⟨w, hwlen, hweval⟩ := M.exists_evalFrom_length_lt_of_reachable hreach
    exact ⟨w, Nat.le_of_lt hwlen, hweval.symm ▸ hq'T⟩

/-- Inner loop scanning a list of letters `as : List α` from state `q`, returning whether any
transition `M.step q a` lands in `S` together with the exact number of transition queries
performed. -/
def checkEdgesCounted [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (S : Finset σ)
    (q : σ) : List α → Bool × ℕ
  | [] => (false, 0)
  | a :: as =>
    let rest := checkEdgesCounted M S q as
    (decide (M.step q a ∈ S) || rest.1, rest.2 + 1)

private lemma checkEdgesCounted_spec [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (S : Finset σ)
    (q : σ) (as : List α) :
    (checkEdgesCounted M S q as).1 = true ↔ ∃ a ∈ as, M.step q a ∈ S := by
  induction as with
  | nil => simp [checkEdgesCounted]
  | cons a as ih =>
    simp [checkEdgesCounted, ih]

private lemma checkEdgesCounted_steps [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (S : Finset σ)
    (q : σ) (as : List α) :
    (checkEdgesCounted M S q as).2 = as.length := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp [checkEdgesCounted, ih]

/-- Outer loop scanning a list of states `qs : List σ` against alphabet list `as : List α`,
accumulating newly backward-reachable states into `S` while counting one state inspection plus
`as.length` edge inspections per state. -/
def expandStatesCounted [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (S : Finset σ)
    (as : List α) : List σ → Finset σ × ℕ
  | [] => (S, 0)
  | q :: qs =>
    let res := checkEdgesCounted M S q as
    let rest := expandStatesCounted M S as qs
    (if res.1 then insert q rest.1 else rest.1, rest.2 + 1 + res.2)

private lemma mem_expandStatesCounted_iff [DecidableEq σ] (M : TauCeti.DFAO α σ Δ)
    (S : Finset σ) (as : List α) (qs : List σ) (x : σ) :
    x ∈ (expandStatesCounted M S as qs).1 ↔
      x ∈ S ∨ (x ∈ qs ∧ ∃ a ∈ as, M.step x a ∈ S) := by
  induction qs with
  | nil => simp [expandStatesCounted]
  | cons q qs ih =>
    simp only [expandStatesCounted]
    by_cases hres : (checkEdgesCounted M S q as).1 = true
    · simp only [hres, ↓reduceIte, Finset.mem_insert, ih, List.mem_cons]
      have hedge := (checkEdgesCounted_spec M S q as).mp hres
      constructor
      · rintro (rfl | hxS | ⟨hxqs, hstep⟩)
        · exact Or.inr ⟨Or.inl rfl, hedge⟩
        · exact Or.inl hxS
        · exact Or.inr ⟨Or.inr hxqs, hstep⟩
      · rintro (hxS | ⟨ rfl | hxqs, hstep⟩)
        · exact Or.inr (Or.inl hxS)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨hxqs, hstep⟩)
    · have hres_f : (checkEdgesCounted M S q as).1 = false :=
        Bool.eq_false_iff.mpr hres
      have hnedge : ¬ ∃ a ∈ as, M.step q a ∈ S :=
        mt (checkEdgesCounted_spec M S q as).mpr hres
      simp only [hres_f, Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons]
      constructor
      · rintro (hxS | ⟨hxqs, hstep⟩)
        · exact Or.inl hxS
        · exact Or.inr ⟨Or.inr hxqs, hstep⟩
      · rintro (hxS | ⟨rfl | hxqs, hstep⟩)
        · exact Or.inl hxS
        · exact False.elim (hnedge hstep)
        · exact Or.inr ⟨hxqs, hstep⟩

private lemma expandStatesCounted_steps [DecidableEq σ] (M : TauCeti.DFAO α σ Δ)
    (S : Finset σ) (as : List α) (qs : List σ) :
    (expandStatesCounted M S as qs).2 = qs.length * (1 + as.length) := by
  induction qs with
  | nil => simp [expandStatesCounted]
  | cons q qs ih =>
    simp only [expandStatesCounted, ih, checkEdgesCounted_steps, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Executable step-counted backward reachability over `k` rounds given explicit enumerations `qs`
of states and `as` of input symbols, returning both the reached `Finset σ` and the exact count of
state and transition inspections executed. -/
def backwardReachCounted [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (T : Finset σ)
    (qs : List σ) (as : List α) : ℕ → Finset σ × ℕ
  | 0 => (T, 0)
  | k + 1 =>
    let prev := M.backwardReachCounted T qs as k
    let step := expandStatesCounted M prev.1 as qs
    (step.1, prev.2 + step.2)

/-- When `qs` covers every state in `σ` and `as` covers every symbol in `α`, the state set computed
by `M.backwardReachCounted T qs as k` equals `M.backwardReachSet T k`. -/
theorem backwardReachCounted_fst_eq_backwardReachSet [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (T : Finset σ)
    {qs : List σ} (hqs : ∀ q : σ, q ∈ qs) {as : List α} (has : ∀ a : α, a ∈ as) (k : ℕ) :
    (M.backwardReachCounted T qs as k).1 = M.backwardReachSet T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    simp only [backwardReachCounted, mem_expandStatesCounted_iff, ih, backwardReachSet,
      Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hqs x]
    constructor
    · rintro (hx | ⟨a, _, ha⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a, ha⟩
    · rintro (hx | ⟨a, ha⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨a, has a, ha⟩

/-- Over `k` rounds on `qs` (`N = qs.length`) and `as` (`|α| = as.length`, `E = N * as.length`),
`M.backwardReachCounted T qs as k` executes `k * (N + E)` elementary inspections; in particular,
for `k = N` rounds, the exact operation count is `N ^ 2 + N * E`. -/
theorem backwardReachCounted_snd_eq [DecidableEq σ] (M : TauCeti.DFAO α σ Δ) (T : Finset σ)
    (qs : List σ) (as : List α) :
    (M.backwardReachCounted T qs as qs.length).2 =
      qs.length ^ 2 + qs.length * (qs.length * as.length) := by
  have hgen : ∀ k : ℕ, (M.backwardReachCounted T qs as k).2 =
      k * (qs.length * (1 + as.length)) := by
    intro k
    induction k with
    | zero => simp [backwardReachCounted]
    | succ k ih =>
      simp only [backwardReachCounted, ih, expandStatesCounted_steps]
      rw [Nat.add_mul, Nat.one_mul]
  rw [hgen qs.length]
  simp only [Nat.mul_add, Nat.mul_one, sq]

/-- Reclassify outputs of a Moore machine `M` by reachability to a set of decisive outputs
`decisive : Set Δ`: states already outputting in `decisive` are mapped by `onDecisive`; remaining
states that can reach `decisive` map to `onReachable`; dead-end states that cannot reach `decisive`
map to `onUnreachable`. -/
noncomputable def classifyByReachability {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ') :
    TauCeti.DFAO α σ Δ' where
  step := M.step
  start := M.start
  output q := by
    classical
    exact if M.output q ∈ decisive then onDecisive (M.output q)
      else if ∃ q' : σ, M.Reachable q q' ∧ M.output q' ∈ decisive then onReachable
      else onUnreachable

/-- Computable finite-state version of `classifyByReachability` evaluating state reachability via
the fixpoint `M.backwardReachSet` in `Fintype.card σ` rounds. -/
def classifyByBackwardReach {Δ' : Type*} [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (isDecisive : Δ → Bool)
    (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ') :
    TauCeti.DFAO α σ Δ' :=
  let T : Finset σ := Finset.univ.filter (fun q => isDecisive (M.output q) = true)
  let R : Finset σ := M.backwardReachSet T (Fintype.card σ)
  { step := M.step
    start := M.start
    output := fun q =>
      if isDecisive (M.output q) then onDecisive (M.output q)
      else if q ∈ R then onReachable
      else onUnreachable }

/-- On any finite-state Moore machine over a finite alphabet, the computable backward-reachability
reclassification `classifyByBackwardReach` equals `classifyByReachability`. -/
theorem classifyByBackwardReach_eq {Δ' : Type*} [Fintype σ] [Fintype α] [DecidableEq σ]
    (M : TauCeti.DFAO α σ Δ) (isDecisive : Δ → Bool)
    (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ') :
    M.classifyByBackwardReach isDecisive onDecisive onReachable onUnreachable =
      M.classifyByReachability {d | isDecisive d = true} onDecisive onReachable onUnreachable := by
  ext q a
  · rfl
  · rfl
  · simp only [classifyByBackwardReach, classifyByReachability, Set.mem_ofPred_eq]
    by_cases hd : isDecisive (M.output q) = true
    · simp [hd]
    · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      have hiff : q ∈ M.backwardReachSet
            (Finset.univ.filter (fun q' => isDecisive (M.output q') = true)) (Fintype.card σ) ↔
          ∃ q' : σ, M.Reachable q q' ∧ isDecisive (M.output q') = true := by
        rw [M.mem_backwardReachSet_card_iff]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
      by_cases hmem : ∃ q' : σ, M.Reachable q q' ∧ isDecisive (M.output q') = true
      · simp [hiff.mpr hmem, hmem]
      · simp [mt hiff.mp hmem, hmem]

@[simp, grind =]
theorem classifyByReachability_step {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ') :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).step = M.step := rfl

@[simp, grind =]
theorem classifyByReachability_start {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ') :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).start = M.start := rfl

@[simp, grind =]
theorem evalFrom_classifyByReachability {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ')
    (q : σ) (w : List α) :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).evalFrom q w =
      M.evalFrom q w := by
  induction w generalizing q with
  | nil => simp
  | cons a xs ih =>
    rw [evalFrom_cons, classifyByReachability_step, ih, evalFrom_cons]

@[simp, grind =]
theorem eval_classifyByReachability {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ')
    (w : List α) :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).eval w =
      M.eval w := by
  rw [eval_eq_evalFrom, classifyByReachability_start, evalFrom_classifyByReachability,
    ← eval_eq_evalFrom]

/-- At any decisive state `q` (`M.output q ∈ decisive`), `classifyByReachability` outputs
`onDecisive (M.output q)`. -/
theorem classifyByReachability_output_of_mem {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ')
    {q : σ} (hq : M.output q ∈ decisive) :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).output q =
      onDecisive (M.output q) := by
  classical
  simp only [classifyByReachability, hq, ↓reduceIte]

/-- At any non-decisive state `q` (`M.output q ∉ decisive`) that cannot reach any decisive state,
`classifyByReachability` outputs `onUnreachable`. -/
theorem classifyByReachability_output_of_not_reachable {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ')
    {q : σ} (hq : M.output q ∉ decisive)
    (hnreach : ¬ ∃ q' : σ, M.Reachable q q' ∧ M.output q' ∈ decisive) :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).output q =
      onUnreachable := by
  classical
  simp only [classifyByReachability, hq, hnreach, ↓reduceIte]

/-- Exact trace-level behavior of `classifyByReachability` on any finite trace `w`:
states with decisive output keep `onDecisive (M.output (M.eval w))`; otherwise they emit
`onReachable` iff some finite continuation `u` reaches a decisive output, and `onUnreachable`
otherwise. -/
theorem classifyByReachability_output_eval {Δ' : Type*} (M : TauCeti.DFAO α σ Δ)
    (decisive : Set Δ) (onDecisive : Δ → Δ') (onReachable : Δ') (onUnreachable : Δ')
    (w : List α) :
    (M.classifyByReachability decisive onDecisive onReachable onUnreachable).output
        ((M.classifyByReachability decisive onDecisive onReachable onUnreachable).eval w) =
      @ite _ (M.output (M.eval w) ∈ decisive) (Classical.propDecidable _)
        (onDecisive (M.output (M.eval w)))
        (@ite _ (∃ u : List α, M.output (M.eval (w ++ u)) ∈ decisive) (Classical.propDecidable _)
          onReachable onUnreachable) := by
  classical
  rw [eval_classifyByReachability]
  change (if M.output (M.eval w) ∈ decisive then onDecisive (M.output (M.eval w))
      else if ∃ q' : σ, M.Reachable (M.eval w) q' ∧ M.output q' ∈ decisive then onReachable
      else onUnreachable) = _
  by_cases hd : M.output (M.eval w) ∈ decisive
  · simp [hd]
  · simp only [hd, ↓reduceIte]
    have hiff : (∃ q' : σ, M.Reachable (M.eval w) q' ∧ M.output q' ∈ decisive) ↔
        ∃ u : List α, M.output (M.eval (w ++ u)) ∈ decisive := by
      constructor
      · rintro ⟨q', ⟨u, rfl⟩, hq'⟩
        exact ⟨u, by simpa [eval_append] using hq'⟩
      · rintro ⟨u, hu⟩
        exact ⟨M.eval (w ++ u), ⟨u, (M.eval_append w u).symm⟩, hu⟩
    by_cases hr : ∃ u : List α, M.output (M.eval (w ++ u)) ∈ decisive
    · simp [hiff.mpr hr, hr]
    · simp [mt hiff.mp hr, hr]

end TauCeti.DFAO
