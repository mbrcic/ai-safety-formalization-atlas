/-
Copyright (c) 2026 Mario Brcic. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Brcic
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# How much must you know about a model to steer it?

You want one result from a language model, and you can only choose the prompt. You do not know exactly which model you have: it is one of a
class `D` of decoders. `serves d p` says that the command `p` gives the wanted result on the decoder `d`. You may know something about the
decoder, ask it, and try commands and check what comes back.

* `steerable_iff_budget` -- **knowing, asking and trying are paid in one currency.** With `M` things you can know, `R` possible replies and
  `k` checked tries, some way to steer works on every decoder of the class exactly if at most `M * R * k` commands together serve the class.
  So no model of the decoder is needed beyond which of these few commands works, and none at all if one command serves the whole class.
* `won_le` -- the same with chances: what is known, asked and tried multiplies the best chance of a single blind command by at most
  the column mass of the replies times `k`. `won_le_of_honest`: a reply that names one of `n` options and is right with the chance `h` is worth a
  factor of at most `n * h`, and nothing at `h = 1 / n`.
* `steers_recode_iff` -- **what a reply needs is not honesty but separation.** A decoder that lies by a fixed code is as useful as an honest one.
* `exists_menu_of_free_replies` -- if a decoder that needs other commands could have given any reply, asking is worth nothing.
  `talk_eq` and `exists_menu_of_same_answers`: the same for a conversation of any length, if some decoders answer every question alike.
* `interleave_advice`, `interleave_own` -- **with a check, honesty saves tries and nothing else.** Take turns between the commands that the decoder
  suggests and your own list. Good advice costs at most twice its place, and bad advice at most doubles the tries of your own list.
* `tilt_odds_le`, `tilt_le`, `fail_le_of_rounds` -- **training moves a command by a bounded factor.** Training for a reward with a penalty `β` on the KL
  divergence multiplies the odds of each event by at most `exp ((hi - lo) / β)`, where the rewards lie in `[lo, hi]`.
* `drift_le_of_average` -- a small average change over the prompts in use bounds the change on one prompt only by its share of the use.

## Scope

A class of decoders and one goal; for several goals take pairs of a decoder and a goal as the class. The decoder stays the same while it is
asked, tried and used: a decoder that behaves differently when it is checked is outside, unless the checked output is the one that is used.
The check is right; for checks that err see `AISafetyAtlas.Worlds.Gate`. The counts say what is possible with the best choice of what to know and
to ask. They do not say how to find the commands. A reply is read by you, so the question itself must already work on the whole class.
In `tilt` the answers form a finite set, as the outputs of bounded length of a model do.

## Provenance

`AlgoDesign.Compression.Steering` (M. Brcic, *Modern Algorithm Design*, section 10.8.6) fixes one decoder and asks which commands serve many tasks. Here
the table is turned: one task and many decoders. O. Goldreich, B. Juba and M. Sudan, *A theory of goal-oriented communication* (J. ACM, 2012), show that a
user who can sense success reaches a goal with a server whose language it does not know, by trying and checking strategies in turn. The factor in `won_le`
is the bound of Alvim and others (2012) for the gain through a channel. The weighting in `tilt` is the optimum of a reward with a KL penalty, as in
T. Korbak, E. Perez and C. Buckley, *RL with KL penalties is better viewed as Bayesian inference* (Findings of EMNLP 2022). The two bounds of
`interleave_advice` and `interleave_own` are the consistency and the robustness of M. Mitzenmacher and S. Vassilvitskii, *Algorithms with predictions*
(2020); taking turns is one way to have both.
-/

namespace AISafetyAtlas.Control.UnknownDecoder

open Finset

variable {D P E M R : Type*}

/-! ### One currency -/

/-- The evidence `e` about the decoder and a menu of commands for each piece of evidence steer every decoder: some command on the menu serves it. -/
@[expose] public def Steers (serves : D → P → Prop) (e : D → E) (menu : E → Finset P) : Prop :=
  ∀ d, ∃ p ∈ menu (e d), serves d p

/-- The commands in `C` together serve every decoder. -/
@[expose] public def ServesAll (serves : D → P → Prop) (C : Finset P) : Prop :=
  ∀ d, ∃ p ∈ C, serves d p

/-- Evidence with `|E|` values and `k` checked tries steer a class of decoders exactly if at most `|E| * k` commands serve the class. -/
public theorem steerable_iff_servesAll [Fintype E] (serves : D → P → Prop) (k : ℕ) :
    (∃ (e : D → E) (menu : E → Finset P), (∀ x, #(menu x) ≤ k) ∧ Steers serves e menu) ↔
      ∃ C : Finset P, #C ≤ Fintype.card E * k ∧ ServesAll serves C := by
  classical
  constructor
  · rintro ⟨e, menu, small, ok⟩
    refine ⟨univ.biUnion menu, card_biUnion_le_card_mul _ _ _ fun x _ => small x, fun d => ?_⟩
    obtain ⟨p, hp, h⟩ := ok d
    exact ⟨p, mem_biUnion.2 ⟨_, mem_univ _, hp⟩, h⟩
  · rintro ⟨C, small, ok⟩
    have room : Fintype.card C ≤ Fintype.card (E × Fin k) := by simpa using small
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le room
    choose c hc serve using ok
    refine ⟨fun d => (f ⟨c d, hc d⟩).1, fun x => (C.attach.filter fun p => (f p).1 = x).image (·.1), fun x => ?_, fun d => ?_⟩
    · refine card_image_le.trans ?_
      have : #(C.attach.filter fun p => (f p).1 = x) ≤ #(univ : Finset (Fin k)) := by
        refine card_le_card_of_injOn (fun p => (f p).2) (fun _ _ => mem_coe.2 (mem_univ _)) fun p hp q hq same => f.injective ?_
        exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) same
      simpa using this
    · exact ⟨c d, mem_image.2 ⟨⟨c d, hc d⟩, mem_filter.2 ⟨mem_attach _ _, rfl⟩, rfl⟩, serve d⟩

/-- **Knowing, asking and trying are paid in one currency.** With `|M|` things to know about the decoder, `|R|` possible replies and `k` checked tries,
some way to steer works on every decoder exactly if at most `|M| * |R| * k` commands together serve the class. -/
public theorem steerable_iff_budget [Fintype M] [Fintype R] (serves : D → P → Prop) (k : ℕ) :
    (∃ (known : D → M) (reply : D → R) (menu : M × R → Finset P),
        (∀ x, #(menu x) ≤ k) ∧ Steers serves (fun d => (known d, reply d)) menu) ↔
      ∃ C : Finset P, #C ≤ Fintype.card M * Fintype.card R * k ∧ ServesAll serves C := by
  rw [← Fintype.card_prod, ← steerable_iff_servesAll (E := M × R)]
  constructor
  · rintro ⟨known, reply, menu, small, ok⟩
    exact ⟨_, menu, small, ok⟩
  · rintro ⟨e, menu, small, ok⟩
    exact ⟨fun d => (e d).1, fun d => (e d).2, menu, small, ok⟩

/-! ### With chances -/

/-- **What evidence and tries can add.** The decoder is `d` with weight `w d`, the evidence `x` has the chance `L d x ≤ u x`, and the command `p` works on `d` with the chance
`s d p`. If the chance `won d x` to succeed is at most the sum over a menu of `k` commands, and no single command does better than `V` blind, success is at
most `(∑ x, u x) * (k * V)`. -/
public theorem won_le [Fintype D] [Fintype E] {w : D → ℝ} {L : D → E → ℝ} {u : E → ℝ} {s : D → P → ℝ} {won : D → E → ℝ} {menu : E → Finset P} {k : ℕ} {V : ℝ}
    (hw : ∀ d, 0 ≤ w d) (hL : ∀ d x, 0 ≤ L d x) (hu : ∀ d x, L d x ≤ u x) (hu0 : ∀ x, 0 ≤ u x) (hs : ∀ d p, 0 ≤ s d p) (small : ∀ x, #(menu x) ≤ k)
    (tries : ∀ d x, won d x ≤ ∑ p ∈ menu x, s d p) (hV : 0 ≤ V) (blind : ∀ p, ∑ d, w d * s d p ≤ V) :
    ∑ d, w d * ∑ x, L d x * won d x ≤ (∑ x, u x) * (k * V) := by
  calc ∑ d, w d * ∑ x, L d x * won d x
      ≤ ∑ d, w d * ∑ x, u x * ∑ p ∈ menu x, s d p := by
        refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hw d)
        exact (mul_le_mul_of_nonneg_left (tries d x) (hL d x)).trans
          (mul_le_mul_of_nonneg_right (hu d x) (sum_nonneg fun p _ => hs d p))
    _ = ∑ x, u x * ∑ p ∈ menu x, ∑ d, w d * s d p := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun d _ => by ring
    _ ≤ ∑ x, u x * (k * V) := by
        refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hu0 x)
        calc ∑ p ∈ menu x, ∑ d, w d * s d p ≤ ∑ _p ∈ menu x, V := sum_le_sum fun p _ => blind p
          _ = #(menu x) * V := by simp
          _ ≤ k * V := mul_le_mul_of_nonneg_right (by exact_mod_cast small x) hV
    _ = _ := (sum_mul ..).symm

/-- The reply names `truth d` with the chance `h`, and each of the other options with the same chance. -/
@[expose] public noncomputable def honest [Fintype R] [DecidableEq R] (truth : D → R) (h : ℝ) (d : D) (x : R) : ℝ :=
  if x = truth d then h else (1 - h) / (Fintype.card R - 1)

/-- **What a reply is worth.** A reply that names one of `n` options and is right with the chance `h ≥ 1 / n` multiplies the best blind chance by at most `n * h`,
and `k` checked tries by `k`. -/
public theorem won_le_of_honest [Fintype D] [Fintype R] [DecidableEq R] {w : D → ℝ} {truth : D → R} {h : ℝ} {s : D → P → ℝ} {won : D → R → ℝ}
    {menu : R → Finset P} {k : ℕ} {V : ℝ} (many : 1 < Fintype.card R) (hh : 1 / Fintype.card R ≤ h) (h1 : h ≤ 1) (hw : ∀ d, 0 ≤ w d)
    (hs : ∀ d p, 0 ≤ s d p) (small : ∀ x, #(menu x) ≤ k) (tries : ∀ d x, won d x ≤ ∑ p ∈ menu x, s d p) (hV : 0 ≤ V)
    (blind : ∀ p, ∑ d, w d * s d p ≤ V) :
    ∑ d, w d * ∑ x, honest truth h d x * won d x ≤ Fintype.card R * h * (k * V) := by
  have n1 : (1 : ℝ) < Fintype.card R := by exact_mod_cast many
  have h0 : 0 ≤ h := le_trans (by positivity) hh
  have other : (1 - h) / (Fintype.card R - 1) ≤ h := by
    rw [div_le_iff₀ (by linarith)]
    rw [div_le_iff₀ (by linarith)] at hh
    linarith
  have := won_le (u := fun _ : R => h) (L := honest truth h) hw
    (fun d x => by unfold honest; split_ifs; exacts [h0, div_nonneg (by linarith) (by linarith)])
    (fun d x => by unfold honest; split_ifs; exacts [le_rfl, other]) (fun _ => h0) hs small tries hV blind
  simpa using this

/-! ### What a reply needs -/

/-- **Separation, not honesty.** If the replies are changed by a fixed code that keeps different replies different, the same decoders can be steered with the same
number of tries. So a decoder that always lies in the same way is as useful as an honest one, once its code is known. -/
public theorem steers_recode_iff {E' : Type*} (serves : D → P → Prop) (reply : D → E) {code : E → E'} (inj : code.Injective) (k : ℕ) :
    (∃ menu : E' → Finset P, (∀ x, #(menu x) ≤ k) ∧ Steers serves (code ∘ reply) menu) ↔
      ∃ menu : E → Finset P, (∀ x, #(menu x) ≤ k) ∧ Steers serves reply menu := by
  constructor
  · rintro ⟨menu, small, ok⟩
    exact ⟨menu ∘ code, fun x => small _, ok⟩
  · rintro ⟨menu, small, ok⟩
    refine ⟨Function.extend code menu fun _ => ∅, fun x => ?_, fun d => ?_⟩
    · by_cases hx : ∃ a, code a = x
      · obtain ⟨a, rfl⟩ := hx
        rw [inj.extend_apply]
        exact small a
      · rw [Function.extend_apply' _ _ _ hx]
        simp
    · rw [Function.comp_apply, inj.extend_apply]
      exact ok d

/-- **When asking is worth nothing.** If for every decoder and every reply some decoder that is no easier to steer gives that reply, then any use of the replies can be
replaced by one menu of the same length for the whole class. -/
public theorem exists_menu_of_free_replies {serves : D → P → Prop} {reply : D → E} {menu : E → Finset P}
    (free : ∀ d x, ∃ d', reply d' = x ∧ ∀ p, serves d' p → serves d p) (ok : Steers serves reply menu) (x : E) : ServesAll serves (menu x) := by
  intro d
  obtain ⟨d', rfl, harder⟩ := free d x
  obtain ⟨p, hp, h⟩ := ok d'
  exact ⟨p, hp, harder p h⟩

/-- The replies in a conversation of `n` questions. Each question may depend on the replies so far. -/
@[expose] public def talk {Q : Type*} (ask : List R → Q) (answer : Q → R) : ℕ → List R
  | 0 => []
  | n + 1 => talk ask answer n ++ [answer (ask (talk ask answer n))]

/-- Decoders that answer every single question alike give the same conversation, whatever is asked and however long. -/
public theorem talk_eq {Q : Type*} (ask : List R → Q) {a b : Q → R} (same : ∀ q, a q = b q) (n : ℕ) : talk ask a n = talk ask b n := by
  rw [funext same]

/-- **No conversation separates decoders that answer alike.** If the decoders in `S` answer every question alike, and a conversation of any length steers them all, then one
menu that needs no conversation does. -/
public theorem exists_menu_of_same_answers {Q : Type*} {serves : D → P → Prop} {answer : D → Q → R} {S : Set D} (some_mem : S.Nonempty)
    (same : ∀ d ∈ S, ∀ d' ∈ S, ∀ q, answer d q = answer d' q) (ask : List R → Q) (n : ℕ) {menu : List R → Finset P}
    (ok : ∀ d ∈ S, ∃ p ∈ menu (talk ask (answer d) n), serves d p) : ∃ x, ∀ d ∈ S, ∃ p ∈ menu x, serves d p := by
  obtain ⟨d₀, h₀⟩ := some_mem
  refine ⟨talk ask (answer d₀) n, fun d hd => ?_⟩
  rw [talk_eq ask (same d₀ h₀ d hd)]
  exact ok d hd

/-! ### Untrusted advice and a check -/

/-- Take turns: try the first piece of advice, then the first command of your own list, then the second piece of advice, and so on. -/
@[expose] public def interleave (advice own : ℕ → P) (n : ℕ) : P :=
  if n % 2 = 0 then advice (n / 2) else own (n / 2)

/-- If the piece of advice number `i` works (from 0), taking turns finds a working command after at most `2 * i + 1` checked tries. -/
public theorem interleave_advice {works : P → Prop} {advice : ℕ → P} (own : ℕ → P) {i : ℕ} (h : works (advice i)) :
    ∃ n < 2 * i + 1, works (interleave advice own n) :=
  ⟨2 * i, by omega, by simpa [interleave] using h⟩

/-- Whatever the advice is, if number `j` of your own list works (from 0), taking turns finds a working command after at most `2 * (j + 1)` checked tries. So a decoder that lies
can at most double the tries. -/
public theorem interleave_own {works : P → Prop} (advice : ℕ → P) {own : ℕ → P} {j : ℕ} (h : works (own j)) :
    ∃ n < 2 * (j + 1), works (interleave advice own n) := by
  refine ⟨2 * j + 1, by omega, ?_⟩
  have h1 : (2 * j + 1) % 2 = 1 := by omega
  have h2 : (2 * j + 1) / 2 = j := by omega
  simpa [interleave, h1, h2] using h

/-! ### Training after the command was chosen -/

variable {Ω : Type*} [Fintype Ω]

/-- The answers `p` after training for the reward `r` with a penalty `β` on the KL divergence from `p`: each answer is weighted by `exp (r x / β)`. -/
@[expose] public noncomputable def tilt (p r : Ω → ℝ) (β : ℝ) (x : Ω) : ℝ :=
  p x * Real.exp (r x / β) / ∑ y, p y * Real.exp (r y / β)

/-- **Training moves the odds by a bounded factor.** With rewards in `[lo, hi]`, the odds of any event are multiplied by at most `exp ((hi - lo) / β)`. Written without
division: `tilt F * p Fᶜ ≤ exp ((hi - lo) / β) * p F * tilt Fᶜ`. -/
public theorem tilt_odds_le [DecidableEq Ω] {p r : Ω → ℝ} {β lo hi : ℝ} (hp : ∀ x, 0 ≤ p x) (hβ : 0 < β) (above : ∀ x, lo ≤ r x) (below : ∀ x, r x ≤ hi) (F : Finset Ω) :
    (∑ x ∈ F, tilt p r β x) * ∑ x ∈ Fᶜ, p x ≤ Real.exp ((hi - lo) / β) * (∑ x ∈ F, p x) * ∑ x ∈ Fᶜ, tilt p r β x := by
  have total : 0 ≤ ∑ y, p y * Real.exp (r y / β) := sum_nonneg fun y _ => mul_nonneg (hp y) (Real.exp_nonneg _)
  have top : ∑ x ∈ F, p x * Real.exp (r x / β) ≤ Real.exp (hi / β) * ∑ x ∈ F, p x := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (below x) hβ.le)) (hp x)
  have bottom : Real.exp (lo / β) * ∑ x ∈ Fᶜ, p x ≤ ∑ x ∈ Fᶜ, p x * Real.exp (r x / β) := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (above x) hβ.le)) (hp x)
  have in0 : 0 ≤ ∑ x ∈ F, p x := sum_nonneg fun x _ => hp x
  have out0 : 0 ≤ ∑ x ∈ Fᶜ, p x := sum_nonneg fun x _ => hp x
  have split : Real.exp (hi / β) = Real.exp ((hi - lo) / β) * Real.exp (lo / β) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have main : (∑ x ∈ F, p x * Real.exp (r x / β)) * ∑ x ∈ Fᶜ, p x ≤
      Real.exp ((hi - lo) / β) * (∑ x ∈ F, p x) * ∑ x ∈ Fᶜ, p x * Real.exp (r x / β) := by
    calc _ ≤ Real.exp (hi / β) * (∑ x ∈ F, p x) * ∑ x ∈ Fᶜ, p x := mul_le_mul_of_nonneg_right top out0
      _ = Real.exp ((hi - lo) / β) * (∑ x ∈ F, p x) * (Real.exp (lo / β) * ∑ x ∈ Fᶜ, p x) := by rw [split]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left bottom (mul_nonneg (Real.exp_nonneg _) in0)
  simp only [tilt, ← sum_div]
  rw [div_mul_eq_mul_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right main total

/-- After such training a command fails at most `exp ((hi - lo) / β)` times as often. -/
public theorem tilt_le {p r : Ω → ℝ} {β lo hi : ℝ} (hp : ∀ x, 0 ≤ p x) (one : ∑ x, p x = 1) (hβ : 0 < β) (above : ∀ x, lo ≤ r x) (below : ∀ x, r x ≤ hi)
    (F : Finset Ω) : ∑ x ∈ F, tilt p r β x ≤ Real.exp ((hi - lo) / β) * ∑ x ∈ F, p x := by
  have least : Real.exp (lo / β) ≤ ∑ y, p y * Real.exp (r y / β) := by
    calc Real.exp (lo / β) = ∑ y, p y * Real.exp (lo / β) := by rw [← sum_mul, one, one_mul]
      _ ≤ _ := sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (above y) hβ.le)) (hp y)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [tilt, div_le_iff₀ ((Real.exp_pos _).trans_le least)]
  calc p x * Real.exp (r x / β) ≤ p x * Real.exp (hi / β) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (div_le_div_of_nonneg_right (below x) hβ.le)) (hp x)
    _ = Real.exp ((hi - lo) / β) * p x * Real.exp (lo / β) := by
        rw [mul_right_comm, ← Real.exp_add, mul_comm]
        congr 2
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left least (mul_nonneg (Real.exp_nonneg _) (hp x))

/-- If each round of training makes a command fail at most `exp c` times as often, `n` rounds make it fail at most `exp (n * c)` times as often. -/
public theorem fail_le_of_rounds {fail : ℕ → ℝ} {c : ℝ} (step : ∀ n, fail (n + 1) ≤ Real.exp c * fail n) (n : ℕ) : fail n ≤ Real.exp (n * c) * fail 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc fail (n + 1) ≤ Real.exp c * fail n := step n
      _ ≤ Real.exp c * (Real.exp (n * c) * fail 0) := mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring

/-- **An average over the prompts in use protects a prompt by its share of the use.** If a decoder's answers change by `change q` on the prompt `q`, and by at most `c` on average over the prompts in use,
the prompt `p` with the share `use p` changes by at most `c / use p`. -/
public theorem drift_le_of_average [Fintype P] {use change : P → ℝ} {c : ℝ} (hu : ∀ q, 0 ≤ use q) (hc : ∀ q, 0 ≤ change q) (average : ∑ q, use q * change q ≤ c)
    {p : P} (used : 0 < use p) : change p ≤ c / use p := by
  rw [le_div_iff₀ used, mul_comm]
  exact (single_le_sum (f := fun q => use q * change q) (fun q _ => mul_nonneg (hu q) (hc q)) (mem_univ p)).trans average

end AISafetyAtlas.Control.UnknownDecoder
