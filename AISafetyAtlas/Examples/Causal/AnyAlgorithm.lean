module

public import AISafetyAtlas.Causal.AnyAlgorithm

import Mathlib.Tactic
import Mathlib.Analysis.Real.Cardinality

/-!
# A network that only copies, and an algorithm that it "runs"

The network `copy` gets two bits, copies them through two layers, and returns the first one. The algorithm `xorTwice` computes the xor of the two bits, then the second bit, and then the xor of these two. Both return
the first bit.

* `copy_runs_xorTwice` -- **the network passes the test for this algorithm**, although it computes no xor. So the assumptions of Theorem 1 can hold together, with more than one layer and more than one variable.
* `copy_runs_xorOnce` -- the same for an algorithm with one inner variable, whose output also reads the input.
* `idle_two_translations`, `copy_runs_idle` -- an algorithm whose inner variable has one value. One intervention on the network then stands for two on the algorithm, and the network passes for both.
* `copy_not_second` -- an algorithm that returns the second bit does not pass.
* `too_many_values` -- nor does an algorithm with a variable that has more values than there are real numbers, in any network.
* `spike_not_compare` -- **nor does an algorithm that solves the task, if the output of the network jumps**. `spike_conditions`: all other conditions of Theorem 1 hold there.
* `wire_runs_store` -- a network that passes when any set of neurons may be replaced, and the output, as Definition 7 of the paper says.
-/

namespace AISafetyAtlas.Examples.Causal.AnyAlgorithm

open AISafetyAtlas.Causal.Interventions Function

/-- A bit as a number. -/
@[expose] public noncomputable def num (b : Bool) : ℝ := if b then 1 else 0

/-- Two bits, copied through two layers with two neurons each; the output is the first one. -/
@[expose] public noncomputable def copy : Network (Bool × Bool) ℝ ℝ where
  W ℓ := {_i : Bool // ℓ ≤ 1}
  L := 1
  isEmpty _ h := ⟨fun i => absurd i.2 (not_le.2 h)⟩
  first x i := num (if i.1 then x.2 else x.1)
  next ℓ s i := s ⟨i.1, (Nat.le_succ ℓ).trans i.2⟩
  out s := s ⟨false, le_rfl⟩

/-- The class of an output: `true` above one half. -/
@[expose] public noncomputable def classOf (o : ℝ) : Bool := decide (1 / 2 < o)

/-- The variable `false` is the xor of the bits, the variable `true` is the second bit, and the output is the xor of the two variables. -/
@[expose] public def xorTwice (x : Bool × Bool) : Mechanisms (NodeVal Bool fun _ : Bool => Bool)
  | none, v => xor (v (some false)) (v (some true))
  | some false, _ => xor x.1 x.2
  | some true, _ => x.2

/-- Returns the second bit. -/
@[expose] public def second (x : Bool × Bool) : Mechanisms (NodeVal Bool fun _ : Bool => Bool)
  | none, v => v (some true)
  | some _, _ => x.2

private theorem num_injective : Injective num := by
  intro a b h
  cases a <;> cases b <;> simp_all [num]

private theorem classOf_num (b : Bool) : classOf (num b) = b := by
  cases b <;> norm_num [classOf, num]

private theorem tail_copy : ∀ ℓ (h : ℓ ≤ copy.L) (s : copy.W ℓ → ℝ) (i : copy.W copy.L), copy.tail h s i = s ⟨i.1, h⟩
  | 0, h, s, i => by
    rw [← copy.tail_next (ℓ := 0) (le_refl 1) s]
    exact congrFun (copy.tail_self _) i
  | 1, _, s, i => congrFun (copy.tail_self s) i
  | _ + 2, h, _, _ => absurd h (by change ¬ _ ≤ 1; omega)

private theorem last_copy (x : Bool × Bool) (i : copy.W copy.L) : copy.last x i = num (if i.1 then x.2 else x.1) := tail_copy 0 _ _ i

/-- The place of the two variables: the first neuron of layer 0 and the first neuron of layer 1. -/
private noncomputable def place (m : Bool) : Σ ℓ, copy.W ℓ := if m then ⟨1, false, le_rfl⟩ else ⟨0, false, Nat.zero_le _⟩

/-- **The network that only copies passes the test for the algorithm that computes an xor.** -/
public theorem copy_runs_xorTwice : copy.IsInputRestrictedAbstraction classOf xorTwice := by
  have hfin (ℓ : ℕ) : Finite (copy.W ℓ) := inferInstanceAs (Finite {_i : Bool // ℓ ≤ 1})
  refine copy.isInputRestrictedAbstraction (pos := place) (fun ℓ _ => ?_) ?_ (fun o y => if y then o else 1 - o) (fun y => ?_) classOf (fun o y h => ?_) (fun x x' h => ?_) (fun ℓ h y => ?_)
    (fun _ => ⟨⟨num, num_injective⟩⟩) xorTwice (fun a b h => ?_) (fun ℓ h => ⟨⟨true, h⟩, ?_⟩) (fun x m v w h => ?_) (fun x v w h => ?_) (fun x v hv => ?_)
  · exact continuous_pi fun i => continuous_apply _
  · exact continuous_apply _
  · cases y
    · exact (continuous_const.sub continuous_id : Continuous fun o : ℝ => 1 - o)
    · exact (continuous_id : Continuous fun o : ℝ => o)
  · have := h (!y) (by cases y <;> simp)
    cases y <;> simp [classOf] at this ⊢ <;> linarith
  · have h₁ (i : copy.W copy.L) := (last_copy x i).symm.trans ((congrFun h i).trans (last_copy x' i))
    exact Prod.ext (num_injective (h₁ ⟨false, le_rfl⟩)) (num_injective (h₁ ⟨true, le_rfl⟩))
  · refine ⟨fun _ => num y, fun y' hy => ?_⟩
    have ht : copy.out (copy.tail h fun _ => num y) = num y := tail_copy ℓ h _ ⟨false, le_rfl⟩
    simp only [ht]
    cases y <;> cases y' <;> simp_all [num]
  · have h₁ : (place a).1 = (place b).1 := congrArg Sigma.fst h
    have h₂ (m : Bool) : (place m).1 = if m then 1 else 0 := by cases m <;> rfl
    rw [h₂, h₂] at h₁
    cases a <;> cases b <;> simp_all
  · rintro ⟨m, hm⟩
    cases m
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hm
      simpa using congrArg Subtype.val (eq_of_heq h')
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hm
      simpa using congrArg Subtype.val (eq_of_heq h')
  · cases m <;> rfl
  · exact congrArg₂ xor (h false) (h true)
  · have h₀ : v none = xor (v (some false)) (v (some true)) := hv none
    have h₁ : v (some false) = xor x.1 x.2 := hv (some false)
    have h₂ : v (some true) = x.2 := hv (some true)
    have : copy.out (copy.last x) = num x.1 := last_copy x ⟨false, le_rfl⟩
    rw [h₀, h₁, h₂, this, classOf_num]
    cases x.1 <;> cases x.2 <;> rfl

/-- One inner variable, the xor of the bits. The output is the xor of this variable and the second bit, which it reads from the input. -/
@[expose] public def xorOnce (x : Bool × Bool) : Mechanisms (NodeVal Bool fun _ : Unit => Bool)
  | none, v => xor (v (some ())) x.2
  | some (), _ => xor x.1 x.2

/-- The network passes the test for every algorithm with one inner variable, computed from the input, and the first bit as output. -/
private theorem copy_runs_one {V : Type} [Nonempty V] (g : V ↪ ℝ) (A : Bool × Bool → Mechanisms (NodeVal Bool fun _ : Unit => V)) (hA : ∀ x v w, A x (some ()) v = A x (some ()) w)
    (hA' : ∀ x v w, v (some ()) = w (some ()) → A x none v = A x none w) (ho : ∀ x, ∀ v ∈ solutions (A x), v none = x.1) : copy.IsInputRestrictedAbstraction classOf A := by
  have hfin (ℓ : ℕ) : Finite (copy.W ℓ) := inferInstanceAs (Finite {_i : Bool // ℓ ≤ 1})
  refine copy.isInputRestrictedAbstraction (pos := fun _ : Unit => ⟨0, false, Nat.zero_le _⟩) (fun ℓ _ => ?_) ?_ (fun o y => if y then o else 1 - o) (fun y => ?_) classOf (fun o y h => ?_)
    (fun x x' h => ?_) (fun ℓ h y => ?_) (fun _ => ⟨g⟩) A (fun a b _ => rfl) (fun ℓ h => ⟨⟨true, h⟩, ?_⟩) (fun x m v w _ => hA x v w) (fun x v w h => hA' x v w (h ())) (fun x v hv => ?_)
  · exact continuous_pi fun i => continuous_apply _
  · exact continuous_apply _
  · cases y
    · exact (continuous_const.sub continuous_id : Continuous fun o : ℝ => 1 - o)
    · exact (continuous_id : Continuous fun o : ℝ => o)
  · have := h (!y) (by cases y <;> simp)
    cases y <;> simp [classOf] at this ⊢ <;> linarith
  · have h₁ (i : copy.W copy.L) := (last_copy x i).symm.trans ((congrFun h i).trans (last_copy x' i))
    exact Prod.ext (num_injective (h₁ ⟨false, le_rfl⟩)) (num_injective (h₁ ⟨true, le_rfl⟩))
  · refine ⟨fun _ => num y, fun y' hy => ?_⟩
    have ht : copy.out (copy.tail h fun _ => num y) = num y := tail_copy ℓ h _ ⟨false, le_rfl⟩
    simp only [ht]
    cases y <;> cases y' <;> simp_all [num]
  · rintro ⟨m, hm⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hm
    simpa using congrArg Subtype.val (eq_of_heq h')
  · have : copy.out (copy.last x) = num x.1 := last_copy x ⟨false, le_rfl⟩
    rw [ho x v hv, this, classOf_num]

/-- The network passes the test for this algorithm too. -/
public theorem copy_runs_xorOnce : copy.IsInputRestrictedAbstraction classOf xorOnce := by
  refine copy_runs_one ⟨num, num_injective⟩ xorOnce (fun _ _ _ => rfl) (fun x _ _ h => congrArg (fun b => xor b x.2) h) fun x v hv => ?_
  have h₀ : v none = xor (v (some ())) x.2 := hv none
  have h₁ : v (some ()) = xor x.1 x.2 := hv (some ())
  rw [h₀, h₁]
  cases x.1 <;> cases x.2 <;> rfl

/-- Returns the first bit. Its inner variable has only one value. -/
@[expose] public def idle (x : Bool × Bool) : Mechanisms (NodeVal Bool fun _ : Unit => Unit)
  | none, _ => x.1
  | some (), _ => ()

/-- **Equation (4) may leave a choice.** For the algorithm `idle`, "change nothing" in the network stands for "change nothing" and for "set the inner variable to its only value", whatever the alignment is. -/
public theorem idle_two_translations (B : Alignment copy.Val (NodeVal Bool fun _ : Unit => Unit)) :
    B.Translates 1 1 ∧ B.Translates 1 (PartialSetting.single (some ()) ()) ∧ (1 : PartialSetting (NodeVal Bool fun _ : Unit => Unit)) ≠ PartialSetting.single (some ()) () := by
  have : ∀ c, Nonempty (copy.Val c) := fun c => by rcases c with _ | c <;> exact ⟨(0 : ℝ)⟩
  have h := (AISafetyAtlas.Causal.Interventions.Alignment.aligned_one B).translates
  refine ⟨h, Eq.trans h (Set.ext fun w => ⟨fun _ X a hX => ?_, fun _ X a hX => by simp at hX⟩), fun e => ?_⟩
  · rcases X with _ | ⟨⟩
    · simp [PartialSetting.single_value_ne] at hX
    · rfl
  · simpa using congrArg (fun i => i.value (some ())) e

/-- There is no choice for the output, which has two values: whatever "change nothing" stands for does not set it. -/
public theorem idle_output_free (B : Alignment copy.Val (NodeVal Bool fun _ : Unit => Unit)) {i' : PartialSetting (NodeVal Bool fun _ : Unit => Unit)} (h : B.Translates 1 i') : i'.value none = none :=
  AISafetyAtlas.Causal.Interventions.Alignment.Translates.value_eq h (idle_two_translations B).1 (fun | none => true | some _ => ()) (inferInstanceAs (Nontrivial Bool))

/-- **The network passes for both.** So Theorem 1 holds with equation (4) as printed, also where equation (4) leaves a choice. -/
public theorem copy_runs_idle : copy.IsInputRestrictedAbstractionOn (fun B => B.cells) {S | ∃ m, S = {m}} classOf idle :=
  AISafetyAtlas.Causal.Interventions.Network.IsInputRestrictedAbstraction.on (copy_runs_one ⟨fun _ => 0, fun _ _ _ => rfl⟩ idle (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ hv => hv none)

/-- **A variable with too many values cannot be found in any network**: here its values are sets of real numbers. So Theorem 1 needs the condition that a variable of the algorithm has at most as many values as
there are real numbers. -/
public theorem too_many_values {X : Type} (N : Network X ℝ ℝ) [∀ ℓ, Finite (N.W ℓ)] (dec : ℝ → Bool) (A : X → Mechanisms (NodeVal Bool fun _ : Unit => Set ℝ)) :
    ¬ N.IsInputRestrictedAbstraction dec A := by
  rintro ⟨φ, B, hd, hc, -⟩
  have hs := B.map_surjective (some ())
  let C := {Y // B.cell Y = some (some ())}
  have g : ∃ f : (C → ℝ) → Set ℝ, Surjective f := by
    have hv : ∀ Y : C, N.Val Y.1 = ℝ := fun ⟨Y, _⟩ => by cases Y <;> rfl
    refine ⟨fun s => (B.map (some ()) fun Y => cast (hv Y).symm (s Y)).get (hd _ _), fun a => ?_⟩
    obtain ⟨s, hs⟩ := hs a
    refine ⟨fun Y => cast (hv Y) (s Y), ?_⟩
    apply Part.get_eq_of_mem
    simpa using hs
  obtain ⟨f, hf⟩ := g
  have h1 := Cardinal.mk_le_of_surjective hf
  have hcc : Countable C := inferInstance
  have h2 : Cardinal.mk (C → ℝ) ≤ Cardinal.continuum := by
    rw [← Cardinal.power_def, Cardinal.mk_real, Cardinal.continuum, ← Cardinal.power_mul]
    exact Cardinal.power_le_power_left two_ne_zero (Cardinal.mul_le_of_le le_rfl le_rfl Cardinal.mk_le_aleph0)
  rw [Cardinal.mk_set, Cardinal.mk_real] at h1
  exact absurd (Cardinal.cantor Cardinal.continuum) (not_lt.2 (h1.trans h2))

/-! ## A network with a jump -/

/-- One bit, copied to two neurons. The output is `1` if both neurons are `2`, which no input does, and `0` everywhere else. -/
@[expose] public noncomputable def spike : Network Bool ℝ ℝ where
  W ℓ := {_i : Bool // ℓ ≤ 0}
  L := 0
  isEmpty _ h := ⟨fun i => absurd i.2 (not_le.2 h)⟩
  first x _ := num x
  next _ _ _ := 0
  out s := open Classical in if s = fun _ => 2 then 1 else 0

/-- Remembers the bit, and returns whether the bit in memory differs from the input. Without interventions this is always `false`. -/
@[expose] public def compare (x : Bool) : Mechanisms (NodeVal Bool fun _ : Unit => Bool)
  | none, v => xor (v (some ())) x
  | some (), _ => x

private theorem last_spike (x : Bool) : spike.last x = fun _ => num x := spike.tail_self _

private theorem out_last_spike (x : Bool) : spike.out (spike.last x) = 0 := by
  rw [last_spike]
  refine if_neg fun h => ?_
  have := congrFun h ⟨false, le_rfl⟩
  cases x <;> norm_num [num] at this

/-- **The network with a jump meets all other conditions of Theorem 1**: different inputs give different hidden states, each class is the strict winner at some hidden state, the variable of the algorithm has a neuron and
another one is free, its values are bits, and the network solves the task. -/
public theorem spike_conditions :
    Injective spike.last ∧ (∀ ℓ (h : ℓ ≤ spike.L) (y : Bool), ∃ s, ∀ y', y' ≠ y →
      (if y' then spike.out (spike.tail h s) else 1 - spike.out (spike.tail h s)) < if y then spike.out (spike.tail h s) else 1 - spike.out (spike.tail h s)) ∧
    (∀ ℓ ≤ spike.L, ∃ i, (⟨ℓ, i⟩ : Σ ℓ, spike.W ℓ) ∉ Set.range fun _ : Unit => (⟨0, false, le_rfl⟩ : Σ ℓ, spike.W ℓ)) ∧
    ∀ x, ∀ v ∈ solutions (compare x), v none = classOf (spike.out (spike.last x)) := by
  refine ⟨fun x x' h => ?_, fun ℓ h y => ?_, fun ℓ h => ⟨⟨true, h⟩, ?_⟩, fun x v hv => ?_⟩
  · rw [last_spike, last_spike] at h
    exact num_injective (congrFun h ⟨false, le_rfl⟩)
  · obtain rfl : ℓ = 0 := Nat.le_zero.1 h
    refine ⟨fun _ => if y then 2 else 0, fun y' hy => ?_⟩
    have e : spike.out (spike.tail h fun _ => if y then 2 else 0) = num y := by
      have t : spike.tail h (fun _ => if y then (2 : ℝ) else 0) = fun _ => if y then 2 else 0 := spike.tail_self _
      refine (congrArg spike.out t).trans ?_
      cases y
      · exact if_neg fun h => by have := congrFun h ⟨false, le_rfl⟩; norm_num at this
      · exact if_pos rfl
    rw [e]
    cases y <;> cases y' <;> simp_all [num]
  · rintro ⟨m, hm⟩
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hm
    simpa using congrArg Subtype.val (eq_of_heq h')
  · have h₀ : v none = xor (v (some ())) x := hv none
    have h₁ : v (some ()) = x := hv (some ())
    rw [out_last_spike, h₀, h₁]
    cases x <;> norm_num [classOf]

/-- **Theorem 1 needs continuity.** The network with a jump does not pass, also if only whole groups are replaced. Put the group that stands for the memory to its value on the other input. The algorithm then returns
`true`, on both inputs. So both runs must have the only hidden state with this output, although the memory is `true` in one of them and `false` in the other. -/
public theorem spike_not_compare : ¬ spike.IsInputRestrictedAbstraction classOf compare := by
  rintro ⟨φ, B, -, hcell, hout, hN, -⟩
  obtain ⟨Y₀, hY₀⟩ := B.cell_nonempty (some ())
  -- the run on `b`, and the memory in it
  have clean (b : Bool) : ∃ v ∈ solutions (spike.latent φ b), b ∈ B.map (some ()) fun Y => v Y := by
    obtain ⟨v, hv, -⟩ := spike.existsUnique_run φ b 1
    obtain ⟨i', hi', -, h⟩ := hN 1 .one
    obtain rfl := B.aligned_one.unique hi'
    obtain ⟨w, hw, hvw⟩ := h b v hv
    have e : w (some ()) = b := hw (some ())
    exact ⟨v, hv, e ▸ Alignment.mem_toSetting.1 hvw (some ())⟩
  -- the run on the other input, with this memory
  have swap (b : Bool) : ∃ u : Setting spike.Val, b ∈ B.map (some ()) (fun Y => u Y) ∧ (φ 0).symm (fun i => u (some ⟨0, i⟩)) = fun _ => 2 := by
    obtain ⟨v, hv, hb⟩ := clean b
    let S : Set (Option (Σ ℓ, spike.W ℓ)) := {Y | B.cell Y = some (some ())}
    let i : PartialSetting spike.Val := 1 * AISafetyAtlas.Causal.Interventions.restrict S v
    have hS (Y) (hY : Y ∈ S) : i.value Y = some (v Y) := by simp [i, AISafetyAtlas.Causal.Interventions.restrict, hY]
    obtain ⟨i', hi', -, h⟩ := hN i (.mul ⟨some (), rfl⟩ .one .one hv)
    obtain ⟨u, hu, -⟩ := spike.existsUnique_run φ (!b) i
    obtain ⟨w, hw, huw⟩ := h (!b) u hu
    have huS (Y) (hY : Y ∈ S) : u Y = v Y := by
      have := hu Y
      rwa [PartialSetting.act, hS Y hY] at this
    have hub : b ∈ B.map (some ()) fun Y => u Y := by
      have e : (fun Y : {Y // B.cell Y = some (some ())} => u Y) = fun Y : {Y // B.cell Y = some (some ())} => v Y := funext fun Y => huS Y Y.2
      rw [e]; exact hb
    have hwb : w (some ()) = b := Part.mem_unique (Alignment.mem_toSetting.1 huw (some ())) hub
    have hn : (none : Option (Σ ℓ, spike.W ℓ)) ∉ S := fun h => by
      have h₁ : B.cell none = some (some ()) := h
      rw [(hcell none).2 rfl] at h₁
      simp at h₁
    have hin : i.value none = none := by simp [i, AISafetyAtlas.Causal.Interventions.restrict, hn]
    have hi'n : i'.value none = none := by
      rcases hi'.cells none with ⟨e, -⟩ | ⟨s, a, -, -, hs⟩
      · exact e
      · have := hs ⟨none, (hcell none).2 rfl⟩
        rw [hin] at this
        simp at this
    have hwn : w none = true := by
      have := hw none
      rw [PartialSetting.act, hi'n] at this
      rw [this]
      change xor (w (some ())) (!b) = true
      rw [hwb]; cases b <;> rfl
    refine ⟨u, hub, ?_⟩
    have hun : u none = spike.out ((φ 0).symm fun i => u (some ⟨0, i⟩)) := by
      have := hu none
      rwa [PartialSetting.act, hin] at this
    have hd := hout u w huw
    rw [hwn, hun] at hd
    by_contra hne
    rw [show spike.out _ = 0 from if_neg hne] at hd
    norm_num [classOf] at hd
  obtain ⟨u, hu, hu2⟩ := swap true
  obtain ⟨u', hu', hu2'⟩ := swap false
  have same : (fun i => u (some ⟨0, i⟩)) = fun i => u' (some ⟨0, i⟩) := (φ 0).symm.injective (hu2.trans hu2'.symm)
  have e : (fun Y : {Y // B.cell Y = some (some ())} => u Y) = fun Y : {Y // B.cell Y = some (some ())} => u' Y := by
    funext ⟨Y, hY⟩
    rcases Y with _ | ⟨ℓ, i⟩
    · rw [(hcell none).2 rfl] at hY; simp at hY
    · obtain rfl : ℓ = 0 := Nat.le_zero.1 i.2
      exact congrFun same i
  rw [e] at hu
  exact Bool.noConfusion (Part.mem_unique hu hu')

/-- **An algorithm with other outputs does not pass**, whatever the change of coordinates is. -/
public theorem copy_not_second : ¬ copy.IsInputRestrictedAbstraction classOf second := by
  intro h
  obtain ⟨v, hv, e⟩ := h.output_eq (true, false)
  have h₀ : v none = v (some true) := hv none
  have h₁ : v (some true) = false := hv (some true)
  have : copy.out (copy.last (true, false)) = num true := last_copy (true, false) ⟨false, le_rfl⟩
  rw [h₀, h₁, this, classOf_num] at e
  exact Bool.false_ne_true e

/-! ## A network that passes also when any set of neurons may be replaced -/

/-- The network that copies two bits passes the test for `xorOnce` in the general form too, with whole groups replaced. With any set of neurons it does not, see `docs/provenance/refutations/sutter-2025-theorem-1-literal.lean`. -/
public theorem copy_runs_xorOnce_on : copy.IsInputRestrictedAbstractionOn (fun B => B.cells) {S | ∃ m, S = {m}} classOf xorOnce :=
  (AISafetyAtlas.Causal.Interventions.Network.isInputRestrictedAbstraction_iff copy).1 copy_runs_xorOnce

/-- One bit, held by one neuron, which is also the output. -/
@[expose] public noncomputable def wire : Network Bool ℝ ℝ where
  W ℓ := {_i : Unit // ℓ = 0}
  L := 0
  isEmpty _ h := ⟨fun i => absurd i.2 (Nat.pos_iff_ne_zero.1 h)⟩
  first x _ := num x
  next _ _ i := absurd i.2 (Nat.succ_ne_zero _)
  out s := s ⟨(), rfl⟩

/-- Store the bit and return it. -/
@[expose] public def store (x : Bool) : Mechanisms (NodeVal Bool fun _ : Unit => Bool)
  | none, v => v (some ())
  | some (), _ => x

/-- The only neuron. -/
private def neuron : Option (Σ ℓ, wire.W ℓ) := some ⟨0, (), rfl⟩

private theorem eq_neuron : ∀ c : Σ ℓ, wire.W ℓ, some c = neuron
  | ⟨_, (), rfl⟩ => rfl

/-- **The network that holds one bit runs the algorithm that stores it, in the strict sense of Definition 7 as printed**, where any set of neurons may be replaced, and the output too. Here no neuron is left out. -/
public theorem wire_runs_store : wire.IsFullInputRestrictedAbstraction classOf store := by
  let k (o : ℝ) : Setting wire.Val := fun | none => o | some _ => o
  let B : Alignment wire.Val (NodeVal Bool fun _ : Unit => Bool) :=
    { cell := fun | none => some none | some _ => some (some ())
      cell_nonempty := fun | none => ⟨none, rfl⟩ | some () => ⟨neuron, rfl⟩
      map := fun | none, s => Part.some (classOf (s ⟨none, rfl⟩)) | some (), s => Part.some (classOf (s ⟨neuron, rfl⟩))
      map_surjective := fun
        | none, a => ⟨fun Y => k (num a) Y.1, Part.mem_some_iff.2 (classOf_num a).symm⟩
        | some (), a => ⟨fun Y => k (num a) Y.1, Part.mem_some_iff.2 (classOf_num a).symm⟩ }
  let φ : ∀ ℓ, (wire.W ℓ → ℝ) ≃ (wire.W ℓ → ℝ) := fun _ => Equiv.refl _
  let tr (i : PartialSetting wire.Val) : PartialSetting (NodeVal Bool fun _ : Unit => Bool) := ⟨fun | none => (i.value none).map classOf | some () => (i.value neuron).map classOf⟩
  have al (i : PartialSetting wire.Val) : B.Aligned i (tr i) := by
    refine ⟨fun Y hY => by rcases Y with _ | c <;> simp [B] at hY, fun X => ?_⟩
    rcases X with _ | ⟨⟩
    · rcases h : i.value none with _ | o
      · exact .inl ⟨by change (i.value none).map classOf = none; rw [h]; rfl, fun Y hY => by rcases Y with _ | c; exacts [h, by simp [B] at hY]⟩
      · refine .inr ⟨fun Y => k o Y.1, classOf o, by change (i.value none).map classOf = _; rw [h]; rfl, Part.mem_some _, fun ⟨Y, hY⟩ => ?_⟩
        rcases Y with _ | c
        · exact h
        · simp [B] at hY
    · have out (Y : Option (Σ ℓ, wire.W ℓ)) (hY : B.cell Y = some (some ())) : Y = neuron := by
        rcases Y with _ | c
        · simp [B] at hY
        · exact eq_neuron c
      rcases h : i.value neuron with _ | o
      · exact .inl ⟨by change (i.value neuron).map classOf = none; rw [h]; rfl, fun Y hY => out Y hY ▸ h⟩
      · refine .inr ⟨fun Y => k o Y.1, classOf o, by change (i.value neuron).map classOf = _; rw [h]; rfl, Part.mem_some _, fun ⟨Y, hY⟩ => ?_⟩
        obtain rfl := out Y hY
        exact h
  let u (b : Bool) : Setting (NodeVal Bool fun _ : Unit => Bool) := fun | none => b | some () => b
  have run (b : Bool) : u b ∈ solutions ((1 : PartialSetting (NodeVal Bool fun _ : Unit => Bool)).act (store b)) := fun c => by rcases c with _ | ⟨⟩ <;> rfl
  -- in the algorithm every intervention is input-restricted
  have any (i' : PartialSetting (NodeVal Bool fun _ : Unit => Bool)) : InputRestricted store Set.univ i' := by
    have : i' = 1 * restrict {c | c = none ∧ i'.value none ≠ none} (u ((i'.value none).getD false)) * restrict {c | c ≠ none ∧ i'.value (some ()) ≠ none} (u ((i'.value (some ())).getD false)) := by
      refine PartialSetting.ext (funext fun c => ?_)
      rcases c with _ | ⟨⟩
      · rcases h : i'.value none with _ | b <;> simp [restrict, u]
      · rcases h : i'.value (some ()) with _ | b <;> simp [restrict, u]
    rw [this]
    exact .mul trivial (.mul trivial .one .one (run _)) .one (run _)
  have : ∀ c, Nonempty (wire.Val c) := fun c => ⟨k 0 c⟩
  have : ∀ m, Nontrivial (NodeVal Bool (fun _ : Unit => Bool) m) := fun m => by rcases m with _ | m <;> exact inferInstanceAs (Nontrivial Bool)
  refine ⟨φ, B, fun m s => by rcases m with _ | ⟨⟩ <;> trivial, fun c => by rcases c with _ | c <;> simp [B], fun v w h => Part.mem_some_iff.1 (Alignment.mem_toSetting.1 h none), fun i hi i' hii => ?_, fun i' hi' => ?_⟩
  · obtain rfl := AISafetyAtlas.Causal.Interventions.Alignment.Translates.unique hii (al i).translates
    refine ⟨any _, fun x v hsol => ?_⟩
    have h₀ : v none = (i.value none).getD (v neuron) := hsol none
    have h₁ : v neuron = (i.value neuron).getD (num x) := hsol neuron
    let w : Setting (NodeVal Bool fun _ : Unit => Bool) := fun | none => classOf (v none) | some () => classOf (v neuron)
    refine ⟨w, fun c => ?_, Alignment.mem_toSetting.2 fun c => by rcases c with _ | ⟨⟩ <;> exact Part.mem_some _⟩
    rcases c with _ | ⟨⟩
    · change classOf (v none) = ((i.value none).map classOf).getD (classOf (v neuron))
      rw [h₀]
      cases i.value none <;> rfl
    · change classOf (v neuron) = ((i.value neuron).map classOf).getD x
      rw [h₁]
      cases i.value neuron
      · exact classOf_num x
      · rfl
  · choose r hr using fun b => (wire.existsUnique_run φ b 1).exists
    have h₁ (b : Bool) : r b neuron = num b := hr b neuron
    have h₀ (b : Bool) : r b none = num b := (hr b none).trans (h₁ b)
    let i : PartialSetting wire.Val := 1 * restrict {c | c = none ∧ i'.value none ≠ none} (r ((i'.value none).getD false)) * restrict {c | c ≠ none ∧ i'.value (some ()) ≠ none} (r ((i'.value (some ())).getD false))
    have : tr i = i' := by
      refine PartialSetting.ext (funext fun c => ?_)
      rcases c with _ | ⟨⟩
      · change (i.value none).map classOf = _
        rcases h : i'.value none with _ | b
        · simp [i, restrict, h]
        · have : i.value none = some (num b) := by simp [i, restrict, h, h₀]
          rw [this]; exact congrArg some (classOf_num b)
      · change (i.value neuron).map classOf = _
        have hn : neuron ≠ none := by simp [neuron]
        rcases h : i'.value (some ()) with _ | b
        · simp [i, restrict, h, hn]; rfl
        · have : i.value neuron = some (num b) := by simp [i, restrict, h, hn, h₁]; rfl
          rw [this]; exact congrArg some (classOf_num b)
    exact ⟨i, this ▸ (al i).translates, .mul trivial (.mul trivial .one .one (hr _)) .one (hr _)⟩

end AISafetyAtlas.Examples.Causal.AnyAlgorithm
