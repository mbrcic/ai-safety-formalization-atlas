module

public import AISafetyAtlas.Causal.Abstraction
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.Countable.Basic
public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# If the translation is unrestricted, every algorithm explains every network

One tests whether a network runs a given algorithm by intervention: replace a part of the hidden state by the value it has on another input, and see whether the output changes as the algorithm says. The parts
may be found after a change of coordinates in each layer. If this change may be any one-to-one map, the test says nothing: under mild conditions every algorithm that solves the same task passes it.

* `Network`, `Network.latent` -- a layered network, and the same network in new coordinates `φ`, one map for each layer.
* `InputRestricted` -- the interventions that give variables values which they have in some run, where that run may have such interventions too.
* `IsInputRestrictedAbstraction` -- **the algorithm describes the network** under some change of coordinates and some alignment, for all these interventions.
* `IsInputRestrictedAbstractionOn` -- the same for any choice of the sets of variables that may be replaced. `IsFullInputRestrictedAbstraction` is the definition as printed, where any set may be, and `isInputRestrictedAbstraction_iff`
  says that `IsInputRestrictedAbstraction` is the case of whole groups.
* `isInputRestrictedAbstraction_of_uncountable` -- **every algorithm with the right output on each input describes the network**, if inputs are countable, different inputs stay different up to the last hidden layer, and
  from each layer each output is reached with uncountably many different last hidden states.
* `isInputRestrictedAbstraction` (**Theorem 1**) -- the same for continuous networks with real neurons, where the output is the most likely class and each class can be the strict winner from each layer.
* `IsInputRestrictedAbstraction.output_eq` -- conversely, an algorithm that describes the network has the same output on every input.

So a perfect score in such a test is no evidence by itself. It counts only together with a limit on the maps, such as linear ones.

## Scope

* The algorithm needs one neuron for each of its variables, in an order that fits its computation, and one more neuron in each layer.
* The network is continuous, or each output has uncountably many hidden states that lead to it. The paper uses continuity in a proof, but does not list it with its assumptions. It is needed: if an output has only one hidden
  state, two different interventions cannot both lead to it (`AISafetyAtlas.Examples.Causal.AnyAlgorithm.spike_not_compare`).
* The variables of the algorithm have at most as many values as a neuron. The paper does not say so. It is needed: finitely many real neurons do not have enough values for a variable with more.
* In Theorem 1 an intervention replaces whole groups that stand for a variable, or the output. The definition in the paper allows any set of hidden variables, but its proof uses only whole groups. **With any set the theorem is
  false**: a replaced unused neuron can erase what the later layers need. `docs/provenance/refutations/sutter-2025-theorem-1-literal.lean` has an example.
* Equation (4) of the paper, which translates interventions, is not a function if a variable of the algorithm has only one value. The theorem holds for every translation that it allows (`IsInputRestrictedAbstraction.on`).
* The change of coordinates exists, but nothing is said about how to find it, or how irregular it is.

## Provenance

D. Sutter, J. Minder, T. Hofmann and T. Pimentel, *The non-linear representation dilemma: is causal abstraction enough for mechanistic interpretability?* (arXiv:2507.08802v2, NeurIPS 2025): Definition 7,
Assumptions 1 to 5, Definition 10 and Theorem 1. The proof here names each hidden state by its history, that is, by the run it belongs to and the run from which each neuron was copied. States that arise only by
intervention are chosen with different images in the last hidden layer, because injectivity on inputs says nothing about them.
-/

namespace AISafetyAtlas.Causal.Interventions

open PartialSetting Function

universe w

/-! ## Input-restricted interventions -/

section restricted

variable {X V V' : Type w} {Val : V → Type w} {Val' : V' → Type w}

open Classical in
/-- Give the variables of `S` their values in `v`. -/
@[expose] public noncomputable def restrict (S : Set V) (v : Setting Val) : PartialSetting Val := ⟨fun Y => if Y ∈ S then some (v Y) else none⟩

/-- **The input-restricted interventions** on a family of models, one for each input: a group from `C` gets the values that it has in a run on some input, possibly with such interventions. -/
public inductive InputRestricted (F : X → Mechanisms Val) (C : Set (Set V)) : PartialSetting Val → Prop
  | one : InputRestricted F C 1
  | mul {i j : PartialSetting Val} {S : Set V} {x : X} {v : Setting Val} : S ∈ C → InputRestricted F C i → InputRestricted F C j → v ∈ solutions (j.act (F x)) →
      InputRestricted F C (i * restrict S v)

/-- The groups of low-level variables of an alignment. -/
@[expose] public def Alignment.cells (B : Alignment Val Val') : Set (Set V) := {S | ∃ X, S = {Y | B.cell Y = some X}}

/-- The empty interventions are aligned. -/
public theorem Alignment.aligned_one (B : Alignment Val Val') : B.Aligned 1 1 := ⟨fun _ _ => rfl, fun _ => .inl ⟨rfl, fun _ _ => rfl⟩⟩

/-- To copy one more group on both sides keeps interventions aligned. -/
public theorem Alignment.Aligned.mul_restrict {B : Alignment Val Val'} {i : PartialSetting Val} {i' : PartialSetting Val'} (h : B.Aligned i i') {v : Setting Val} {w : Setting Val'}
    (hw : w ∈ B.toSetting v) (X : V') : B.Aligned (i * restrict {Y | B.cell Y = some X} v) (i' * restrict {X} w) := by
  refine ⟨fun Y hY => by simp [restrict, hY, h.out Y hY], fun Z => ?_⟩
  by_cases hZ : Z = X
  · subst hZ
    exact .inr ⟨fun Y => v Y, w Z, by simp [restrict], Alignment.mem_toSetting.1 hw Z, fun Y => by simp [restrict, Y.2]⟩
  · have hout (Y : V) (hY : B.cell Y = some Z) : (i * restrict {Y | B.cell Y = some X} v).value Y = i.value Y := by simp [restrict, hY, hZ]
    have hout' : (i' * restrict {X} w).value Z = i'.value Z := by simp [restrict, hZ]
    rcases h.cells Z with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
    · exact .inl ⟨hout'.trans e, fun Y hY => (hout Y hY).trans (hn Y hY)⟩
    · exact .inr ⟨s, a, hout'.trans e, ha, fun Y => (hout Y Y.2).trans (hs Y)⟩

variable {F : X → Mechanisms Val} {F' : X → Mechanisms Val'} {B : Alignment Val Val'}

/-- If translated runs are runs, input-restricted interventions translate to input-restricted ones. -/
public theorem exists_aligned
    (h : ∀ x i, InputRestricted F B.cells i → ∀ i', B.Aligned i i' → ∀ v ∈ solutions (i.act (F x)), ∃ w ∈ solutions (i'.act (F' x)), w ∈ B.toSetting v)
    {i : PartialSetting Val} (hi : InputRestricted F B.cells i) : ∃ i', B.Aligned i i' ∧ InputRestricted F' {S | ∃ X, S = {X}} i' := by
  induction hi with
  | one => exact ⟨1, B.aligned_one, .one⟩
  | @mul i j S x v hS _ hj hv ih₁ ih₂ =>
    obtain ⟨X, rfl⟩ := hS
    obtain ⟨i', hi', hr⟩ := ih₁
    obtain ⟨j', hj', hr'⟩ := ih₂
    obtain ⟨w, hw, hvw⟩ := h x j hj j' hj' v hv
    exact ⟨_, hi'.mul_restrict hvw X, .mul ⟨X, rfl⟩ hr hr' hw⟩

/-- And every input-restricted intervention on the simple model comes from one on the detailed model. -/
public theorem exists_aligned' (hF : ∀ x (i : PartialSetting Val), (solutions (i.act (F x))).Nonempty)
    (hF' : ∀ x (i : PartialSetting Val'), (solutions (i.act (F' x))).Subsingleton)
    (h : ∀ x i, InputRestricted F B.cells i → ∀ i', B.Aligned i i' → ∀ v ∈ solutions (i.act (F x)), ∃ w ∈ solutions (i'.act (F' x)), w ∈ B.toSetting v)
    {i' : PartialSetting Val'} (hi : InputRestricted F' {S | ∃ X, S = {X}} i') : ∃ i, B.Aligned i i' ∧ InputRestricted F B.cells i := by
  induction hi with
  | one => exact ⟨1, B.aligned_one, .one⟩
  | @mul i' j' S x w hS _ hj hw ih₁ ih₂ =>
    obtain ⟨X, rfl⟩ := hS
    obtain ⟨i, hi, hr⟩ := ih₁
    obtain ⟨j, hj, hr'⟩ := ih₂
    obtain ⟨v, hv⟩ := hF x j
    obtain ⟨w', hw', hvw⟩ := h x j hr' j' hj v hv
    rw [hF' x j' hw' hw] at hvw
    exact ⟨_, hi.mul_restrict hvw X, .mul ⟨X, rfl⟩ hr hr' hv⟩

/-- **`i` stands for `i'`** (equation (4)): the states that `i` allows translate to exactly the states that `i'` allows. Here `i` may fix any detailed variables, also a part of a group, or variables that are left out. -/
@[expose] public def Alignment.Translates (B : Alignment Val Val') (i : PartialSetting Val) (i' : PartialSetting Val') : Prop :=
  {w | ∃ v, (∀ Y a, i.value Y = some a → v Y = a) ∧ w ∈ B.toSetting v} = {w | ∀ X a, i'.value X = some a → w X = a}

/-- Aligned interventions, which fix whole groups, stand for each other. -/
public theorem Alignment.Aligned.translates [∀ Y, Nonempty (Val Y)] {i : PartialSetting Val} {i' : PartialSetting Val'} (h : B.Aligned i i') : B.Translates i i' := by
  classical
  ext w
  constructor
  · rintro ⟨v, hv, hw⟩ X a hX
    rcases h.cells X with ⟨e, -⟩ | ⟨s, a', e, ha, hs⟩
    · rw [e] at hX; simp at hX
    · obtain rfl : a' = a := Option.some_injective _ (e.symm.trans hX)
      have := Alignment.mem_toSetting.1 hw X
      rw [show (fun Y : {Y // B.cell Y = some X} => v Y) = s from funext fun Y => hv _ _ (hs Y)] at this
      exact Part.mem_unique this ha
  · intro hw
    have key (X : V') : ∃ s : ∀ Y : {Y // B.cell Y = some X}, Val Y, w X ∈ B.map X s ∧ ∀ Y a, i.value Y.1 = some a → s Y = a := by
      rcases h.cells X with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
      · obtain ⟨s, hs⟩ := B.map_surjective X (w X)
        exact ⟨s, hs, fun Y a hY => by rw [hn Y.1 Y.2] at hY; simp at hY⟩
      · exact ⟨s, by rw [hw X a e]; exact ha, fun Y a hY => Option.some_injective _ ((hs Y).symm.trans hY)⟩
    choose s hs hsi using key
    let v : Setting Val := fun Y => if hY : ∃ X, B.cell Y = some X then s hY.choose ⟨Y, hY.choose_spec⟩ else Classical.arbitrary _
    have hv (X : V') (Y : V) (hY : B.cell Y = some X) : v Y = s X ⟨Y, hY⟩ := by
      have hY' : ∃ X, B.cell Y = some X := ⟨X, hY⟩
      have key : ∀ Z (hZ : B.cell Y = some Z), s Z ⟨Y, hZ⟩ = s X ⟨Y, hY⟩ := by
        intro Z hZ
        obtain rfl : X = Z := Option.some_injective _ (hY.symm.trans hZ)
        rfl
      exact (dif_pos hY').trans (key _ _)
    refine ⟨v, fun Y a ha => ?_, Alignment.mem_toSetting.2 fun X => ?_⟩
    · rcases hY : B.cell Y with _ | X
      · rw [h.out Y hY] at ha; simp at ha
      · exact (hv X Y hY).trans (hsi X ⟨Y, hY⟩ a ha)
    · rw [show (fun Y : {Y // B.cell Y = some X} => v Y) = s X from funext fun Y => hv X Y.1 Y.2]
      exact hs X

/-- **What is left open by equation (4)**: two interventions that `i` stands for can differ only at variables with one value. -/
public theorem Alignment.Translates.value_eq {i : PartialSetting Val} {i' j' : PartialSetting Val'} (h : B.Translates i i') (h' : B.Translates i j') (w : Setting Val') {X : V'} (hX : Nontrivial (Val' X)) :
    i'.value X = j'.value X := by
  classical
  have key {i j : PartialSetting Val'} (e : {w : Setting Val' | ∀ X a, i.value X = some a → w X = a} = {w | ∀ X a, j.value X = some a → w X = a}) (a : Val' X) (ha : j.value X = some a) :
      i.value X = some a := by
    obtain ⟨b, hb⟩ := exists_ne a
    have hf := e.subset (show i.fill (update w X b) ∈ {w : Setting Val' | ∀ X a, i.value X = some a → w X = a} from fun Y c hY => by simp [fill, hY]) X a ha
    rcases hi : i.value X with _ | c
    · simp [fill, hi, hb] at hf
    · simp only [fill, hi, Option.getD_some] at hf
      rw [hf]
  have e := h.symm.trans h'
  exact Option.ext fun a => ⟨fun ha => key e.symm a ha, fun ha => key e a ha⟩

/-- So they change a model in the same way. -/
public theorem Alignment.Translates.act_eq {i : PartialSetting Val} {i' j' : PartialSetting Val'} (h : B.Translates i i') (h' : B.Translates i j') (w : Setting Val') (G : Mechanisms Val') : i'.act G = j'.act G := by
  funext X v
  by_cases hX : Nontrivial (Val' X)
  · simp only [act, h.value_eq h' w hX]
  · have := not_nontrivial_iff_subsingleton.1 hX
    exact Subsingleton.elim _ _

/-- To fix a variable with one value, or not to fix it, does not change whether an intervention is input-restricted. -/
public theorem InputRestricted.congr_of_nontrivial [Finite V] {i j : PartialSetting Val} (hj : InputRestricted F {S | ∃ X, S = {X}} j) {x : X} {w : Setting Val} (hw : w ∈ solutions (F x))
    (h : ∀ Y, Nontrivial (Val Y) → i.value Y = j.value Y) : InputRestricted F {S | ∃ X, S = {X}} i := by
  classical
  let T : Set V := {Y | Nontrivial (Val Y) ∨ i.value Y ≠ none}
  have drop {j : PartialSetting Val} (hj : InputRestricted F {S | ∃ X, S = {X}} j) : InputRestricted F {S | ∃ X, S = {X}} ⟨fun Y => if Y ∈ T then j.value Y else none⟩ := by
    induction hj with
    | one =>
      convert InputRestricted.one using 1
      exact PartialSetting.ext (funext fun Y => by simp)
    | @mul i j S x v hS _ hj hv ih _ =>
      obtain ⟨X, rfl⟩ := hS
      by_cases hX : X ∈ T
      · convert InputRestricted.mul (S := {X}) (C := {S | ∃ X, S = {X}}) ⟨X, rfl⟩ ih hj hv using 1
        refine PartialSetting.ext (funext fun Y => ?_)
        by_cases hY : Y = X
        · subst hY; simp [restrict, hX]
        · by_cases hT : Y ∈ T <;> simp [restrict, hY, hT]
      · convert ih using 1
        refine PartialSetting.ext (funext fun Y => ?_)
        by_cases hY : Y = X
        · subst hY; simp [hX]
        · by_cases hT : Y ∈ T <;> simp [restrict, hY, hT]
  have := Fintype.ofFinite V
  have add (s : Finset V) : InputRestricted F {S | ∃ X, S = {X}} ⟨fun Y => if Y ∈ s then i.value Y else if Y ∈ T then j.value Y else none⟩ := by
    induction s using Finset.induction_on with
    | empty => simpa using drop hj
    | @insert X s hX ih =>
      by_cases hc : ¬ Nontrivial (Val X) ∧ i.value X ≠ none
      · obtain ⟨hn, a, ha⟩ := And.imp_right Option.ne_none_iff_exists'.1 hc
        have := not_nontrivial_iff_subsingleton.1 hn
        convert InputRestricted.mul (S := {X}) (C := {S | ∃ X, S = {X}}) ⟨X, rfl⟩ ih .one (x := x) (v := w) (by rwa [act_one]) using 1
        refine PartialSetting.ext (funext fun Y => ?_)
        by_cases hY : Y = X
        · subst hY; simp [restrict, ha, Subsingleton.elim (w Y) a]
        · simp [restrict, hY]
      · convert ih using 1
        refine PartialSetting.ext (funext fun Y => ?_)
        by_cases hY : Y = X
        · subst hY
          by_cases hn : Nontrivial (Val Y)
          · have : Y ∈ T := .inl hn
            simp [hX, this, h Y hn]
          · have hi : i.value Y = none := by_contra fun h => hc ⟨hn, h⟩
            have : Y ∉ T := by simp [T, hn, hi]
            simp [hX, this, hi]
        · simp [hY]
  simpa using add Finset.univ

/-- If the simple variables have at least two values, an intervention stands for at most one other. -/
public theorem Alignment.Translates.unique [∀ X, Nontrivial (Val' X)] {i : PartialSetting Val} {i' j' : PartialSetting Val'} (h : B.Translates i i') (h' : B.Translates i j') : i' = j' := by
  have e := h.symm.trans h'
  have key (i j : PartialSetting Val') (e : {w : Setting Val' | ∀ X a, i.value X = some a → w X = a} = {w | ∀ X a, j.value X = some a → w X = a}) (v : Setting Val') (X : V') (a : Val' X)
      (hX : i.value X = some a) : j.fill v X = a :=
    (e.superset (show j.fill v ∈ {w : Setting Val' | ∀ X a, j.value X = some a → w X = a} from fun Y b hY => by simp [fill, hY]) :) X a hX
  refine fill_injective (fun _ _ => inferInstance) (fun _ _ => inferInstance) (funext fun v => funext fun X => ?_)
  rcases hi : i'.value X with _ | a
  · rcases hj : j'.value X with _ | b
    · simp [fill, hi, hj]
    · rw [key j' i' e.symm v X b hj]; simp [fill, hj]
  · rw [key i' j' e v X a hi]; simp [fill, hi]

end restricted

/-! ## Networks and algorithms -/

variable {X K O Y M : Type w} {V : M → Type w}

/-- The values of the variables `Option M`: `none` is the output, with values in `Y`, and `m : M` is an inner variable with values in `V m`. -/
public abbrev NodeVal (Y : Type w) (V : M → Type w) : Option M → Type w
  | none => Y
  | some m => V m

/-- **A layered network** with inputs `X`, neurons with values in `K`, and outputs in `O`. The hidden layers are `0, …, L`, and `W ℓ` are the neurons of layer `ℓ`. -/
public structure Network (X K O : Type w) where
  W : ℕ → Type w
  L : ℕ
  isEmpty : ∀ ℓ, L < ℓ → IsEmpty (W ℓ)
  first : X → W 0 → K
  next : ∀ ℓ, (W ℓ → K) → W (ℓ + 1) → K
  out : (W L → K) → O

namespace Network

variable (N : Network X K O)

/-- The values of the neurons and of the output. -/
public abbrev Val : Option (Σ ℓ, N.W ℓ) → Type w := NodeVal O fun _ => K

/-- The network as a causal model, one for each input. -/
@[expose] public def model (x : X) : Mechanisms N.Val
  | none, v => N.out fun i => v (some ⟨N.L, i⟩)
  | some ⟨0, i⟩, _ => N.first x i
  | some ⟨ℓ + 1, i⟩, v => N.next ℓ (fun j => v (some ⟨ℓ, j⟩)) i

/-- One change of coordinates for each layer. -/
@[expose] public def layerwise (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) : Setting N.Val ≃ Setting N.Val where
  toFun v := fun
    | none => v none
    | some ⟨ℓ, i⟩ => φ ℓ (fun j => v (some ⟨ℓ, j⟩)) i
  invFun v := fun
    | none => v none
    | some ⟨ℓ, i⟩ => (φ ℓ).symm (fun j => v (some ⟨ℓ, j⟩)) i
  left_inv v := by
    funext c
    rcases c with _ | ⟨ℓ, i⟩
    · rfl
    · exact congrFun ((φ ℓ).symm_apply_apply fun j => v (some ⟨ℓ, j⟩)) i
  right_inv v := by
    funext c
    rcases c with _ | ⟨ℓ, i⟩
    · rfl
    · exact congrFun ((φ ℓ).apply_symm_apply fun j => v (some ⟨ℓ, j⟩)) i

/-- **The network in the new coordinates.** To intervene on it is to change coordinates, replace some of the new ones, and change back. -/
@[expose] public def latent (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) (x : X) : Mechanisms N.Val := translate (N.layerwise φ) (N.model x)

/-- From layer `ℓ` to the last hidden layer. -/
@[expose] public def tail {ℓ : ℕ} (h : ℓ ≤ N.L) : (N.W ℓ → K) → N.W N.L → K := Nat.leRecOn (C := fun ℓ => N.W ℓ → K) h fun {k} => N.next k

/-- The last hidden state on the input `x`. -/
@[expose] public def last (x : X) : N.W N.L → K := N.tail (Nat.zero_le _) (N.first x)

public theorem tail_next {ℓ : ℕ} (h : ℓ + 1 ≤ N.L) (s : N.W ℓ → K) : N.tail h (N.next ℓ s) = N.tail (Nat.le_of_succ_le h) s :=
  Nat.leRecOn_succ_left (C := fun ℓ => N.W ℓ → K) (next := fun {k} => N.next k) s _ h

public theorem tail_self (s : N.W N.L → K) : N.tail le_rfl s = s := Nat.leRecOn_self (C := fun ℓ => N.W ℓ → K) (next := fun {k} => N.next k) s

/-- When a variable is computed. -/
private def rank : Option (Σ ℓ, N.W ℓ) → ℕ
  | none => N.L + 1
  | some c => c.1

/-- The network has exactly one run after every intervention, in any coordinates. -/
public theorem existsUnique_run [Nonempty K] [Nonempty O] (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) (x : X) (i : PartialSetting N.Val) :
    ∃! v, v ∈ solutions (i.act (N.latent φ x)) := by
  have : ∀ c, Nonempty (N.Val c) := fun c => by rcases c with _ | c <;> assumption
  refine existsUnique_solution_act (r := fun c d => N.rank c < N.rank d) (InvImage.wf N.rank Nat.lt_wfRel.wf) (fun c v w h => ?_) i
  rcases c with _ | ⟨_ | ℓ, j⟩
  · change N.out ((φ N.L).symm fun i => v (some ⟨N.L, i⟩)) = N.out ((φ N.L).symm fun i => w (some ⟨N.L, i⟩))
    congr 2; funext i; exact h (some ⟨N.L, i⟩) (Nat.lt_succ_self _)
  · rfl
  · change φ (ℓ + 1) (N.next ℓ ((φ ℓ).symm fun j => v (some ⟨ℓ, j⟩))) j = φ (ℓ + 1) (N.next ℓ ((φ ℓ).symm fun j => w (some ⟨ℓ, j⟩))) j
    have : (fun j => v (some ⟨ℓ, j⟩)) = fun j => w (some ⟨ℓ, j⟩) := funext fun j => h (some ⟨ℓ, j⟩) (Nat.lt_succ_self _)
    rw [this]

/-- **`A` is an input-restricted distributed abstraction of the network** (Definition 7). `A x` is the algorithm on input `x`, with inner variables `M` and an output in `Y`; `dec` reads the output of the network.
There are a change of coordinates for each layer and an alignment, with maps that are defined everywhere, such that
* the output of the network, read by `dec`, stands for the output of the algorithm, and no neuron does;
* every input-restricted intervention on the network translates to one on the algorithm, and then **every run of the network translates to the run of the algorithm**;
* every input-restricted intervention on the algorithm is obtained. -/
@[expose] public def IsInputRestrictedAbstraction (dec : O → Y) (A : X → Mechanisms (NodeVal Y V)) : Prop :=
  ∃ (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) (B : Alignment N.Val (NodeVal Y V)),
    (∀ m s, (B.map m s).Dom) ∧ (∀ c, B.cell c = some none ↔ c = none) ∧ (∀ v w, w ∈ B.toSetting v → w none = dec (v none)) ∧
    (∀ i, InputRestricted (N.latent φ) B.cells i → ∃ i', B.Aligned i i' ∧ InputRestricted A {S | ∃ m, S = {m}} i' ∧
      ∀ x, ∀ v ∈ solutions (i.act (N.latent φ x)), ∃ w ∈ solutions (i'.act (A x)), w ∈ B.toSetting v) ∧
    ∀ i', InputRestricted A {S | ∃ m, S = {m}} i' → ∃ i, B.Aligned i i' ∧ InputRestricted (N.latent φ) B.cells i

/-- **The same for any choice of what may be replaced.** `C B` are the sets of hidden variables that may get values from another run, given the alignment `B`, and `D` are the sets of variables of the algorithm. There are a change of
coordinates for each layer and an alignment, with maps that are defined everywhere, such that
* the output of the network, read by `dec`, stands for the output of the algorithm, and no neuron does;
* if an input-restricted intervention on the network stands for one on the algorithm (equation (4)), that one is input-restricted too, and **every run of the network translates to the run of the algorithm** (equation (35));
* every input-restricted intervention on the algorithm is obtained. -/
@[expose] public def IsInputRestrictedAbstractionOn (C : Alignment N.Val (NodeVal Y V) → Set (Set (Option (Σ ℓ, N.W ℓ)))) (D : Set (Set (Option M))) (dec : O → Y) (A : X → Mechanisms (NodeVal Y V)) : Prop :=
  ∃ (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) (B : Alignment N.Val (NodeVal Y V)),
    (∀ m s, (B.map m s).Dom) ∧ (∀ c, B.cell c = some none ↔ c = none) ∧ (∀ v w, w ∈ B.toSetting v → w none = dec (v none)) ∧
    (∀ i, InputRestricted (N.latent φ) (C B) i → ∀ i', B.Translates i i' → InputRestricted A D i' ∧
      ∀ x, ∀ v ∈ solutions (i.act (N.latent φ x)), ∃ w ∈ solutions (i'.act (A x)), w ∈ B.toSetting v) ∧
    ∀ i', InputRestricted A D i' → ∃ i, B.Translates i i' ∧ InputRestricted (N.latent φ) (C B) i

/-- **Definition 7 as printed**: every set of variables after the input may be replaced, in the network and in the algorithm. The outputs are among them. As in
equation (5), equation (35) is asked of the interventions on the network that have a translation. Theorem 1 of the paper is false for it, see
`docs/provenance/refutations/sutter-2025-theorem-1-literal.lean`. -/
@[expose] public def IsFullInputRestrictedAbstraction (dec : O → Y) (A : X → Mechanisms (NodeVal Y V)) : Prop :=
  N.IsInputRestrictedAbstractionOn (fun _ => Set.univ) Set.univ dec A

/-- **`IsInputRestrictedAbstraction` is the case where whole groups are replaced**, if every variable of the algorithm has at least two values. -/
public theorem isInputRestrictedAbstraction_iff [Nonempty K] [Nonempty O] [Nontrivial Y] [∀ m, Nontrivial (V m)] {dec : O → Y} {A : X → Mechanisms (NodeVal Y V)} :
    N.IsInputRestrictedAbstraction dec A ↔ N.IsInputRestrictedAbstractionOn (fun B => B.cells) {S | ∃ m, S = {m}} dec A := by
  have : ∀ c, Nonempty (N.Val c) := fun c => by rcases c with _ | c <;> assumption
  have : ∀ m, Nontrivial (NodeVal Y V m) := fun m => by rcases m with _ | m <;> infer_instance
  constructor
  · rintro ⟨φ, B, hdom, hcell, hout, h, h'⟩
    refine ⟨φ, B, hdom, hcell, hout, fun i hi i' hii => ?_, fun i' hi' => (h' i' hi').imp fun i hi => ⟨hi.1.translates, hi.2⟩⟩
    obtain ⟨j, hj, hr⟩ := h i hi
    exact hii.unique hj.translates ▸ hr
  · rintro ⟨φ, B, hdom, hcell, hout, h, h'⟩
    have al {i} (hi : InputRestricted (N.latent φ) B.cells i) : ∃ i', B.Aligned i i' ∧ InputRestricted A {S | ∃ m, S = {m}} i' :=
      exists_aligned (fun x i hi i' hii => (h i hi i' hii.translates).2 x) hi
    refine ⟨φ, B, hdom, hcell, hout, fun i hi => (al hi).imp fun i' hi' => ⟨hi'.1, h i hi i' hi'.1.translates⟩, fun i' hi' => ?_⟩
    obtain ⟨i, hii, hi⟩ := h' i' hi'
    obtain ⟨j, hj, -⟩ := al hi
    exact ⟨i, hii.unique hj.translates ▸ hj, hi⟩

/-- Without interventions, the output does not depend on the coordinates. -/
public theorem run_none (φ : ∀ ℓ, (N.W ℓ → K) ≃ (N.W ℓ → K)) (x : X) {v : Setting N.Val} (hv : v ∈ solutions (N.latent φ x)) : v none = N.out (N.last x) := by
  let s : ∀ ℓ, N.W ℓ → K := fun ℓ => (φ ℓ).symm fun j => v (some ⟨ℓ, j⟩)
  have h₀ : s 0 = N.first x := (Equiv.symm_apply_eq _).2 (funext fun j => hv (some ⟨0, j⟩))
  have h₁ (ℓ : ℕ) : s (ℓ + 1) = N.next ℓ (s ℓ) := (Equiv.symm_apply_eq _).2 (funext fun j => hv (some ⟨ℓ + 1, j⟩))
  have key : ∀ ℓ (h : ℓ ≤ N.L), N.tail h (s ℓ) = N.last x := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => congrArg _ h₀
    | succ ℓ ih => exact fun h => by rw [h₁, N.tail_next, ih]
  have hL := key N.L le_rfl
  rw [N.tail_self] at hL
  exact (hv none).trans (congrArg N.out hL)

/-- **An algorithm that describes the network has the same output on every input.** So a network that fails at the task is not described by an algorithm that solves it. -/
public theorem IsInputRestrictedAbstraction.output_eq {N : Network X K O} {dec : O → Y} {A : X → Mechanisms (NodeVal Y V)} [Nonempty K] [Nonempty O]
    (h : N.IsInputRestrictedAbstraction dec A) (x : X) : ∃ v ∈ solutions (A x), v none = dec (N.out (N.last x)) := by
  obtain ⟨φ, B, -, -, hout, hN, -⟩ := h
  obtain ⟨i', hi', -, hrun⟩ := hN 1 .one
  obtain rfl : i' = 1 := Alignment.Aligned.unique hi' B.aligned_one
  obtain ⟨v, hv, -⟩ := N.existsUnique_run φ x 1
  obtain ⟨w, hw, hvw⟩ := hrun x v hv
  rw [act_one] at hv hw
  exact ⟨w, hw, (hout v w hvw).trans (congrArg dec (N.run_none φ x hv))⟩

/-- **Equation (4) as printed, with whole groups.** If a variable of the algorithm has one value, equation (4) lets an intervention on the network stand for more than one on the algorithm: that variable is fixed in some and not in others.
All of them give the same runs, so an algorithm that describes the network passes for every one of them. With `isInputRestrictedAbstraction` this is Theorem 1 with equation (4) as printed. -/
public theorem IsInputRestrictedAbstraction.on {N : Network X K O} {dec : O → Y} {A : X → Mechanisms (NodeVal Y V)} [Nonempty X] [Nonempty K] [Nonempty O] [Finite M] (h : N.IsInputRestrictedAbstraction dec A) :
    N.IsInputRestrictedAbstractionOn (fun B => B.cells) {S | ∃ m, S = {m}} dec A := by
  have : ∀ c, Nonempty (N.Val c) := fun c => by rcases c with _ | c <;> assumption
  obtain ⟨w, hw, -⟩ := h.output_eq (Classical.arbitrary X)
  obtain ⟨φ, B, hdom, hcell, hout, h, h'⟩ := h
  refine ⟨φ, B, hdom, hcell, hout, fun i hi i' hii => ?_, fun i' hi' => (h' i' hi').imp fun i hi => ⟨hi.1.translates, hi.2⟩⟩
  obtain ⟨j, hj, hr, hrun⟩ := h i hi
  refine ⟨hr.congr_of_nontrivial hw fun Y hY => hii.value_eq hj.translates w hY, fun x v hv => ?_⟩
  rw [hii.act_eq hj.translates w]
  exact hrun x v hv

end Network

/-! ## Three facts about countable and uncountable sets -/

/-- From countably many uncountable sets one can choose different elements. -/
private theorem exists_injective_choice {ι Z : Type*} [Countable ι] (S : ι → Set Z) (h : ∀ i, ¬ (S i).Countable) : ∃ f : ι → Z, Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  have key (i : ι) (g : ∀ j, e j < e i → Z) : ∃ z ∈ S i, ∀ j hj, z ≠ g j hj := by
    by_contra hc
    push Not at hc
    refine h i ((Set.countable_range fun j : {j // e j < e i} => g j j.2).mono fun z hz => ?_)
    obtain ⟨j, hj, e⟩ := hc z hz
    exact ⟨⟨j, hj⟩, e.symm⟩
  let f : ι → Z := (InvImage.wf e Nat.lt_wfRel.wf).fix fun i g => (key i g).choose
  have hf (i : ι) : f i = (key i fun j _ => f j).choose := WellFounded.fix_eq _ _ i
  have hne (i j : ι) (hj : e j < e i) : f i ≠ f j := by
    rw [hf i]; exact (key i fun j _ => f j).choose_spec.2 j hj
  refine ⟨f, fun i j hij => ?_, fun i => by rw [hf i]; exact (key i fun j _ => f j).choose_spec.1⟩
  by_contra hn
  rcases lt_or_gt_of_ne (he.ne hn) with h | h
  · exact hne j i h hij.symm
  · exact hne i j h hij

/-- A one-to-one map between countable parts of an uncountable type extends to a one-to-one map of the type onto itself. -/
private theorem exists_equiv_extension {H ι : Type w} [Uncountable H] [Countable ι] {a b : ι → H} (ha : Injective a) (hb : Injective b) : ∃ φ : H ≃ H, ∀ i, φ (a i) = b i := by
  have hs : Cardinal.mk (Set.range a) < Cardinal.mk H :=
    (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range a).to_subtype).trans_lt (Cardinal.aleph0_lt_mk_iff.2 inferInstance)
  obtain ⟨φ, hφ⟩ := Cardinal.extend_function_of_lt ((Equiv.ofInjective a ha).symm.toEmbedding.trans ⟨b, hb⟩) hs ⟨Equiv.refl _⟩
  refine ⟨φ, fun i => ?_⟩
  rw [hφ ⟨a i, i, rfl⟩]
  exact congrArg b (Equiv.ofInjective_symm_apply ha i)

/-- A map on a countable part of an uncountable type extends to one with every value. -/
private theorem exists_surjective_extension {P K V : Type w} [Countable P] [Uncountable K] [Nonempty V] {f : P → K} (hf : Injective f) (g : P → V) (j : V ↪ K) :
    ∃ t : K → V, Surjective t ∧ ∀ p, t (f p) = g p := by
  classical
  have hs : Cardinal.mk (Set.range f) < Cardinal.mk K :=
    (Cardinal.mk_le_aleph0_iff.2 (Set.countable_range f).to_subtype).trans_lt (Cardinal.aleph0_lt_mk_iff.2 inferInstance)
  obtain ⟨ε⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite _ hs)
  refine ⟨fun k => if h : k ∈ Set.range f then g h.choose else invFun j (ε ⟨k, h⟩), fun a => ?_, fun p => ?_⟩
  · refine ⟨ε.symm (j a), ?_⟩
    exact (dif_neg (ε.symm (j a)).2).trans (by simp [leftInverse_invFun j.injective a])
  · have h : f p ∈ Set.range f := ⟨p, rfl⟩
    exact (dif_pos h).trans (congrArg g (hf h.choose_spec))

/-! ## Histories -/

section histories

variable {W : ℕ → Type w} (pos : M → Σ ℓ, W ℓ)

variable (X) in
/-- The history of a state in layer `ℓ`, before the interventions on this layer: the history of the run in the layer before, and for each neuron there the history of the run that it was copied from. Neurons that stand for
no variable are never replaced. -/
private def History : ℕ → Type w
  | 0 => X
  | ℓ + 1 => {q : History ℓ × (W ℓ → History ℓ) // ∀ i, (⟨ℓ, i⟩ : Σ ℓ, W ℓ) ∉ Set.range pos → q.2 i = q.1}

private theorem history_countable [Countable X] [∀ ℓ, Finite (W ℓ)] : ∀ ℓ, Countable (History X pos ℓ)
  | 0 => ‹Countable X›
  | ℓ + 1 => by
    have := history_countable ℓ
    exact Subtype.countable

private theorem history_subsingleton [Subsingleton X] : ∀ ℓ, Subsingleton (History X pos ℓ)
  | 0 => ‹Subsingleton X›
  | ℓ + 1 => by
    have := history_subsingleton ℓ
    exact ⟨fun p q => Subtype.ext (Subsingleton.elim _ _)⟩

variable {pos}

/-- Nothing is replaced. -/
private def keep {ℓ : ℕ} (p : History X pos ℓ) : History X pos (ℓ + 1) := ⟨(p, fun _ => p), fun _ _ => rfl⟩

private theorem keep_injective {ℓ : ℕ} : Injective (keep (X := X) (pos := pos) (ℓ := ℓ)) := fun _ _ h => congrArg (fun q => q.1.1) h

/-- The input of the run. -/
private def input : ∀ {ℓ : ℕ}, History X pos ℓ → X
  | 0, x => x
  | _ + 1, q => input q.1.1

open Classical in
/-- The history of the run that the variable `m` was copied from, or of the run itself if `m` has no neuron in this layer. -/
private noncomputable def source {ℓ : ℕ} (q : History X pos (ℓ + 1)) (m : M) : History X pos ℓ := if h : (pos m).1 = ℓ then q.1.2 (h ▸ (pos m).2) else q.1.1

private theorem source_eq {ℓ : ℕ} (q : History X pos (ℓ + 1)) {m : M} {i : W ℓ} (h : pos m = ⟨ℓ, i⟩) : source q m = q.1.2 i := by
  have key : ∀ (c : Σ ℓ, W ℓ) (_ : c = ⟨ℓ, i⟩) (h : c.1 = ℓ), q.1.2 (h ▸ c.2) = q.1.2 i := by
    rintro _ rfl _; rfl
  rw [source, dif_pos (congrArg Sigma.fst h)]
  exact key _ h _

private theorem source_ne {ℓ : ℕ} (q : History X pos (ℓ + 1)) {m : M} (h : (pos m).1 ≠ ℓ) : source q m = q.1.1 := by rw [source, dif_neg h]

private theorem source_keep {ℓ : ℕ} (p : History X pos ℓ) (m : M) : source (keep p) m = p := by
  rw [source]; split_ifs <;> rfl

open Classical in
/-- Fix the variables with a neuron in the layers before `ℓ`. -/
private noncomputable def fixBelow (pos : M → Σ ℓ, W ℓ) (ℓ : ℕ) (u : Setting (NodeVal Y V)) : PartialSetting (NodeVal Y V) := ⟨fun
  | none => none
  | some m => if (pos m).1 < ℓ then some (u (some m)) else none⟩

variable (sol : X → PartialSetting (NodeVal Y V) → Setting (NodeVal Y V))

/-- What the algorithm does in a run with this history: the variables of earlier layers have their values, and the others are computed. -/
private noncomputable def value : ∀ {ℓ : ℕ}, History X pos ℓ → Setting (NodeVal Y V)
  | 0, x => sol x 1
  | ℓ + 1, q => sol (input q.1.1) (fixBelow pos (ℓ + 1) fun
      | none => value q.1.1 none
      | some m => value (source q m) (some m))

variable {sol} {A : X → Mechanisms (NodeVal Y V)}

private theorem eq_of_fixed {ℓ : ℕ} {F : Mechanisms (NodeVal Y V)} {u v : Setting (NodeVal Y V)} (hv : v ∈ solutions ((fixBelow pos ℓ u).act F)) {m : M} (hm : (pos m).1 < ℓ) :
    v (some m) = u (some m) := by
  have := hv (some m)
  simpa [act, fixBelow, hm] using this

private theorem eq_of_not_fixed {ℓ : ℕ} {F : Mechanisms (NodeVal Y V)} {u v : Setting (NodeVal Y V)} (hv : v ∈ solutions ((fixBelow pos ℓ u).act F)) {m : M} (hm : ¬ (pos m).1 < ℓ) :
    v (some m) = F (some m) v := by
  have := hv (some m)
  simpa [act, fixBelow, hm] using this

private theorem value_spec (hsol : ∀ x i, sol x i ∈ solutions (i.act (A x))) : ∀ {ℓ : ℕ} (p : History X pos ℓ), value sol p ∈ solutions ((fixBelow pos ℓ (value sol p)).act (A (input p)))
  | 0, x => by
    have : fixBelow pos 0 (value sol (pos := pos) (ℓ := 0) x) = 1 := by
      ext1; funext c; rcases c with _ | m
      · rfl
      · simp [fixBelow]
    rw [this]; exact hsol x 1
  | ℓ + 1, q => by
    have h := hsol (input q.1.1) (fixBelow pos (ℓ + 1) fun
      | none => value sol q.1.1 none
      | some m => value sol (source q m) (some m))
    have : fixBelow pos (ℓ + 1) (value sol q) = fixBelow pos (ℓ + 1) fun
        | none => value sol q.1.1 none
        | some m => value sol (source q m) (some m) := by
      ext1; funext c; rcases c with _ | m
      · rfl
      · by_cases hm : (pos m).1 < ℓ + 1
        · simp only [fixBelow, hm, if_true]
          exact congrArg some (eq_of_fixed h hm)
        · simp only [fixBelow, hm, if_false]
    rw [this]; exact h

private theorem value_succ (hsol : ∀ x i, sol x i ∈ solutions (i.act (A x))) {ℓ : ℕ} (q : History X pos (ℓ + 1)) {m : M} (hm : (pos m).1 < ℓ + 1) :
    value sol q (some m) = value sol (source q m) (some m) :=
  eq_of_fixed (hsol (input q.1.1) (fixBelow pos (ℓ + 1) fun
      | none => value sol q.1.1 none
      | some m => value sol (source q m) (some m))) hm

private theorem value_keep (hsol : ∀ x i, sol x i ∈ solutions (i.act (A x))) (huniq : ∀ x (i : PartialSetting (NodeVal Y V)), (solutions (i.act (A x))).Subsingleton)
    {ℓ : ℕ} (p : History X pos ℓ) :
    value sol (keep p) = value sol p := by
  refine huniq (input p) (fixBelow pos (ℓ + 1) (value sol p)) ?_ ?_
  · have h := value_spec hsol (keep p)
    have : fixBelow pos (ℓ + 1) (value sol (keep p)) = fixBelow pos (ℓ + 1) (value sol p) := by
      ext1; funext c; rcases c with _ | m
      · rfl
      · by_cases hm : (pos m).1 < ℓ + 1
        · simp only [fixBelow, hm, if_true, value_succ hsol _ hm, source_keep]
        · simp only [fixBelow, hm, if_false]
    rw [this] at h; exact h
  · have h := value_spec hsol p
    intro c
    rcases c with _ | m
    · exact h none
    · by_cases hm : (pos m).1 < ℓ + 1
      · simp only [act, fixBelow, hm, if_true, Option.getD_some]
      · have := eq_of_not_fixed h fun h => hm (h.trans (Nat.lt_succ_self _))
        simp only [act, fixBelow, hm, if_false, Option.getD_none]
        exact this

end histories

/-! ## The construction -/

section construction

variable (N : Network X K O) {pos : M → Σ ℓ, N.W ℓ}

/-- **The states.** Each history gets a state in its layer. A state that arises only by intervention is new, leads to the output that the algorithm wants, and differs from all others up to the last hidden layer. -/
private theorem exists_states [Countable X] [∀ ℓ, Finite (N.W ℓ)] (dec : O → Y) (goal : ∀ {ℓ : ℕ}, History X pos ℓ → Y) (hkeep : ∀ {ℓ : ℕ} (p : History X pos ℓ), goal (keep p) = goal p)
    (hinj : Injective N.last) (htask : ∀ x : X, dec (N.out (N.last x)) = goal (ℓ := 0) x)
    (hU : Nontrivial X → ∀ ℓ (h : ℓ ≤ N.L) y, ¬ {z | z ∈ Set.range (N.tail h) ∧ dec (N.out z) = y}.Countable) :
    ∃ (st : ∀ ℓ, History X pos ℓ → N.W ℓ → K) (post : ∀ ℓ, History X pos (ℓ + 1) → N.W ℓ → K), (∀ x, st 0 x = N.first x) ∧ (∀ ℓ q, st (ℓ + 1) q = N.next ℓ (post ℓ q)) ∧
      ∀ ℓ (h : ℓ ≤ N.L), (∀ p, post ℓ (keep p) = st ℓ p) ∧ Injective (post ℓ) ∧ ∀ q, dec (N.out (N.tail h (post ℓ q))) = goal q := by
  classical
  have step (ℓ : ℕ) (σ : History X pos ℓ → N.W ℓ → K) : ∃ post : History X pos (ℓ + 1) → N.W ℓ → K, ∀ h : ℓ ≤ N.L,
      Injective (fun p => N.tail h (σ p)) → (∀ p, dec (N.out (N.tail h (σ p))) = goal p) →
        (∀ p, post (keep p) = σ p) ∧ Injective (fun q => N.tail h (post q)) ∧ ∀ q, dec (N.out (N.tail h (post q))) = goal q := by
    by_cases h : ℓ ≤ N.L
    swap
    · by_cases hne : Nonempty (N.W ℓ → K)
      · exact ⟨fun _ => Classical.arbitrary _, fun h' => absurd h' h⟩
      · have := N.isEmpty ℓ (not_le.1 h)
        exact absurd ⟨fun i => isEmptyElim i⟩ hne
    by_cases hσ : Injective fun p => N.tail h (σ p)
    swap
    · exact ⟨fun q => σ q.1.1, fun _ h' => absurd h' hσ⟩
    have hc := history_countable (X := X) (pos := pos)
    have ex : ∃ z : {q : History X pos (ℓ + 1) // q ∉ Set.range keep} → N.W N.L → K, Injective z ∧
        ∀ q, z q ∈ {z | z ∈ Set.range (N.tail h) ∧ dec (N.out z) = goal q.1} \ Set.range fun p => N.tail h (σ p) := by
      have := hc (ℓ + 1)
      refine exists_injective_choice _ fun q hq => ?_
      have hX : Nontrivial X := by
        by_contra hX
        have := not_nontrivial_iff_subsingleton.1 hX
        have := history_subsingleton (X := X) (pos := pos) (ℓ + 1)
        exact q.2 ⟨q.1.1.1, Subsingleton.elim _ _⟩
      have := hc ℓ
      exact hU hX ℓ h _ ((hq.union (Set.countable_range fun p => N.tail h (σ p))).mono fun z hz => by
        by_cases hz' : z ∈ Set.range fun p => N.tail h (σ p)
        · exact .inr hz'
        · exact .inl ⟨hz, hz'⟩)
    obtain ⟨z, hz, hz'⟩ := ex
    choose s hs using fun q => (hz' q).1.1
    let post : History X pos (ℓ + 1) → N.W ℓ → K := fun q => if hq : q ∈ Set.range keep then σ q.1.1 else s ⟨q, hq⟩
    have hp₁ (p : History X pos ℓ) : post (keep p) = σ p := dif_pos ⟨p, rfl⟩
    have hp₂ (q) (hq : q ∉ Set.range keep) : N.tail h (post q) = z ⟨q, hq⟩ := by
      simp only [post, hq, dite_false]; exact hs _
    refine ⟨post, fun _ _ hlab => ⟨hp₁, fun q q' hqq => ?_, fun q => ?_⟩⟩
    · change N.tail h (post q) = N.tail h (post q') at hqq
      by_cases hq : q ∈ Set.range keep <;> by_cases hq' : q' ∈ Set.range keep
      · obtain ⟨p, rfl⟩ := hq
        obtain ⟨p', rfl⟩ := hq'
        rw [hp₁, hp₁] at hqq
        exact congrArg keep (hσ hqq)
      · obtain ⟨p, rfl⟩ := hq
        rw [hp₁, hp₂ q' hq'] at hqq
        exact absurd ⟨p, hqq⟩ (hz' ⟨q', hq'⟩).2
      · obtain ⟨p, rfl⟩ := hq'
        rw [hp₁, hp₂ q hq] at hqq
        exact absurd ⟨p, hqq.symm⟩ (hz' ⟨q, hq⟩).2
      · rw [hp₂ q hq, hp₂ q' hq'] at hqq
        exact congrArg Subtype.val (hz hqq)
    · by_cases hq : q ∈ Set.range keep
      · obtain ⟨p, rfl⟩ := hq
        rw [hp₁, hlab, hkeep]
      · rw [hp₂ q hq]; exact (hz' ⟨q, hq⟩).1.2
  choose post hpost using step
  let st : ∀ ℓ, History X pos ℓ → N.W ℓ → K := fun ℓ => Nat.rec (motive := fun ℓ => History X pos ℓ → N.W ℓ → K) (fun x => N.first x) (fun ℓ σ q => N.next ℓ (post ℓ σ q)) ℓ
  have hst (ℓ : ℕ) (q) : st (ℓ + 1) q = N.next ℓ (post ℓ (st ℓ) q) := rfl
  have good : ∀ ℓ (h : ℓ ≤ N.L), Injective (fun p => N.tail h (st ℓ p)) ∧ ∀ p, dec (N.out (N.tail h (st ℓ p))) = goal p := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => ⟨hinj, htask⟩
    | succ ℓ ih =>
      intro h
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le h)
      obtain ⟨-, h₃, h₄⟩ := hpost ℓ (st ℓ) _ h₁ h₂
      simp only [hst, N.tail_next]
      exact ⟨h₃, h₄⟩
  refine ⟨st, fun ℓ => post ℓ (st ℓ), fun _ => rfl, hst, fun ℓ h => ?_⟩
  obtain ⟨h₁, h₂⟩ := good ℓ h
  obtain ⟨h₃, h₄, h₅⟩ := hpost ℓ (st ℓ) h h₁ h₂
  exact ⟨h₃, fun q q' e => h₄ (congrArg (N.tail h) e), h₅⟩

open Classical in
/-- Each variable is read from its own neuron by `t`, and the output by `dec`. -/
private noncomputable def readOff (hpos : Injective pos) (dec : O → Y) (hdec : Surjective dec) (t : ∀ m, K → V m) (ht : ∀ m, Surjective (t m)) [Nonempty K] [Nonempty O] : Alignment N.Val (NodeVal Y V) where
  cell
    | none => some none
    | some c => (partialInv pos c).map some
  cell_nonempty
    | none => ⟨none, rfl⟩
    | some m => ⟨some (pos m), by simp [partialInv_left hpos m]⟩
  map
    | none, s => Part.some (dec (s ⟨none, rfl⟩))
    | some m, s => Part.some (t m (s ⟨some (pos m), by simp [partialInv_left hpos m]⟩))
  map_surjective
    | none, y => by
      obtain ⟨o, ho⟩ := hdec y
      exact ⟨fun c => (fun | none => o | some _ => Classical.arbitrary K : Setting N.Val) c.1, Part.mem_some_iff.2 ho.symm⟩
    | some m, a => by
      obtain ⟨k, hk⟩ := ht m a
      exact ⟨fun c => (fun | none => Classical.arbitrary O | some _ => k : Setting N.Val) c.1, Part.mem_some_iff.2 hk.symm⟩

private theorem readOff_cell_iff {hpos : Injective pos} {dec : O → Y} {hdec : Surjective dec} {t : ∀ m, K → V m} {ht : ∀ m, Surjective (t m)} [Nonempty K] [Nonempty O]
    {c : Σ ℓ, N.W ℓ} {m : M} : (readOff N hpos dec hdec t ht).cell (some c) = some (some m) ↔ pos m = c := by
  change (partialInv pos c).map some = some (some m) ↔ _
  rw [← hpos.isPartialInv m c]
  simp

/-- **Every algorithm that solves the task describes the network**, if inputs are countable, different inputs give different last hidden states, and from each layer each output is reached with uncountably many
last hidden states. `pos` gives each inner variable of the algorithm its own neuron, so that each variable depends only on variables of earlier layers and some neuron of each layer stays free. -/
public theorem Network.isInputRestrictedAbstraction_of_uncountable [Countable X] [Uncountable K] [∀ ℓ, Finite (N.W ℓ)] [∀ m, Nonempty (V m)] (hV : ∀ m, Nonempty (V m ↪ K))
    (dec : O → Y) (hdec : Surjective dec) (A : X → Mechanisms (NodeVal Y V)) (hpos : Injective pos) (hfree : ∀ ℓ ≤ N.L, ∃ i, (⟨ℓ, i⟩ : Σ ℓ, N.W ℓ) ∉ Set.range pos)
    (hA : ∀ x m v w, (∀ m', (pos m').1 < (pos m).1 → v (some m') = w (some m')) → A x (some m) v = A x (some m) w)
    (hA' : ∀ x v w, (∀ m, v (some m) = w (some m)) → A x none v = A x none w)
    (hinj : Injective N.last) (htask : ∀ x, ∀ v ∈ solutions (A x), v none = dec (N.out (N.last x)))
    (hU : Nontrivial X → ∀ ℓ (h : ℓ ≤ N.L) y, ¬ {z | z ∈ Set.range (N.tail h) ∧ dec (N.out z) = y}.Countable) : N.IsInputRestrictedAbstraction dec A := by
  classical
  have : Nonempty K := inferInstance
  have : Nonempty O := ⟨N.out fun _ => Classical.arbitrary K⟩
  have : Infinite K := inferInstance
  have hL (c : Σ ℓ, N.W ℓ) : c.1 ≤ N.L := by
    by_contra h
    exact (N.isEmpty c.1 (not_le.1 h)).false c.2
  -- the algorithm has one run
  have hrun (x : X) (i : PartialSetting (NodeVal Y V)) : ∃! v, v ∈ solutions (i.act (A x)) := by
    have : Nonempty Y := ⟨dec (Classical.arbitrary O)⟩
    have : ∀ c, Nonempty (NodeVal Y V c) := fun c => by rcases c with _ | c <;> infer_instance
    let rank : Option M → ℕ := fun | none => N.L + 1 | some m => (pos m).1
    refine existsUnique_solution_act (r := fun c d => rank c < rank d) (InvImage.wf rank Nat.lt_wfRel.wf) (fun c v w h => ?_) i
    rcases c with _ | m
    · exact hA' x v w fun m => h (some m) (Nat.lt_succ_of_le (hL _))
    · exact hA x m v w fun m' hm' => h (some m') hm'
  have huniq (x : X) (i : PartialSetting (NodeVal Y V)) : (solutions (i.act (A x))).Subsingleton := fun v hv w hw => (hrun x i).unique hv hw
  choose sol hsol using fun x i => (hrun x i).exists
  have hcount := history_countable (X := X) (pos := pos)
  let goal : ∀ {ℓ : ℕ}, History X pos ℓ → Y := fun p => value sol p none
  obtain ⟨st, post, hst₀, hst, hpost⟩ := exists_states N dec goal (fun p => congrFun (value_keep hsol huniq p) none) hinj
    (fun x => (htask x _ (by have := hsol x 1; rwa [act_one] at this)).symm) hU
  -- one number for each history
  have he (ℓ : ℕ) : ∃ e : History X pos ℓ → K, Injective e := by
    obtain ⟨f, hf⟩ := exists_injective_nat (History X pos ℓ)
    exact ⟨_, (Infinite.natEmbedding K).injective.comp hf⟩
  choose e he using he
  let lat : ∀ ℓ, History X pos (ℓ + 1) → N.W ℓ → K := fun ℓ q i => e ℓ (q.1.2 i)
  have hlat (ℓ : ℕ) (h : ℓ ≤ N.L) : Injective (lat ℓ) := fun q q' hqq => by
    have h₂ : q.1.2 = q'.1.2 := funext fun i => he ℓ (congrFun hqq i)
    obtain ⟨i, hi⟩ := hfree ℓ h
    exact Subtype.ext (Prod.ext ((q.2 i hi).symm.trans ((congrFun h₂ i).trans (q'.2 i hi))) h₂)
  have hφ (ℓ : ℕ) : ∃ φ : (N.W ℓ → K) ≃ (N.W ℓ → K), ℓ ≤ N.L → ∀ q, φ (post ℓ q) = lat ℓ q := by
    by_cases h : ℓ ≤ N.L
    · obtain ⟨i, -⟩ := hfree ℓ h
      have : Nonempty (N.W ℓ) := ⟨i⟩
      have : Uncountable (N.W ℓ → K) := (const_injective (α := N.W ℓ) (β := K)).uncountable
      have := hcount (ℓ + 1)
      obtain ⟨φ, hφ⟩ := exists_equiv_extension (hpost ℓ h).2.1 (hlat ℓ h)
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨Equiv.refl _, fun h' => absurd h' h⟩
  choose φ hφ using hφ
  have ht (m : M) : ∃ t : K → V m, Surjective t ∧ ∀ p : History X pos (pos m).1, t (e _ p) = value sol p (some m) := by
    have := hcount (pos m).1
    exact exists_surjective_extension (he _) _ (hV m).some
  choose t ht ht' using ht
  let B := readOff N hpos dec hdec t ht
  -- a replaced neuron stands for a variable and has the number of a history
  let Copied : PartialSetting N.Val → Prop := fun i => ∀ c : Σ ℓ, N.W ℓ, i.value (some c) = none ∨ c ∈ Set.range pos ∧ ∃ p, i.value (some c) = some (e c.1 p)
  -- the history of the run on `x` with the intervention `i`
  let path (x : X) (i : PartialSetting N.Val) (hi : Copied i) : ∀ ℓ, History X pos ℓ := fun ℓ => Nat.rec (motive := fun ℓ => History X pos ℓ) x
    (fun ℓ p => ⟨(p, fun j => if h : ∃ p', i.value (some ⟨ℓ, j⟩) = some (e ℓ p') then h.choose else p), fun j hj => by
      have hn : i.value (some ⟨ℓ, j⟩) = none := (hi ⟨ℓ, j⟩).resolve_right fun h => hj h.1
      simp [hn]⟩) ℓ
  have hinput (x : X) (i) (hi : Copied i) (ℓ : ℕ) : input (path x i hi ℓ) = x := by
    induction ℓ with
    | zero => rfl
    | succ ℓ ih => exact ih
  have hcopy (x : X) (i) (hi : Copied i) (ℓ : ℕ) (j : N.W ℓ) (p) (h : i.value (some ⟨ℓ, j⟩) = some (e ℓ p)) : (path x i hi (ℓ + 1)).1.2 j = p := by
    have h' : ∃ p', i.value (some ⟨ℓ, j⟩) = some (e ℓ p') := ⟨p, h⟩
    exact (dif_pos h').trans (he ℓ (Option.some_injective _ (h'.choose_spec.symm.trans h)))
  have hstay (x : X) (i) (hi : Copied i) (ℓ : ℕ) (j : N.W ℓ) (h : i.value (some ⟨ℓ, j⟩) = none) : (path x i hi (ℓ + 1)).1.2 j = path x i hi ℓ :=
    dif_neg (by simp [h])
  let run (x : X) (i : PartialSetting N.Val) (hi : Copied i) : Setting N.Val := fun
    | none => (i.value none).getD (N.out (post N.L (path x i hi (N.L + 1))))
    | some ⟨ℓ, j⟩ => e ℓ ((path x i hi (ℓ + 1)).1.2 j)
  -- it is the run
  have hrunN (x : X) (i) (hi : Copied i) : run x i hi ∈ solutions (i.act (N.latent φ x)) := by
    have hback (ℓ : ℕ) (h : ℓ ≤ N.L) : (φ ℓ).symm (fun j => run x i hi (some ⟨ℓ, j⟩)) = post ℓ (path x i hi (ℓ + 1)) := by
      rw [Equiv.symm_apply_eq, hφ ℓ h]
    intro c
    rcases c with _ | ⟨ℓ, j⟩
    · change (i.value none).getD _ = (i.value none).getD (N.out ((φ N.L).symm fun j => run x i hi (some ⟨N.L, j⟩)))
      rw [hback _ le_rfl]
    · rcases hc : i.value (some ⟨ℓ, j⟩) with _ | k
      · simp only [act, hc, Option.getD_none]
        have hℓ := hL ⟨ℓ, j⟩
        have hkeep (p : History X pos ℓ) : φ ℓ (st ℓ p) j = e ℓ p := by
          rw [← (hpost ℓ hℓ).1 p, hφ ℓ hℓ]; rfl
        change e ℓ _ = _
        rw [hstay x i hi ℓ j hc]
        rcases ℓ with _ | ℓ
        · exact ((congrArg (fun s => φ 0 s j) (hst₀ x)).symm.trans (hkeep _)).symm
        · change _ = φ (ℓ + 1) (N.next ℓ ((φ ℓ).symm fun j => run x i hi (some ⟨ℓ, j⟩))) j
          rw [hback ℓ (Nat.le_of_succ_le hℓ), ← hst, hkeep]
      · obtain ⟨-, p, hp⟩ := (hi ⟨ℓ, j⟩).resolve_left (by simp [hc])
        simp only [act, hc, Option.getD_some]
        change e ℓ _ = _
        rw [hcopy x i hi ℓ j p hp]
        exact Option.some_injective _ (hp.symm.trans hc)
  have huniqN (x : X) (i : PartialSetting N.Val) (hi : Copied i) (v) (hv : v ∈ solutions (i.act (N.latent φ x))) : v = run x i hi :=
    (N.existsUnique_run φ x i).unique hv (hrunN x i hi)
  have hcopied (i : PartialSetting N.Val) (hi : InputRestricted (N.latent φ) B.cells i) : Copied i := by
    induction hi with
    | one => exact fun _ => .inl rfl
    | @mul i j S x v hS _ _ hv ih₁ ih₂ =>
      obtain ⟨m, rfl⟩ := hS
      intro c
      by_cases hc : B.cell (some c) = some m
      · right
        rw [huniqN x j ih₂ v hv]
        refine ⟨?_, ?_⟩
        · rcases m with _ | m
          · change (partialInv pos c).map some = some none at hc
            simp at hc
          · exact ⟨m, (readOff_cell_iff N).1 hc⟩
        · exact ⟨(path x j ih₂ (c.1 + 1)).1.2 c.2, by simp [restrict, hc, run]⟩
      · simpa [restrict, hc] using ih₁ c
  -- the run of the algorithm in the same history
  have hval (x : X) (i) (hi : Copied i) (m : M) (ℓ : ℕ) (h : (pos m).1 < ℓ) : value sol (path x i hi ℓ) (some m) = t m (run x i hi (some (pos m))) := by
    induction ℓ with
    | zero => exact absurd h (Nat.not_lt_zero _)
    | succ ℓ ih =>
      rw [value_succ hsol _ h]
      by_cases hm : (pos m).1 = ℓ
      · subst hm
        exact (congrArg (fun p => value sol p (some m)) (source_eq (path x i hi ((pos m).1 + 1)) (i := (pos m).2) rfl)).trans (ht' m _).symm
      · rw [source_ne _ hm]
        exact ih (lt_of_le_of_ne (Nat.lt_succ_iff.1 h) hm)
  have main (x : X) (i) (hi : InputRestricted (N.latent φ) B.cells i) (i') (hii : B.Aligned i i') (v) (hv : v ∈ solutions (i.act (N.latent φ x))) :
      ∃ w ∈ solutions (i'.act (A x)), w ∈ B.toSetting v := by
    have hc := hcopied i hi
    rw [huniqN x i hc v hv]
    let u : Setting (NodeVal Y V) := fun
      | none => dec (run x i hc none)
      | some m => t m (run x i hc (some (pos m)))
    refine ⟨u, fun c => ?_, Alignment.mem_toSetting.2 fun c => by rcases c with _ | m <;> exact Part.mem_some _⟩
    rcases c with _ | m
    · rcases hii.cells none with ⟨h₁, h₂⟩ | ⟨s, a, h₁, ha, h₂⟩
      · have hn := h₂ none rfl
        simp only [act, h₁, Option.getD_none]
        have hg := (hpost N.L le_rfl).2.2 (path x i hc (N.L + 1))
        rw [N.tail_self] at hg
        have hs := value_spec hsol (path x i hc (N.L + 1)) none
        rw [hinput x i hc] at hs
        calc u none = dec (N.out (post N.L (path x i hc (N.L + 1)))) := by simp only [u, run, hn, Option.getD_none]
          _ = value sol (path x i hc (N.L + 1)) none := hg
          _ = A x none (value sol (path x i hc (N.L + 1))) := hs
          _ = A x none u := hA' x _ _ fun m => hval x i hc m _ (Nat.lt_succ_of_le (hL _))
      · have hs := h₂ ⟨none, rfl⟩
        simp only [act, h₁, Option.getD_some]
        have : a = dec (s ⟨none, rfl⟩) := Part.mem_some_iff.1 ha
        rw [this]
        simp only [u, run, hs, Option.getD_some]
    · rcases hii.cells (some m) with ⟨h₁, h₂⟩ | ⟨s, a, h₁, ha, h₂⟩
      · have hn := h₂ (some (pos m)) ((readOff_cell_iff N).2 rfl)
        simp only [act, h₁, Option.getD_none]
        have hs := eq_of_not_fixed (value_spec hsol (path x i hc (pos m).1)) (m := m) (lt_irrefl _)
        rw [hinput x i hc] at hs
        calc u (some m) = t m (e (pos m).1 (path x i hc (pos m).1)) := by
              change t m (e _ _) = _
              rw [hstay x i hc _ _ hn]
          _ = value sol (path x i hc (pos m).1) (some m) := ht' m _
          _ = A x (some m) (value sol (path x i hc (pos m).1)) := hs
          _ = A x (some m) u := hA x m _ _ fun m' hm' => hval x i hc m' _ hm'
      · have hs := h₂ ⟨some (pos m), (readOff_cell_iff N).2 rfl⟩
        simp only [act, h₁, Option.getD_some]
        have : a = t m (s ⟨some (pos m), (readOff_cell_iff N).2 rfl⟩) := Part.mem_some_iff.1 ha
        rw [this]
        have hv := hrunN x i hc (some (pos m))
        simp only [act, hs, Option.getD_some] at hv
        exact congrArg (t m) hv
  refine ⟨φ, B, fun c s => by rcases c with _ | m <;> trivial, fun c => ?_, fun v w hw => Part.mem_some_iff.1 (Alignment.mem_toSetting.1 hw none), fun i hi => ?_, fun i' hi' => ?_⟩
  · rcases c with _ | c
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · refine ⟨fun h => ?_, fun h => by simp at h⟩
      change (partialInv pos c).map some = some none at h
      simp at h
  · obtain ⟨i', hii, hr⟩ := exists_aligned main hi
    exact ⟨i', hii, hr, fun x v hv => main x i hi i' hii v hv⟩
  · exact exists_aligned' (fun x i => (N.existsUnique_run φ x i).exists) huniq main hi'

end construction

/-! ## Continuous networks -/

/-- A nontrivial connected set meets an open set in no point or in uncountably many. -/
private theorem not_countable_inter {Z : Type*} [MetricSpace Z] {C U : Set Z} (hC : IsPreconnected C) (hn : C.Nontrivial) (hU : IsOpen U) (h : (C ∩ U).Nonempty) : ¬ (C ∩ U).Countable := by
  obtain ⟨p, hp, hpU⟩ := h
  obtain ⟨q, hq, hqp⟩ := hn.exists_ne p
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU p hpU
  have hd : 0 < dist q p := dist_pos.2 hqp
  have hI : Set.Icc 0 (dist q p) ⊆ (fun z => dist z p) '' C := by
    have := (hC.image (fun z => dist z p) (by fun_prop)).ordConnected.out ⟨p, hp, dist_self p⟩ ⟨q, hq, rfl⟩
    exact this
  intro hc
  refine (Cardinal.Real.Ioo_countable_iff (x := 0) (y := min ε (dist q p))).not.2 (not_le.2 (lt_min hε hd)) ((hc.image fun z => dist z p).mono fun r hr => ?_)
  obtain ⟨z, hz, rfl⟩ := hI ⟨hr.1.le, hr.2.le.trans (min_le_right _ _)⟩
  exact ⟨z, ⟨hz, hball (hr.2.trans_le (min_le_left _ _))⟩, rfl⟩

/-- **Theorem 1: any algorithm describes any network** that solves the task, under print's assumptions and the two conditions named at the end: countably many inputs; different inputs give different hidden states; from each layer each class can be the strict
winner; the algorithm has a place in the network that fits its order, and one neuron in each layer stays free. The neurons are real numbers, `score o y` is the probability of the class `y` in the output `o`, and `dec` is
the most likely class, with any rule for ties. The layers are continuous, which the proof in print uses, and a variable of the algorithm has at most as many values as there are real numbers. -/
public theorem Network.isInputRestrictedAbstraction {X O Y M : Type} {V : M → Type} (N : Network X ℝ O) [Countable X] [Finite Y] [∀ ℓ, Finite (N.W ℓ)] [TopologicalSpace O]
    (hnext : ∀ ℓ < N.L, Continuous (N.next ℓ)) (hout : Continuous N.out) (score : O → Y → ℝ) (hscore : ∀ y, Continuous fun o => score o y)
    (dec : O → Y) (hdec : ∀ o y, (∀ y', y' ≠ y → score o y' < score o y) → dec o = y)
    (hinj : Injective N.last) (hsurj : ∀ ℓ (h : ℓ ≤ N.L) y, ∃ s, ∀ y', y' ≠ y → score (N.out (N.tail h s)) y' < score (N.out (N.tail h s)) y)
    [∀ m, Nonempty (V m)] (hV : ∀ m, Nonempty (V m ↪ ℝ)) (A : X → Mechanisms (NodeVal Y V)) {pos : M → Σ ℓ, N.W ℓ} (hpos : Injective pos)
    (hfree : ∀ ℓ ≤ N.L, ∃ i, (⟨ℓ, i⟩ : Σ ℓ, N.W ℓ) ∉ Set.range pos)
    (hA : ∀ x m v w, (∀ m', (pos m').1 < (pos m).1 → v (some m') = w (some m')) → A x (some m) v = A x (some m) w)
    (hA' : ∀ x v w, (∀ m, v (some m) = w (some m)) → A x none v = A x none w)
    (htask : ∀ x, ∀ v ∈ solutions (A x), v none = dec (N.out (N.last x))) : N.IsInputRestrictedAbstraction dec A := by
  have hcont : ∀ k ℓ (h : ℓ ≤ N.L), ℓ + k = N.L → Continuous (N.tail h) := by
    intro k
    induction k with
    | zero =>
      rintro ℓ h rfl
      exact continuous_id.congr fun s => (N.tail_self s).symm
    | succ k ih =>
      intro ℓ h hk
      have h' : ℓ + 1 ≤ N.L := by omega
      exact ((ih (ℓ + 1) h' (by omega)).comp (hnext ℓ h')).congr fun s => N.tail_next h' s
  have hrange : ∀ ℓ (h : ℓ ≤ N.L), Set.range (N.tail (Nat.zero_le _)) ⊆ Set.range (N.tail h) := by
    intro ℓ
    induction ℓ with
    | zero => exact fun _ => le_rfl
    | succ ℓ ih =>
      intro h z hz
      obtain ⟨s, rfl⟩ := ih (Nat.le_of_succ_le h) hz
      exact ⟨N.next ℓ s, N.tail_next h s⟩
  refine N.isInputRestrictedAbstraction_of_uncountable hV dec (fun y => ?_) A hpos hfree hA hA' hinj htask fun hX ℓ h y hc => ?_
  · obtain ⟨s, hs⟩ := hsurj _ le_rfl y
    exact ⟨_, hdec _ y hs⟩
  · have := Fintype.ofFinite (N.W N.L)
    have := Fintype.ofFinite (N.W ℓ)
    let U : Set (N.W N.L → ℝ) := {z | ∀ y', y' ≠ y → score (N.out z) y' < score (N.out z) y}
    have hU : IsOpen U := by
      have : U = ⋂ y', {z | y' ≠ y → score (N.out z) y' < score (N.out z) y} := by ext; simp [U]
      rw [this]
      refine isOpen_iInter_of_finite fun y' => ?_
      by_cases hy : y' = y
      · simp [hy]
      · simpa [hy] using isOpen_lt ((hscore y').comp hout) ((hscore y).comp hout)
    have hC : IsPreconnected (Set.range (N.tail h)) := isPreconnected_range (hcont _ ℓ h (Nat.add_sub_cancel' h))
    have hn : (Set.range (N.tail h)).Nontrivial := by
      obtain ⟨x, x', hx⟩ := hX
      exact ⟨N.last x, hrange ℓ h ⟨N.first x, rfl⟩, N.last x', hrange ℓ h ⟨N.first x', rfl⟩, fun e => hx (hinj e)⟩
    obtain ⟨s, hs⟩ := hsurj ℓ h y
    have hsub : Set.range (N.tail h) ∩ U ⊆ {z | z ∈ Set.range (N.tail h) ∧ dec (N.out z) = y} := fun z hz => ⟨hz.1, hdec _ y hz.2⟩
    exact not_countable_inter hC hn hU ⟨N.tail h s, ⟨s, rfl⟩, hs⟩ (hc.mono hsub)

end AISafetyAtlas.Causal.Interventions
