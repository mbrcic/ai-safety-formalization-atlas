import AISafetyAtlas.Examples.Causal.AnyAlgorithm
import AISafetyAtlas.Causal.ConstructiveMap
import Mathlib.Tactic

/-!
# Sutter et al., Theorem 1, fails if every set of hidden variables may be replaced

Denis Sutter, Julian Minder, Thomas Hofmann and Tiago Pimentel, *The non-linear
representation dilemma: is causal abstraction enough for mechanistic interpretability?*,
arXiv:2507.08802v2 (NeurIPS 2025). Theorem 1 says that under Assumptions 1 to 5 any
algorithm is an input-restricted distributed abstraction (Definition 7) of any network
that solves the task. The words that matter are on pp. 4, 5 and 26:

    (4)  ω_τ(h_ψ ← c_ψ) = v_η ← c_η  if N_{v_η = c_η} = {τ(h) | h ∈ H_{h_ψ = c_ψ}},
         undefined else.

    [...] we restrict interventions h_ψ′ ← c_ψ′ (where ψ′ ⊆ ψ_int or ψ′ ⊆ ψ_int^φ) [...]

    A maximal input-restricted intervention set is composed of all interventions produced
    from other input-restricted interventions [...]

**The slip.** The proof of Theorem 1 replaces only whole groups of hidden variables, those
that stand for a variable of the algorithm. The definition allows any set. If a whole group
and some unused variables are replaced, `ω_τ` in (4) is still defined, and equation (35) has
to hold. But the unused variables carry what the later layers need.

**The instance.** The network gets two bits, copies them through two layers and returns the
first one. The algorithm computes `m := x₁ xor x₂` and returns `m xor x₂`, where the output
reads `x₂` from the input. Replace all hidden variables by their values on the input
`(1, 1)`, and run the network on `(1, 0)`. The network returns `1`. In the algorithm `m`
gets the value `0`, and it returns `0`.

`literal_fails` holds for all changes of coordinates and all alignments, and it uses only
some of the conditions of Definition 7. `definition_seven_fails` is the same for the whole
definition as printed, `Network.IsFullInputRestrictedAbstraction`. The same network and the same algorithm pass the
test if only whole groups are replaced (`copy_runs_xorOnce`), and the assumptions of
Theorem 1 are checked there.

**A repair has three parts.** An intervention replaces whole groups that stand for a variable
of the algorithm, as in section 3.2 and in the proof: p. 20 takes interventions on `ψ_η^φ` for
variables `η`, and the proof of Lemma 2 (p. 27) says *"we never intervene on neurons in
`ψ_⊥^φ`"*, the unused ones. And two conditions are not in Assumptions 1 to 5:

* the layers, the output and the scores of the classes are continuous. The proof of Lemma 6
  uses this (*"given continuity of neural networks"*, p. 28). `continuity_condition` shows that
  the theorem fails without it: if a class wins at one hidden state only, two different
  interventions cannot both lead to it.
* a variable of the algorithm has at most as many values as there are real numbers.
  `size_condition` shows that it is needed.

With all three, `Network.isInputRestrictedAbstraction` is Theorem 1. Instead of continuity it is
enough that each output has uncountably many hidden states that lead to it
(`Network.isInputRestrictedAbstraction_of_uncountable`).

**Equation (4) needs no repair.** If a variable of the algorithm has one value, equation (4)
does not say whether that variable is fixed, so `ω_τ` is no function there. The answer makes no
difference: `Network.IsInputRestrictedAbstraction.on` proves equation (35) for every
intervention that satisfies equation (4), and `copy_runs_idle` is a case with two of them.

Supplementary, not library: nothing imports this file. CI checks it with
`lake env lean docs/provenance/refutations/sutter-2025-theorem-1-literal.lean`.
-/

open AISafetyAtlas.Causal.Interventions PartialSetting Function
open AISafetyAtlas.Examples.Causal.AnyAlgorithm

namespace SutterTheoremOneLiteral

theorem classOf_num (b : Bool) : classOf (num b) = b := by cases b <;> norm_num [classOf, num]

/-- Print's equation (4): the states that `i` allows translate to exactly those that `i'` allows. -/
def Omega {N : Network (Bool × Bool) ℝ ℝ} (B : Alignment N.Val (NodeVal Bool fun _ : Unit => Bool)) (i : PartialSetting N.Val)
    (i' : PartialSetting (NodeVal Bool fun _ : Unit => Bool)) : Prop := {w | ∃ v ∈ i.cylinder, w ∈ B.toSetting v} = i'.cylinder

/-- Some conditions of Definition 7: a change of coordinates for each layer and an alignment with total maps, where the output stands for the output. If any set of hidden variables gets values from runs, and
equation (4) translates this, then equation (35) holds. -/
def Literal (N : Network (Bool × Bool) ℝ ℝ) (dec : ℝ → Bool) (A : Bool × Bool → Mechanisms (NodeVal Bool fun _ : Unit => Bool)) : Prop :=
  ∃ (φ : ∀ ℓ, (N.W ℓ → ℝ) ≃ (N.W ℓ → ℝ)) (B : Alignment N.Val (NodeVal Bool fun _ : Unit => Bool)),
    (∀ m s, (B.map m s).Dom) ∧ (∀ c, B.cell c = some none ↔ c = none) ∧ (∀ v w, w ∈ B.toSetting v → w none = dec (v none)) ∧
    ∀ i i', InputRestricted (N.latent φ) Set.univ i → Omega B i i' → ∀ x, ∀ v ∈ solutions (i.act (N.latent φ x)), ∃ w ∈ solutions (i'.act (A x)), w ∈ B.toSetting v

theorem literal_fails : ¬ Literal copy classOf xorOnce := by
  rintro ⟨φ, B, hdom, hcell, hout, h⟩
  have tot (v) : ∃ w, w ∈ B.toSetting v := Part.dom_iff_mem.1 (fun m => hdom m _)
  have hsurj (b : Bool) : ∃ o, classOf o = b := ⟨num b, classOf_num b⟩
  have h1 : Omega B 1 1 := by
    rw [Omega, cylinder_one, cylinder_one]
    refine Set.eq_univ_of_forall fun w => ?_
    choose s hs using fun m => B.map_surjective m (w m)
    classical
    refine ⟨fun Y => if hY : ∃ X, B.cell Y = some X then s hY.choose ⟨Y, hY.choose_spec⟩ else (match Y with | none => (0:ℝ) | some _ => (0:ℝ)), trivial, Alignment.mem_toSetting.2 fun X => ?_⟩
    convert hs X using 1
    congr 1
    funext ⟨Y, hY⟩
    have hY' : ∃ X, B.cell Y = some X := ⟨X, hY⟩
    have key : ∀ Z (hZ : B.cell Y = some Z), s Z ⟨Y, hZ⟩ = s X ⟨Y, hY⟩ := by
      intro Z hZ
      obtain rfl : X = Z := Option.some_injective _ (hY.symm.trans hZ)
      rfl
    simp only [hY', dite_true]
    exact key _ _
  obtain ⟨v, hv, -⟩ := copy.existsUnique_run φ (true, true) 1
  obtain ⟨w, hw, hvw⟩ := h 1 1 .one h1 (true, true) v hv
  rw [act_one] at hw
  have hm : w (some ()) = false := hw (some ())
  let S : Set (Option (Σ ℓ, copy.W ℓ)) := {c | c ≠ none}
  let i := (1 : PartialSetting copy.Val) * AISafetyAtlas.Causal.Interventions.restrict S v
  let i' : PartialSetting (NodeVal Bool fun _ : Unit => Bool) := single (some ()) (w (some ()))
  have hi : InputRestricted (copy.latent φ) Set.univ i := .mul trivial .one .one hv
  have hval (c : Σ ℓ, copy.W ℓ) : i.value (some c) = some (v (some c)) := by
    simp [i, S, AISafetyAtlas.Causal.Interventions.restrict]
  have hvaln : i.value none = none := by simp [i, S, AISafetyAtlas.Causal.Interventions.restrict]
  have same (v₁ : Setting copy.Val) (h₁ : ∀ c, v₁ (some c) = v (some c)) (w₁) (hw₁ : w₁ ∈ B.toSetting v₁) : w₁ (some ()) = w (some ()) := by
    have a := Alignment.mem_toSetting.1 hw₁ (some ())
    have b := Alignment.mem_toSetting.1 hvw (some ())
    have e : (fun Y : {Y // B.cell Y = some (some ())} => v₁ Y.1) = fun Y : {Y // B.cell Y = some (some ())} => v Y.1 := by
      funext ⟨Y, hY⟩
      rcases Y with _ | c
      · rw [(hcell none).2 rfl] at hY; simp at hY
      · exact h₁ c
    rw [e] at a
    exact Part.mem_unique a b
  have ho : Omega B i i' := by
    ext u
    constructor
    · rintro ⟨v₁, h₁, hu⟩ X a hX
      by_cases hXe : X = some ()
      · subst hXe
        rw [single_value_same, Option.some_inj] at hX
        rw [← hX]
        exact same v₁ (fun c => h₁ _ _ (hval c)) u hu
      · simp [i', single_value_ne hXe] at hX
    · intro hu
      have hu' := hu (some ()) _ (single_value_same _ _)
      obtain ⟨o, ho⟩ := hsurj (u none)
      let v₁ : Setting copy.Val := fun | none => o | some c => v (some c)
      obtain ⟨u₁, hu₁⟩ := tot v₁
      have : u₁ = u := by
        funext X
        rcases X with _ | ⟨⟩
        · exact (hout _ _ hu₁).trans ho
        · exact (same v₁ (fun _ => rfl) u₁ hu₁).trans hu'.symm
      refine ⟨v₁, ?_, this ▸ hu₁⟩
      rintro (_ | c) a ha
      · rw [hvaln] at ha; simp at ha
      · rw [hval] at ha; exact Option.some_injective _ ha
  obtain ⟨z, hz, -⟩ := copy.existsUnique_run φ (true, false) i
  obtain ⟨u, hu, hzu⟩ := h i i' hi ho (true, false) z hz
  have e1 : u none = classOf (z none) := hout _ _ hzu
  have hzv : z none = v none := by
    have a := hz none
    have b := hv none
    simp only [act, hvaln, one_value, Option.getD_none] at a b
    rw [a, b]
    change copy.out ((φ copy.L).symm fun i => z (some ⟨copy.L, i⟩)) = copy.out ((φ copy.L).symm fun i => v (some ⟨copy.L, i⟩))
    congr 2; funext c
    have := hz (some ⟨copy.L, c⟩)
    simpa [act, hval] using this
  have e2 : w none = classOf (v none) := hout _ _ hvw
  have e3 : w none = true := by have := hw none; rw [this]; change xor (w (some ())) true = true; rw [hm]; rfl
  have u1 : u (some ()) = false := by
    have := hu (some ()); simp only [act, i', single_value_same, Option.getD_some] at this; rw [this, hm]
  have u2 : u none = xor (u (some ())) false := by
    have := hu none
    rw [this]; simp [act, i', single_value_ne, xorOnce]
  rw [u1] at u2
  rw [e1, hzv, ← e2, e3] at u2
  exact absurd u2 (by decide)

/-- **The conclusion of Theorem 1 with Definition 7 as printed is false** for this network and this algorithm. -/
theorem definition_seven_fails : ¬ copy.IsFullInputRestrictedAbstraction classOf xorOnce := fun ⟨φ, B, hdom, hcell, hout, h, _⟩ =>
  literal_fails ⟨φ, B, hdom, hcell, hout, fun i i' hi ho => (h i hi i' ho).2⟩

/-- With whole groups only, the same algorithm passes. -/
theorem whole_groups : copy.IsInputRestrictedAbstraction classOf xorOnce := copy_runs_xorOnce

/-- **Whole groups and few values are not enough.** The network `spike` meets Assumptions 1 to 5 (`spike_conditions`), the variable of the algorithm is a bit, and only whole groups are replaced, but the network does not
pass. Its output is not continuous. -/
theorem continuity_condition : ¬ spike.IsInputRestrictedAbstraction classOf compare := spike_not_compare

/-- Returns the first bit, and has a variable, always the empty set, whose values are sets of real numbers. -/
def large (x : Bool × Bool) : Mechanisms (NodeVal Bool fun _ : Unit => Set ℝ)
  | none, _ => x.1
  | some (), _ => ∅

/-- The algorithm has the outputs of the network, and one variable, but it does not pass, also with whole groups only. -/
theorem size_condition : ¬ copy.IsInputRestrictedAbstraction classOf large := by
  have (ℓ : ℕ) : Finite (copy.W ℓ) := inferInstanceAs (Finite {_i : Bool // ℓ ≤ 1})
  exact too_many_values copy classOf large

end SutterTheoremOneLiteral
