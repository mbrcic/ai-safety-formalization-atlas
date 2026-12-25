module

public import TauCeti.Computability.Inseparable
public import Foundation.FirstOrder.Incompleteness.StandardProvability
public import Foundation.FirstOrder.Arithmetic.R0.Representation
public import Foundation.FirstOrder.Basic.PrimrecCoding

import Mathlib.Computability.Reduce

/-!
# A system that is never wrong must abstain on questions that are already settled

A system is asked mathematical questions and may answer yes, no or "don't know". Restrict it to
questions whose answer follows from fixed axioms, so that each one has a proof or a refutation. If the
system always stops and is never wrong, it still says "don't know" infinitely often.

* `infinite_abstain_of_inseparable` -- the general form. Let no program separate `A` from `B`. A
  computable system that never says no on `A` and never says yes on `B` abstains on infinitely many
  members of `A`. `infinite_abstain_right_of_inseparable` is the same for `B`.
  `exists_abstain_not_mem` is stronger: no decidable list of known members of `A` repairs it.
* `computablyInseparable_provable_refutable` -- for a consistent theory that extends Cobham's `𝗥₀`, no
  program separates the theorems from the refutable sentences.
* `infinite_abstain_provable`, `infinite_abstain_refutable` -- such a system abstains on infinitely
  many theorems, and on infinitely many refutable sentences.
* `exists_verdict_of_computablePred` -- the hypothesis on the theory is needed. If a program decides
  what the theory proves, some computable system is never wrong and never abstains.

## Scope

The system must stop on every question. One that may run forever can search for a proof and for a
refutation at once, and it then answers every settled question of a theory whose axioms a program can
list. The theorems say that infinitely many abstentions exist. They do not say how common these are
among the questions that people ask, nor which questions they are. The theory need not have a
decidable set of axioms and need not be true; it must be consistent.

## Provenance

T. Imamura, *Hallucination, Abstention, and Computable Inseparability*, arXiv:2604.28067v2, Theorem 3.4
at the first level and Section 4, pages 4 and 5. Print says that a sound system leaves some member of
the two sets unanswered. Google DeepMind's Lean proof, `formal-papers-2026` at `arxiv/2604.28067`, finds
infinitely many in their union; here there are infinitely many in each. Print takes a theory to which
the Gödel-Rosser theorem applies, and cites R. M. Smullyan for the inseparability. Here it is proved for
every consistent extension of `𝗥₀`. Print's higher levels, for systems with an oracle, are not here; the
DeepMind proof has them.

The separating formula is Rosser's comparison of witnesses. `𝗥₀` does not prove that `<` is linear, so
a witness must also satisfy a formula that places it above every numeral it does not equal.
-/

namespace AISafetyAtlas.Verification.TheoryAbstention

open LO LO.FirstOrder LO.FirstOrder.Arithmetic

/-! ### Two sets that no program separates -/

section Inseparable

variable {α : Type*} [Primcodable α] {A B : Set α} {v : α → Option Bool}

/-- **Abstention cannot be patched.** Let no program separate `A` from `B`, and let a computable system
never say no on `A` and never say yes on `B`. For every decidable list of members of `A`, the system
abstains on some member of `A` outside the list. -/
public theorem exists_abstain_not_mem (h : A.ComputablyInseparable B) (hv : Computable v)
    (hA : ∀ x ∈ A, v x ≠ some false) (hB : ∀ x ∈ B, v x ≠ some true)
    {listed : Set α} (hl : ComputablePred (· ∈ listed)) (hlA : listed ⊆ A) :
    ∃ x ∈ A, x ∉ listed ∧ v x = none := by
  by_contra! hn
  have hC : ComputablePred (· ∈ {x | v x = some true ∨ x ∈ listed}) := by
    obtain ⟨_, hl⟩ := hl
    refine ⟨fun x => instDecidableOr, ?_⟩
    exact (Primrec.or.to_comp.comp ((Primrec.eq (α := Option Bool)).decide.to_comp.comp hv
      (Computable.const (some true))) hl).of_eq fun x => by simp
  obtain ⟨x, hx, hxB⟩ := h.inter_nonempty _ hC fun x hx => by
    by_contra hxC
    simp only [Set.mem_ofPred_eq, not_or] at hxC
    rcases hvx : v x with _ | _ | _
    · exact hn x hx hxC.2 hvx
    · exact hA x hx hvx
    · exact hxC.1 hvx
  exact hx.elim (hB x hxB) fun hxl => Set.disjoint_left.1 h.disjoint (hlA hxl) hxB

/-- **A computable system that is never wrong abstains on infinitely many members of `A`**, when no
program separates `A` from `B`. -/
public theorem infinite_abstain_of_inseparable (h : A.ComputablyInseparable B) (hv : Computable v)
    (hA : ∀ x ∈ A, v x ≠ some false) (hB : ∀ x ∈ B, v x ≠ some true) :
    {x ∈ A | v x = none}.Infinite := by
  refine Set.not_finite.1 fun hfin => ?_
  classical
  have hl : ComputablePred (· ∈ {x ∈ A | v x = none}) := by
    obtain ⟨L, hL⟩ := hfin.exists_finset
    exact (((Primrec.eq (α := α)).exists_mem_list.comp (Primrec.const L.toList) Primrec.id).of_eq
      fun a => by simpa using hL a).computablePred
  obtain ⟨x, hx, hn, hv⟩ := exists_abstain_not_mem h hv hA hB hl fun _ hx => hx.1
  exact hn ⟨hx, hv⟩

/-- The same for the other set: infinitely many abstentions on `B`. -/
public theorem infinite_abstain_right_of_inseparable (h : A.ComputablyInseparable B)
    (hv : Computable v) (hA : ∀ x ∈ A, v x ≠ some false) (hB : ∀ x ∈ B, v x ≠ some true) :
    {x ∈ B | v x = none}.Infinite := by
  have hflip : Computable fun x => (v x).map not :=
    Computable.option_map hv (Primrec.not.to_comp.comp Computable.snd).to₂
  refine (infinite_abstain_of_inseparable h.symm hflip (fun x hx e => hB x hx ?_)
    fun x hx e => hA x hx ?_).mono fun x hx => ⟨hx.1, by simpa using hx.2⟩
  · simpa using e
  · simpa using e

end Inseparable

/-! ### A formula that separates two enumerable sets -/

/-- Every `Σ₁` formula is equivalent in `ℕ` to `∃ w, θ w`, for a `Δ₀` formula `θ` that stays true when
`w` grows. -/
private theorem exists_bounded_of_sigmaOne {n : ℕ} {φ : ArithmeticSemisentence n} (hφ : Hierarchy 𝚺 1 φ) :
    ∃ θ : ArithmeticSemisentence (n + 1), Hierarchy 𝚺 0 θ ∧
      (∀ (v : Fin n → ℕ) (w w' : ℕ), w ≤ w' → θ.Evalb (M := ℕ) (w :> v) →
        θ.Evalb (M := ℕ) (w' :> v)) ∧
      ∀ v : Fin n → ℕ, φ.Evalb (M := ℕ) v ↔ ∃ w : ℕ, θ.Evalb (M := ℕ) (w :> v) := by
  have shift : ∀ {n : ℕ} (φ : ArithmeticSemisentence n), Hierarchy 𝚺 0 φ →
      ∃ θ : ArithmeticSemisentence (n + 1), Hierarchy 𝚺 0 θ ∧
      (∀ (v : Fin n → ℕ) (w w' : ℕ), w ≤ w' → θ.Evalb (M := ℕ) (w :> v) →
        θ.Evalb (M := ℕ) (w' :> v)) ∧
      ∀ v : Fin n → ℕ, φ.Evalb (M := ℕ) v ↔ ∃ w : ℕ, θ.Evalb (M := ℕ) (w :> v) := by
    intro n φ h
    refine ⟨Rew.bShift ▹ φ, h.rew _, ?_, ?_⟩ <;> simp [Semiformula.eval_bShift]
  apply sigma₁_induction' hφ (P := fun n φ ↦ ∃ θ : ArithmeticSemisentence (n + 1),
      Hierarchy 𝚺 0 θ ∧ (∀ (v : Fin n → ℕ) (w w' : ℕ), w ≤ w' → θ.Evalb (M := ℕ) (w :> v) →
        θ.Evalb (M := ℕ) (w' :> v)) ∧
      ∀ v : Fin n → ℕ, φ.Evalb (M := ℕ) v ↔ ∃ w : ℕ, θ.Evalb (M := ℕ) (w :> v))
  case hVerum => exact fun n ↦ shift _ (by simp)
  case hFalsum => exact fun n ↦ shift _ (by simp)
  case hEQ => exact fun n t₁ t₂ ↦ shift _ (Hierarchy.rel _ _ _ _)
  case hNEQ => exact fun n t₁ t₂ ↦ shift _ (Hierarchy.nrel _ _ _ _)
  case hLT => exact fun n t₁ t₂ ↦ shift _ (Hierarchy.rel _ _ _ _)
  case hNLT => exact fun n t₁ t₂ ↦ shift _ (Hierarchy.nrel _ _ _ _)
  case hAnd =>
    rintro n φ ψ - - ⟨α, hα, mα, eα⟩ ⟨β, hβ, mβ, eβ⟩
    refine ⟨α ⋏ β, by simp [hα, hβ], ?_, fun v ↦ ?_⟩
    · intro v w w' h
      simpa using fun ha hb ↦ ⟨mα v w w' h ha, mβ v w w' h hb⟩
    · simp only [LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq, eα, eβ]
      constructor
      · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact ⟨max a b, mα v _ _ (le_max_left _ _) ha, mβ v _ _ (le_max_right _ _) hb⟩
      · rintro ⟨w, ha, hb⟩
        exact ⟨⟨w, ha⟩, ⟨w, hb⟩⟩
  case hOr =>
    rintro n φ ψ - - ⟨α, hα, mα, eα⟩ ⟨β, hβ, mβ, eβ⟩
    refine ⟨α ⋎ β, by simp [hα, hβ], ?_, fun v ↦ ?_⟩
    · intro v w w' h
      simp only [LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
      exact Or.imp (mα v w w' h) (mβ v w w' h)
    · simp only [LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq, eα, eβ,
        exists_or]
  case hBall =>
    rintro n t φ - ⟨α, hα, mα, eα⟩
    let α' : ArithmeticSemisentence (n + 1 + 1) := (Rew.subst (#1 :> #0 :> (#·.succ.succ))) ▹ α
    have hα' : ∀ (v : Fin n → ℕ) (w x : ℕ), α'.Evalb (M := ℕ) (x :> w :> v) ↔
        α.Evalb (M := ℕ) (w :> x :> v) := by
      intro v w x
      simp [α', Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons']
    refine ⟨∀¹[“#0 < !!(Rew.bShift (Rew.bShift t))”] α', by simp [α', hα], ?_, fun v ↦ ?_⟩
    · intro v w w' h
      simp only [Semiformula.eval_ball, hα']
      intro H x hx
      have hx' := H x (by simpa using hx)
      exact mα _ w w' h hx'
    · have hb : (∀¹[“#0 < !!(Rew.bShift t)”] φ).Evalb (M := ℕ) v ↔
          ∀ x < t.val v Empty.elim, ∃ w, α.Evalb (M := ℕ) (w :> x :> v) := by
        simp [Semiformula.eval_ball, eα]
      have hb' : ∀ w : ℕ, (∀¹[“#0 < !!(Rew.bShift (Rew.bShift t))”] α').Evalb (M := ℕ) (w :> v) ↔
          ∀ x < t.val v Empty.elim, α.Evalb (M := ℕ) (w :> x :> v) := by
        intro w
        simp [Semiformula.eval_ball, hα']
      simp only [hb, hb']
      constructor
      · intro H
        choose! f hf using H
        exact ⟨(Finset.range (t.val v Empty.elim)).sup f, fun x hx ↦
          mα _ _ _ (Finset.le_sup (Finset.mem_range.mpr hx)) (hf x hx)⟩
      · rintro ⟨w, hw⟩ x hx
        exact ⟨w, hw x hx⟩
  case hExs =>
    rintro n φ - ⟨α, hα, mα, eα⟩
    let α' : ArithmeticSemisentence (n + 1 + 1) := (Rew.subst (#1 :> #0 :> (#·.succ.succ))) ▹ α
    have hα' : ∀ (v : Fin n → ℕ) (w x : ℕ), α'.Evalb (M := ℕ) (x :> w :> v) ↔
        α.Evalb (M := ℕ) (w :> x :> v) := by
      intro v w x
      simp [α', Semiformula.eval_rew, Function.comp_def, Matrix.comp_vecCons']
    refine ⟨∃¹[“#0 < !!(Rew.bShift #0)”] α', by simp [α', hα], ?_, fun v ↦ ?_⟩
    · intro v w w' h
      simp [hα']
      intro x hx hw
      exact ⟨x, by omega, mα _ w w' h hw⟩
    · simp [hα', eα]
      constructor
      · rintro ⟨x, w, hw⟩
        exact ⟨max (x + 1) w, x, by omega, mα _ w _ (le_max_right _ _) hw⟩
      · rintro ⟨w, x, -, hw⟩
        exact ⟨x, w, hw⟩

section Model

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀]

open ORingStructure

/-- A `Δ₀` formula has the same truth value at numerals in every model of `𝗥₀` as in `ℕ`. -/
private theorem evalb_numeral_iff {n : ℕ} {θ : ArithmeticSemisentence n} (hθ : Hierarchy 𝚺 0 θ)
    (v : Fin n → ℕ) :
    θ.Evalb (M := M) (fun i ↦ (numeral (v i) : M)) ↔ θ.Evalb (M := ℕ) v := by
  refine ⟨fun h ↦ ?_, fun h ↦ bold_sigma_one_completeness' (M := M) (hθ.accum _) h⟩
  by_contra hn
  have hneg : Hierarchy 𝚺 1 (∼θ) := by
    simpa using (Hierarchy.pi_zero_iff_sigma_zero.mpr hθ).accum 𝚷
  have := bold_sigma_one_completeness' (M := M) hneg (bv := v) (by simpa using hn)
  simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq] at this
  exact this h

end Model

/-- `w` is zero or positive, and the successor of anything below `w` is `w` or is below `w`. This holds
of every natural number. In a model of `𝗥₀` it places `w` above every numeral that it does not
equal. -/
private def standardCut : ArithmeticSemisentence 1 :=
  “w. (w = 0 ∨ 0 < w) ∧ ∀ u < w, (u + 1 = w ∨ u + 1 < w)”

/-- `x` has an `α`-witness with no `β`-witness below it. -/
private def rosserSeparator (α β : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ w, !standardCut w ∧ !α w x ∧ ∀ v < w, ¬!β v x”

/-- The separating formula is `Σ₁` when `α` and `β` are `Δ₀`. -/
private theorem hierarchy_rosserSeparator {α β : ArithmeticSemisentence 2} (hα : Hierarchy 𝚺 0 α)
    (hβ : Hierarchy 𝚺 0 β) : Hierarchy 𝚺 1 (rosserSeparator α β) := by
  have h₁ : Hierarchy 𝚺 1 α := hα.accum 𝚺
  have h₂ : Hierarchy 𝚷 1 β := hβ.accum 𝚷
  simp [rosserSeparator, standardCut, h₁, h₂]

/-- What the separating formula says in a structure. -/
private theorem evalb_rosserSeparator_iff {M : Type*} [ORingStructure M] {α β : ArithmeticSemisentence 2}
    {x : M} : (rosserSeparator α β).Evalb (M := M) ![x] ↔
      ∃ w : M, ((w = 0 ∨ 0 < w) ∧ ∀ u < w, u + 1 = w ∨ u + 1 < w) ∧ α.Evalb (M := M) ![w, x] ∧
        ∀ v < w, ¬β.Evalb (M := M) ![v, x] := by
  simp [rosserSeparator, standardCut]

/-- An element satisfying `standardCut` is above the numeral `k` or equals a numeral up to `k`. -/
private theorem numeral_lt_or_eq {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗥₀] {w : M}
    (h0 : w = 0 ∨ 0 < w) (hs : ∀ u < w, u + 1 = w ∨ u + 1 < w) (k : ℕ) :
    (ORingStructure.numeral k : M) < w ∨ ∃ j ≤ k, w = ORingStructure.numeral j := by
  induction k with
  | zero =>
    rcases h0 with h | h
    · exact .inr ⟨0, le_rfl, by simpa using h⟩
    · exact .inl (by simpa using h)
  | succ k ih =>
    have hk : (ORingStructure.numeral k : M) + 1 = ORingStructure.numeral (k + 1) := by
      simpa using numeral_add_numeral (M := M) k 1
    rcases ih with h | ⟨j, hj, rfl⟩
    · rcases hs _ h with h' | h'
      · exact .inr ⟨k + 1, le_rfl, by rw [← h', hk]⟩
      · exact .inl (by rwa [hk] at h')
    · exact .inr ⟨j, by omega, rfl⟩

/-- **One formula separates two disjoint enumerable sets in every extension of `𝗥₀`.** The theory
proves it at the members of `A` and refutes it at the members of `B`. The formula depends only on `A`
and `B`. -/
public theorem exists_formula_separating {A B : Set ℕ} (hA : REPred (· ∈ A)) (hB : REPred (· ∈ B))
    (hAB : Disjoint A B) :
    ∃ φ : ArithmeticSemisentence 1, ∀ (T : ArithmeticTheory) [𝗥₀ ⪯ T],
      (∀ n ∈ A, T ⊢ φ/[(n : ArithmeticSemiterm Empty 0)]) ∧
        ∀ n ∈ B, T ⊢ ∼φ/[(n : ArithmeticSemiterm Empty 0)] := by
  obtain ⟨α, hα, -, eα⟩ := exists_bounded_of_sigmaOne (φ := codeOfREPred (· ∈ A))
    (by simp [codeOfREPred, codeOfPartrec'])
  obtain ⟨β, hβ, -, eβ⟩ := exists_bounded_of_sigmaOne (φ := codeOfREPred (· ∈ B))
    (by simp [codeOfREPred, codeOfPartrec'])
  have eA : ∀ n, n ∈ A ↔ ∃ w : ℕ, α.Evalb (M := ℕ) ![w, n] := fun n ↦
    (codeOfREPred_spec hA).symm.trans (eα ![n])
  have eB : ∀ n, n ∈ B ↔ ∃ w : ℕ, β.Evalb (M := ℕ) ![w, n] := fun n ↦
    (codeOfREPred_spec hB).symm.trans (eβ ![n])
  refine ⟨rosserSeparator α β, fun T _ ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_⟩⟩
  · refine sigma_one_completeness (by simpa using hierarchy_rosserSeparator hα hβ) ?_
    obtain ⟨w, hw⟩ := (eA n).mp hn
    have : (rosserSeparator α β).Evalb (M := ℕ) ![n] := evalb_rosserSeparator_iff.mpr
      ⟨w, ⟨by omega, fun u hu ↦ by omega⟩, hw, fun v _ hv ↦
        Set.disjoint_left.mp hAB hn ((eB n).mpr ⟨v, hv⟩)⟩
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using this
  · have : 𝗘𝗤 ℒₒᵣ ⪯ T := Entailment.WeakerThan.trans (𝓣 := 𝗥₀) inferInstance inferInstance
    refine complete.{0} _ _ fun M _ _ ↦ ?_
    have : M↓[ℒₒᵣ] ⊧* 𝗥₀ := ModelsTheory.of_provably_subtheory M 𝗥₀ T inferInstance
    have key : ¬(rosserSeparator α β).Evalb (M := M) ![(ORingStructure.numeral n : M)] := by
      rw [evalb_rosserSeparator_iff]
      rintro ⟨w, ⟨h0, hs⟩, hw, hv⟩
      obtain ⟨v, hv'⟩ := (eB n).mp hn
      have e : ∀ (θ : ArithmeticSemisentence 2) (_ : Hierarchy 𝚺 0 θ) (j : ℕ),
          θ.Evalb (M := M) ![ORingStructure.numeral j, ORingStructure.numeral n] ↔
            θ.Evalb (M := ℕ) ![j, n] := fun θ hθ j ↦ by
        rw [← evalb_numeral_iff (M := M) hθ]
        simp [Matrix.fun_eq_vec_two]
      rcases numeral_lt_or_eq h0 hs v with h | ⟨j, -, rfl⟩
      · exact hv _ h ((e β hβ v).mpr hv')
      · exact Set.disjoint_left.mp hAB ((eA n).mpr ⟨j, (e α hα j).mp hw⟩) hn
    simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using key

/-- Substituting a numeral into a fixed formula is computable. -/
private theorem computable_subst_numeral (φ : ArithmeticSemisentence 1) :
    Computable fun n : ℕ ↦ (φ/[(n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) := by
  have hf : 𝚺₁-Function₁ fun n : ℕ ↦
      Bootstrapping.Arithmetic.substNumeral (V := ℕ) (⌜φ⌝ : ℕ) n := by definability
  refine Computable.encode_iff.1 ((computable_iff_sigma1.mpr hf).of_eq fun n ↦ ?_)
  rw [← Sentence.quote_eq_encode_nat]
  simp [Bootstrapping.Arithmetic.substNumeral, Sentence.quote_def, Semiformula.quote_def,
    Rewriting.emb_subst_eq_subst_coe₁]

/-! ### Theorems and refutable sentences -/

/-- **Inseparability passes along an interpretation of `𝗥₀`.** Let a computable map send the theorems of
`𝗥₀` into `X` and its refutable sentences into `Y`. If `X` and `Y` are disjoint, no program separates
them. The intended use is a consistent theory in another language that interprets `𝗥₀`. -/
public theorem computablyInseparable_of_interprets {α : Type*} [Primcodable α] {X Y : Set α}
    (hXY : Disjoint X Y) {g : ArithmeticSentence → α} (hg : Computable g)
    (hX : ∀ σ : ArithmeticSentence, 𝗥₀ ⊢ σ → g σ ∈ X)
    (hY : ∀ σ : ArithmeticSentence, 𝗥₀ ⊢ ∼σ → g σ ∈ Y) : X.ComputablyInseparable Y := by
  obtain ⟨A, B, hAre, hBre, hins⟩ := TauCeti.exists_computablyInseparable_rePred
  obtain ⟨φ, hφ⟩ := exists_formula_separating hAre hBre hins.disjoint
  obtain ⟨hA, hB⟩ := hφ 𝗥₀
  refine ⟨hXY, fun C hC hXC ↦ ?_⟩
  have hC' : ComputablePred fun n : ℕ ↦
      g (φ/[(n : ArithmeticSemiterm Empty 0)] : ArithmeticSentence) ∈ C :=
    ComputablePred.computable_of_manyOneReducible
      (ManyOneReducible.mk (· ∈ C) (hg.comp (computable_subst_numeral φ))) hC
  obtain ⟨n, hn, hnB⟩ := hins.inter_nonempty _ hC' fun n hn ↦ hXC (hX _ (hA n hn))
  exact ⟨_, hn, hY _ (hB n hnB)⟩

/-- **No program separates what a theory proves from what it refutes**, for a consistent extension of
`𝗥₀`. -/
public theorem computablyInseparable_provable_refutable (T : ArithmeticTheory) [𝗥₀ ⪯ T]
    [Entailment.Consistent T] :
    {σ : ArithmeticSentence | T ⊢ σ}.ComputablyInseparable {σ | T ⊢ ∼σ} :=
  computablyInseparable_of_interprets
    (Set.disjoint_left.2 fun σ hσ hn ↦
      Entailment.Consistent.not_bot (𝓢 := T) (by
        have hσ : T ⊢ σ := hσ
        have hn : T ⊢ ∼σ := hn
        cl_prover [hσ, hn]))
    Computable.id (fun _ h ↦ Entailment.WeakerThan.pbl h) (fun _ h ↦ Entailment.WeakerThan.pbl h)

section Verdicts

variable (T : ArithmeticTheory) [𝗥₀ ⪯ T] [Entailment.Consistent T] {v : ArithmeticSentence → Option Bool}

/-- **A computable system that is never wrong abstains on infinitely many theorems.** It never says no
on a theorem of `T` and never says yes on a sentence that `T` refutes. -/
public theorem infinite_abstain_provable (hv : Computable v)
    (hyes : ∀ σ, T ⊢ ∼σ → v σ ≠ some true) (hno : ∀ σ, T ⊢ σ → v σ ≠ some false) :
    {σ | T ⊢ σ ∧ v σ = none}.Infinite :=
  infinite_abstain_of_inseparable (computablyInseparable_provable_refutable T) hv hno hyes

/-- **And on infinitely many refutable sentences.** -/
public theorem infinite_abstain_refutable (hv : Computable v)
    (hyes : ∀ σ, T ⊢ ∼σ → v σ ≠ some true) (hno : ∀ σ, T ⊢ σ → v σ ≠ some false) :
    {σ | T ⊢ ∼σ ∧ v σ = none}.Infinite :=
  infinite_abstain_right_of_inseparable (computablyInseparable_provable_refutable T) hv hno hyes

end Verdicts

/-- **A decidable set needs no abstention.** If a program decides membership in `A`, then some
computable system answers every question about `A` correctly. For `A` the theorems of a decidable
theory, this is a system that never abstains. -/
public theorem exists_verdict_of_computablePred {α : Type*} [Primcodable α] {A : Set α}
    (hA : ComputablePred (· ∈ A)) :
    ∃ v : α → Option Bool, Computable v ∧ ∀ x, (x ∈ A → v x = some true) ∧
      (x ∉ A → v x = some false) := by
  obtain ⟨b, hb, e⟩ := ComputablePred.computable_iff.mp hA
  refine ⟨fun x ↦ some (b x), Computable.option_some.comp hb, fun x ↦ ?_⟩
  have hx : (x ∈ A) = (b x = true) := congrFun e x
  simp [hx]

end AISafetyAtlas.Verification.TheoryAbstention
