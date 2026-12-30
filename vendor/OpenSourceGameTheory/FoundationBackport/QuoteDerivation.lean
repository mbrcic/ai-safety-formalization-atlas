import Foundation.FirstOrder.Bootstrapping.Syntax.Proof.Coding

/-!
# The code of a derivation, rule by rule (backport)

From `FormalizedFormalLogic/Foundation` (Apache-2.0) at `58c76ac8b26cfda45d0d5430511750489d39b25a`, the lemmas `quote_cast` and `quote_closed` to `quote_cut` of
`Foundation/FirstOrder/Bootstrapping/Syntax/Proof/Coding.lean`, and `exp_nat_eq_two_pow` of `Foundation/FirstOrder/Arithmetic/Exponential/Exp.lean`. The revision that this repository pins does not have them yet. The root namespace is `LO` here and
`FFL` upstream. Delete this file when the pin moves.
-/

namespace LO.FirstOrder

namespace Arithmetic

lemma exp_nat_eq_two_pow (n : ℕ) : Exp.exp n = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => grind [exp_succ]

end Arithmetic

namespace Derivation2

open Arithmetic Bootstrapping

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
variable {L : Language} [L.DecidableEq] [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]

attribute [local simp] Semiformula.quote_def Semiterm.quote_def Sentence.quote_eq

variable {Γ Δ : Finset (Proposition L)} {φ ψ : Proposition L}

lemma quote_cast (d : T ⟹₂ Γ) (h : Γ = Δ) :
    (⌜Derivation2.cast d h⌝ : V) = ⌜d⌝ := by subst h; rfl

/-- The later form of `quote_def`. -/
private lemma quote_def' (d : T ⟹₂ Γ) : (⌜d⌝ : V) = (typedQuote V d).val := rfl

lemma quote_closed (h : φ ∈ Γ) (hn : ∼φ ∈ Γ) :
    (⌜closed (T := T) Γ φ h hn⌝ : V) = axL ⌜Γ⌝ ⌜φ⌝ := by
  simp [quote_def', typedQuote]

lemma quote_axm (σ : Sentence L) (hT : σ ∈ T) (hΓ : (σ : Proposition L) ∈ Γ) :
    (⌜axm (Γ := Γ) σ hT hΓ⌝ : V) = Bootstrapping.axm ⌜Γ⌝ ⌜σ⌝ := by
  simp [quote_def', typedQuote]

lemma quote_verum (h : ⊤ ∈ Γ) : (⌜verum (T := T) h⌝ : V) = verumIntro ⌜Γ⌝ := by
  simp [quote_def', typedQuote]

lemma quote_and (h : φ ⋏ ψ ∈ Γ) (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert ψ Γ) :
    (⌜and h d₁ d₂⌝ : V) = andIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def', typedQuote]

lemma quote_or (h : φ ⋎ ψ ∈ Γ) (d : T ⟹₂ insert φ (insert ψ Γ)) :
    (⌜or h d⌝ : V) = orIntro ⌜Γ⌝ ⌜φ⌝ ⌜ψ⌝ ⌜d⌝ := by
  simp [quote_def', typedQuote]

lemma quote_all {φ : Semiproposition L 1} (h : ∀¹ φ ∈ Γ)
    (d : T ⟹₂ insert (Rewriting.free φ) (Γ.image Rewriting.shift)) :
    (⌜all h d⌝ : V) = allIntro ⌜Γ⌝ ⌜φ⌝ ⌜d⌝ := by
  simp [quote_def', typedQuote]

lemma quote_exs {φ : Semiproposition L 1} (h : ∃¹ φ ∈ Γ) (t : SyntacticTerm L)
    (d : T ⟹₂ insert (φ/[t]) Γ) :
    (⌜exs h t d⌝ : V) = exsIntro ⌜Γ⌝ ⌜φ⌝ ⌜t⌝ ⌜d⌝ := by
  simp [quote_def', typedQuote]

lemma quote_wk (d : T ⟹₂ Δ) (ss : Δ ⊆ Γ) : (⌜wk d ss⌝ : V) = wkRule ⌜Γ⌝ ⌜d⌝ := by
  simp [quote_def', typedQuote]

lemma quote_shift (d : T ⟹₂ Γ) :
    (⌜shift d⌝ : V) = shiftRule ⌜Γ.image Rewriting.shift⌝ ⌜d⌝ := by
  simp [quote_def', typedQuote, ←setShift_typed_quote]

lemma quote_cut (d₁ : T ⟹₂ insert φ Γ) (d₂ : T ⟹₂ insert (∼φ) Γ) :
    (⌜cut d₁ d₂⌝ : V) = cutRule ⌜Γ⌝ ⌜φ⌝ ⌜d₁⌝ ⌜d₂⌝ := by
  simp [quote_def', typedQuote]

end Derivation2

end LO.FirstOrder
