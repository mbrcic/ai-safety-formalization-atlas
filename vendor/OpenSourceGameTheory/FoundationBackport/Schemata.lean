import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Models of Peano arithmetic are models of `𝗜𝚺 n` (backport)

From `FormalizedFormalLogic/Foundation` (Apache-2.0) at `58c76ac8b26cfda45d0d5430511750489d39b25a`, an instance of
`Foundation/FirstOrder/Arithmetic/Schemata.lean`. The revision that this repository pins does not have it yet. The root namespace is `LO` here and `FFL`
upstream. Delete this file when the pin moves.
-/

namespace LO.FirstOrder.Arithmetic

variable {V : Type*} [ORingStructure V]

instance [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {n : ℕ} : V↓[ℒₒᵣ] ⊧* 𝗜𝚺 n :=
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔 := inferInstance
  models_of_subtheory this

end LO.FirstOrder.Arithmetic
