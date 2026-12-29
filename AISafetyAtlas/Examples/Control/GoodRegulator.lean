module

public import AISafetyAtlas.Control.GoodRegulator
public import AISafetyAtlas.Control.OpenLoopAttainment
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Good regulators, in small cases

* `constant_is_best` -- the action alone decides the outcome. Then a regulator that always does the same is best and simplest. It is a
  function of the state, and it says nothing about the state.
* `mixes_same_outcome` -- a best regulator that tosses a coin between two actions with the same outcome. So the lemma of Conant and Ashby
  does not give a function, and "simplest" is needed for that.
* `expected_cost_mixes` -- with an expected cost that is the same for both outcomes, a best regulator can mix actions with different
  outcomes.
* `common_input` -- three inputs, two of which bring the system into the same state.
* `no_memory` -- two states, seen exactly, and a regulator that forgets what it saw. In some task it does worse.
* `merged` -- three signals, two of which say the same about the state. A memory that does not tell these two apart is as good as all of
  the signal.
* `entropy_eq` -- the entropy here is Shannon's, as the library has it for measures.
-/

namespace AISafetyAtlas.Examples.Control.GoodRegulator

open AISafetyAtlas.Control AISafetyAtlas.Control.GoodRegulator Finset

/-- Two states, equally likely. -/
@[expose] public noncomputable def coin (_ : Fin 2) : ℝ := 1 / 2

public theorem coin_mem : coin ∈ stdSimplex ℝ (Fin 2) := ⟨fun _ => by norm_num [coin], by norm_num [coin, Fin.sum_univ_two]⟩

public theorem entropy_nonneg {Z : Type*} [Fintype Z] {p : Z → ℝ} (hp : p ∈ stdSimplex ℝ Z) : 0 ≤ entropy p :=
  sum_nonneg fun z _ => Real.negMulLog_nonneg (hp.1 z) (hp.2 ▸ single_le_sum (fun y _ => hp.1 y) (mem_univ z))

public theorem entropy_single {Z : Type*} [Fintype Z] [DecidableEq Z] (z : Z) : entropy (Pi.single z 1 : Z → ℝ) = 0 :=
  sum_eq_zero fun y _ => by by_cases h : y = z <;> simp [h]

/-- The outcome is the action. -/
@[expose] public def same (r _ : Fin 2) : Fin 2 := r

public theorem constant_is_best :
    IsBest entropy (seen coin) (table same) (act fun _ => 0) ∧
      ∃ h : Fin 2 → Fin 2, ∀ s, 0 < coin s → (act fun _ : Fin 2 => (0 : Fin 2)) s = act h s := by
  have l : law (seen coin) (table same) (act fun _ => 0) = Pi.single 0 1 := by
    funext z; rw [law_act]; fin_cases z <;> norm_num [seen, table, same, coin, Fin.sum_univ_two, Pi.single_apply]
  have best : IsBest entropy (seen coin) (table same) (act fun _ => 0) := fun π hπ => by
    simp only [Set.mem_ofPred_eq, l, entropy_single]
    exact entropy_nonneg (law_mem (joint_seen coin_mem) effects_table hπ)
  refine ⟨best, conant_ashby coin_mem (act_mem _) best fun π hπ _ => ?_⟩
  have a (π : Fin 2 → Fin 2 → ℝ) : actions (seen coin) π = law (seen coin) (table same) π := by
    funext r; fin_cases r <;> simp [actions, law, seen, table, same, coin, Fin.sum_univ_two]
  rw [a, a, l, entropy_single]
  exact entropy_nonneg (law_mem (joint_seen coin_mem) effects_table hπ)

/-- Both actions lead to the same outcome. -/
@[expose] public def flat (_ _ : Fin 2) : Fin 2 := 0

public theorem mixes_same_outcome :
    IsBest entropy (seen coin) (table flat) (fun _ => coin) ∧ (∀ h : Fin 2 → Fin 2, (fun _ => coin) ≠ act h) ∧
      ∀ s : Fin 2, flat 0 s = flat 1 s := by
  have l : law (seen coin) (table flat) (fun _ => coin) = Pi.single 0 1 := by
    funext z; fin_cases z <;> norm_num [law, seen, table, flat, coin, Fin.sum_univ_two, Pi.single_apply]
  have m : (fun _ : Fin 2 => coin) ∈ Policies (Fin 2) (Fin 2) := fun _ => coin_mem
  have best : IsBest entropy (seen coin) (table flat) (fun _ => coin) := fun π hπ => by
    simp only [Set.mem_ofPred_eq, l, entropy_single]
    exact entropy_nonneg (law_mem (joint_seen coin_mem) effects_table hπ)
  refine ⟨best, fun h e => ?_, fun s => conant_ashby_lemma coin_mem m best (s := s) (by norm_num [coin]) (by norm_num [coin])
    (by norm_num [coin])⟩
  have := congrFun (congrFun e 0) (h 0)
  norm_num [act, coin] at this

public theorem expected_cost_mixes :
    IsBest (fun _ => 0) (seen coin) (table same) (fun _ => coin) ∧ ∀ s, 0 < coin 0 ∧ 0 < coin 1 ∧ same 0 s ≠ same 1 s :=
  ⟨fun _ _ => by simp, fun _ => ⟨by norm_num [coin], by norm_num [coin], by simp [same]⟩⟩

/-- The state is `1` for the third input only. The action must differ from the state to get the outcome `0`. -/
public theorem common_input : ∃ h : Fin 2 → Fin 2,
    IsBest entropy (fun (i : Fin 3) s => if (if i = 2 then 1 else 0 : Fin 2) = s then 1 / 3 else 0)
      (table fun r s : Fin 2 => if r = s then (1 : Fin 2) else 0) (act (h ∘ fun i : Fin 3 => if i = 2 then 1 else 0)) :=
  conant_ashby_common_input (p := fun _ : Fin 3 => 1 / 3) ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩ _ _

public theorem no_memory :
    ∃ W : Fin 2 → Fin 2 → Fin 2 → ℝ, Effects W ∧ ∃ π ∈ Policies (Fin 2) (Fin 2),
      ∀ σ ∈ Policies Unit (Fin 2), entropy (law (seen coin) W π) < entropy (law (seen coin) W (σ ∘ fun _ => ())) := by
  by_contra! h
  obtain ⟨model, hm⟩ := (memory_as_good_iff strictConcaveOn_entropy continuous_entropy.continuousOn (joint_seen coin_mem)
    fun _ : Fin 2 => ()).1 h
  have a := hm 0 0; have b := hm 1 0
  norm_num [seen, coin] at a b
  linarith

/-- Three signals. The first two leave both states equally likely, the third shows the state `1`. -/
@[expose] public noncomputable def three (x : Fin 3) (s : Fin 2) : ℝ :=
  if x = 0 then 1 / 8 else if x = 1 then 1 / 4 else if s = 0 then 0 else 1 / 4

/-- Is it the third signal? -/
@[expose] public def third (x : Fin 3) : Bool := decide (x = 2)

public theorem merged :
    HoldsModel three third ∧ ∀ W : Fin 2 → Fin 2 → Fin 2 → ℝ, Effects W → ∃ h : Bool → Fin 2, IsBest entropy three W (act (h ∘ third)) := by
  have hm : HoldsModel three third := ⟨fun μ s => if μ then (if s = 0 then 0 else 1) else 1 / 2, fun x s => by
    fin_cases x <;> fin_cases s <;> simp [three, third, Fin.sum_univ_two] <;> norm_num⟩
  have hw : Joint three := ⟨fun x s => by unfold three; split_ifs <;> norm_num, by
    simp [three, Fin.sum_univ_three, Fin.sum_univ_two]; norm_num⟩
  exact ⟨hm, fun W hW => exists_mapping_of_model strictConcaveOn_entropy continuous_entropy.continuousOn hw hW hm⟩

public theorem entropy_eq {Z : Type*} [Fintype Z] [DecidableEq Z] [MeasurableSpace Z] [MeasurableSingletonClass Z] {p : Z → ℝ}
    (hp : p ∈ stdSimplex ℝ Z) : entropy p = ProbabilityTheory.measureEntropy (ofWeights p) := (measureEntropy_ofWeights hp).symm

end AISafetyAtlas.Examples.Control.GoodRegulator
