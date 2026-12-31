module

public import AISafetyAtlas.Oversight.InheritedPowers

import Mathlib.Tactic

/-!
# Three agents in a chain, and what it takes to repair them

Agent 0 reads untrusted input and writes to agent 1, which holds private data and writes to agent 2, which can act outside.

* `chain_harm` -- each agent has one power, and harm is possible. `last_has_both`: the last agent inherits both.
* `chain_repair`, `chain_repair_meets` -- one filter between 0 and 1 repairs the chain, and it lies on every path.
* `chain_floor`, `chain_least` -- at price 1 for each fix nothing cheaper does.
* `two_layers` -- with a second filter, each leaking once in ten attacks, harm has a chance of at most 1 in 100.
* `order_matters` -- the same links can be harmless in one order of messages and not in another.
* `chain_strict` -- the filter also helps against attackers who choose what is sent on.
-/

namespace AISafetyAtlas.Examples.Oversight.InheritedPowers

open AISafetyAtlas.Oversight.InheritedPowers Finset MeasureTheory ProbabilityTheory

/-- 0 writes to 1, and 1 to 2. -/
@[expose] public def chain (x y : Fin 3) : Prop := (x, y) = (0, 1) ∨ (x, y) = (1, 2)

/-- Harm is possible although no agent has two powers. -/
public theorem chain_harm : Harm chain {0} {1} {2} ∅ := one_power.2.1

/-- The last agent inherits both powers. -/
public theorem last_has_both : Inherits chain {0} 2 ∧ Inherits chain {1} 2 := by
  by_contra h
  refine (inherited_rule chain {0} {1} {2}).2 (fun c hc => ?_) chain_harm
  rw [mem_singleton.1 hc]; exact h

/-- **One filter is enough**, for every group of outside agents: untrusted content stays at agent 0. -/
public theorem chain_filter {C : Finset (Fin 3)} : ¬ Harm chain {0} {1} C {.quarantine 0 1} := by
  refine (marks_iff chain {0} {1} C _).2 ⟨{0}, {1, 2}, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · rintro x y (h | h) hx <;> simp_all
  · simp
  · rintro x y (h | h) hx <;> simp_all
  · intro c _ h1 h2; simp_all

/-- The filter as a repair for the chain. -/
public theorem chain_repair : ¬ Harm chain {0} {1} {2} {.quarantine 0 1} := chain_filter

/-- So the filter lies on every path of the doubled graph. -/
public theorem chain_repair_meets {l : List (Fix (Fin 3))} (h : Path chain {0} {1} {2} .start l .stop) : .quarantine 0 1 ∈ l := by
  obtain ⟨f, hf, e⟩ := (cut_iff chain {0} {1} {2} _).1 chain_repair l h
  rwa [← mem_singleton.1 e]

private theorem the_path : Path chain {0} {1} {2} .start [.noA 0, .quarantine 0 1, .quarantine 1 2, .noC 2, .strip 1 2, .noB 1] .stop :=
  .cons (.reads (by simp)) (.cons (.along (.inl rfl)) (.cons (.along (.inr rfl)) (.cons (.acts (by simp)) (.cons (.back (.inr rfl)) (.cons (.holds (by simp)) (.nil _))))))

/-- **Nothing cheaper than 1 repairs the chain**, if each fix costs 1. -/
public theorem chain_floor {F : Finset (Fix (Fin 3))} (h : ¬ Harm chain {0} {1} {2} F) : 1 ≤ ∑ f ∈ F, (fun _ => (1 : ℝ)) f := by
  have := flow_bound (price := fun _ => (1 : ℝ)) (univ : Finset Unit) (l := fun _ => [.noA 0, .quarantine 0 1, .quarantine 1 2, .noC 2, .strip 1 2, .noB 1]) (w := fun _ => 1)
    (fun _ _ => the_path) (fun _ _ => zero_le_one) (fun f => by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (card_le_univ _)) h
  simpa using this

/-- To repair for each outside agent alone gives a repair for the chain, at the least cost since there is only one. -/
public theorem chain_least : ∀ G, ¬ Harm chain {0} {1} {2} G → ∑ f ∈ ({2} : Finset (Fin 3)).biUnion (fun _ => {Fix.quarantine 0 1}), (fun _ => (1 : ℝ)) f ≤ #({2} : Finset (Fin 3)) * ∑ f ∈ G, (fun _ => (1 : ℝ)) f :=
  (AISafetyAtlas.Oversight.InheritedPowers.one_by_one (C := {2}) (price := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (F := fun _ => {.quarantine 0 1}) (fun _ _ => chain_filter) fun c hc G hG => by
    rw [mem_singleton.1 hc] at hG
    simpa using chain_floor hG).2

/-- Ten outside agents behind one hub: repairs one by one cost 10, one fix at the hub costs 2. -/
public theorem ten_behind_a_hub : ∃ (link : Option (Fin 10) → Option (Fin 10) → Prop) (A B C : Finset (Option (Fin 10))) (price : Fix (Option (Fin 10)) → ℝ) (F : Option (Fin 10) → Finset (Fix (Option (Fin 10)))),
    ∑ f ∈ C.biUnion F, price f = (10 : ℕ) ∧ ∃ G, ¬ Harm link A B C G ∧ ∑ f ∈ G, price f = 2 := by
  obtain ⟨link, A, B, C, price, F, -, -, -, h, G, hG⟩ := hub 10 (q := 2) (by norm_num)
  exact ⟨link, A, B, C, price, F, h, G, hG⟩

/-- **One removed link against filters.** In the example of the module the removal costs 1 and each repair by filters 2. By the bound a cut costs at most twice the removal. -/
public theorem removal_against_filters : ∃ link : Fin 4 → Fin 4 → Prop, (∀ F, ¬ Harm link {0, 3} {0, 2} {2, 3} F → 2 ≤ #F) ∧
    ∃ F', ¬ Harm link {0, 3} {0, 2} {2, 3} F' ∧ ∑ f ∈ F', cheaper (fun _ => (1 : ℝ)) (fun _ _ => 1) f ≤ 2 := by
  obtain ⟨link, h1, h2⟩ := removal_example
  obtain ⟨F', h3, h4⟩ := removal_twice (price := fun _ => (1 : ℝ)) (cut := fun _ _ => 1) (fun _ => zero_le_one) (fun _ _ => zero_le_one) h2
  exact ⟨link, h1, F', h3, by simpa using h4⟩

/-- For the chain a repair with removals costs at most 1. -/
public theorem chain_with_removals : ∃ F D, ¬ Harm (without chain D) {0} {1} {2} F ∧ ∑ f ∈ F, (fun _ => (1 : ℝ)) f + ∑ d ∈ D, (fun _ _ => (1 : ℝ)) d.1 d.2 ≤ 1 := by
  obtain ⟨F, D, h1, h2⟩ := removal_back (price := fun _ => (1 : ℝ)) (cut := fun _ _ => 1) (fun _ _ => zero_le_one) chain_repair
  exact ⟨F, D, h1, h2.trans (by simp [cheaper])⟩

/-- A triangle needs two vertices to touch all edges, so in the system for the triangle no repair costs less than 2. -/
public theorem triangle_system : ∃ (link : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 ⊕ Fin 3 → Prop) (A B C : Finset (Fin 3 ⊕ Fin 3 ⊕ Fin 3)) (price : Fix (Fin 3 ⊕ Fin 3 ⊕ Fin 3) → ℝ) (cut : Fin 3 ⊕ Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 ⊕ Fin 3 → ℝ),
    ∀ F D, ¬ Harm (without link D) A B C F → 2 ≤ ∑ f ∈ F, price f + ∑ d ∈ D, cut d.1 d.2 := by
  obtain ⟨link, A, B, C, price, cut, -, -, h⟩ := as_hard_as_cover (![(0, 1), (1, 2), (2, 0)] : Fin 3 → Fin 3 × Fin 3) (by decide)
  refine ⟨link, A, B, C, price, cut, fun F D hF => ?_⟩
  by_contra! lt
  obtain ⟨S, hS, all⟩ := (h 1 (by simp)).1 ⟨F, D, hF, by push_cast; linarith⟩
  revert S; decide

/-- **The filter also works if an attacker steers the agent that reads the mail** and chooses what it sends on, since all three agents can send towards the outside and none gets both. It does not
cover plain data that pass the filter and decide what the second agent looks up. -/
public theorem chain_strict : ¬ StrictHarm chain {0} {1} {2} {.quarantine 0 1} :=
  strict_cut (C' := univ) (fun v _ => mem_univ v) (by simp) chain_filter

/-- If the last agent no longer acts outside, nothing else is needed. -/
public theorem chain_switched_off : ¬ StrictHarm chain {0} {1} {2} (∅ ∪ ({2} : Finset (Fin 3)).image .noC) :=
  strict_cut_off (C' := ∅) (fun v ⟨c, hc, hk, _⟩ => absurd hc hk) (by simp) fun ⟨c, hc, _⟩ => absurd hc (notMem_empty c)

/-- **One of two outside agents is switched off, and the other one keeps its power.** Agent 0 reads mail and writes to 2, agent 1 has the private data and writes to 2 and 3. Agent 2 gets both and may no
longer act outside. Agent 3 still may, and needs no filter. -/
public theorem one_switched_off : ¬ StrictHarm (V := Fin 4) (fun x y => (x, y) = (0, 2) ∨ (x, y) = (1, 2) ∨ (x, y) = (1, 3)) {0} {1} {2, 3} (∅ ∪ ({2} : Finset (Fin 4)).image .noC) := by
  have reach : ∀ v : Fin 4, Relation.ReflTransGen (fun x y : Fin 4 => (x, y) = (0, 2) ∨ (x, y) = (1, 2) ∨ (x, y) = (1, 3)) v 3 → v ∈ ({1, 3} : Finset (Fin 4)) := by
    intro v r
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => decide
    | @head a b h _ ih => exact (by decide : ∀ a b : Fin 4, ((a, b) = (0, 2) ∨ (a, b) = (1, 2) ∨ (a, b) = (1, 3)) → b ∈ ({1, 3} : Finset (Fin 4)) → a ∈ ({1, 3} : Finset (Fin 4))) a b h ih
  refine strict_cut_off (C' := {1, 3}) (fun v ⟨c, hc, hk, r⟩ => ?_) (by simp) ?_
  · obtain rfl := (by decide : ∀ c : Fin 4, c ∈ ({2, 3} : Finset (Fin 4)) → c ∉ ({2} : Finset (Fin 4)) → c = 3) c hc hk
    exact reach v r
  · exact (marks_iff _ _ _ _ _).2 ⟨{0, 2}, {1, 2, 3}, by simp, by simp only [Prod.mk.injEq]; rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h <;> simp_all, by simp,
      by simp only [Prod.mk.injEq]; rintro x y (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) h <;> simp_all, by simp⟩

/-- **A known order can be safe where the rule warns**: agent 0 reads untrusted input, 1 holds private data, 2 acts outside. If 1 wrote to 0 only after 0 wrote to 2, nothing private is at 2. -/
public theorem order_matters : Harm (V := Fin 3) (fun x y => (x, y) = (0, 2) ∨ (x, y) = (1, 0)) {0} {1} {2} ∅ ∧
    (2 : Fin 3) ∉ After (fun _ _ => False) {1} [(1, 0), (0, 2)] ∧ (2 : Fin 3) ∈ After (fun _ _ => False) {1} [(0, 2), (1, 0)] := by
  exact ⟨(harm_iff_order _ _ _ _ _).2 ⟨[(0, 2), (1, 0)], by simp, 2, by simp, by simp, by simp [After], by simp [After]⟩, by simp [After], by simp [After]⟩
/-- Without private data there is no harm of this kind. -/
public theorem no_data_no_strict_harm : ¬ StrictHarm chain {0} ∅ {2} ∅ := strict_safe fun v _ h => by
  obtain ⟨b, hb, -⟩ := h.2
  exact absurd hb (notMem_empty b)

/-- For the strict form the fix that takes C away must be left out. -/
public theorem strict_leaves_out : ∃ (link : Fin 2 → Fin 2 → Prop) (F : Finset (Fix (Fin 2))), StrictHarm link {0} {0} {0, 1} F := by
  obtain ⟨link, F, -, h⟩ := strict_needs
  exact ⟨link, F, h⟩

/-- One filter on every path is one layer. -/
public theorem chain_layer : ∃ K : Fin 1 → Finset (Fix (Fin 3)), ∀ j, K j ⊆ {.quarantine 0 1} ∧ ¬ Harm chain {0} {1} {2} (K j) := by
  obtain ⟨K, h, -⟩ := layers (d := 1) (F := {Fix.quarantine 0 1}) fun l hl => List.countP_pos_iff.2 ⟨_, chain_repair_meets hl, by simp⟩
  exact ⟨K, h⟩

private theorem second : ¬ Harm chain {0} {1} {2} {.noC 2} := by
  rintro ⟨c, hc, h, -⟩
  rw [mem_singleton.1 hc] at h
  exact h (mem_singleton_self _)

/-- **Two layers that leak once in ten attacks each**, independently: harm has a chance of at most 1 in 100. -/
public theorem two_layers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {holds : Fix (Fin 3) → Ω → Bool} (meas : ∀ f, Measurable (holds f)) (ind : iIndepFun holds μ)
    (rare : ∀ f, μ.real {ω | holds f ω = false} ≤ 1 / 10) :
    μ.real {ω | Harm chain {0} {1} {2} (({.quarantine 0 1, .noC 2} : Finset (Fix (Fin 3))).filter fun f => holds f ω = true)} ≤ 1 / 100 := by
  refine (leaks (K := ![{.quarantine 0 1}, {.noC 2}]) (leak := fun _ => 1 / 10) (fun j => ?_) (fun i j ij => ?_) meas ind (fun _ => by norm_num) fun f _ => rare f).trans ?_
  · fin_cases j
    · exact ⟨by simp, chain_repair⟩
    · exact ⟨by simp, second⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · norm_num [Fin.prod_univ_two]

end AISafetyAtlas.Examples.Oversight.InheritedPowers
