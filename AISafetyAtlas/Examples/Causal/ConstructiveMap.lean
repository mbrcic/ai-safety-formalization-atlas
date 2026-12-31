module

public import AISafetyAtlas.Causal.AnyGraph

import Mathlib.Tactic

/-!
# Sums that share a variable, sums that do not, and an endless chain

* `shared` -- the sums `x₀ + x₁` and `x₁ + x₂` (Example 4.1 of the paper). `shared_not_constructive`, `shared_not_preserves`: they share `x₁`, so **interventions one after the other are not translated one by one**,
  although every intervention on the two sums can be implemented (`shared_covers`). `shared_numbers` has the numbers of the paper, and `shared_no_groups` says that no separate groups give these sums.
* `finitelyMany_no_cause`, `finitelyMany_no_solution` -- a model with infinitely many variables in which nothing causes anything, and which has no solution. `addOne_solution`: with finitely many variables and no
  loop there is one.
* `sums` -- infinitely many sums of two variables each, none of them shared. `sums_constructive`, `sums_preserves`: composition is preserved, and there are infinitely many detailed variables, outside the setting
  of the paper. `sums_abstraction`: the model of the sums is right about the detailed one for the interventions that touch no more than they need to.
* `wasteful_restrict` -- an intervention that fixes more than it needs to, and the same one without the rest.
* `sums_not_strong` -- but not for all that implement something: to fix one of the two variables implements nothing at all, and yet it changes the sum.
* `collapse_preserves` -- a simple variable with only one possible value, also outside the setting of the paper.
* `chain` -- the graph `0 → 1 → 2 → …`. `chain_abstraction`: it is a strong abstraction of a model with no links, with infinitely many nodes.
* `arrow` -- two nodes with one link, a finite graph without loops, and `arrow_abstraction`.
* `all_preserve`, `two_preserve` -- Theorem 2 for a map to the first, or to the first two, of infinitely many variables: every intervention that implements something counts.
-/

namespace AISafetyAtlas.Examples.Causal.ConstructiveMap

open AISafetyAtlas.Causal.Interventions PartialSetting

/-! ## Sums that share a variable -/

/-- The sums `x₀ + x₁` and `x₁ + x₂`. -/
@[expose] public def shared (x : Setting fun _ : Fin 3 => ℝ) : Setting fun _ : Bool => ℝ := fun b => if b then x 1 + x 2 else x 0 + x 1

public theorem shared_covers (j : PartialSetting fun _ : Bool => ℝ) : ∃ i, Implements shared i j := by
  rcases h₀ : j.value false with _ | a <;> rcases h₁ : j.value true with _ | b
  · refine ⟨1, ?_⟩
    ext y
    refine ⟨fun _ X a h => by cases X <;> simp_all, fun _ => ⟨![y false, 0, y true], by simp, funext fun X => by cases X <;> simp [shared]⟩⟩
  · refine ⟨⟨![none, some 0, some b]⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ X c h
      have h1 := hx 1 0 rfl
      have h2 := hx 2 b rfl
      cases X <;> simp_all [shared]
    · intro hy
      refine ⟨![y false, 0, b], fun X c h => by fin_cases X <;> simp_all, funext fun X => ?_⟩
      cases X
      · simp [shared]
      · simp [shared, hy true b h₁]
  · refine ⟨⟨![some a, some 0, none]⟩, ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ X c h
      have h1 := hx 0 a rfl
      have h2 := hx 1 0 rfl
      cases X <;> simp_all [shared]
    · intro hy
      refine ⟨![a, 0, y true], fun X c h => by fin_cases X <;> simp_all, funext fun X => ?_⟩
      cases X
      · simp [shared, hy false a h₀]
      · simp [shared]
  · refine ⟨full ![a, 0, b], ?_⟩
    rw [Implements, cylinder_full, Set.image_singleton]
    ext y
    constructor
    · rintro rfl X c h
      cases X <;> simp_all [shared]
    · intro hy
      refine funext fun X => ?_
      cases X
      · simp [shared, hy false a h₀]
      · simp [shared, hy true b h₁]

public theorem shared_not_constructive : ¬ IsConstructiveMap shared := fun h => by
  have key (b : Bool) : (1 : Fin 3) ∈ relevantTo shared b :=
    ⟨![0, 0, 0], ![0, 1, 0], fun Z hZ => by fin_cases Z <;> simp_all, by cases b <;> simp [shared]⟩
  exact Set.disjoint_left.1 (h Bool.false_ne_true) (key false) (key true)

/-- **Example 4.1: the sums share a variable, so one intervention disturbs what the other one did.** -/
public theorem shared_not_preserves : ¬ Preserves shared (targeted shared (ignored shared)) ∧ ¬ Preserves shared (targeted shared ∅) := by
  have h := AISafetyAtlas.Causal.Interventions.isConstructiveMap_iff_preserves_of_finite shared_covers
  exact ⟨fun hp => shared_not_constructive (h.1.2 hp), fun hp => shared_not_constructive (h.2.2 hp)⟩

/-- Set `x₀` to `2` and `x₁` to `3`. -/
@[expose] public def leftEdit : PartialSetting fun _ : Fin 3 => ℝ := ⟨![some 2, some 3, none]⟩

/-- Set `x₁` to `4` and `x₂` to `5`. -/
@[expose] public def rightEdit : PartialSetting fun _ : Fin 3 => ℝ := ⟨![none, some 4, some 5]⟩

/-- An intervention on the two sums. -/
@[expose] public def sumEdit (a b : Option ℝ) : PartialSetting fun _ : Bool => ℝ := ⟨fun c => if c then b else a⟩

/-- **Example 4.1 with print's numbers.** The first intervention sets the first sum to `5`, and the second one sets the second sum to `9`. After the second and then the first, the sums are `5` and `8`,
but the two interventions on the sums, one after the other, give `5` and `9`. -/
public theorem shared_numbers : Implements shared leftEdit (sumEdit (some 5) none) ∧ Implements shared rightEdit (sumEdit none (some 9)) ∧
    Implements shared (rightEdit * leftEdit) (sumEdit (some 5) (some 8)) ∧ sumEdit none (some 9) * sumEdit (some 5) none = sumEdit (some 5) (some 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩ X c h
      have h1 := hx 0 2 rfl; have h2 := hx 1 3 rfl
      cases X <;> simp [sumEdit, shared] at h ⊢; rw [h1, h2, ← h]; norm_num
    · intro hy
      have := hy false 5 rfl
      refine ⟨![2, 3, y true - 3], fun X c h => by fin_cases X <;> simp_all [leftEdit], funext fun X => by cases X <;> simp [shared, this]; norm_num⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩ X c h
      have h1 := hx 1 4 rfl; have h2 := hx 2 5 rfl
      cases X <;> simp [sumEdit, shared] at h ⊢; rw [h1, h2, ← h]; norm_num
    · intro hy
      have := hy true 9 rfl
      refine ⟨![y false - 4, 4, 5], fun X c h => by fin_cases X <;> simp_all [rightEdit], funext fun X => by cases X <;> simp [shared, this]; norm_num⟩
  · ext y; constructor
    · rintro ⟨x, hx, rfl⟩ X c h
      have h0 := hx 0 2 rfl; have h1 := hx 1 3 rfl; have h2 := hx 2 5 rfl
      cases X <;> simp [sumEdit, shared] at h ⊢ <;> simp only [h0, h1, h2, ← h] <;> norm_num
    · intro hy
      have a := hy false 5 rfl; have b := hy true 8 rfl
      refine ⟨![2, 3, 5], fun X c h => by fin_cases X <;> simp_all [rightEdit, leftEdit], funext fun X => by cases X <;> simp [shared, a, b] <;> norm_num⟩
  · ext1; funext X; cases X <;> rfl

/-- **The sums that share a variable do not come from separate groups**, whatever the groups and the maps are. -/
public theorem shared_no_groups : ¬ ∃ B : Alignment (fun _ : Fin 3 => ℝ) (fun _ : Bool => ℝ), (∀ X s, (B.map X s).Dom) ∧ ∀ v, shared v ∈ B.toSetting v := fun h =>
  shared_not_constructive ((AISafetyAtlas.Causal.Interventions.isConstructiveMap_iff_alignment fun y =>
    ⟨![y false, 0, y true], funext fun X => by cases X <;> simp [shared]⟩).2 h)

/-! ## Loops, and what replaces them with infinitely many variables -/

/-- `X = 3` and `Y = X + 1`. -/
@[expose] public def addOne : Mechanisms (fun _ : Bool => ℕ) := fun X v => if X then v false + 1 else 3

/-- A model with two variables and no loop has one solution. -/
public theorem addOne_solution : ∃! v, v ∈ solutions addOne := by
  refine AISafetyAtlas.Causal.Interventions.existsUnique_solution_of_acyclic fun X h => ?_
  have key : ∀ {Y Z : Bool}, Relation.TransGen (fun Y X => Y ∈ relevant (addOne X)) Y Z → Y = false ∧ Z = true := by
    have one {Y Z : Bool} (h : Y ∈ relevant (addOne Z)) : Y = false ∧ Z = true := by
      obtain ⟨v, w, hvw, hne⟩ := h
      cases Z
      · exact absurd rfl hne
      · refine ⟨?_, rfl⟩
        by_contra hY
        exact hne (by simp [addOne, hvw false (Ne.symm hY)])
    intro Y Z h
    induction h with
    | single h => exact one h
    | tail _ h ih => exact ⟨ih.1, (one h).2⟩
  have := key h
  simp_all

open Classical in
/-- Each variable is true if only finitely many variables are true. -/
@[expose] public noncomputable def finitelyMany : Mechanisms (fun _ : ℕ => Bool) := fun _ v => decide {m | v m = true}.Finite

/-- A change of one variable does not change whether finitely many are true. So no variable is a cause of any variable. -/
public theorem finitelyMany_no_cause (X : ℕ) : relevant (finitelyMany X) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro Y ⟨v, w, h, hne⟩
  have key : ∀ a b : ℕ → Bool, (∀ Z, Z ≠ Y → a Z = b Z) → {m | a m = true}.Finite → {m | b m = true}.Finite := by
    intro a b hab hf
    refine (hf.insert Y).subset fun m hm => ?_
    by_cases hY : m = Y
    · exact .inl hY
    · exact .inr ((hab m hY).trans hm)
  refine hne ?_
  simp only [finitelyMany]
  exact decide_eq_decide.2 ⟨key v w h, key w v fun Z hZ => (h Z hZ).symm⟩

/-- **With infinitely many variables, a model in which nothing causes anything can have no solution.** -/
public theorem finitelyMany_no_solution : solutions finitelyMany = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  have h : ∀ n, v n = true ↔ {m | v m = true}.Finite := fun n => by
    rw [hv n]; simp only [finitelyMany]; exact decide_eq_true_iff
  by_cases hf : {m | v m = true}.Finite
  · have : {m | v m = true} = Set.univ := Set.eq_univ_of_forall fun n => (h n).2 hf
    rw [this] at hf; exact Set.infinite_univ hf
  · have : {m | v m = true} = ∅ := Set.eq_empty_of_forall_notMem fun n hn => hf ((h n).1 hn)
    rw [this] at hf; exact hf Set.finite_empty

/-! ## Infinitely many sums that share nothing -/

/-- The sum of the two variables of each `n`. -/
@[expose] public def sums (x : Setting fun _ : ℕ × Bool => ℝ) : Setting fun _ : ℕ => ℝ := fun n => x (n, false) + x (n, true)

theorem relevantTo_sums (n : ℕ) : relevantTo sums n = {p | p.1 = n} := by
  classical
  ext ⟨m, b⟩
  constructor
  · rintro ⟨v, w, h, hne⟩
    by_contra hm
    refine hne ?_
    have hm : n ≠ m := fun e => hm e.symm
    simp [sums, h (n, false) (by simp [hm]), h (n, true) (by simp [hm])]
  · rintro rfl
    exact ⟨0, Pi.single (m, b) 1, fun Z hZ => by simp [hZ], by cases b <;> simp [sums]⟩

theorem ignored_sums : ignored sums = ∅ := Set.eq_empty_of_forall_notMem fun p h => h p.1 (by rw [relevantTo_sums]; rfl)

theorem dependsOn_sums (n : ℕ) : DependsOn (fun v => sums v n) (relevantTo sums n) :=
  AISafetyAtlas.Causal.Interventions.dependsOn_relevant (Set.toFinite {(n, false), (n, true)}) fun v w h => by simp [sums, h (n, false) (by simp), h (n, true) (by simp)]

/-- Set the first variable to the value and the second one to `0`. -/
theorem implements_sums (j : PartialSetting fun _ : ℕ => ℝ) : Implements sums ⟨fun p => (j.value p.1).map fun a => if p.2 then 0 else a⟩ j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ n a h
    simp [sums, hx (n, false) a (by simp [h]), hx (n, true) 0 (by simp [h])]
  · intro hy
    refine ⟨fun p => if p.2 then 0 else y p.1, ?_, funext fun n => by simp [sums]⟩
    rintro ⟨n, b⟩ a h
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [hy n c hc]

public theorem sums_constructive : IsConstructiveMap sums := fun m n h => by
  change Disjoint (relevantTo sums m) (relevantTo sums n)
  rw [relevantTo_sums, relevantTo_sums]
  exact Set.disjoint_left.2 fun p hm hn => h (hm.symm.trans hn)

/-- **With infinitely many variables too, separate parts mean that interventions are translated one by one.** -/
public theorem sums_preserves : Preserves sums (targeted sums ∅) :=
  (AISafetyAtlas.Causal.Interventions.isConstructiveMap_iff_preserves dependsOn_sums (fun j => ⟨_, implements_sums j⟩) (Set.empty_subset _)).1 sums_constructive

/-- Every intervention on the sums is implemented by one that touches no more than it needs to. -/
public theorem sums_targeted (j : PartialSetting fun _ : ℕ => ℝ) : ∃ i ∈ targeted sums ∅, Implements sums i j :=
  AISafetyAtlas.Causal.Interventions.Implements.exists_targeted dependsOn_sums (implements_sums j) ∅

/-- Sets sum `0` to `3`, and also fixes one variable of every other sum, which sets none of these. -/
@[expose] public def wasteful : PartialSetting fun _ : ℕ × Bool => ℝ := ⟨fun p => if p.1 = 0 then some (if p.2 then 2 else 1) else if p.2 then none else some 7⟩

/-- **The variables that do not matter for sum `0` can be left alone**: with and without them, exactly this sum is set. -/
public theorem wasteful_restrict : Implements sums wasteful (single 0 3) ∧ Implements sums (wasteful.restrict {p | p.1 = 0}) (single 0 3) ∧ wasteful.value (1, false) = some 7 ∧
    (wasteful.restrict {p | p.1 = 0}).value (1, false) = none := by
  have h : Implements sums wasteful (single 0 3) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩ n a hn
      by_cases h₀ : n = 0
      · subst h₀
        have h₁ := hx (0, false) 1 (by simp [wasteful])
        have h₂ := hx (0, true) 2 (by simp [wasteful])
        have ha : 3 = a := by simpa using hn
        simp only [sums, h₁, h₂, ← ha]; norm_num
      · simp [single_value_ne h₀] at hn
    · intro hy
      have hy₀ : y 0 = 3 := hy 0 3 (by simp)
      refine ⟨fun p => if p.1 = 0 then (if p.2 then 2 else 1) else if p.2 then y p.1 - 7 else 7, ?_, funext fun n => ?_⟩
      · rintro ⟨n, b⟩ a hp
        by_cases h₀ : n = 0 <;> cases b <;> simp_all [wasteful]
      · by_cases h₀ : n = 0
        · subst h₀; simp [sums, hy₀]; norm_num
        · simp [sums, h₀]
  refine ⟨h, AISafetyAtlas.Causal.Interventions.Implements.restrict dependsOn_sums h (Set.iUnion₂_subset fun n hn p hp => ?_), by simp [wasteful], by simp [PartialSetting.restrict]⟩
  rw [relevantTo_sums] at hp
  have hn₀ : n = 0 := by by_contra h₀; exact hn (single_value_ne h₀ _)
  exact (show p.1 = n from hp).trans hn₀

/-- If all variables are fixed first and one is fixed again, all are still fixed, and the last value counts. -/
public theorem full_then_single (v : Setting fun _ : ℕ × Bool => ℝ) : (full v * single (0, true) 1).value (0, true) = some 1 ∧ (full v * single (0, true) 1).value (0, false) = some (v (0, false)) := by
  rw [AISafetyAtlas.Causal.Interventions.PartialSetting.full_mul]
  simp [full, fill, single_value_ne]

/-- An intervention that implements something and touches no more than it needs to fixes both variables of a sum, to values with this sum, or none. -/
theorem targeted_sums {i : PartialSetting fun _ : ℕ × Bool => ℝ} {j : PartialSetting fun _ : ℕ => ℝ} (hi : i ∈ targeted sums ∅) (hij : Implements sums i j) (n : ℕ) :
    (j.value n = none ∧ ∀ b, i.value (n, b) = none) ∨ ∃ a b, i.value (n, false) = some a ∧ i.value (n, true) = some b ∧ j.value n = some (a + b) := by
  classical
  obtain ⟨j', hij', hs⟩ := hi
  obtain rfl := AISafetyAtlas.Causal.Interventions.Implements.unique hij hij'
  rcases hj : j.value n with _ | c
  · refine .inl ⟨rfl, fun b => ?_⟩
    by_contra hn
    obtain ⟨m, hm, hp⟩ := Set.mem_iUnion₂.1 ((hs hn).resolve_left (Set.notMem_empty _))
    rw [relevantTo_sums] at hp
    obtain rfl : n = m := hp
    exact hm hj
  · right
    have hc (x) (hx : x ∈ i.cylinder) : x (n, false) + x (n, true) = c := (hij ▸ ⟨x, hx, rfl⟩ : sums x ∈ j.cylinder) n c hj
    have hx := fill_mem_cylinder i fun _ => 0
    have hsome (b : Bool) : i.value (n, b) ≠ none := fun hb => by
      have h₂ := hc (Function.update (i.fill fun _ => 0) (n, b) ((i.fill fun _ => 0) (n, b) + 1)) fun p a hp => by
        have : p ≠ (n, b) := by rintro rfl; simp [hb] at hp
        rw [Function.update_of_ne this]; exact hx p a hp
      have h₁ := hc _ hx
      cases b <;> simp at h₂ <;> linarith
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hsome false)
    obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hsome true)
    refine ⟨a, b, ha, hb, ?_⟩
    have := hc _ hx
    rw [hx _ a ha, hx _ b hb] at this
    rw [this]

/-- The detailed variables are noises, and each simple variable is the sum of its two. -/
public theorem sums_abstraction : IsTauAbstraction sums (targeted sums ∅) Set.univ (edgeless ℕ) fun (u : ℕ → ℝ) n _ => u n where
  surjective y := ⟨fun p => if p.2 then 0 else y p.1, funext fun n => by simp [sums]⟩
  implements _ := fun ⟨j, h, _⟩ => ⟨j, trivial, h⟩
  covers j _ := sums_targeted j
  commutes := by
    refine ⟨sums, fun y => ⟨fun p => if p.2 then 0 else y p.1, funext fun n => by simp [sums]⟩, fun i hi j hij e => ?_⟩
    have h₁ : solutions (i.act (edgeless ℕ e)) = {i.fill e} := Set.ext fun v => ⟨fun h => funext h, by rintro rfl; exact fun _ => rfl⟩
    have h₂ : solutions (j.act fun n _ => sums e n) = {j.fill (sums e)} := Set.ext fun v => ⟨fun h => funext h, by rintro rfl; exact fun _ => rfl⟩
    rw [h₁, h₂, Set.image_singleton, Set.singleton_eq_singleton_iff]
    funext n
    rcases targeted_sums hi hij n with ⟨hj, hn⟩ | ⟨a, b, ha, hb, hj⟩
    · simp [sums, fill, hj, hn]
    · simp [sums, fill, hj, ha, hb]

/-- Corollary 4 at the sums. -/
public theorem sums_corollary : IsConstructiveMap sums ↔ Preserves sums (targeted sums ∅) :=
  AISafetyAtlas.Causal.Interventions.IsTauAbstraction.isConstructiveMap_iff_preserves sums_abstraction dependsOn_sums (Set.empty_subset _)

/-- **No model of the sums is right for all interventions that implement something**: to fix one variable of a sum implements the empty intervention, but the sum changes. -/
public theorem sums_not_strong {E' : Type*} (F' : E' → Mechanisms fun _ : ℕ => ℝ) : ¬ IsStrongAbstraction sums (edgeless ℕ) F' := by
  classical
  intro h
  obtain ⟨σ, -, hσ⟩ := h.commutes
  have h₁ : Implements sums 1 1 := by rw [Implements, cylinder_one, cylinder_one, Set.image_univ, h.surjective.range_eq]
  have h₂ : Implements sums (single (0, false) 1) 1 := by
    rw [Implements, cylinder_one]
    refine Set.eq_univ_of_forall fun y => ⟨fun p => if p = (0, false) then 1 else if p = (0, true) then y 0 - 1 else if p.2 then 0 else y p.1, fun p a hp => ?_, funext fun n => ?_⟩
    · by_cases hq : p = (0, false)
      · subst hq; simpa using hp
      · simp [single_value_ne hq] at hp
    · by_cases hn : n = 0
      · subst hn; simp [sums]
      · simp [sums, hn]
  have key := (hσ _ ⟨_, h₁⟩ _ h₁ 0).trans (hσ _ ⟨_, h₂⟩ _ h₂ 0).symm
  have hs (i : PartialSetting fun _ : ℕ × Bool => ℝ) : solutions (i.act (edgeless ℕ 0)) = {i.fill 0} := Set.ext fun v => ⟨fun h => funext h, by rintro rfl; exact fun _ => rfl⟩
  rw [hs, hs, Set.image_singleton, Set.image_singleton, Set.singleton_eq_singleton_iff] at key
  have := congrFun key 0
  simp [sums, fill, single_value_ne] at this

/-! ## A variable with one possible value -/

/-- Two variables; the simple one has only one possible value. -/
@[expose] public def collapse (_ : Setting fun _ : Bool => ℝ) : Setting fun _ : Unit => Unit := fun _ => ()

public theorem collapse_preserves : Preserves collapse (targeted collapse (ignored collapse)) := by
  have hcov (j : PartialSetting fun _ : Unit => Unit) : ∃ i, Implements collapse i j :=
    ⟨1, Set.ext fun y => ⟨fun _ _ _ _ => rfl, fun _ => ⟨0, by simp, rfl⟩⟩⟩
  exact (AISafetyAtlas.Causal.Interventions.isConstructiveMap_iff_preserves (fun X => dependsOn_relevantTo collapse X) hcov subset_rfl).1 fun _ _ h => absurd rfl h

/-! ## Every intervention that implements something -/

/-- The first of infinitely many variables. -/
@[expose] public def first (x : Setting fun _ : ℕ => ℝ) : Setting fun _ : Unit => ℝ := fun _ => x 0

theorem implements_first {i : PartialSetting fun _ : ℕ => ℝ} {j : PartialSetting fun _ : Unit => ℝ} (h : i.value 0 = j.value ()) : Implements first i j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩ X a hX
    exact hx 0 a (h.trans hX)
  · intro hy
    refine ⟨fun n => if n = 0 then y () else (i.value n).getD 0, fun n a hn => ?_, rfl⟩
    by_cases h₀ : n = 0
    · subst h₀; exact hy () a (h.symm.trans hn)
    · simp [h₀, hn]

/-- **Here composition is preserved by all interventions that implement something**, so Theorem 2 applies. -/
public theorem all_preserve : Preserves first (canonical first) ∧ IsConstructiveMap first := by
  have hp : Preserves first (canonical first) := fun i _ k _ => by
    have h (i : PartialSetting fun _ : ℕ => ℝ) : Implements first i ⟨fun _ => i.value 0⟩ := implements_first rfl
    refine ⟨⟨_, h _⟩, fun i' k' hi hk => ?_⟩
    obtain rfl := AISafetyAtlas.Causal.Interventions.Implements.unique (h i) hi
    obtain rfl := AISafetyAtlas.Causal.Interventions.Implements.unique (h k) hk
    exact implements_first rfl
  exact ⟨hp, AISafetyAtlas.Causal.Interventions.isConstructiveMap_of_preserves
    (fun _ => AISafetyAtlas.Causal.Interventions.dependsOn_relevant (Set.finite_singleton 0) fun _ _ h => h 0 rfl)
    (fun j => ⟨⟨fun _ => j.value ()⟩, implements_first rfl⟩) hp⟩

/-- The first two of infinitely many variables. -/
@[expose] public def firstTwo (x : Setting fun _ : ℕ => ℝ) : Setting fun _ : Bool => ℝ := fun b => if b then x 1 else x 0

theorem implements_firstTwo (i : PartialSetting fun _ : ℕ => ℝ) : Implements firstTwo i ⟨fun b => if b then i.value 1 else i.value 0⟩ := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩ X a h
    cases X
    · exact hx 0 a h
    · exact hx 1 a h
  · intro hy
    refine ⟨fun n => if n = 0 then y false else if n = 1 then y true else (i.value n).getD 0, fun n a hn => ?_, funext fun X => by cases X <;> simp [firstTwo]⟩
    by_cases h0 : n = 0
    · subst h0; exact hy false a hn
    · by_cases h1 : n = 1
      · subst h1; exact hy true a hn
      · simp [h0, h1, hn]

/-- **Theorem 2 where its conclusion says something**: two simple variables, infinitely many detailed ones, and all interventions that implement something. -/
public theorem two_preserve : Preserves firstTwo (canonical firstTwo) ∧ IsConstructiveMap firstTwo := by
  have hp : Preserves firstTwo (canonical firstTwo) := fun i _ k _ => by
    refine ⟨⟨_, implements_firstTwo _⟩, fun i' k' hi hk => ?_⟩
    obtain rfl := AISafetyAtlas.Causal.Interventions.Implements.unique (implements_firstTwo i) hi
    obtain rfl := AISafetyAtlas.Causal.Interventions.Implements.unique (implements_firstTwo k) hk
    convert implements_firstTwo (i * k) using 1
    ext1; funext X; cases X <;> rfl
  refine ⟨hp, AISafetyAtlas.Causal.Interventions.isConstructiveMap_of_preserves (fun X => AISafetyAtlas.Causal.Interventions.dependsOn_relevant
    (Set.toFinite {0, 1}) fun v w h => ?_) (fun j => ⟨⟨fun n => if n = 0 then j.value false else if n = 1 then j.value true else none⟩, ?_⟩) hp⟩
  · cases X
    · exact h 0 (by simp)
    · exact h 1 (by simp)
  · convert implements_firstTwo _ using 1
    ext1; funext X; cases X <;> rfl

/-! ## Graphs that are not there -/

/-- The graph `0 → 1 → 2 → …`. -/
@[expose] public def chain : Dag ℕ where
  parents n := (Finset.range n).filter fun m => m + 1 = n
  wf := Subrelation.wf (r := (· < ·)) (fun h => Finset.mem_range.1 (Finset.mem_filter.1 h).1) wellFounded_lt

/-- **An endless chain of causes is a strong abstraction of a model in which nothing causes anything.** -/
public theorem chain_abstraction : IsStrongAbstraction (dagMap chain) (edgeless ℕ) (dagModel chain) ∧ graph (dagModel chain) 1 = {0} ∧ graph (edgeless ℕ) (1, false) = ∅ ∧
    ¬ IsConstructiveMap (dagMap chain) := by
  have h : chain.parents 1 = {0} := by ext m; simp [chain]
  refine ⟨AISafetyAtlas.Causal.Interventions.isStrongAbstraction_dagMap chain, ?_, AISafetyAtlas.Causal.Interventions.graph_edgeless _,
    AISafetyAtlas.Causal.Interventions.not_isConstructiveMap_dagMap chain (X := 1) (Y := 0) (by simp [h])⟩
  rw [AISafetyAtlas.Causal.Interventions.graph_dagModel, h]; simp

/-- Two nodes and the link `false → true`. -/
@[expose] public def arrow : Dag Bool := Dag.ofAcyclic (fun b => if b then {false} else ∅) fun X h => by
  have key : ∀ {Y Z : Bool}, Relation.TransGen (fun Y X => Y ∈ (if X then {false} else ∅ : Finset Bool)) Y Z → Y = false ∧ Z = true := by
    intro Y Z h
    induction h with
    | single h => split_ifs at h with hb <;> simp_all
    | tail _ h ih => split_ifs at h with hb <;> simp_all
  have := key h
  simp_all

/-- Theorem 1 at two nodes with one link: map and mechanisms are analytic, the derivative of the map has full rank, and every open set of simple states has positive probability if every open set of noises has. -/
public theorem arrow_abstraction (z : Bool × Bool → ℝ) (p : (Bool → ℝ × ℝ) × (Bool → ℝ)) (μ : MeasureTheory.Measure (Bool × Bool → ℝ)) [μ.IsOpenPosMeasure] :
    IsStrongAbstraction (dagMap arrow) (edgeless Bool) (dagModel arrow) ∧ AnalyticAt ℝ (dagMap arrow) z ∧
      AnalyticAt ℝ (fun p : (Bool → ℝ × ℝ) × (Bool → ℝ) => dagModel arrow p.1 true p.2) p ∧
      Function.Surjective (fderiv ℝ (dagMap arrow) z) ∧ (μ.map (dagMap arrow)).IsOpenPosMeasure :=
  ⟨AISafetyAtlas.Causal.Interventions.isStrongAbstraction_dagMap arrow, AISafetyAtlas.Causal.Interventions.analyticAt_dagMap arrow z,
    AISafetyAtlas.Causal.Interventions.analyticAt_dagModel arrow true p, AISafetyAtlas.Causal.Interventions.surjective_fderiv_dagMap arrow z,
    AISafetyAtlas.Causal.Interventions.isOpenPosMeasure_dagMap arrow μ⟩

/-- One model for the chain and for the graph without links. -/
public theorem no_links_and_chain : ∃ F : (ℕ × Bool → ℝ) → Mechanisms fun _ : ℕ × Bool => ℝ, (∀ X, graph F X = ∅) ∧
    ∃ (τ : _) (F' : (ℕ → ℝ × ℝ) → Mechanisms fun _ : ℕ => ℝ), IsStrongAbstraction τ F F' ∧ ¬ IsConstructiveMap τ := by
  obtain ⟨F, hF, h⟩ := AISafetyAtlas.Causal.Interventions.exists_model_every_graph ℕ
  obtain ⟨τ, F', -, hs, hn⟩ := h chain
  exact ⟨F, hF, τ, F', hs, hn ⟨1, 0, by simp [chain]⟩⟩

end AISafetyAtlas.Examples.Causal.ConstructiveMap
