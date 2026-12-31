module

public import AISafetyAtlas.Causal.Abstraction
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Tactic

/-!
# Examples of abstraction

* `loop_no_solution`, `loop_two_solutions` -- a model with a loop can have no solution, or two.
* `yablo_no_solution` -- so can a model without loops, if it has infinitely many variables.
* `negate_twice` -- a change that depends on the old mechanism does not act like an intervention.
* `last_wins` -- on sequences of interventions: an earlier one on the same variable counts for nothing.
* `negateSecond_mem`, `negateSecond_larger` -- a change that touches the mechanism of one variable only.
* `onlyFalse_exact` -- an exact transformation whose interventions all change something. `setTo_not_isInterventionAlgebra`: with two such interventions there is no intervention algebra.
* `press_exact`, `press_comp`, `press_score` -- an exact transformation between two actions of one algebra, where two elements act in the same way on the first model and in different ways on the second.
* `network_max` -- the network of Example 4 of Geiger et al., with six variables, returns the larger of two numbers.
* `max_marginalized`, `max_joined` -- **the first two steps of that example**: one variable is left out, and then two are joined. `max_merged` does both at once.
* `max_not_two_valued` -- **the last step of that example fails**: whatever map gives the joined variable two values, and whatever the mechanisms of the simple model are, it is not a constructive abstraction.
* `max_two_valued` -- **what holds instead, for another kind of abstraction**: "`y` says which input is larger, and the output is that input" is an exact transformation of the network, for every intervention on it. To set `y` means to replace the mechanisms of two hidden
  units by others that read the inputs.
* `sequences_isFunctionInterventionAlgebra`, `one_letter`, `copy_or_negate` -- intervention algebras of functions on models, and two that are algebras of assignments only.
* `parity` -- an abstraction that keeps only whether a number is odd.
* `parity_renamed`, `renamed_score`, `renamed_approximate` -- the same followed by a new name for the values, and the full score of a correct description.
* `rotated` -- a change of coordinates: one new variable is a mix of two old ones.
-/

namespace AISafetyAtlas.Examples.Causal.Abstraction

open AISafetyAtlas.Causal.Interventions PartialSetting

/-! ## Loops -/

/-- `X = not Y` and `Y = X`. -/
@[expose] public def contrary : Mechanisms (fun _ : Bool => Bool) := fun X v => if X then v false else !(v true)

/-- `X = Y` and `Y = X`. -/
@[expose] public def agree : Mechanisms (fun _ : Bool => Bool) := fun X v => if X then v false else v true

/-- A model with a loop can have two solutions. -/
public theorem loop_two_solutions : solutions agree = {fun _ => false, fun _ => true} := by
  ext v
  simp only [mem_solutions, agree, Bool.forall_bool, Bool.false_eq_true, if_false, if_true, Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff]
  rcases v false <;> rcases v true <;> simp

/-- A model with a loop can have no solution. -/
public theorem loop_no_solution : solutions contrary = ∅ := by
  ext v
  simp only [mem_solutions, contrary, Bool.forall_bool, if_true, Bool.false_eq_true, if_false, Set.mem_empty_iff_false, iff_false, not_and]
  rcases v false <;> rcases v true <;> simp

/-- Each variable is true if all later ones are false. No variable depends on itself, directly or through others. -/
@[expose] public noncomputable def yablo : Mechanisms (fun _ : ℕ => Bool) := by
  classical exact fun n v => decide (∀ m, n < m → v m = false)

/-- **With infinitely many variables, a model without loops can have no solution** (Yablo's paradox). `existsUnique_solution` asks for more than no loops: each variable has to depend only on earlier ones, in an
order without endless descent. -/
public theorem yablo_no_solution : solutions yablo = ∅ := by
  classical
  refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
  have h (n : ℕ) : v n = true ↔ ∀ m, n < m → v m = false := by
    rw [hv n]
    exact decide_eq_true_iff
  have hf (n : ℕ) : v n = false := by
    by_contra hn
    have hl := (h n).1 (by simpa using hn)
    have : v (n + 1) = true := (h _).2 fun m hm => hl m ((Nat.lt_succ_self n).trans hm)
    simp [hl _ (Nat.lt_succ_self n)] at this
  have := (h 0).2 fun m _ => hf m
  simp [hf] at this

/-- Negate the mechanism of the only variable. -/
@[expose] public def negate : Interventional (fun _ : Unit => Bool) := MulOpposite.op fun F X v => !(F X v)

/-- **Changes that depend on the old mechanism need not act like interventions**: to negate twice is not to negate once (Remark 22). -/
public theorem negate_twice : negate * negate = 1 ∧ negate * negate ≠ negate := by
  have h : negate * negate = 1 := MulOpposite.unop_injective (funext fun F => funext fun X => funext fun v => Bool.not_not _)
  refine ⟨h, fun h' => ?_⟩
  have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop (h.symm.trans h')) fun _ _ => true) ()) fun _ => true
  exact absurd this (by decide)

/-- To negate the mechanism of one of two variables. -/
@[expose] public def negateSecond : Interventional (fun _ : Bool => Bool) := MulOpposite.op fun F X v => if X then !(F X v) else F X v

/-- **It is an interventional on this variable, and not on the other one.** -/
public theorem negateSecond_mem : negateSecond ∈ interventionalsOn (fun _ : Bool => Bool) {true} ∧ negateSecond ∉ interventionalsOn (fun _ : Bool => Bool) {false} := by
  constructor
  · refine mem_interventionalsOn.2 ⟨fun F X hX => ?_, fun F G h X hX => ?_⟩
    · obtain rfl : X = false := by simpa using hX
      rfl
    · obtain rfl : X = true := hX
      funext v
      change (!(F true v)) = !(G true v)
      rw [h true rfl]
  · intro h
    have := congrFun ((mem_interventionalsOn.1 h).1 (fun _ _ => true) true (by simp)) fun _ => true
    exact absurd this (by decide)

/-- The same change counts for any larger set of variables, and on all variables every change counts. To set a variable is an interventional on this variable. -/
public theorem negateSecond_larger : negateSecond ∈ interventionalsOn (fun _ : Bool => Bool) {false, true} ∧ negateSecond ∈ interventionalsOn (fun _ : Bool => Bool) Set.univ ∧
    actHom (fun _ : Bool => Bool) (single true false) ∈ interventionalsOn (fun _ : Bool => Bool) (single (Val := fun _ : Bool => Bool) true false).support :=
  ⟨AISafetyAtlas.Causal.Interventions.interventionalsOn_mono (by simp) negateSecond_mem.1, by rw [AISafetyAtlas.Causal.Interventions.interventionalsOn_univ]; trivial,
    AISafetyAtlas.Causal.Interventions.actHom_mem_interventionalsOn _⟩

/-! ## An intervention algebra without the empty intervention -/

/-- Set the only variable to `false`. -/
@[expose] public def setFalse : Interventional (fun _ : Unit => Bool) := MulOpposite.op fun _ _ _ => false

/-- The only intervention is to set the variable to `false`. -/
@[expose] public def onlyFalse : Subsemigroup (Interventional (fun _ : Unit => Bool)) := ⟨{setFalse}, by rintro _ _ rfl rfl; rfl⟩

/-- One intervention that overwrites itself is an intervention algebra. -/
public theorem onlyFalse_isInterventionAlgebra : IsInterventionAlgebra onlyFalse := by
  refine ⟨PEmpty, fun _ => PEmpty, fun X => X.elim, ⟨⟨⟨fun _ => 1, fun _ => ⟨setFalse, rfl⟩, ?_, ?_⟩, ?_⟩⟩⟩
  · rintro ⟨_, rfl⟩; rfl
  · intro x; exact Subtype.ext (PartialSetting.ext (funext fun X => X.elim))
  · intro x y; rfl

/-- **An exact transformation may use interventions that all change something**: "change nothing" is not among them. Here each model is an exact transformation of itself. -/
public theorem onlyFalse_exact (F : Mechanisms fun _ : Unit => Bool) : (1 : Interventional fun _ : Unit => Bool) ∉ onlyFalse ∧
    IsExactTransformation (MulMemClass.subtype onlyFalse) (MulMemClass.subtype onlyFalse) F F (fun v => Part.some v) (fun i => Part.some i) := by
  refine ⟨fun h => ?_, onlyFalse_isInterventionAlgebra, onlyFalse_isInterventionAlgebra, fun w => ⟨w, Part.mem_some w⟩, fun i => ⟨i, Part.mem_some i⟩, fun i j i' j' hi hj hij => ?_, fun i i' hi => ?_⟩
  · have h : (1 : Interventional (fun _ : Unit => Bool)) = setFalse := h
    have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop h) fun _ _ => true) ()) fun _ => true
    exact Bool.noConfusion this
  · rw [Part.mem_some_iff] at hi hj
    exact hi ▸ hj ▸ hij
  · rw [Part.mem_some_iff] at hi
    rw [hi]

/-- An intervention algebra with two elements, "nothing" and "press", on a model with one bit: to press sets the bit to `true`. -/
@[expose] public def press : Hard (fun _ : Unit => Unit) →ₙ* Interventional (fun _ : Unit => Bool) where
  toFun i := MulOpposite.op fun F X v => if i.1.value () = none then F X v else true
  map_mul' i j := MulOpposite.unop_injective <| funext fun F => funext fun X => funext fun v => by
    change (if (i.1 * j.1).value () = none then F X v else true) = if j.1.value () = none then (if i.1.value () = none then F X v else true) else true
    rcases h : j.1.value () with _ | _ <;> simp [h]

/-- The same algebra on another model, where to press does nothing. -/
@[expose] public def idlePress : Hard (fun _ : Unit => Unit) →ₙ* Interventional (fun _ : Unit => Bool) := (1 : Hard (fun _ : Unit => Unit) →* Interventional (fun _ : Unit => Bool)).toMulHom

/-- **An exact transformation between a button that does nothing and one that sets a bit**, if the bit is `true` anyway. Two elements of the first algebra are the same change of models, and they are translated to two different changes. So this is no
exact transformation in the sense of the paper, where the elements are changes of models. -/
public theorem press_exact : IsExactTransformation idlePress press (fun _ _ => true) (fun _ _ => true) (fun v => Part.some v) (fun i => Part.some i) ∧
    ∃ i, idlePress i = idlePress 1 ∧ press i ≠ press 1 := by
  refine ⟨⟨hard_isInterventionAlgebra, hard_isInterventionAlgebra, fun w => ⟨w, Part.mem_some w⟩, fun i => ⟨i, Part.mem_some i⟩, fun i j i' j' hi hj hij => ?_, fun i i' _ => ?_⟩, ?_⟩
  · rw [Part.mem_some_iff] at hi hj
    exact hi ▸ hj ▸ hij
  · have : (press i').unop (fun _ _ => true) = fun _ _ => true := funext fun X => funext fun v => ite_self _
    rw [this]; rfl
  · refine ⟨⟨single () (), Set.toFinite _⟩, rfl, fun h => ?_⟩
    have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop h) fun _ _ => false) ()) fun _ => false
    change (if (single (Val := fun _ : Unit => Unit) () ()).value () = none then false else true) = if (1 : PartialSetting fun _ : Unit => Unit).value () = none then false else true at this
    simp at this

/-- Such transformations compose: here the second one is the identity of the second model. -/
public theorem press_comp : IsExactTransformation idlePress press (fun _ _ => true) (fun _ _ => true) ((PFun.id _).comp (PFun.id _)) ((PFun.id _).comp (PFun.id _)) :=
  AISafetyAtlas.Causal.Interventions.IsExactTransformation.comp (a' := press)
    ⟨hard_isInterventionAlgebra, hard_isInterventionAlgebra, fun w => ⟨w, Part.mem_some w⟩, fun i => ⟨i, Part.mem_some i⟩,
      fun i j i' j' hi hj hij => by rw [Part.mem_some_iff.1 hi, Part.mem_some_iff.1 hj]; exact hij, fun i i' hi => by rw [Part.mem_some_iff.1 hi]; rfl⟩ press_exact.1

/-- And they have the full score, for any law of the interventions: `1` if `1` is the value for equal states. -/
public theorem press_score [MeasurableSpace (PFun.id (Hard fun _ : Unit => Unit)).Dom] (P : MeasureTheory.Measure (PFun.id (Hard fun _ : Unit => Unit)).Dom) [MeasureTheory.IsProbabilityMeasure P] :
    score idlePress press (fun _ _ => true) (fun _ _ => true) (PFun.id _) (PFun.id _) P (fun S T => open Classical in if S = T then 1 else 0) (fun μ => ∫ x, x ∂μ) = 1 := by
  have h : IsExactTransformation idlePress press (fun _ _ => true) (fun _ _ => true) (PFun.id _) (PFun.id _) := press_exact.1
  rw [AISafetyAtlas.Causal.Interventions.IsExactTransformation.score_eq h P (c := 1) fun _ => by simp]
  simp

/-- Set the only variable to `b`. -/
@[expose] public def setTo (b : Bool) : Interventional (fun _ : Unit => Bool) := MulOpposite.op fun _ _ _ => b

/-- **Without the empty intervention, two interventions on one variable are no intervention algebra**: neither of them is neutral. So the closure in Theorem 21 of Geiger et al. has to contain it. -/
public theorem setTo_not_isInterventionAlgebra : ¬ IsInterventionAlgebra (Subsemigroup.closure (Set.range setTo)) := by
  rintro ⟨V, Val, -, ⟨e⟩⟩
  have hr : ∀ x ∈ Subsemigroup.closure (Set.range setTo), ∀ y ∈ Subsemigroup.closure (Set.range setTo), y * x = x := by
    intro x hx
    induction hx using Subsemigroup.closure_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; intro y _; rfl
    | mul a b _ _ ha _ => intro y hy; rw [← mul_assoc, ha y hy]
  let u := e.symm 1
  have h1 : ∀ x : Subsemigroup.closure (Set.range setTo), x = u := fun x => by
    have h : x * u = x := e.injective (by rw [map_mul, e.apply_symm_apply, mul_one])
    exact h.symm.trans (Subtype.ext (hr u u.2 x x.2))
  have := (h1 ⟨setTo true, Subsemigroup.subset_closure ⟨_, rfl⟩⟩).trans (h1 ⟨setTo false, Subsemigroup.subset_closure ⟨_, rfl⟩⟩).symm
  have := congrFun (congrFun (congrFun (congrArg MulOpposite.unop (congrArg Subtype.val this)) fun _ _ => true) ()) fun _ => true
  exact Bool.noConfusion this

/-! ## Sequences of interventions -/

/-- Interventions `(X, a)`: set `X` to `a`. Two are on the same variable if the first parts agree. -/
@[expose] public def sameVariable : Setoid (ℕ × ℕ) := Setoid.comap Prod.fst ⊥

/-- Set `0` to `5`, `1` to `7`, `0` to `6`: the same as to set `0` to `6` and `1` to `7`. To set `0` to `5` is not the same as to set it to `6`. -/
public theorem last_wins :
    equivalent sameVariable (FreeMonoid.ofList [(0, 5), (1, 7), (0, 6)]) (FreeMonoid.ofList [(0, 6), (1, 7)]) ∧
      ¬ equivalent sameVariable (FreeMonoid.ofList [(0, 5)]) (FreeMonoid.ofList [(0, 6)]) := by
  classical
  have h (a b : ℕ × ℕ) : sameVariable a b ↔ a.1 = b.1 := Iff.rfl
  constructor
  · rw [equivalent_iff_collapse_perm]
    simpa [collapse, h] using List.Perm.swap _ _ _
  · rw [equivalent_iff_collapse_perm]
    simp [collapse]

/-- So the two sequences have the same normal form, for any order of the variables. -/
public theorem last_wins_normalForm [LinearOrder (Quotient sameVariable)] :
    normalForm sameVariable [(0, 5), (1, 7), (0, 6)] = normalForm sameVariable [(0, 6), (1, 7)] :=
  (AISafetyAtlas.Causal.Interventions.equivalent_iff_normalForm).1 last_wins.1

/-- Sequences of interventions on natural numbers, up to this relation, are an intervention algebra. -/
public theorem sequences_isInterventionAlgebra : IsInterventionAlgebra (equivalent sameVariable).Quotient :=
  AISafetyAtlas.Causal.Interventions.words_isInterventionAlgebra sameVariable

/-- They are one also in the paper's sense, as functions on models: every variable can be set to more than one number. -/
public theorem sequences_isFunctionInterventionAlgebra : IsFunctionInterventionAlgebra (equivalent sameVariable).Quotient :=
  (words_isFunctionInterventionAlgebra_iff sameVariable).2 fun a => ⟨(a.1, a.2 + 1), rfl, by simp [Prod.ext_iff]⟩

/-- **The two notions differ**: with one single intervention there are two sequences, to do it or not. This is an algebra of assignments and not one of functions on models. -/
public theorem one_letter : IsInterventionAlgebra (equivalent (⊤ : Setoid Unit)).Quotient ∧ ¬ IsFunctionInterventionAlgebra (equivalent (⊤ : Setoid Unit)).Quotient :=
  ⟨AISafetyAtlas.Causal.Interventions.words_isInterventionAlgebra _, fun h => by
    obtain ⟨b, -, hb⟩ := (words_isFunctionInterventionAlgebra_iff _).1 h ()
    exact hb rfl⟩

/-- One bit. -/
public abbrev OneBit : Unit → Type := fun _ => Bool

/-- What the given mechanisms of one bit generate, as changes of models. -/
public abbrev generated (S : ∀ X, Set (Setting OneBit → OneBit X)) : Submonoid (Interventional OneBit) :=
  Submonoid.closure {f | ∃ X, ∃ I ∈ S X, f = fillHom (fun X => Setting OneBit → OneBit X) (single X I)}

/-- **The same for soft interventions on one bit**: to copy the bit and to negate it generate an algebra of functions on models, and to negate it alone does not. -/
public theorem copy_or_negate : IsFunctionInterventionAlgebra (generated fun _ => {fun v => v (), fun v => !v ()}) ∧ ¬ IsFunctionInterventionAlgebra (generated fun _ => {fun v => !v ()}) := by
  have hne : (fun v : Setting OneBit => v ()) ≠ fun v => !v () := fun h => by simpa using congrFun h fun _ => true
  constructor
  · refine (soft_isFunctionInterventionAlgebra_iff (Val := OneBit) _).2 fun _ _ I hI => ?_
    rcases hI with rfl | rfl
    · exact ⟨_, .inr rfl, hne.symm⟩
    · exact ⟨_, .inl rfl, hne⟩
  · intro h
    obtain ⟨J, hJ, hn⟩ := (soft_isFunctionInterventionAlgebra_iff (Val := OneBit) _).1 h () inferInstance _ rfl
    exact hn hJ

/-- Two variables with numbers as values: the last edit of a variable wins, edits of different variables can be swapped, an edit fixes the value, no edit fixes none, and different edits are different changes of models. -/
public theorem two_variables :
    single false 5 * single false 6 = (single false 6 : PartialSetting fun _ : Bool => ℕ) ∧ single false 5 * single true 7 = (single true 7 * single false 5 : PartialSetting fun _ : Bool => ℕ) ∧
      (single false 6 : PartialSetting fun _ : Bool => ℕ).value false = some 6 ∧ (1 : PartialSetting fun _ : Bool => ℕ).value false = none ∧
      (single false 5 : PartialSetting fun _ : Bool => ℕ).act ≠ (single false 6).act := by
  refine ⟨PartialSetting.single_mul_same _ _ _, PartialSetting.single_mul_comm (by decide) _ _, PartialSetting.single_value_same _ _, PartialSetting.one_value _, fun h => ?_⟩
  have := congrArg (fun i => i.value false) (PartialSetting.act_injective h)
  simp at this

/-! ## The larger of two numbers -/

/-- The variables of the network: two inputs, three hidden units, one output. -/
public inductive Low | x₁ | x₂ | y₁ | y₂ | y₃ | z

/-- The inputs are positive numbers, all other values are real numbers. -/
public abbrev LowVal : Low → Type
  | .x₁ | .x₂ => {x : ℝ // 0 < x}
  | _ => ℝ

/-- `y₁ = (x₁ - x₂)⁺`, `y₂ = (x₂ - x₁)⁺`, `y₃ = (x₁ + x₂)⁺` and `z = (y₁ + y₂ + y₃) / 2`, which is the larger input. -/
@[expose] public noncomputable def network : Mechanisms LowVal
  | .x₁, _ => ⟨1, one_pos⟩
  | .x₂, _ => ⟨1, one_pos⟩
  | .y₁, v => max ((v .x₁).1 - (v .x₂).1) 0
  | .y₂, v => max ((v .x₂).1 - (v .x₁).1) 0
  | .y₃, v => max ((v .x₁).1 + (v .x₂).1) 0
  | .z, v => (v .y₁ + v .y₂ + v .y₃) / 2

/-- The variables of the simple model. -/
public inductive High | x₁ | x₂ | y | z

/-- The variable `y` has values in `B`. -/
public abbrev HighVal (B : Type) : High → Type
  | .x₁ | .x₂ => {x : ℝ // 0 < x}
  | .y => B
  | .z => ℝ

/-- `y₃` is left out, and `y` stands for `y₁` and `y₂`, with the map `δ`. -/
@[expose] public noncomputable def alignment {B : Type} (δ : ℝ → ℝ → Part B) (hδ : ∀ b, ∃ s t, b ∈ δ s t) : Alignment LowVal (HighVal B) where
  cell
    | .x₁ => some .x₁
    | .x₂ => some .x₂
    | .y₁ | .y₂ => some .y
    | .y₃ => none
    | .z => some .z
  cell_nonempty
    | .x₁ => ⟨.x₁, rfl⟩
    | .x₂ => ⟨.x₂, rfl⟩
    | .y => ⟨.y₁, rfl⟩
    | .z => ⟨.z, rfl⟩
  map
    | .x₁, s => Part.some (s ⟨.x₁, rfl⟩)
    | .x₂, s => Part.some (s ⟨.x₂, rfl⟩)
    | .y, s => δ (s ⟨.y₁, rfl⟩) (s ⟨.y₂, rfl⟩)
    | .z, s => Part.some (s ⟨.z, rfl⟩)
  map_surjective X a := by
    let v (x x' : {x : ℝ // 0 < x}) (s t z : ℝ) : Setting LowVal := fun
      | .x₁ => x
      | .x₂ => x'
      | .y₁ => s
      | .y₂ => t
      | .y₃ => (0 : ℝ)
      | .z => z
    cases X with
    | x₁ => exact ⟨fun Y => v a a 0 0 0 Y.1, Part.mem_some _⟩
    | x₂ => exact ⟨fun Y => v a a 0 0 0 Y.1, Part.mem_some _⟩
    | y =>
      obtain ⟨s, t, h⟩ := hδ a
      exact ⟨fun Y => v ⟨1, one_pos⟩ ⟨1, one_pos⟩ s t 0 Y.1, h⟩
    | z => exact ⟨fun Y => v ⟨1, one_pos⟩ ⟨1, one_pos⟩ 0 0 a Y.1, Part.mem_some _⟩

/-- The simple model after two steps: `y` is the pair, and `z = (y₁ + y₂ + x₁ + x₂) / 2`. -/
@[expose] public noncomputable def merged : Mechanisms (HighVal (ℝ × ℝ))
  | .x₁, _ => ⟨1, one_pos⟩
  | .x₂, _ => ⟨1, one_pos⟩
  | .y, v => (max ((v .x₁).1 - (v .x₂).1) 0, max ((v .x₂).1 - (v .x₁).1) 0)
  | .z, v => ((v .y).1 + (v .y).2 + (v .x₁).1 + (v .x₂).1) / 2

/-- How late a variable is computed. -/
@[expose] public def depth : Low → ℕ
  | .x₁ | .x₂ => 0
  | .z => 2
  | _ => 1

/-- How late a variable of the simple model is computed. -/
@[expose] public def depth' : High → ℕ
  | .x₁ | .x₂ => 0
  | .y => 1
  | .z => 2

public instance (X : Low) : Nonempty (LowVal X) := by
  cases X <;> first | exact ⟨(0 : ℝ)⟩ | exact ⟨(⟨1, one_pos⟩ : {x : ℝ // 0 < x})⟩

/-- The alignment to the simple model is made of three steps: leave out variables, join variables, and give new values. -/
public theorem pair_three_steps : ∃ (S : Set Low) (p : {Y // Y ∉ S} → High) (hp : Function.Surjective p) (δ : ∀ X, (∀ Y : {Y // p Y = X}, LowVal Y.1) →. HighVal (ℝ × ℝ) X)
    (hδ : ∀ X a, ∃ b, a ∈ δ X b), alignment (fun s t => Part.some (s, t)) (fun b => ⟨b.1, b.2, Part.mem_some _⟩) =
      (Alignment.mergeValues δ hδ).comp ((Alignment.mergeVariables (fun Y : {Y // Y ∉ S} => LowVal Y) p hp).comp (Alignment.marginalize LowVal S)) :=
  AISafetyAtlas.Causal.Interventions.Alignment.exists_decomposition _

public instance {B : Type} [Nonempty B] (X : High) : Nonempty (HighVal B X) := by
  cases X <;> first | exact ⟨(0 : ℝ)⟩ | exact ⟨(⟨1, one_pos⟩ : {x : ℝ // 0 < x})⟩ | (change Nonempty B; infer_instance)

private theorem network_unique (i : PartialSetting LowVal) : ∃! v, v ∈ solutions (i.act network) :=
  existsUnique_solution_act (r := fun Y X => depth Y < depth X) (InvImage.wf depth Nat.lt_wfRel.wf) (fun X v w h => by
    cases X with
    | x₁ => rfl
    | x₂ => rfl
    | y₁ => simp only [network, h .x₁ (by decide), h .x₂ (by decide)]
    | y₂ => simp only [network, h .x₁ (by decide), h .x₂ (by decide)]
    | y₃ => simp only [network, h .x₁ (by decide), h .x₂ (by decide)]
    | z => simp only [network, h .y₁ (by decide), h .y₂ (by decide), h .y₃ (by decide)]) i

private theorem merged_unique (i : PartialSetting (HighVal (ℝ × ℝ))) : ∃! v, v ∈ solutions (i.act merged) :=
  existsUnique_solution_act (r := fun Y X => depth' Y < depth' X) (InvImage.wf depth' Nat.lt_wfRel.wf) (fun X v w h => by
    cases X with
    | x₁ => rfl
    | x₂ => rfl
    | y => simp only [merged, h .x₁ (by decide), h .x₂ (by decide)]
    | z => simp only [merged, h .x₁ (by decide), h .x₂ (by decide), h .y (by decide)]) i

private theorem cells_finite {B : Type} (δ : ℝ → ℝ → Part B) (hδ : ∀ b, ∃ s t, b ∈ δ s t) (X : High) : {Y | (alignment δ hδ).cell Y = some X}.Finite := by
  have : Finite Low := .of_injective (β := Fin 6) (fun | .x₁ => 0 | .x₂ => 1 | .y₁ => 2 | .y₂ => 3 | .y₃ => 4 | .z => 5) fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  exact Set.toFinite _

/-- **Two steps of Example 4: with one hidden unit left out and the other two joined, the simple model describes every intervention correctly.** -/
public theorem max_merged : IsConstructiveAbstraction (alignment (fun s t => Part.some (s, t)) fun b => ⟨b.1, b.2, Part.mem_some _⟩) network merged := by
  refine isConstructiveAbstraction_of_unique (cells_finite _ _) (fun i _ => (network_unique i).exists) (fun i _ v hv w hw => (merged_unique i).unique hv hw)
    fun i _ i' _ h v hv => ?_
  let w : Setting (HighVal (ℝ × ℝ)) := fun
    | .x₁ => v .x₁
    | .x₂ => v .x₂
    | .y => (v .y₁, v .y₂)
    | .z => v .z
  refine ⟨w, fun X => ?_, Alignment.mem_toSetting.2 fun X => ?_⟩
  · have hc := h.cells X
    cases X with
    | x₁ =>
      have hv := hv .x₁
      rcases hc with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
      · simpa [act, e, hn .x₁ rfl, network, merged] using hv
      · simp only [act, hs ⟨.x₁, rfl⟩, Option.getD_some] at hv
        simp only [act, e, Option.getD_some]
        exact hv.trans (Part.mem_some_iff.1 ha).symm
    | x₂ =>
      have hv := hv .x₂
      rcases hc with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
      · simpa [act, e, hn .x₂ rfl, network, merged] using hv
      · simp only [act, hs ⟨.x₂, rfl⟩, Option.getD_some] at hv
        simp only [act, e, Option.getD_some]
        exact hv.trans (Part.mem_some_iff.1 ha).symm
    | y =>
      have h₁ := hv .y₁
      have h₂ := hv .y₂
      rcases hc with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
      · simp only [act, hn .y₁ rfl, hn .y₂ rfl, network, Option.getD_none] at h₁ h₂
        simp only [act, e, Option.getD_none, merged]
        exact Prod.ext h₁ h₂
      · simp only [act, hs ⟨.y₁, rfl⟩, hs ⟨.y₂, rfl⟩, Option.getD_some] at h₁ h₂
        simp only [act, e, Option.getD_some]
        exact (Prod.ext h₁ h₂ : (v .y₁, v .y₂) = (s ⟨.y₁, rfl⟩, s ⟨.y₂, rfl⟩)).trans (Part.mem_some_iff.1 ha).symm
    | z =>
      have h₁ := hv .z
      have h₃ := hv .y₃
      simp only [act, h.out .y₃ rfl, network, Option.getD_none] at h₃
      rw [max_eq_left (add_pos (v .x₁).2 (v .x₂).2).le] at h₃
      rcases hc with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
      · simp only [act, hn .z rfl, network, Option.getD_none, h₃] at h₁
        simp only [act, e, Option.getD_none, merged]
        exact h₁.trans (by ring)
      · simp only [act, hs ⟨.z, rfl⟩, Option.getD_some] at h₁
        simp only [act, e, Option.getD_some]
        exact h₁.trans (Part.mem_some_iff.1 ha).symm
  · cases X <;> exact Part.mem_some _

/-- **The network returns the larger number**: with the inputs set to `a` and `b` it has one solution, and there `z` is the maximum. -/
public theorem network_max (a b : {x : ℝ // 0 < x}) : ∃ v : Setting LowVal, solutions ((single .x₁ a * single .x₂ b : PartialSetting LowVal).act network) = {v} ∧ v .z = max a.1 b.1 := by
  obtain ⟨v, hv, hu⟩ := network_unique (single .x₁ a * single .x₂ b)
  refine ⟨v, Set.eq_singleton_iff_unique_mem.2 ⟨hv, hu⟩, ?_⟩
  have h₁ : v .x₁ = a := by
    have := hv .x₁
    rwa [act, mul_value, single_value_ne (by simp), single_value_same] at this
  have h₂ : v .x₂ = b := by
    have := hv .x₂
    rwa [act, mul_value, single_value_same] at this
  have rest (X : Low) (e₁ : X ≠ .x₁) (e₂ : X ≠ .x₂) : v X = network X v := by
    have := hv X
    rwa [act, mul_value, single_value_ne e₁, single_value_ne e₂] at this
  have h₃ : v .y₁ = max ((v .x₁).1 - (v .x₂).1) 0 := rest .y₁ (by simp) (by simp)
  have h₄ : v .y₂ = max ((v .x₂).1 - (v .x₁).1) 0 := rest .y₂ (by simp) (by simp)
  have h₅ : v .y₃ = max ((v .x₁).1 + (v .x₂).1) 0 := rest .y₃ (by simp) (by simp)
  have h₆ : v .z = (v .y₁ + v .y₂ + v .y₃) / 2 := rest .z (by simp) (by simp)
  rw [h₆, h₃, h₄, h₅, h₁, h₂, max_eq_left (add_pos a.2 b.2).le]
  rcases le_total a.1 b.1 with h | h
  · rw [max_eq_right (sub_nonpos.2 h), max_eq_left (sub_nonneg.2 h), max_eq_right h]; ring
  · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h), max_eq_left h]; ring

/-! ### One step after the other -/

/-- The variables of the network without `y₃`. -/
public abbrev Kept : Type := {Y : Low // Y ∉ ({.y₃} : Set Low)}

/-- The network without `y₃`: now `z = (y₁ + y₂ + x₁ + x₂) / 2`. -/
@[expose] public noncomputable def marginal : Mechanisms fun Y : Kept => LowVal Y
  | ⟨.x₁, _⟩, _ => ⟨1, one_pos⟩
  | ⟨.x₂, _⟩, _ => ⟨1, one_pos⟩
  | ⟨.y₁, _⟩, v => max ((v ⟨.x₁, by simp⟩).1 - (v ⟨.x₂, by simp⟩).1) 0
  | ⟨.y₂, _⟩, v => max ((v ⟨.x₂, by simp⟩).1 - (v ⟨.x₁, by simp⟩).1) 0
  | ⟨.y₃, h⟩, _ => absurd rfl h
  | ⟨.z, _⟩, v => (v ⟨.y₁, by simp⟩ + v ⟨.y₂, by simp⟩ + (v ⟨.x₁, by simp⟩).1 + (v ⟨.x₂, by simp⟩).1) / 2

private theorem marginal_unique (i : PartialSetting fun Y : Kept => LowVal Y) : ∃! v, v ∈ solutions (i.act marginal) :=
  existsUnique_solution_act (r := fun Y X => depth Y.1 < depth X.1) (InvImage.wf (fun Y : Kept => depth Y.1) Nat.lt_wfRel.wf) (fun X v w h => by
    obtain ⟨X, hX⟩ := X
    cases X with
    | x₁ => rfl
    | x₂ => rfl
    | y₁ => simp only [marginal, h ⟨.x₁, by simp⟩ Nat.zero_lt_one, h ⟨.x₂, by simp⟩ Nat.zero_lt_one]
    | y₂ => simp only [marginal, h ⟨.x₁, by simp⟩ Nat.zero_lt_one, h ⟨.x₂, by simp⟩ Nat.zero_lt_one]
    | y₃ => exact absurd rfl hX
    | z => simp only [marginal, h ⟨.x₁, by simp⟩ Nat.zero_lt_two, h ⟨.x₂, by simp⟩ Nat.zero_lt_two, h ⟨.y₁, by simp⟩ Nat.one_lt_two, h ⟨.y₂, by simp⟩ Nat.one_lt_two]) i

/-- If variables are left out, an intervention translates to the same one on the others, and it fixes none of those left out. -/
private theorem aligned_marginalize {V : Type} {Val : V → Type} {S : Set V} {i : PartialSetting Val} {i' : PartialSetting fun Y : {Y // Y ∉ S} => Val Y}
    (h : (Alignment.marginalize Val S).Aligned i i') : (∀ Y ∈ S, i.value Y = none) ∧ ∀ X, i'.value X = i.value X.1 := by
  refine ⟨fun Y hY => h.out Y (by simp [Alignment.marginalize, hY]), fun X => ?_⟩
  have c : (Alignment.marginalize Val S).cell X.1 = some X := by simp [Alignment.marginalize, X.2]
  rcases h.cells X with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
  · rw [e, hn X.1 c]
  · exact (e.trans (congrArg some (Part.mem_some_iff.1 ha))).trans (hs ⟨X.1, c⟩).symm

private theorem low_finite : Finite Low := .of_injective (β := Fin 6) (fun | .x₁ => 0 | .x₂ => 1 | .y₁ => 2 | .y₂ => 3 | .y₃ => 4 | .z => 5) fun a b h => by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The first step of Example 4**: without `y₃` the model describes every intervention on the other variables correctly. -/
public theorem max_marginalized : IsConstructiveAbstraction (Alignment.marginalize LowVal {.y₃}) network marginal := by
  have := low_finite
  refine isConstructiveAbstraction_of_unique (fun X => Set.toFinite _) (fun i _ => (network_unique i).exists) (fun i _ v hv w hw => (marginal_unique i).unique hv hw)
    fun i _ i' _ h v hv => ⟨fun Y => v Y.1, fun X => ?_, Alignment.mem_toSetting.2 fun X => Part.mem_some _⟩
  obtain ⟨h₀, h₁⟩ := aligned_marginalize h
  have h₃ := hv .y₃
  rw [act, h₀ .y₃ rfl] at h₃
  have h₃ : v .y₃ = (v .x₁).1 + (v .x₂).1 := h₃.trans (max_eq_left (add_pos (v .x₁).2 (v .x₂).2).le)
  have key : network X.1 v = marginal X fun Y => v Y.1 := by
    obtain ⟨X, hX⟩ := X
    cases X with
    | y₃ => exact absurd rfl hX
    | z => simp only [network, marginal, h₃]; ring
    | _ => rfl
  have hX := hv X.1
  rw [act, key] at hX
  rw [act, h₁ X]
  exact hX

/-- The variable of the simple model that a variable belongs to: `y₁` and `y₂` go together. -/
@[expose] public def group : Kept → High
  | ⟨.x₁, _⟩ => .x₁
  | ⟨.x₂, _⟩ => .x₂
  | ⟨.y₁, _⟩ | ⟨.y₂, _⟩ => .y
  | ⟨.y₃, h⟩ => absurd rfl h
  | ⟨.z, _⟩ => .z

public theorem group_surjective : Function.Surjective group := fun
  | .x₁ => ⟨⟨.x₁, by simp⟩, rfl⟩
  | .x₂ => ⟨⟨.x₂, by simp⟩, rfl⟩
  | .y => ⟨⟨.y₁, by simp⟩, rfl⟩
  | .z => ⟨⟨.z, by simp⟩, rfl⟩

/-- The model after the second step: each variable has the values of its group, and `y` is the pair of `y₁` and `y₂`. The mechanisms are those of the model before. -/
@[expose] public noncomputable def joined : Mechanisms fun X : High => ∀ Y : {Y : Kept // group Y = X}, LowVal Y.1 := fun _ w Y => marginal Y.1 fun Z => w (group Z) ⟨Z, rfl⟩

/-- **The second step of Example 4**: with `y₁` and `y₂` joined into one variable, the model is right about every intervention on the model before. -/
public theorem max_joined : IsConstructiveAbstraction (Alignment.mergeVariables (fun Y : Kept => LowVal Y) group group_surjective) marginal joined := by
  have := low_finite
  have (X : High) : Nonempty (∀ Y : {Y : Kept // group Y = X}, LowVal Y.1) := ⟨fun Y => Classical.arbitrary _⟩
  refine (isConstructiveAbstraction_iff fun X => Set.toFinite _).2 fun i _ i' _ h => ?_
  have key (v : Setting fun Y : Kept => LowVal Y) (w : Setting fun X : High => ∀ Y : {Y : Kept // group Y = X}, LowVal Y.1) (hw : ∀ X Y, w X Y = v Y.1) :
      w ∈ solutions (i'.act joined) ↔ v ∈ solutions (i.act marginal) := by
    have e : (fun Z => w (group Z) ⟨Z, rfl⟩) = v := funext fun Z => hw _ _
    have one (X : High) (Y : {Y : Kept // group Y = X}) : ((i'.value X).getD (joined X w)) Y = (i.value Y.1).getD (marginal Y.1 v) := by
      rcases h.cells X with ⟨e', hn⟩ | ⟨s, a, e', ha, hs⟩
      · rw [e', hn Y.1 (congrArg some Y.2)]
        change marginal Y.1 (fun Z => w (group Z) ⟨Z, rfl⟩) = marginal Y.1 v
        rw [e]
      · rw [e', hs ⟨Y.1, congrArg some Y.2⟩, Part.mem_some_iff.1 ha]; rfl
    constructor
    · intro hs Y
      have := congrFun (hs (group Y)) ⟨Y, rfl⟩
      rw [hw] at this
      exact this.trans (one _ ⟨Y, rfl⟩)
    · intro hs X
      funext Y
      rw [hw]
      exact (hs Y.1).trans (one X Y).symm
  refine ⟨fun v hv => ⟨fun X Y => v Y.1, (key v _ fun _ _ => rfl).2 hv, Alignment.mem_toSetting.2 fun X => Part.mem_some _⟩, fun w hw =>
    ⟨fun Z => w (group Z) ⟨Z, rfl⟩, (key _ w ?_).1 hw, Alignment.mem_toSetting.2 fun X => Part.mem_some_iff.2 (funext ?_)⟩⟩
  · rintro _ ⟨Y, rfl⟩; rfl
  · rintro ⟨Y, rfl⟩; rfl

/-- In this model `y` is the pair `(x₁ - x₂)⁺, (x₂ - x₁)⁺`, and `z = (y₁ + y₂ + x₁ + x₂) / 2`, as in print. -/
public theorem joined_eq (w : Setting fun X : High => ∀ Y : {Y : Kept // group Y = X}, LowVal Y.1) :
    joined .y w ⟨⟨.y₁, by simp⟩, rfl⟩ = max ((w .x₁ ⟨⟨.x₁, by simp⟩, rfl⟩).1 - (w .x₂ ⟨⟨.x₂, by simp⟩, rfl⟩).1) 0 ∧
      joined .y w ⟨⟨.y₂, by simp⟩, rfl⟩ = max ((w .x₂ ⟨⟨.x₂, by simp⟩, rfl⟩).1 - (w .x₁ ⟨⟨.x₁, by simp⟩, rfl⟩).1) 0 ∧
      joined .z w ⟨⟨.z, by simp⟩, rfl⟩ = (w .y ⟨⟨.y₁, by simp⟩, rfl⟩ + w .y ⟨⟨.y₂, by simp⟩, rfl⟩ + (w .x₁ ⟨⟨.x₁, by simp⟩, rfl⟩).1 + (w .x₂ ⟨⟨.x₂, by simp⟩, rfl⟩).1) / 2 :=
  ⟨rfl, rfl, rfl⟩

/-- The interventions that set the inputs to `x` and `1`, and the hidden units to `s` and `0`. -/
@[expose] public def setUnits (x : {x : ℝ // 0 < x}) (s : Option ℝ) : PartialSetting LowVal := ⟨fun
  | .x₁ => some x
  | .x₂ => some ⟨1, one_pos⟩
  | .y₁ => s
  | .y₂ => s.map fun _ => 0
  | .y₃ => none
  | .z => none⟩

private theorem setUnits_hard (x : {x : ℝ // 0 < x}) (s : Option ℝ) : setUnits x s ∈ Hard LowVal := by
  have : Finite Low := .of_injective (β := Fin 6) (fun | .x₁ => 0 | .x₂ => 1 | .y₁ => 2 | .y₂ => 3 | .y₃ => 4 | .z => 5) fun a b h => by
    cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  exact Set.toFinite _

/-- **The last step of Example 4 fails.** Print gives `y` the two values `0` and `1`, to say which input is larger. No partial map to two values and no mechanisms of the simple model make this a
constructive abstraction: with the inputs fixed, the output of the network still depends on the size of `y₁`. -/
public theorem max_not_two_valued : ¬ ∃ (δ : ℝ → ℝ → Part Bool) (hδ : ∀ b, ∃ s t, b ∈ δ s t) (F' : Mechanisms (HighVal Bool)),
    IsConstructiveAbstraction (alignment δ hδ) network F' := by
  rintro ⟨δ, hδ, F', h⟩
  have h := (isConstructiveAbstraction_iff (cells_finite δ hδ)).1 h
  have hdom (s : ℝ) (hs : 0 < s) : ∃ b, b ∈ δ s 0 := by
    let x : {x : ℝ // 0 < x} := ⟨1 + s, by linarith⟩
    let i' : PartialSetting (HighVal Bool) := ⟨fun | .x₁ => some x | .x₂ => some ⟨1, one_pos⟩ | .y => none | .z => none⟩
    have hi' : i' ∈ Hard (HighVal Bool) := by
      refine (Set.toFinite {High.x₁, High.x₂}).subset fun X hX => ?_
      cases X <;> simp [i', support] at hX ⊢
    have hA : (alignment δ hδ).Aligned (setUnits x none) i' := by
      refine ⟨fun Y hY => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment]), fun X => ?_⟩
      cases X with
      | x₁ => exact .inr ⟨fun Y => (fun | .x₁ => x | .x₂ => x | .y₁ => 0 | .y₂ => 0 | .y₃ => 0 | .z => 0 : Setting LowVal) Y.1, x, rfl, Part.mem_some _, fun ⟨Y, hY⟩ => by
          cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | x₂ => exact .inr ⟨fun Y => (fun | .x₁ => x | .x₂ => ⟨1, one_pos⟩ | .y₁ => 0 | .y₂ => 0 | .y₃ => 0 | .z => 0 : Setting LowVal) Y.1, ⟨1, one_pos⟩, rfl, Part.mem_some _,
          fun ⟨Y, hY⟩ => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | y => exact .inl ⟨rfl, fun Y hY => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | z => exact .inl ⟨rfl, fun Y hY => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
    obtain ⟨v, hv, -⟩ := network_unique (setUnits x none)
    obtain ⟨w, -, hw⟩ := (h _ (setUnits_hard _ _) i' hi' hA).1 v hv
    have h₁ : v .x₁ = x := hv .x₁
    have h₂ : v .x₂ = ⟨1, one_pos⟩ := hv .x₂
    have h₃ : v .y₁ = max ((v .x₁).1 - (v .x₂).1) 0 := hv .y₁
    have h₄ : v .y₂ = max ((v .x₂).1 - (v .x₁).1) 0 := hv .y₂
    have e₁ : v .y₁ = s := by rw [h₃, h₁, h₂]; simp [x, hs.le]
    have e₂ : v .y₂ = 0 := by rw [h₄, h₁, h₂]; simp [x, hs.le]
    have := Alignment.mem_toSetting.1 hw .y
    exact ⟨w .y, by rw [← e₁, ← e₂]; exact this⟩
  have hout (s t : ℝ) (b : Bool) (hs : b ∈ δ s 0) (ht : b ∈ δ t 0) : s = t := by
    let x : {x : ℝ // 0 < x} := ⟨1, one_pos⟩
    let i' : PartialSetting (HighVal Bool) := ⟨fun | .x₁ => some x | .x₂ => some x | .y => some b | .z => none⟩
    have hi' : i' ∈ Hard (HighVal Bool) := by
      refine (Set.toFinite {High.x₁, High.x₂, High.y}).subset fun X hX => ?_
      cases X <;> simp [i', support] at hX ⊢
    have hA (s : ℝ) (hs : b ∈ δ s 0) : (alignment δ hδ).Aligned (setUnits x (some s)) i' := by
      refine ⟨fun Y hY => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment]), fun X => ?_⟩
      let u : Setting LowVal := fun | .x₁ => x | .x₂ => x | .y₁ => s | .y₂ => 0 | .y₃ => 0 | .z => 0
      cases X with
      | x₁ => exact .inr ⟨fun Y => u Y.1, x, rfl, Part.mem_some _, fun ⟨Y, hY⟩ => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | x₂ => exact .inr ⟨fun Y => u Y.1, x, rfl, Part.mem_some _, fun ⟨Y, hY⟩ => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | y => exact .inr ⟨fun Y => u Y.1, b, rfl, hs, fun ⟨Y, hY⟩ => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
      | z => exact .inl ⟨rfl, fun Y hY => by cases Y <;> first | rfl | exact absurd hY (by simp [alignment])⟩
    have hz (s : ℝ) (v : Setting LowVal) (hv : v ∈ solutions ((setUnits x (some s)).act network)) : v .z = (s + 2) / 2 := by
      have h₁ : v .x₁ = x := hv .x₁
      have h₂ : v .x₂ = x := hv .x₂
      have h₃ : v .y₁ = s := hv .y₁
      have h₄ : v .y₂ = 0 := hv .y₂
      have h₅ : v .y₃ = max ((v .x₁).1 + (v .x₂).1) 0 := hv .y₃
      have h₆ : v .z = (v .y₁ + v .y₂ + v .y₃) / 2 := hv .z
      rw [h₆, h₃, h₄, h₅, h₁, h₂]
      norm_num [x]
    obtain ⟨v, hv, -⟩ := network_unique (setUnits x (some s))
    obtain ⟨w, hw, hvw⟩ := (h _ (setUnits_hard _ _) i' hi' (hA s hs)).1 v hv
    obtain ⟨v', hv', hvw'⟩ := (h _ (setUnits_hard _ _) i' hi' (hA t ht)).2 w hw
    have e : w .z = v .z := Part.mem_some_iff.1 (Alignment.mem_toSetting.1 hvw .z)
    have e' : w .z = v' .z := Part.mem_some_iff.1 (Alignment.mem_toSetting.1 hvw' .z)
    have := (e.symm.trans e')
    rw [hz s v hv, hz t v' hv'] at this
    linarith
  obtain ⟨b₁, h₁⟩ := hdom 1 one_pos
  obtain ⟨b₂, h₂⟩ := hdom 2 two_pos
  obtain ⟨b₃, h₃⟩ := hdom 3 three_pos
  have : b₁ = b₂ ∨ b₁ = b₃ ∨ b₂ = b₃ := by cases b₁ <;> cases b₂ <;> cases b₃ <;> simp
  rcases this with rfl | rfl | rfl
  · exact absurd (hout 1 2 _ h₁ h₂) (by norm_num)
  · exact absurd (hout 1 3 _ h₁ h₃) (by norm_num)
  · exact absurd (hout 2 3 _ h₂ h₃) (by norm_num)

/-! ### What holds instead of the last step

To say which input is larger, `y` has to be read as "`y₂` is not positive"; the paper has "`y₁` is not negative", which always holds. And to set `y` in the simple model cannot mean to set `y₁` and `y₂` to fixed numbers in the network, by
`max_not_two_valued`. Here it means to replace their mechanisms by others that also read the inputs. This is not the constructive abstraction that the paper claims, but an exact transformation of another kind. -/

/-- The model of the last step: `y` says whether `x₁ ≥ x₂`, and `z = y x₁ + (1 - y) x₂`. -/
@[expose] public noncomputable def chooser : Mechanisms (HighVal Bool)
  | .x₁, _ => ⟨1, one_pos⟩
  | .x₂, _ => ⟨1, one_pos⟩
  | .y, v => decide ((v .x₂).1 ≤ (v .x₁).1)
  | .z, v => (if v .y = true then 1 else 0) * (v .x₁).1 + (1 - if v .y = true then 1 else 0) * (v .x₂).1

/-- The state of the network as a state of this model: `y` says whether `y₂` is not positive. -/
@[expose] public noncomputable def choice : Alignment LowVal (HighVal Bool) :=
  alignment (fun _ t => Part.some (decide (t ≤ 0))) fun b => ⟨0, if b then 0 else 1, by cases b <;> simp⟩

/-- New mechanisms for `y₁` and `y₂`, which read the inputs, **say `b`** if they have the sign that stands for `b`, and if they give the output what it needs to be `x₁` (for `b = true`) or `x₂`. The mechanisms of the network say `true` where `x₁ ≥ x₂`
and `false` elsewhere. -/
@[expose] public def Says (b : Bool) (g₁ g₂ : ℝ → ℝ → ℝ) : Prop := ∀ s t, g₁ s t + g₂ s t = (if b then s - t else t - s) ∧ (g₂ s t ≤ 0 ↔ b = true)

/-- **What a change of the network means in the simple model.** The inputs and the output may be set to values, `y₃` is left alone, and the mechanisms of `y₁` and `y₂` stay, or get new ones that say `b`. -/
@[expose] public def Means (i : PartialSetting fun X => Setting LowVal → LowVal X) (i' : PartialSetting (HighVal Bool)) : Prop :=
  i.value .y₃ = none ∧ i.value .x₁ = (i'.value .x₁).map (fun a _ => a) ∧ i.value .x₂ = (i'.value .x₂).map (fun a _ => a) ∧ i.value .z = (i'.value .z).map (fun a _ => a) ∧
    ((i.value .y₁ = none ∧ i.value .y₂ = none ∧ i'.value .y = none) ∨
      ∃ b g₁ g₂, Says b g₁ g₂ ∧ i.value .y₁ = some (fun v => g₁ (v .x₁).1 (v .x₂).1) ∧ i.value .y₂ = some (fun v => g₂ (v .x₁).1 (v .x₂).1) ∧ i'.value .y = some b)

private theorem const_injective {V : Type} {Val : V → Type} [∀ X, Nonempty (Val X)] {α : Type} : Function.Injective (Option.map (fun (a : α) (_ : Setting Val) => a)) :=
  Option.map_injective fun _ _ h => congrFun h fun _ => Classical.arbitrary _

/-- What is known of `y` in `i` is kept in `j`. -/
private theorem Means.mono {i j : PartialSetting fun X => Setting LowVal → LowVal X} {i' j' : PartialSetting (HighVal Bool)} (hi : Means i i') (hj : Means j j')
    (h : ∀ X a, i.value X = some a → j.value X = some a) : ∀ X a, i'.value X = some a → j'.value X = some a := by
  obtain ⟨-, a₁, a₂, a₃, ha⟩ := hi
  obtain ⟨-, b₁, b₂, b₃, hb⟩ := hj
  intro X a hX
  cases X with
  | x₁ => rw [hX] at a₁; exact const_injective (Val := LowVal) (b₁.symm.trans (h _ _ a₁))
  | x₂ => rw [hX] at a₂; exact const_injective (Val := LowVal) (b₂.symm.trans (h _ _ a₂))
  | z => rw [hX] at a₃; exact const_injective (Val := LowVal) (b₃.symm.trans (h _ _ a₃))
  | y =>
    rcases ha with ⟨-, -, e⟩ | ⟨b, g₁, g₂, hg, -, e₂, e⟩
    · rw [e] at hX; simp at hX
    · obtain rfl : b = a := Option.some_injective _ (e.symm.trans hX)
      have e₂' := h _ _ e₂
      rcases hb with ⟨-, e', -⟩ | ⟨c, k₁, k₂, hk, -, e', e''⟩
      · rw [e'] at e₂'; simp at e₂'
      · rw [e'', Option.some_inj]
        have := congrFun (Option.some_injective _ (e'.symm.trans e₂')) fun | .x₁ => ⟨1, one_pos⟩ | .x₂ => ⟨1, one_pos⟩ | .y₁ => (0 : ℝ) | .y₂ => (0 : ℝ) | .y₃ => (0 : ℝ) | .z => (0 : ℝ)
        have h₁ := (hg 1 1).2
        have h₂ := (hk 1 1).2
        rw [show k₂ 1 1 = g₂ 1 1 from this] at h₂
        exact Bool.eq_iff_iff.2 (h₂.symm.trans h₁)

private theorem Means.unique {i : PartialSetting fun X => Setting LowVal → LowVal X} {i' j' : PartialSetting (HighVal Bool)} (h : Means i i') (h' : Means i j') : i' = j' := by
  refine PartialSetting.ext (funext fun X => Option.ext fun a => ⟨h.mono h' (fun _ _ h => h) X a, h'.mono h (fun _ _ h => h) X a⟩)

/-- What a change of the network means, as a partial map. -/
@[expose] public noncomputable def meaning : Hard (fun X => Setting LowVal → LowVal X) →. Hard (HighVal Bool) := fun i => ⟨∃ i' : Hard (HighVal Bool), Means i.1 i'.1, fun h => h.choose⟩

private theorem mem_meaning {i : Hard fun X => Setting LowVal → LowVal X} {i' : Hard (HighVal Bool)} : i' ∈ meaning i ↔ Means i.1 i'.1 :=
  ⟨fun ⟨h, e⟩ => e ▸ h.choose_spec, fun h => ⟨⟨i', h⟩, Subtype.ext ((Exists.choose_spec (⟨i', h⟩ : ∃ i' : Hard (HighVal Bool), Means i.1 i'.1)).unique h)⟩⟩

private theorem chooser_unique (i : PartialSetting (HighVal Bool)) : ∃! v, v ∈ solutions (i.act chooser) :=
  existsUnique_solution_act (r := fun Y X => depth' Y < depth' X) (InvImage.wf depth' Nat.lt_wfRel.wf) (fun X v w h => by
    cases X with
    | x₁ => rfl
    | x₂ => rfl
    | y => simp only [chooser, h .x₁ (by decide), h .x₂ (by decide)]
    | z => simp only [chooser, h .x₁ (by decide), h .x₂ (by decide), h .y (by decide)]) i

/-- The changes of the network, and how they act: each variable may get any new mechanism. -/
public noncomputable abbrev softAct : Hard (fun X => Setting LowVal → LowVal X) →ₙ* Interventional LowVal := ((fillHom fun X => Setting LowVal → LowVal X).comp (Hard _).subtype).toMulHom

/-- **What holds instead of the last step of Example 4: "`y` says which input is larger, and the output is that input" is an exact transformation of the network**, for every intervention on the simple model. To set the inputs or the output means the same in
both models. To set `y` to `b` means to give `y₁` and `y₂` mechanisms that say `b`. -/
public theorem max_two_valued : IsExactTransformation softAct ((actHom (HighVal Bool)).comp (Hard (HighVal Bool)).subtype).toMulHom network chooser choice.toSetting meaning where
  algebra := hard_isInterventionAlgebra
  algebra' := hard_isInterventionAlgebra
  surjective w := by
    refine ⟨fun | .x₁ => w .x₁ | .x₂ => w .x₂ | .y₁ => (0 : ℝ) | .y₂ => (if w .y = true then 0 else 1 : ℝ) | .y₃ => (0 : ℝ) | .z => w .z, Alignment.mem_toSetting.2 fun X => ?_⟩
    cases X with
    | y =>
      refine Part.mem_some_iff.2 ?_
      change w .y = decide ((if w .y = true then 0 else 1 : ℝ) ≤ 0)
      cases w .y <;> simp
    | _ => exact Part.mem_some _
  surjective' i' := by
    have := low_finite
    let i : PartialSetting fun X => Setting LowVal → LowVal X := ⟨fun
      | .x₁ => (i'.1.value .x₁).map fun a _ => a
      | .x₂ => (i'.1.value .x₂).map fun a _ => a
      | .y₁ => (i'.1.value .y).map fun b v => if b = true then (v .x₁).1 - (v .x₂).1 else (v .x₂).1 - (v .x₁).1 - 1
      | .y₂ => (i'.1.value .y).map fun b _ => if b = true then 0 else 1
      | .y₃ => none
      | .z => (i'.1.value .z).map fun a _ => a⟩
    refine ⟨⟨i, Set.toFinite _⟩, mem_meaning.2 ⟨rfl, rfl, rfl, rfl, ?_⟩⟩
    rcases h : i'.1.value .y with _ | b
    · exact .inl ⟨by simp [i, h], by simp [i, h], rfl⟩
    · refine .inr ⟨b, fun s t => if b = true then s - t else t - s - 1, fun _ _ => if b = true then 0 else 1, fun s t => ?_, by simp [i, h], by simp [i, h], rfl⟩
      cases b <;> simp
  mono i j i' j' hi hj hij := by
    have h := (mem_meaning.1 hi).mono (mem_meaning.1 hj) (le_iff.1 (congrArg Subtype.val hij))
    exact Subtype.ext (le_iff.2 h)
  commutes i i' hii := by
    have hm := mem_meaning.1 hii
    obtain ⟨h₃, h₁, h₂, hz, hy⟩ := hm
    have low : ∃ v, v ∈ solutions (i.1.fill network) := by
      refine (existsUnique_solution (r := fun Y X => depth Y < depth X) (InvImage.wf depth Nat.lt_wfRel.wf) fun X v w h => ?_).exists
      change (i.1.value X).getD (network X) v = (i.1.value X).getD (network X) w
      cases X with
      | x₁ => rw [h₁]; cases i'.1.value .x₁ <;> rfl
      | x₂ => rw [h₂]; cases i'.1.value .x₂ <;> rfl
      | y₁ => rcases hy with ⟨e, -, -⟩ | ⟨b, g₁, g₂, -, e, -, -⟩ <;> rw [e] <;> simp only [Option.getD_none, Option.getD_some, network, h .x₁ (by decide), h .x₂ (by decide)]
      | y₂ => rcases hy with ⟨-, e, -⟩ | ⟨b, g₁, g₂, -, -, e, -⟩ <;> rw [e] <;> simp only [Option.getD_none, Option.getD_some, network, h .x₁ (by decide), h .x₂ (by decide)]
      | y₃ => rw [h₃]; simp only [Option.getD_none, network, h .x₁ (by decide), h .x₂ (by decide)]
      | z =>
        rw [hz]
        cases i'.1.value .z
        · simp only [Option.map_none, Option.getD_none, network, h .y₁ (by decide), h .y₂ (by decide), h .y₃ (by decide)]
        · rfl
    have step : ∀ v ∈ solutions (i.1.fill network), ∃ w ∈ solutions (i'.1.act chooser), w ∈ choice.toSetting v := by
      intro v hv
      have hv (X : Low) : v X = (i.1.value X).getD (network X) v := hv X
      have v₃ : v .y₃ = (v .x₁).1 + (v .x₂).1 := by
        have := hv .y₃
        rw [h₃] at this
        exact this.trans (max_eq_left (add_pos (v .x₁).2 (v .x₂).2).le)
      -- `y₁` and `y₂` give the output what it needs, whether they were replaced or not
      have sum : ∃ b : Bool, (i'.1.value .y).getD (decide ((v .x₂).1 ≤ (v .x₁).1)) = b ∧ (v .y₂ ≤ 0 ↔ b = true) ∧ v .y₁ + v .y₂ = if b then (v .x₁).1 - (v .x₂).1 else (v .x₂).1 - (v .x₁).1 := by
        have e₁ := hv .y₁
        have e₂ := hv .y₂
        rcases hy with ⟨a₁, a₂, a⟩ | ⟨b, g₁, g₂, hg, a₁, a₂, a⟩
        · rw [a₁] at e₁
          rw [a₂] at e₂
          have e₁ : v .y₁ = max ((v .x₁).1 - (v .x₂).1) 0 := e₁
          have e₂ : v .y₂ = max ((v .x₂).1 - (v .x₁).1) 0 := e₂
          refine ⟨_, by rw [a, Option.getD_none], ?_, ?_⟩
          · rw [e₂]; simp
          · rw [e₁, e₂]
            by_cases h : (v .x₂).1 ≤ (v .x₁).1
            · rw [max_eq_left (sub_nonneg.2 h), max_eq_right (sub_nonpos.2 h)]; simp [h]
            · have h' := (not_le.1 h).le
              rw [max_eq_right (sub_nonpos.2 h'), max_eq_left (sub_nonneg.2 h')]; simp [h]
        · rw [a₁] at e₁
          rw [a₂] at e₂
          have e₁ : v .y₁ = g₁ (v .x₁).1 (v .x₂).1 := e₁
          have e₂ : v .y₂ = g₂ (v .x₁).1 (v .x₂).1 := e₂
          exact ⟨b, by rw [a]; rfl, by rw [e₂]; exact (hg _ _).2, by rw [e₁, e₂]; exact (hg _ _).1⟩
      obtain ⟨b, hb, hb', hsum⟩ := sum
      let w : Setting (HighVal Bool) := fun | .x₁ => v .x₁ | .x₂ => v .x₂ | .y => b | .z => v .z
      refine ⟨w, fun X => ?_, Alignment.mem_toSetting.2 fun X => ?_⟩
      · cases X with
        | x₁ =>
          have := hv .x₁
          rw [h₁] at this
          change v .x₁ = (i'.1.value .x₁).getD ⟨1, one_pos⟩
          cases h : i'.1.value .x₁ <;> rw [h] at this <;> exact this
        | x₂ =>
          have := hv .x₂
          rw [h₂] at this
          change v .x₂ = (i'.1.value .x₂).getD ⟨1, one_pos⟩
          cases h : i'.1.value .x₂ <;> rw [h] at this <;> exact this
        | y => exact hb.symm
        | z =>
          have := hv .z
          rw [hz] at this
          change v .z = (i'.1.value .z).getD ((if b = true then 1 else 0) * (v .x₁).1 + (1 - if b = true then 1 else 0) * (v .x₂).1)
          cases h : i'.1.value .z with
          | some a => rw [h] at this; exact this
          | none =>
            rw [h] at this
            have this : v .z = (v .y₁ + v .y₂ + v .y₃) / 2 := this
            rw [this, hsum, v₃, Option.getD_none]
            cases b <;> simp
            ring
      · cases X with
        | y => exact Part.mem_some_iff.2 (Bool.eq_iff_iff.2 (hb'.symm.trans decide_eq_true_iff.symm))
        | _ => exact Part.mem_some _
    refine image_eq_some_image_iff.2 ⟨step, fun w hw => ?_⟩
    obtain ⟨v, hv⟩ := low
    obtain ⟨w', hw', hvw⟩ := step v hv
    exact ⟨v, hv, (chooser_unique i'.1).unique hw' hw ▸ hvw⟩

/-! ## Values merged -/

/-- `X = 3` and `Y = X + 1`. -/
@[expose] public def successor : Mechanisms (fun _ : Bool => ℕ) := fun X v => if X then v false + 1 else 3

/-- `X` is odd, and `Y` is odd if `X` is not. -/
@[expose] public def flips : Mechanisms (fun _ : Bool => Bool) := fun X v => if X then !(v false) else true

private theorem successor_unique (i : PartialSetting fun _ : Bool => ℕ) : ∃! v, v ∈ solutions (i.act successor) :=
  existsUnique_solution_act (r := (· < ·)) wellFounded_lt (fun X v w h => by cases X <;> simp [successor, h false]) i

private theorem flips_unique (i : PartialSetting fun _ : Bool => Bool) : ∃! v, v ∈ solutions (i.act flips) :=
  existsUnique_solution_act (r := (· < ·)) wellFounded_lt (fun X v w h => by cases X <;> simp [flips, h false]) i

/-- Keep only whether a number is odd. -/
@[expose] public def odds : Alignment (fun _ : Bool => ℕ) (fun _ : Bool => Bool) :=
  Alignment.mergeValues (fun _ n => Part.some (n % 2 == 1)) fun _ a => ⟨if a then 1 else 0, by cases a <;> simp⟩

/-- **To know only whether the numbers are odd is a correct description** of `Y = X + 1`: many interventions on the numbers become one intervention on "odd". -/
public theorem parity : IsConstructiveAbstraction odds successor flips := by
  refine isConstructiveAbstraction_of_unique (fun X => Set.toFinite _) (fun i _ => (successor_unique i).exists) (fun i _ v hv w hw => (flips_unique i).unique hv hw)
    fun i _ i' _ h v hv => ⟨fun X => v X % 2 == 1, fun X => ?_, Alignment.mem_toSetting.2 fun X => Part.mem_some _⟩
  have hv := hv X
  rcases h.cells X with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
  · simp only [act, hn X rfl, Option.getD_none] at hv
    simp only [act, e, Option.getD_none]
    cases X
    · simp only [successor, Bool.false_eq_true, if_false] at hv
      simp [hv, flips]
    · simp only [successor, if_true] at hv
      simp only [hv, flips, if_true]
      rcases Nat.mod_two_eq_zero_or_one (v false) with h | h <;> simp [Nat.add_mod, h]
  · simp only [act, hs ⟨X, rfl⟩, Option.getD_some] at hv
    simp only [act, e, Option.getD_some, Part.mem_some_iff.1 ha, hv]
    rfl

/-- `X` is not even, and `Y` is even if `X` is not. -/
@[expose] public def evens : Mechanisms (fun _ : Bool => Bool) := fun X v => if X then !(v false) else false

private theorem evens_unique (i : PartialSetting fun _ : Bool => Bool) : ∃! v, v ∈ solutions (i.act evens) :=
  existsUnique_solution_act (r := (· < ·)) wellFounded_lt (fun X v w h => by cases X <;> simp [evens, h false]) i

/-- "Even" in place of "odd". -/
@[expose] public def negated : Alignment (fun _ : Bool => Bool) (fun _ : Bool => Bool) := Alignment.mergeValues (fun _ b => Part.some (!b)) fun _ a => ⟨!a, by simp⟩

/-- To say "even" in place of "odd" is a correct description. -/
public theorem renamed : IsConstructiveAbstraction negated flips evens := by
  refine isConstructiveAbstraction_of_unique (fun X => Set.toFinite _) (fun i _ => (flips_unique i).exists) (fun i _ v hv w hw => (evens_unique i).unique hv hw)
    fun i _ i' _ h v hv => ⟨fun X => !(v X), fun X => ?_, Alignment.mem_toSetting.2 fun X => Part.mem_some _⟩
  have hv := hv X
  rcases h.cells X with ⟨e, hn⟩ | ⟨s, a, e, ha, hs⟩
  · simp only [act, hn X rfl, Option.getD_none] at hv
    simp only [act, e, Option.getD_none]
    cases X
    · simp only [flips, Bool.false_eq_true, if_false] at hv
      simp [hv, evens]
    · simp only [flips, if_true] at hv
      simp [hv, evens]
  · simp only [act, hs ⟨X, rfl⟩, Option.getD_some] at hv
    simp only [act, e, Option.getD_some, Part.mem_some_iff.1 ha, hv]
    rfl

/-- **Two descriptions, one after the other**: from numbers to "odd", and from "odd" to "even". -/
public theorem parity_renamed : IsExactTransformation ((actHom fun _ : Bool => ℕ).comp (Hard _).subtype).toMulHom ((actHom fun _ : Bool => Bool).comp (Hard _).subtype).toMulHom successor evens
    (negated.toSetting.comp odds.toSetting) (negated.toHard.comp odds.toHard) := AISafetyAtlas.Causal.Interventions.IsExactTransformation.comp renamed parity

open MeasureTheory in
/-- **A correct description has the full score.** Two sets of states count `1` if they are equal and `0` if not, the statistic is the mean, and the only intervention is the empty one. -/
public theorem renamed_score : ∃ (_ : MeasurableSpace negated.toHard.Dom) (P : Measure negated.toHard.Dom) (_ : IsProbabilityMeasure P),
    score ((actHom fun _ : Bool => Bool).comp (Hard _).subtype).toMulHom ((actHom fun _ : Bool => Bool).comp (Hard _).subtype).toMulHom flips evens negated.toSetting negated.toHard P
      (by classical exact fun T T' => if T = T' then 1 else 0) (fun μ => ∫ x, x ∂μ) = 1 := by
  classical
  have h1 : (1 : Hard fun _ : Bool => Bool) ∈ negated.toHard 1 := Alignment.mem_toHard.2 ⟨fun _ _ => rfl, fun _ => .inl ⟨rfl, fun _ _ => rfl⟩⟩
  let _ : MeasurableSpace negated.toHard.Dom := ⊤
  refine ⟨⊤, Measure.dirac ⟨1, Part.dom_iff_mem.2 ⟨_, h1⟩⟩, inferInstance, ?_⟩
  rw [AISafetyAtlas.Causal.Interventions.IsExactTransformation.score_eq renamed _ (c := 1) (fun T => if_pos rfl)]
  exact integral_dirac _ _

open MeasureTheory in
/-- So it is a `9/10`-approximate abstraction. -/
public theorem renamed_approximate : ∃ (_ : MeasurableSpace negated.toHard.Dom) (P : Measure negated.toHard.Dom) (_ : IsProbabilityMeasure P),
    IsApproximateAbstraction ((actHom fun _ : Bool => Bool).comp (Hard _).subtype).toMulHom ((actHom fun _ : Bool => Bool).comp (Hard _).subtype).toMulHom flips evens
      negated.toSetting negated.toHard P (by classical exact fun T T' => if T = T' then 1 else 0) (fun μ => ∫ x, x ∂μ) (9 / 10) := by
  obtain ⟨m, P, hP, h⟩ := renamed_score
  refine ⟨m, P, hP, ?_⟩
  rw [IsApproximateAbstraction, h]
  norm_num

/-! ## New coordinates -/

/-- The new variables are the sum and the difference of the old ones, up to a factor. -/
@[expose] public noncomputable def turn : Setting (fun _ : Bool => ℝ) ≃ Setting (fun _ : Bool => ℝ) where
  toFun v X := if X then v false - v true else v false + v true
  invFun w X := if X then (w false - w true) / 2 else (w false + w true) / 2
  left_inv v := by funext X; cases X <;> simp
  right_inv w := by funext X; cases X <;> simp <;> ring

/-- Both variables are constant. -/
@[expose] public def still : Mechanisms (fun _ : Bool => ℝ) := fun X _ => if X then 1 else 2

/-- **An intervention on one new variable changes both old ones.** To set the sum to `10` and keep the difference `1` gives `5.5` and `4.5`. -/
public theorem rotated : solutions ((pull turn (actHom _ (single false 10))).unop still) = {fun X => if X then 9 / 2 else 11 / 2} := by
  ext v
  rw [pull_act, mem_solutions, Set.mem_singleton_iff, funext_iff]
  refine forall_congr' fun X => ?_
  cases X <;> simp [turn, fill, still, single] <;> norm_num

/-- The model in the new variables is an exact transformation of the old one. -/
public theorem turn_exact : IsExactTransformation
    ((hardInterventionals fun _ : Bool => ℝ).map (pull turn : Interventional (fun _ : Bool => ℝ) →* Interventional fun _ : Bool => ℝ)).subtype.toMulHom
    (hardInterventionals fun _ : Bool => ℝ).subtype.toMulHom still (translate turn still) (fun v => Part.some (turn v))
    (fun i => Part.some (((pull turn).submonoidMap (hardInterventionals fun _ : Bool => ℝ)).symm i)) := translate_hard turn still

end AISafetyAtlas.Examples.Causal.Abstraction
