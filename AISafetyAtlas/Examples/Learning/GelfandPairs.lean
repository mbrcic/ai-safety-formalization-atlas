module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import AISafetyAtlas.Learning.GelfandPairs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic

/-!
# Shuffled lists, and the circle as a Gelfand pair

* `shuffled_copies` -- shuffle `k` copies of a list of `n` numbers and multiply them place by place. The mean of the products is the `k`-th power of the mean of the list, up to a mean squared error of one part in `n - 1` of the scale. Nothing is assumed. One number per step is kept, since permutations
  leave only two irreducible parts, of dimensions `1` and `n - 1` (`isMultiplicityFree_perm`).
* `shuffled_lists_size`, `shuffled_lists_constants`, `shuffled_lists_step_errors` -- a different function at each step, shuffled at
  random, so the laws differ from step to step: the size of the product is the product of the sizes, keeping the constants costs one
  part in `n - 1`, and the errors of the steps are uncorrelated and add up. `shuffled_lists_kernel`: the kernel of the product is the
  product of the kernels.
* `shuffled_lists_trace`, `shuffled_lists_times` -- the size of the product is the sum of the two weights, each counted as often as its part has dimensions; and the product times a fixed function.
* `cube_monomials_orthogonal` -- on the cube the parts are orthogonal because they are irreducible and different.
* `random_lines_kernel` -- the kernel of a product of random lines through zero, which have no common bound.
* `shuffled_lists_sampling` -- the error of sampling the same product at random places.
* `isMultiplicityFree_circle` -- on a circle each frequency is one part.
* `turning_operators_comm` -- operators that commute with every turn commute with each other.
* `constant_of_turns` -- what no turn changes is constant.
* `random_height` -- a wave whose height is a normal number, as a random element of L² that has values.
* `exists_gelfandDecomposition`, `frequencies_error` -- the circle in the form `G ⧸ H` of the main theorem.
-/

namespace AISafetyAtlas.Examples.Learning.GelfandPairs

open MeasureTheory ProbabilityTheory Finset
open AISafetyAtlas.Learning.CommutingKernels AISafetyAtlas.Learning.MultiplicityFree AISafetyAtlas.Learning.GelfandPairs
open scoped ComplexConjugate InnerProductSpace ENNReal

set_option linter.unusedSectionVars false

/-! ### Exchangeable inputs -/

section
variable {n : ℕ} [NeZero n]

/-- The uniform measure on `n` inputs. -/
public noncomputable abbrev uniform (n : ℕ) : Measure (Fin n) := uniformOn Set.univ

private theorem point_pos (x : Fin n) : uniform n {x} ≠ 0 := by
  rw [uniformOn_univ]; simp

private theorem everywhere {p : Fin n → Prop} (h : ∀ᵐ x ∂uniform n, p x) (x : Fin n) : p x := by
  by_contra hx
  exact point_pos x (measure_mono_null (Set.singleton_subset_iff.2 hx) h)

/-- Any permutation keeps the uniform measure. -/
public theorem measurePreserving_perm (σ : Equiv.Perm (Fin n)) : MeasurePreserving (σ : Fin n → Fin n) (uniform n) (uniform n) := by
  refine ⟨measurable_of_finite _, Measure.ext_of_singleton fun x => ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton x), uniformOn_univ, uniformOn_univ]
  have : (σ : Fin n → Fin n) ⁻¹' {x} = {σ.symm x} := by ext y; simp [Equiv.eq_symm_apply]
  rw [this]; simp

private noncomputable abbrev Space (n : ℕ) := Lp ℂ 2 (uniform n)

private theorem all_memLp (g : Fin n → ℂ) : MemLp g 2 (uniform n) := MemLp.of_bound (measurable_of_finite g).aestronglyMeasurable (∑ x, ‖g x‖) (.of_forall fun x => single_le_sum (f := fun x => ‖g x‖) (fun _ _ => norm_nonneg _) (mem_univ x))

private noncomputable def el (g : Fin n → ℂ) : Space n := (all_memLp g).toLp

private theorem el_apply (g : Fin n → ℂ) (x : Fin n) : el g x = g x := everywhere (all_memLp g).coeFn_toLp x

private theorem ext_el {u w : Space n} (h : ∀ x, u x = w x) : u = w := Lp.ext (.of_forall h)

private theorem move_apply (σ : Equiv.Perm (Fin n)) (u : Space n) (x : Fin n) : moves (measurePreserving_perm (n := n)) σ u x = u (σ x) := everywhere (Lp.coeFn_compMeasurePreserving u (measurePreserving_perm σ)) x

private theorem add_ap (u w : Space n) (x : Fin n) : (u + w : Space n) x = u x + w x := everywhere (Lp.coeFn_add u w) x
private theorem sub_ap (u w : Space n) (x : Fin n) : (u - w : Space n) x = u x - w x := everywhere (Lp.coeFn_sub u w) x
private theorem smul_ap (c : ℂ) (u : Space n) (x : Fin n) : (c • u : Space n) x = c * u x := everywhere (Lp.coeFn_smul c u) x
private theorem zero_ap (x : Fin n) : (0 : Space n) x = 0 := everywhere (Lp.coeFn_zero ℂ 2 (uniform n)) x

private noncomputable def toFun : Space n ≃ₗ[ℂ] (Fin n → ℂ) where
  toFun u := u
  invFun := el
  map_add' u w := funext (add_ap u w)
  map_smul' c u := funext (smul_ap c u)
  left_inv _ := ext_el (el_apply _)
  right_inv g := funext (el_apply g)

private noncomputable instance : FiniteDimensional ℂ (Space n) := toFun.symm.finiteDimensional

/-- Two parts: the constant functions, and the functions with mean zero. -/
public noncomputable def constantsAndRest (n : ℕ) [NeZero n] (b : Bool) : Submodule ℂ (Lp ℂ 2 (uniform n)) :=
  bif b then (ℂ ∙ (memLp_const (1 : ℂ) : MemLp (fun _ : Fin n => (1 : ℂ)) 2 (uniform n)).toLp)ᗮ else ℂ ∙ (memLp_const (1 : ℂ) : MemLp (fun _ : Fin n => (1 : ℂ)) 2 (uniform n)).toLp

private theorem parts_false : constantsAndRest n false = ℂ ∙ (el fun _ => 1) := rfl
private theorem parts_true : constantsAndRest n true = (ℂ ∙ (el fun _ => 1))ᗮ := rfl

private theorem mem_true (u : Space n) : u ∈ constantsAndRest n true ↔ ∑ x, u x = 0 := by
  rw [parts_true, Submodule.mem_orthogonal_singleton_iff_inner_right, L2.inner_def, integral_fintype (.of_finite)]
  have w (x : Fin n) : (uniform n).real {x} = (n : ℝ)⁻¹ := by rw [measureReal_def, uniformOn_univ]; simp
  simp only [w, el_apply, RCLike.inner_apply, map_one, mul_one, ← smul_sum]
  rw [smul_eq_zero_iff_right (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne n)))]

private noncomputable def edge (i j : Fin n) : Space n := el fun x => (if x = i then 1 else 0) - if x = j then 1 else 0

/-- **Permutations of `n` inputs leave two irreducible parts, which are different.** -/
public theorem isMultiplicityFree_perm (hn : 2 ≤ n) : IsMultiplicityFree (moves (measurePreserving_perm (n := n))) (constantsAndRest n) := by
  have one0 : (el fun _ => 1 : Space n) ≠ 0 := fun h => by
    have := el_apply (n := n) (fun _ => 1) 0; rw [h, zero_ap] at this; exact zero_ne_one this
  have one_fix (σ : Equiv.Perm (Fin n)) : moves (measurePreserving_perm (n := n)) σ (el fun _ => 1) = el fun _ => 1 := ext_el fun x => by rw [move_apply, el_apply, el_apply]
  have st (b : Bool) (σ : Equiv.Perm (Fin n)) (u : Space n) (hu : u ∈ constantsAndRest n b) : moves (measurePreserving_perm (n := n)) σ u ∈ constantsAndRest n b := by
    cases b
    · rw [parts_false] at hu ⊢
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
      rw [map_smul, one_fix]; exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
    · rw [mem_true] at hu ⊢
      simp only [move_apply]; rw [← hu]; exact Equiv.sum_comp σ u
  have i01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have edge_mem (i j : Fin n) : edge i j ∈ constantsAndRest n true := by rw [mem_true]; simp [edge, el_apply]
  refine ⟨fun b => Submodule.closed_of_finiteDimensional _, fun b => ?_, st, fun b W hW _ hs => ?_, fun b b' hb => ?_, ?_, fun b b' hT => ?_⟩
  · cases b
    · rw [parts_false, ne_eq, Submodule.span_singleton_eq_bot]; exact one0
    · refine (Submodule.ne_bot_iff _).2 ⟨_, edge_mem ⟨0, by omega⟩ ⟨1, by omega⟩, fun h => ?_⟩
      have := el_apply (n := n) (fun x => (if x = ⟨0, by omega⟩ then 1 else 0) - if x = ⟨1, by omega⟩ then 1 else 0) ⟨0, by omega⟩
      rw [show el _ = edge _ _ from rfl, h, zero_ap] at this
      simp at this
  · cases b
    · rw [parts_false] at hW ⊢
      exact (nonzero_span_atom _ one0).le_iff.1 hW
    · by_cases hb : W = ⊥
      · exact Or.inl hb
      refine Or.inr (le_antisymm hW fun v hv => ?_)
      obtain ⟨w, hw, w0⟩ := (Submodule.ne_bot_iff W).1 hb
      -- some two values differ
      obtain ⟨i, j, hij⟩ : ∃ i j, w i ≠ w j := by
        by_contra hc
        push Not at hc
        have s := (mem_true w).1 (hW hw)
        rw [sum_congr rfl fun x _ => hc x 0] at s
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, NeZero.ne n, false_or] at s
        exact w0 (ext_el fun x => by rw [hc x 0, s, zero_ap])
      have ne : i ≠ j := fun h => hij (by rw [h])
      have e1 : edge i j ∈ W := by
        have : edge i j = (w i - w j)⁻¹ • (w - moves (measurePreserving_perm (n := n)) (Equiv.swap i j) w) := ext_el fun x => by
          rw [smul_ap, sub_ap, move_apply, edge, el_apply]
          have d := sub_ne_zero.2 hij
          by_cases h1 : x = i
          · subst h1; rw [Equiv.swap_apply_left]; simp [ne, d]
          by_cases h2 : x = j
          · subst h2; rw [Equiv.swap_apply_right]; simp only [h1, if_false, if_true]; field_simp; ring
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [h1, h2]
        rw [this]; exact W.smul_mem _ (W.sub_mem hw (hs _ _ hw))
      have e2 (x y : Fin n) (hxy : x ≠ y) : edge x y ∈ W := by
        obtain ⟨σ, h1, h2⟩ : ∃ σ : Equiv.Perm (Fin n), σ x = i ∧ σ y = j := by
          refine ⟨(Equiv.swap x i).trans (Equiv.swap (Equiv.swap x i y) j), ?_, by simp⟩
          have : i ≠ Equiv.swap x i y := fun h => hxy ((Equiv.swap x i).injective (by rw [Equiv.swap_apply_left]; exact h))
          simp [Equiv.swap_apply_of_ne_of_ne this ne]
        have : edge x y = moves (measurePreserving_perm (n := n)) σ (edge i j) := ext_el fun z => by
          rw [move_apply, edge, edge, el_apply, el_apply]
          simp only [← h1, ← h2, EmbeddingLike.apply_eq_iff_eq]
        rw [this]; exact hs _ _ e1
      have ex : v = ∑ x, v x • edge x 0 := by
        apply toFun.injective
        rw [map_sum]; funext z
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change v z = ∑ x, v x * edge x 0 z
        simp only [edge, el_apply, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
        have := (mem_true v).1 hv
        split_ifs <;> simp [this]
      rw [ex]
      refine W.sum_mem fun x _ => W.smul_mem _ ?_
      by_cases hx : x = 0
      · subst hx
        have : edge (0 : Fin n) 0 = 0 := ext_el fun z => by rw [edge, el_apply, zero_ap, sub_self]
        rw [this]; exact W.zero_mem
      · exact e2 x 0 hx
  · cases b <;> cases b'
    · exact absurd rfl hb
    · exact Submodule.isOrtho_orthogonal_right _
    · exact Submodule.isOrtho_orthogonal_left _
    · exact absurd rfl hb
  · rw [iSup_bool_eq, parts_true, parts_false, sup_comm, Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact top_le_iff.1 (Submodule.le_topologicalClosure _)
  · have no (T : constantsAndRest n false ≃L[ℂ] constantsAndRest n true) (hT : ∀ a (x y : constantsAndRest n false), moves (measurePreserving_perm (n := n)) a x = y → moves (measurePreserving_perm (n := n)) a (T x) = T y) : False := by
      let o : constantsAndRest n false := ⟨el fun _ => 1, by rw [parts_false]; exact Submodule.mem_span_singleton_self _⟩
      have fx (σ : Equiv.Perm (Fin n)) := hT σ o o (one_fix σ)
      have cst (x : Fin n) : (T o : Space n) x = (T o : Space n) 0 := by
        have := congrArg (fun u : Space n => u x) (fx (Equiv.swap x 0))
        simp only [move_apply, Equiv.swap_apply_left] at this
        exact this.symm
      have s := (mem_true _).1 (T o).2
      rw [sum_congr rfl fun x _ => cst x] at s
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, NeZero.ne n, false_or] at s
      have z : T o = 0 := Subtype.ext (ext_el fun x => by rw [cst x, s]; exact (zero_ap x).symm)
      have := T.injective (z.trans (map_zero T).symm)
      exact one0 (congrArg Subtype.val this)
    obtain ⟨T, hT⟩ := hT
    cases b <;> cases b'
    · rfl
    · exact (no T hT).elim
    · refine (no T.symm fun a x y hxy => ?_).elim
      have h1 := hT a (T.symm x) ⟨moves (measurePreserving_perm (n := n)) a (T.symm x), st true a _ (T.symm x).2⟩ rfl
      rw [T.apply_symm_apply, hxy] at h1
      have h2 := T.injective ((Subtype.ext h1 : y = _).symm.trans (T.apply_symm_apply y).symm)
      exact congrArg Subtype.val h2
    · rfl

private theorem finrank_rest : Module.finrank ℂ (constantsAndRest n true) = n - 1 := by
  have a := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ (el fun _ => 1 : Space n))
  have one0 : (el fun _ => 1 : Space n) ≠ 0 := fun h => by
    have := el_apply (n := n) (fun _ => 1) 0; rw [h, zero_ap] at this; exact zero_ne_one this
  rw [finrank_span_singleton one0, toFun.finrank_eq, Module.finrank_fin_fun] at a
  exact Nat.eq_sub_of_add_eq' a

private theorem mean_eq (g : Fin n → ℂ) : ∫ x, g x ∂uniform n = (∑ x, g x) / n := by
  rw [integral_fintype (.of_finite)]
  have w (x : Fin n) : (uniform n).real {x} = (n : ℝ)⁻¹ := by rw [measureReal_def, uniformOn_univ]; simp
  simp only [w, ← smul_sum]; rw [Complex.real_smul, div_eq_inv_mul]; simp

private theorem size_el (g : Fin n → ℂ) : ‖el g‖ ^ 2 = (∑ x, ‖g x‖ ^ 2) / n := by
  have : ((‖el g‖ ^ 2 : ℝ) : ℂ) = (((∑ x, ‖g x‖ ^ 2) / n : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (el g)
    rw [L2.inner_def, mean_eq] at h
    rw [Complex.ofReal_pow]
    refine Eq.trans h.symm ?_
    push_cast; congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [el_apply, inner_self_eq_norm_sq_to_K]; simp
  exact_mod_cast this

/-- **Shuffled copies of one list.** Take `k` copies of a list `g` of `n` numbers, shuffle each copy by its own random permutation, and multiply them place by place. The mean of the products is close to the `k`-th power of the mean of `g`: the mean squared difference is at most one part in `n - 1` of
the `k`-th power of the mean square, for any number `k` of copies. -/
public theorem shuffled_copies (hn : 2 ≤ n) (g : Fin n → ℂ) (k : ℕ) :
    ∫ σ : ℕ → Equiv.Perm (Fin n), ‖(∑ x, ∏ i ∈ range k, g (σ i x)) / n - ((∑ x, g x) / n) ^ k‖ ^ 2 ∂Measure.infinitePi (fun _ => @uniformOn _ ⊤ Set.univ) ≤ ((∑ x, ‖g x‖ ^ 2) / n) ^ k / (n - 1) := by
  let mP : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  let mS : MeasurableSpace (Space n) := borel _
  have : BorelSpace (Space n) := ⟨rfl⟩
  set ν : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ with hν
  have hV := isMultiplicityFree_perm hn
  let F : ℕ → (ℕ → Equiv.Perm (Fin n)) → Space n := fun i σ => moves (measurePreserving_perm (n := n)) (σ i) (el g)
  have mF (i) : Measurable (F i) := (measurable_of_finite fun τ : Equiv.Perm (Fin n) => moves (measurePreserving_perm (n := n)) τ (el g)).comp (measurable_pi_apply i)
  have nF (i σ) : ‖F i σ‖ = ‖el g‖ := LinearIsometry.norm_map _ _
  have hF : SymmetricElements (Measure.infinitePi fun _ : ℕ => ν) F (measurePreserving_perm (n := n)) :=
    { meas := mF
      indep := (iIndepFun_infinitePi (X := fun _ τ => moves (measurePreserving_perm (n := n)) τ (el g)) fun _ => measurable_of_finite _)
      memLp := fun i => by
        refine MemLp.of_bound ?_ ‖el g‖ (.of_forall fun σ => (nF i σ).le)
        exact ((StronglyMeasurable.of_discrete (f := fun τ : Equiv.Perm (Fin n) => moves (measurePreserving_perm (n := n)) τ (el g))).comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
      law := fun i a => by
        have l : (Measure.infinitePi fun _ : ℕ => ν).map (F i) = ν.map fun τ => moves (measurePreserving_perm (n := n)) τ (el g) := by
          have m : Measurable fun τ : Equiv.Perm (Fin n) => moves (measurePreserving_perm (n := n)) τ (el g) := measurable_of_finite _
          have := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => ν) m (measurable_pi_apply i)
          rw [Measure.infinitePi_map_eval] at this; exact this.symm
        have r : ν.map (fun τ => τ * a) = ν := by
          refine Measure.ext_of_singleton fun τ => ?_
          rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ), hν, uniformOn_univ, uniformOn_univ]
          have : (fun τ => τ * a) ⁻¹' {τ} = {τ * a⁻¹} := by ext y; simp [eq_mul_inv_iff_mul_eq]
          rw [this]; simp
        rw [l, Measure.map_map (moves _ a).continuous.measurable (measurable_of_finite _)]
        conv_rhs => rw [← r, Measure.map_map (measurable_of_finite _) (measurable_of_finite _)]
        congr 1 }
  -- the constant function is the only direction
  have o1 : ‖(el fun _ => 1 : Space n)‖ = 1 := by
    have := size_el (n := n) fun _ => 1
    rw [← Real.sqrt_sq (norm_nonneg (el fun _ => 1 : Space n)), this]
    simp [NeZero.ne n]
  have sf : (({false} : Finset Bool).sup (constantsAndRest n)) = ℂ ∙ (el fun _ => 1) := by rw [Finset.sup_singleton, parts_false]
  have om : (el fun _ => 1 : Space n) ∈ ({false} : Finset Bool).sup (constantsAndRest n) := by rw [sf]; exact Submodule.mem_span_singleton_self _
  let e : OrthonormalBasis (Fin 1) ℂ (({false} : Finset Bool).sup (constantsAndRest n) : Submodule ℂ (Space n)) :=
    OrthonormalBasis.mk (v := fun _ => ⟨el fun _ => 1, om⟩) (by
      rw [orthonormal_iff_ite]; intro i j
      rw [Subsingleton.elim i j, if_pos rfl]; exact inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) o1) (by
      rintro ⟨u, hu⟩ -
      have hu' := hu; rw [sf] at hu'
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu'
      have : (⟨c • el fun _ => 1, hu⟩ : (({false} : Finset Bool).sup (constantsAndRest n) : Submodule ℂ (Space n))) = c • ⟨el fun _ => 1, om⟩ := rfl
      rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
  have ev (j : Fin 1) (x : Fin n) : (e j : Space n) x = 1 := by
    simp only [e, OrthonormalBasis.coe_mk]; exact el_apply _ x
  have b := mean_error_le_of_large_parts hF hV (d := n - 1) (by omega) k (fun _ => {false}) (fun i _ l hl => by
    cases l
    · simp at hl
    · rw [finrank_rest]) (fun _ => e) (memLp_const (1 : ℂ))
  have st (σ : ℕ → Equiv.Perm (Fin n)) (j : ℕ) (x : Fin n) : projectedState (uniform n) (fun i => F i σ) (fun _ j => ((e j : Space n) : Fin n → ℂ)) (fun _ => 1) j x = ((∑ x, g x) / n) ^ j := by
    induction j generalizing x with
    | zero => simp [projectedState]
    | succ j ih =>
      simp only [projectedState, projectOn, univ_unique, sum_singleton, ev, ih, map_one, one_mul, mul_one]
      rw [integral_mul_const, mean_eq, pow_succ']
      congr 2
      simp only [F, move_apply, el_apply]; exact Equiv.sum_comp (σ j) g
  simp only [st, mul_one, norm_one, one_pow, integral_const, probReal_univ, one_smul, nF, prod_const, card_range, smul_eq_mul, size_el] at b
  refine (le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))).trans (b.trans (le_of_eq ?_))
  · simp only [mean_eq, F, move_apply, el_apply]
  · rw [Nat.cast_sub (by omega), Nat.cast_one]; ring

/-- **Example 19 with two parts.** For any independent random functions on `n ≥ 3` inputs whose laws do not change under permutations, keep the constants after each step. The other part has `n - 1` dimensions, so growth by `α = n - 1` gives a mean squared error of at most one part in `n - 2` of the scale. -/
public theorem constants_by_growth (hn : 3 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] {F : ℕ → Ω → Lp ℂ 2 (uniform n)}
    (h : SymmetricElements μ F (measurePreserving_perm (n := n))) (k : ℕ) {r : ℕ → ℕ} (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ (({false} : Finset Bool).sup (constantsAndRest n) : Submodule ℂ (Lp ℂ 2 (uniform n)))) {v : Fin n → ℂ} (v2 : MemLp v 2 (uniform n)) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂uniform n - ∫ x, projectedState (uniform n) (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 (uniform n)) : Fin n → ℂ)) v k x ∂uniform n‖ ^ 2 ∂μ ≤
      1 / (n - 2) * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂uniform n := by
  have one : Module.finrank ℂ (constantsAndRest n false) = 1 := by
    rw [parts_false, finrank_span_singleton]
    intro z
    have := el_apply (n := n) (fun _ => 1) ⟨0, by omega⟩; rw [z, zero_ap] at this; exact zero_ne_one this
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have b := mean_error_le_of_growth h (isMultiplicityFree_perm (by omega)) k 0 (fun _ => false) {false} (α := n - 1) (by linarith) (fun d hd => absurd hd (Nat.not_lt_zero d)) (fun l hl => by
      cases l
      · simp at hl
      · rw [one, finrank_rest, Nat.cast_sub (by omega)]; simp) e v2
  refine b.trans (le_of_eq ?_)
  simp only [zero_add, range_one, sum_singleton, one, Nat.cast_one, mul_one]
  ring

/-- **The size of a product of shuffle-invariant functions** (eq. (5)–(7) of the note). For any independent random functions on `n ≥ 2` inputs whose laws
do not change under permutations, the mean squared size of the product of the first `k` is the product of their mean squared sizes. -/
public theorem product_size (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] {F : ℕ → Ω → Lp ℂ 2 (uniform n)}
    (h : SymmetricElements μ F (measurePreserving_perm (n := n))) (k : ℕ) :
    ∫ ω, ∫ x, ‖∏ i ∈ range k, F i ω x‖ ^ 2 ∂uniform n ∂μ = ∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ :=
  SymmetricElements.integral_sq_prod h (isMultiplicityFree_perm hn) k

/-- **Example 18 with two parts.** For any independent random functions on `n ≥ 2` inputs whose laws do not change under permutations, keep the constants
after each step. List the other part, of `n - 1` dimensions: the part that is dropped weighs no more than itself, so the mean squared error is at most one part
in `n - 1` of the scale. -/
public theorem constants_by_decreasing (hn : 2 ≤ n) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] {F : ℕ → Ω → Lp ℂ 2 (uniform n)}
    (h : SymmetricElements μ F (measurePreserving_perm (n := n))) (k : ℕ) {r : ℕ → ℕ} (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ (({false} : Finset Bool).sup (constantsAndRest n) : Submodule ℂ (Lp ℂ 2 (uniform n)))) {v : Fin n → ℂ} (v2 : MemLp v 2 (uniform n)) :
    ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * v x ∂uniform n - ∫ x, projectedState (uniform n) (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 (uniform n)) : Fin n → ℂ)) v k x ∂uniform n‖ ^ 2 ∂μ ≤
      1 / (n - 1) * (∏ i ∈ range k, ∫ ω, ‖F i ω‖ ^ 2 ∂μ) * ∫ x, ‖v x‖ ^ 2 ∂uniform n := by
  have hV := isMultiplicityFree_perm hn
  have b := mean_error_le_of_decreasing h hV k (fun _ => {false}) e 0 (fun _ => true) (fun a b _ => Fin.subsingleton_one.elim a b) (fun i _ l hl g hg d u hu hu1 => by
      obtain ⟨c, hc⟩ := SymmetricElements.exists_weight h hV (i + 1) (k - (i + 1)) true
      cases l
      · simp at hl
      · rw [hc g hg, hc u hu, hu1]; simp) v2
  refine b.trans (le_of_eq ?_)
  rw [Fin.sum_univ_one, finrank_rest, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Every set of permutations is an event. -/
public scoped instance : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- A different function `u i` at each step, each shuffled by its own uniform random permutation: the laws differ from step to
step. -/
private theorem shuffled_lists [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) :
    SymmetricElements (Measure.infinitePi fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)
      (fun i σ => moves (measurePreserving_perm (n := n)) (σ i) (u i)) (measurePreserving_perm (n := n)) := by
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  set ν : Measure (Equiv.Perm (Fin n)) := uniformOn Set.univ with hν
  have m (i : ℕ) : Measurable fun τ : Equiv.Perm (Fin n) => moves (measurePreserving_perm (n := n)) τ (u i) := measurable_of_finite _
  exact
    { meas := fun i => (m i).comp (measurable_pi_apply i)
      indep := iIndepFun_infinitePi (X := fun i τ => moves (measurePreserving_perm (n := n)) τ (u i)) fun i => m i
      memLp := fun i => by
        refine MemLp.of_bound ?_ ‖u i‖ (.of_forall fun σ => (LinearIsometry.norm_map _ _).le)
        exact ((StronglyMeasurable.of_discrete (f := fun τ : Equiv.Perm (Fin n) => moves (measurePreserving_perm (n := n)) τ (u i))).comp_measurable (measurable_pi_apply i)).aestronglyMeasurable
      law := fun i a => by
        have l : (Measure.infinitePi fun _ : ℕ => ν).map (fun σ => moves (measurePreserving_perm (n := n)) (σ i) (u i)) =
            ν.map fun τ => moves (measurePreserving_perm (n := n)) τ (u i) := by
          have := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => ν) (m i) (measurable_pi_apply i)
          rw [Measure.infinitePi_map_eval] at this; exact this.symm
        have r : ν.map (fun τ => τ * a) = ν := by
          refine Measure.ext_of_singleton fun τ => ?_
          rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton τ), hν, uniformOn_univ, uniformOn_univ]
          have : (fun τ => τ * a) ⁻¹' {τ} = {τ * a⁻¹} := by ext y; simp [eq_mul_inv_iff_mul_eq]
          rw [this]; simp
        rw [l, Measure.map_map (moves _ a).continuous.measurable (m i)]
        conv_rhs => rw [← r, Measure.map_map (m i) (measurable_of_finite _)]
        congr 1
        funext τ
        exact ext_el fun x => by simp only [Function.comp_apply, move_apply, Equiv.Perm.coe_mul] }

/-- **Eq. (5)–(7) with a different law at each step.** Shuffle a different function `u i` at each step by its own random permutation. The
mean squared size of the product of the first `k` is the product of their mean squared sizes. -/
public theorem shuffled_lists_size (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ) :
    ∫ σ, ∫ x, ‖∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x‖ ^ 2 ∂uniform n
        ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) =
      ∏ i ∈ range k, ∫ σ, ‖moves (measurePreserving_perm (n := n)) (σ i) (u i)‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) :=
  AISafetyAtlas.Examples.Learning.GelfandPairs.product_size hn (shuffled_lists u) k

/-- **Eq. (5) with two parts.** The product of the shuffled functions gives the constants a weight `c₀` and each direction with mean zero a weight `c₁`. The first counts once and the second `n - 1` times, and together they are the size of the product. -/
public theorem shuffled_lists_trace (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ) :
    ∃ c₀ c₁ : ℝ, (∀ w ∈ constantsAndRest n true, ∫ σ, ‖∫ x, (∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x) * w x ∂uniform n‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) = c₁ * ‖w‖ ^ 2) ∧
      c₀ + c₁ * (n - 1) = ∏ i ∈ range k, ∫ σ, ‖moves (measurePreserving_perm (n := n)) (σ i) (u i)‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) := by
  obtain ⟨c, hc, sum⟩ := AISafetyAtlas.Learning.GelfandPairs.SymmetricElements.hasSum_weight (shuffled_lists u) (isMultiplicityFree_perm hn) k
  have one : Module.finrank ℂ (constantsAndRest n false) = 1 := by
    rw [parts_false, finrank_span_singleton]
    intro z
    have := el_apply (n := n) (fun _ => 1) ⟨0, by omega⟩; rw [z, zero_ap] at this; exact zero_ne_one this
  refine ⟨c false, c true, hc true, (sum.unique (hasSum_fintype _)).symm ▸ ?_⟩
  rw [Fintype.sum_bool, one, finrank_rest, Nat.cast_sub (by omega)]; push_cast; ring

/-- **Eq. (7) with shuffled functions.** Multiply the product by any fixed function `g`: the mean squared size is the size of the product times the size of `g`, wherever `g` is large. -/
public theorem shuffled_lists_times (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ) (g : Fin n → ℂ) :
    ∫ σ, ∫ x, ‖(∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x) * g x‖ ^ 2 ∂uniform n ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) =
      (∏ i ∈ range k, ∫ σ, ‖moves (measurePreserving_perm (n := n)) (σ i) (u i)‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)) * ∫ x, ‖g x‖ ^ 2 ∂uniform n :=
  AISafetyAtlas.Learning.GelfandPairs.SymmetricElements.integral_sq_prod_mul (shuffled_lists u) (isMultiplicityFree_perm hn) k (all_memLp g)

/-- **Sampling the shuffled lists instead** (p. 10 of the note). With `m` independent random places the mean squared error is the product of the mean squared sizes, less the mean square of the true mean, over `m`; so it is at most the first over `m`. -/
public theorem shuffled_lists_sampling (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ) {m : ℕ} (hm : m ≠ 0) :
    let err := ∫ σ, ∫ s : Fin m → Fin n, ‖(m : ℝ)⁻¹ • ∑ j, ∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) (s j) -
        ∫ x, ∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x ∂uniform n‖ ^ 2 ∂Measure.pi (fun _ => uniform n) ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)
    let size := ∏ i ∈ range k, ∫ σ, ‖moves (measurePreserving_perm (n := n)) (σ i) (u i)‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)
    let mean := ∫ σ, ‖∫ x, ∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x ∂uniform n‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)
    err = (size - mean) / m ∧ ∀ r, mean ≤ r * size → (1 - r) * (size / m) ≤ err ∧ err ≤ size / m := by
  have hx (j : Fin m) : MeasurePreserving (fun s : Fin m → Fin n => s j) (Measure.pi fun _ => uniform n) (uniform n) := measurePreserving_eval (fun _ => uniform n) j
  have hi : Pairwise fun i j : Fin m => IndepFun (fun s : Fin m → Fin n => s i) (fun s : Fin m → Fin n => s j) (Measure.pi fun _ => uniform n) := fun _ _ ne =>
    (iIndepFun_pi (μ := fun _ : Fin m => uniform n) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun ne
  exact ⟨AISafetyAtlas.Learning.GelfandPairs.SymmetricElements.sampling_error (shuffled_lists u) (isMultiplicityFree_perm hn) k hm hx hi,
    fun r hr => AISafetyAtlas.Learning.GelfandPairs.SymmetricElements.sampling_error_bounds (shuffled_lists u) (isMultiplicityFree_perm hn) k hm hx hi hr⟩

/-- **Example 18 with a different law at each step.** For the shuffled functions `u i`, keep the constants after each step: the mean
squared error is at most one part in `n - 1` of the scale. -/
public theorem shuffled_lists_constants (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ)
    {r : ℕ → ℕ} (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ (({false} : Finset Bool).sup (constantsAndRest n) : Submodule ℂ (Lp ℂ 2 (uniform n)))) :
    ∫ σ, ‖∫ x, (∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x) * 1 ∂uniform n -
        ∫ x, projectedState (uniform n) (fun i => (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ))
          (fun i j => ((e i j : Lp ℂ 2 (uniform n)) : Fin n → ℂ)) (fun _ => 1) k x ∂uniform n‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) ≤
      1 / (n - 1) * (∏ i ∈ range k, ∫ σ, ‖moves (measurePreserving_perm (n := n)) (σ i) (u i)‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ)) * ∫ _, ‖(1 : ℂ)‖ ^ 2 ∂uniform n :=
  AISafetyAtlas.Examples.Learning.GelfandPairs.constants_by_decreasing hn (shuffled_lists u) k e (memLp_const 1)

/-- **The errors of the steps add up, with a different law at each step.** For the shuffled functions `u i` and any parts kept after
each step, the errors of two different steps have a mean product of zero, and the mean squared error is the sum of those of the steps. -/
public theorem shuffled_lists_step_errors (hn : 2 ≤ n) [MeasurableSpace (Lp ℂ 2 (uniform n))] [BorelSpace (Lp ℂ 2 (uniform n))] (u : ℕ → Lp ℂ 2 (uniform n)) (k : ℕ)
    (S : ℕ → Finset Bool) {r : ℕ → ℕ} (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup (constantsAndRest n) : Submodule ℂ (Lp ℂ 2 (uniform n)))) :
    let ε := fun i (σ : ℕ → Equiv.Perm (Fin n)) => stepError (uniform n) (fun i => (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ))
      (fun i j => ((e i j : Lp ℂ 2 (uniform n)) : Fin n → ℂ)) (fun _ => 1) k i
    (∀ i < k, ∀ j < k, i ≠ j → ∫ σ, conj (ε i σ) * ε j σ ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) = 0) ∧
    ∫ σ, ‖∫ x, (∏ i ∈ range k, (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ) x) * 1 ∂uniform n -
        ∫ x, projectedState (uniform n) (fun i => (moves (measurePreserving_perm (n := n)) (σ i) (u i) : Fin n → ℂ))
          (fun i j => ((e i j : Lp ℂ 2 (uniform n)) : Fin n → ℂ)) (fun _ => 1) k x ∂uniform n‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) =
      ∑ i ∈ range k, ∫ σ, ‖ε i σ‖ ^ 2 ∂Measure.infinitePi (fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) :=
  AISafetyAtlas.Learning.GelfandPairs.step_errors_of_symmetricElements (shuffled_lists u) (isMultiplicityFree_perm hn) k S e (memLp_const 1)

/-- **Eq. (3) with a different law at each step.** For lists `g i` that may differ from step to step, each shuffled by its own random
permutation, the kernel of the product of the first `k` is the product of their kernels. -/
public theorem shuffled_lists_kernel (g : ℕ → Fin n → ℝ) (k : ℕ) (x y : Fin n) :
    secondMoment (Measure.infinitePi fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) (fun σ x => ∏ i ∈ range k, g i (σ i x)) x y =
      ∏ i ∈ range k, secondMoment (Measure.infinitePi fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) (fun σ x => g i (σ i x)) x y := by
  have : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set (Equiv.Perm (Fin n)))) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have bd (i : ℕ) (σ : ℕ → Equiv.Perm (Fin n)) (x : Fin n) : ‖g i (σ i x)‖ ≤ ∑ y, ‖g i y‖ :=
    single_le_sum (f := fun y => ‖g i y‖) (fun _ _ => norm_nonneg _) (mem_univ _)
  have h : IndependentFactors (Measure.infinitePi fun _ : ℕ => @uniformOn (Equiv.Perm (Fin n)) ⊤ Set.univ) (fun i τ x => g i (τ x))
      (fun i σ => σ i) fun i => (∑ y, ‖g i y‖) ^ 2 :=
    { meas := fun i => measurable_of_finite _
      param := fun i => measurable_pi_apply i
      indep := iIndepFun_infinitePi (X := fun _ τ => τ) fun _ => measurable_id
      memLp := fun i x => MemLp.of_bound ((measurable_of_finite fun τ : Equiv.Perm (Fin n) => g i (τ x)).comp (measurable_pi_apply i)).aestronglyMeasurable
        _ (.of_forall fun σ => bd i σ x)
      sq_le := fun i x => by
        refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const ((∑ y, ‖g i y‖) ^ 2))
          (.of_forall fun σ => pow_le_pow_left₀ (norm_nonneg _) (bd i σ x) 2)).trans ?_
        simp }
  exact h.secondMoment_prod k x y

end

/-! ### A circle -/

/-- The group of turns of the circle, written as products. -/
public abbrev Turns := Multiplicative UnitAddCircle

public instance : MeasurableSpace Turns := borel Turns
public instance : BorelSpace Turns := ⟨rfl⟩

/-- Turn the circle back by `a`. -/
@[expose] public def back (a : Turns) (x : UnitAddCircle) : UnitAddCircle := -a.toAdd + x

public theorem measurePreserving_back (a : Turns) : MeasurePreserving (back a) (AddCircle.haarAddCircle (T := 1)) AddCircle.haarAddCircle := measurePreserving_add_left _ _

/-- The functions of one frequency. -/
public noncomputable def frequency (n : ℤ) : Submodule ℂ (Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := ℂ ∙ fourierLp 2 n

private theorem back_fourier (a : Turns) (n : ℤ) : moves measurePreserving_back a (fourierLp 2 n) = fourier n (-a.toAdd) • (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  apply Lp.ext
  have h := coeFn_fourierLp (T := 1) 2 n
  filter_upwards [Lp.coeFn_compMeasurePreserving (fourierLp 2 n) (measurePreserving_back a), (measurePreserving_back a).quasiMeasurePreserving.ae_eq_comp h, Lp.coeFn_smul (fourier n (-a.toAdd)) (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))), h] with x h1 h2 h3 h4
  refine h1.trans (h2.trans ?_)
  rw [h3, Pi.smul_apply, h4, smul_eq_mul]
  simp only [Function.comp, back, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]

/-- **On a circle each frequency is one part.** -/
public theorem isMultiplicityFree_circle : IsMultiplicityFree (moves measurePreserving_back) frequency := by
  have on := orthonormal_fourier (T := 1)
  have ne (n : ℤ) : (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ≠ 0 := on.ne_zero n
  have act (a : Turns) (n : ℤ) {u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hu : u ∈ frequency n) : moves measurePreserving_back a u = fourier n (-a.toAdd) • u := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [map_smul, back_fourier, smul_comm]
  refine ⟨fun n => Submodule.closed_of_finiteDimensional (ℂ ∙ fourierLp 2 n), fun n => ?_, fun n a u hu => ?_, fun n W hW _ _ => ?_, fun n m hnm => ?_, ?_, fun n m hT => ?_⟩
  · rw [frequency, ne_eq, Submodule.span_singleton_eq_bot]; exact ne n
  · rw [act a n hu]; exact Submodule.smul_mem _ _ hu
  · exact (nonzero_span_atom _ (ne n)).le_iff.1 hW
  · rw [frequency, frequency, Submodule.isOrtho_span]
    rintro _ rfl _ rfl; exact on.2 hnm
  · have := span_fourierLp_closure_eq_top (T := 1) (p := 2) (by norm_num)
    rw [← this, Submodule.span_range_eq_iSup]; rfl
  · obtain ⟨T, hT⟩ := hT
    let u : frequency n := ⟨fourierLp 2 n, Submodule.mem_span_singleton_self _⟩
    have Tu : (T u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ≠ 0 := fun h => ne n (by
      have := T.injective ((Subtype.ext h : T u = 0).trans (map_zero T).symm); exact congrArg Subtype.val this)
    have same (x : UnitAddCircle) : fourier n x = (fourier m x : ℂ) := by
      have h := hT (.ofAdd (-x)) u (fourier n x • u) (by rw [act _ n u.2]; simp)
      rw [act _ m (T u).2, map_smul] at h
      simp only [toAdd_ofAdd, neg_neg, Submodule.coe_smul] at h
      exact (smul_left_injective ℂ Tu h).symm
    by_contra hnm
    have e : (fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) = fourierLp 2 m := by rw [fourierLp, fourierLp, ContinuousMap.ext same]
    have z := on.2 hnm
    simp only at z
    rw [e, inner_self_eq_zero] at z
    exact ne m z

/-- **What commutes with every turn commutes with everything else that does.** Smoothing with a fixed function is such an operator. -/
public theorem turning_operators_comm {A B : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))}
    (hA : ∀ a u, A (moves measurePreserving_back a u) = moves measurePreserving_back a (A u)) (hB : ∀ a u, B (moves measurePreserving_back a u) = moves measurePreserving_back a (B u)) : A * B = B * A := by
  have (n : ℤ) : FiniteDimensional ℂ (frequency n) := by unfold frequency; infer_instance
  exact ContinuousLinearMap.ext (IsMultiplicityFree.comm isMultiplicityFree_circle hA hB)

/-- **An operator that commutes with every turn multiplies each frequency by a number** (Lemma 3 of the note). If the operator is self-adjoint, the numbers are real. -/
public theorem turning_operator_frequencies {A : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →L[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))} (hA : ∀ a u, A (moves measurePreserving_back a u) = moves measurePreserving_back a (A u)) :
    ∃ l : ℤ → ℂ, (∀ n, A (fourierLp 2 n) = l n • fourierLp 2 n) ∧ ((A : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗ[ℂ] Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))).IsSymmetric → ∀ n, conj (l n) = l n) := by
  have (n : ℤ) : FiniteDimensional ℂ (frequency n) := by unfold frequency; infer_instance
  obtain ⟨l, h1, -, h3⟩ := isMultiplicityFree_circle.exists_eigenvalues hA
  exact ⟨l, fun n => h1 n _ (Submodule.mem_span_singleton_self _), h3⟩

/-- **What no turn changes is constant**, up to a null set. -/
public theorem constant_of_turns {F : UnitAddCircle → ℝ≥0∞} (mF : Measurable F) (inv : ∀ a : Turns, ∀ᵐ x ∂AddCircle.haarAddCircle, F (back a x) = F x) : ∃ c, F =ᵐ[AddCircle.haarAddCircle] fun _ => c := by
  have (n : ℤ) : FiniteDimensional ℂ (frequency n) := by unfold frequency; infer_instance
  exact exists_ae_const measurePreserving_back isMultiplicityFree_circle mF inv

/-- **A wave of random height.** The height is a standard normal number, so the wave is an unbounded random element of L². It has values, measurable in the height and the angle together. -/
public theorem random_height (n : ℤ) : ∃ f : ℝ → UnitAddCircle → ℂ, Measurable (Function.uncurry f) ∧ MemLp (Function.uncurry f) 2 ((gaussianReal 0 1).prod AddCircle.haarAddCircle) ∧
    ∀ᵐ h ∂gaussianReal 0 1, f h =ᵐ[AddCircle.haarAddCircle] ((h : ℂ) • fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
  refine exists_version ?_
  have m : MemLp (fun h : ℝ => (h : ℂ)) 2 (gaussianReal 0 1) := (memLp_id_gaussianReal 2).ofReal
  refine (m.norm.mul_const ‖(fourierLp 2 n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))‖).of_le ?_ (.of_forall fun h => by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
  exact (Continuous.smul Complex.continuous_ofReal continuous_const).aestronglyMeasurable

/-- The normalized Haar measure on the group of turns. -/
public noncomputable def turnMeasure : Measure Turns := Measure.haarMeasure ⊤

public instance : IsProbabilityMeasure turnMeasure := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Turns))
  simpa [turnMeasure] using this⟩

public instance : turnMeasure.IsHaarMeasure := by unfold turnMeasure; infer_instance
public instance : turnMeasure.Regular := by unfold turnMeasure; infer_instance

private abbrev Q := Turns ⧸ (⊥ : Subgroup Turns)

private def down : Q → UnitAddCircle := Quotient.lift (s := QuotientGroup.leftRel ⊥) (fun a : Turns => a.toAdd) (fun a b h => by
  have := QuotientGroup.leftRel_apply.1 h
  rw [Subgroup.mem_bot, inv_mul_eq_one] at this; rw [this])

private theorem down_mk (a : Turns) : down (QuotientGroup.mk a) = a.toAdd := rfl

section
variable [MeasurableSpace (Turns ⧸ (⊥ : Subgroup Turns))] [BorelSpace (Turns ⧸ (⊥ : Subgroup Turns))]

private theorem mp_toAdd : MeasurePreserving (fun a : Turns => a.toAdd) turnMeasure (AddCircle.haarAddCircle (T := 1)) := by
  have m : Measurable fun a : Turns => a.toAdd := continuous_toAdd.measurable
  refine ⟨m, ?_⟩
  have pr : IsProbabilityMeasure (turnMeasure.map fun a : Turns => a.toAdd) := Measure.isProbabilityMeasure_map m.aemeasurable
  have inv : (turnMeasure.map fun a : Turns => a.toAdd).IsAddLeftInvariant := ⟨fun x => by
    rw [Measure.map_map (measurable_const_add x) m]
    have : (fun y => x + y) ∘ (fun a : Turns => a.toAdd) = (fun a : Turns => a.toAdd) ∘ fun a => .ofAdd x * a := by funext a; rfl
    rw [this, ← Measure.map_map m (measurable_const_mul _), map_mul_left_eq_self]⟩
  have ha : (turnMeasure.map fun a : Turns => a.toAdd).IsAddHaarMeasure := Measure.isAddHaarMeasure_of_isCompact_nonempty_interior _ Set.univ isCompact_univ (by rw [interior_univ]; exact Set.univ_nonempty) (by simp) (by simp)
  have := Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure (turnMeasure.map fun a : Turns => a.toAdd) (AddCircle.haarAddCircle (T := 1))
  exact this

private theorem mp_mk : MeasurePreserving (QuotientGroup.mk : Turns → Q) turnMeasure (quotientMeasure turnMeasure ⊥) := ⟨continuous_quotient_mk'.measurable, rfl⟩

private theorem mp_down : MeasurePreserving down (quotientMeasure turnMeasure ⊥) (AddCircle.haarAddCircle (T := 1)) := by
  have m : Measurable down := (Continuous.quotient_lift continuous_toAdd _).measurable
  refine ⟨m, ?_⟩
  rw [quotientMeasure, Measure.map_map m mp_mk.measurable]; exact mp_toAdd.map_eq

private theorem mp_up : MeasurePreserving (fun x : UnitAddCircle => (QuotientGroup.mk (Multiplicative.ofAdd x) : Q)) (AddCircle.haarAddCircle (T := 1)) (quotientMeasure turnMeasure ⊥) := by
  have m : Measurable (fun x : UnitAddCircle => (QuotientGroup.mk (Multiplicative.ofAdd x) : Q)) := (continuous_quotient_mk'.comp continuous_ofAdd).measurable
  refine ⟨m, ?_⟩
  rw [← mp_toAdd.map_eq, Measure.map_map m mp_toAdd.measurable]; rfl

private noncomputable def Φ : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) ≃ₗᵢ[ℂ] Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)) :=
  LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℂ down mp_down) fun u => ⟨Lp.compMeasurePreservingₗᵢ ℂ _ mp_up u, by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ mp_down).trans ((mp_down.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u mp_up)).trans (.of_forall fun q => ?_))
    induction q using QuotientGroup.induction_on
    rfl⟩

/-- **The circle is a Gelfand pair:** the group of turns, with the trivial subgroup. Its irreducible parts are the frequencies. -/
public theorem exists_gelfandDecomposition : ∃ V : ℤ → Submodule ℂ (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))), IsGelfandDecomposition turnMeasure ⊥ V :=
  ⟨_, isMultiplicityFree_circle.transport Φ fun a u => by
    apply Lp.ext
    have l := (Lp.coeFn_compMeasurePreserving (moves measurePreserving_back a u) mp_down).trans (mp_down.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u (measurePreserving_back a)))
    have r := (Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ down mp_down u) (measurePreserving_turn (ρ := turnMeasure) (H := ⊥) a)).trans ((measurePreserving_turn (ρ := turnMeasure) (H := ⊥) a).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving u mp_down))
    refine l.trans (Filter.EventuallyEq.trans (.of_forall fun q => ?_) r.symm)
    induction q using QuotientGroup.induction_on
    rfl⟩

/-- **Random functions on the circle, seen as a Gelfand pair.** Keep any finite set of frequencies. The mean squared error is at most the `k`-th power of the mean squared size `t`, whatever the law; `gelfand_pair_error` gives the smaller bound `c * t ^ k` when the other frequencies have a share of at most `c`. -/
public theorem frequencies_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)))] [BorelSpace (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)))] :
    ∃ V : ℤ → Submodule ℂ (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))), ∀ F : ℕ → Ω → Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)), SymmetricElements μ F (measurePreserving_turn (ρ := turnMeasure) (H := ⊥)) → (∀ i, μ.map (F i) = μ.map (F 0)) →
      ∀ (S : Finset ℤ) (r : ℕ) (e : OrthonormalBasis (Fin r) ℂ (S.sup V : Submodule ℂ (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))))) (k : ℕ),
        ∫ ω, ‖∫ x, ∏ i ∈ range k, F i ω x ∂quotientMeasure turnMeasure ⊥ - ∫ x, projectedState (quotientMeasure turnMeasure ⊥) (fun i => F i ω) (fun _ j => ((e j : Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))) : Turns ⧸ (⊥ : Subgroup Turns) → ℂ)) (fun _ => 1) k x ∂quotientMeasure turnMeasure ⊥‖ ^ 2 ∂μ ≤ (∫ ω, ‖F 0 ω‖ ^ 2 ∂μ) ^ k := by
  obtain ⟨V, hV⟩ := exists_gelfandDecomposition
  have cl : IsClosed ((⊥ : Subgroup Turns) : Set Turns) := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  have fin := finiteDimensional_part cl hV
  refine ⟨V, fun F h same S r e k => ?_⟩
  have := gelfand_pair_error_of_large_parts cl hV h same S e (d := 1) one_pos (fun l _ => ?_) k
  · simpa only [Nat.cast_one, div_one] using this
  · have : Nontrivial (V l) := Submodule.nontrivial_iff_ne_bot.2 (hV.ne_bot l)
    exact Module.finrank_pos

/-- **The errors of the steps add up.** For random functions on the circle with symmetric laws, keep any frequencies after each step. The errors that the projections make at two different steps have a mean product of zero, so the mean squared error is the sum of those of the steps. -/
public theorem frequencies_step_errors {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [MeasurableSpace (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)))] [BorelSpace (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)))] :
    ∃ V : ℤ → Submodule ℂ (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))), ∀ F : ℕ → Ω → Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns)), SymmetricElements μ F (measurePreserving_turn (ρ := turnMeasure) (H := ⊥)) →
      ∀ (S : ℕ → Finset ℤ) (r : ℕ → ℕ) (e : ∀ i, OrthonormalBasis (Fin (r i)) ℂ ((S i).sup V : Submodule ℂ (Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))))) (k : ℕ),
        let ε := fun i ω => stepError (quotientMeasure turnMeasure ⊥) (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))) : Turns ⧸ (⊥ : Subgroup Turns) → ℂ)) (fun _ => 1) k i
        (∀ i < k, ∀ j < k, i ≠ j → ∫ ω, conj (ε i ω) * ε j ω ∂μ = 0) ∧
        ∫ ω, ‖∫ x, (∏ i ∈ range k, F i ω x) * 1 ∂quotientMeasure turnMeasure ⊥ - ∫ x, projectedState (quotientMeasure turnMeasure ⊥) (fun i => F i ω) (fun i j => ((e i j : Lp ℂ 2 (quotientMeasure turnMeasure (⊥ : Subgroup Turns))) : Turns ⧸ (⊥ : Subgroup Turns) → ℂ)) (fun _ => 1) k x ∂quotientMeasure turnMeasure ⊥‖ ^ 2 ∂μ =
          ∑ i ∈ range k, ∫ ω, ‖ε i ω‖ ^ 2 ∂μ := by
  obtain ⟨V, hV⟩ := exists_gelfandDecomposition
  have cl : IsClosed ((⊥ : Subgroup Turns) : Set Turns) := by rw [Subgroup.coe_bot]; exact isClosed_singleton
  have fin := finiteDimensional_part cl hV
  exact ⟨V, fun F h S r e k => step_errors_of_symmetricElements h hV k S e (memLp_const 1)⟩

end

/-! ### The cube -/

/-- The cube `{±1}ⁿ` as a group: `n` bits, added place by place. -/
public abbrev Cube (n : ℕ) := Multiplicative (Fin n → ZMod 2)

public instance (n : ℕ) : MeasurableSpace (Cube n) := borel (Cube n)
public instance (n : ℕ) : BorelSpace (Cube n) := ⟨rfl⟩

/-- The uniform measure on the cube, as its normalized Haar measure. -/
public noncomputable def cubeMeasure (n : ℕ) : Measure (Cube n) := Measure.haarMeasure ⊤

public instance (n : ℕ) : IsProbabilityMeasure (cubeMeasure n) := ⟨by
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (Cube n)))
  simpa [cubeMeasure] using this⟩

public instance (n : ℕ) : (cubeMeasure n).IsHaarMeasure := by unfold cubeMeasure; infer_instance
public instance (n : ℕ) : (cubeMeasure n).InnerRegular := by unfold cubeMeasure; infer_instance

/-- The sign of a bit: `1` for `0` and `-1` for `1`. -/
@[expose] public noncomputable def bitSign (b : ZMod 2) : Circle := if b = 0 then 1 else -1

private theorem zmod_two (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  exacts [Or.inl rfl, Or.inr rfl]

private theorem bitSign_add (a b : ZMod 2) : bitSign (a + b) = bitSign a * bitSign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod_two a with rfl | rfl <;> rcases zmod_two b with rfl | rfl <;> simp [bitSign, h11, h10]

/-- The monomial `x_S` on the cube, as a homomorphism to the circle. -/
@[expose] public noncomputable def monomialHom (n : ℕ) (S : Finset (Fin n)) : Cube n →* Circle where
  toFun x := ∏ i ∈ S, bitSign (x.toAdd i)
  map_one' := by simp [bitSign]
  map_mul' x y := by simp only [toAdd_mul, Pi.add_apply, bitSign_add, prod_mul_distrib]

/-- **The monomial `x_S`**, the product of the signs of the bits in `S`, as a continuous character of the cube. -/
@[expose] public noncomputable def monomial (n : ℕ) (S : Finset (Fin n)) : (Cube n ⧸ (⊥ : Subgroup (Cube n))) →ₜ* Circle :=
  ⟨QuotientGroup.lift ⊥ (monomialHom n S) fun h hh => by rw [Subgroup.mem_bot.1 hh]; exact one_mem _, (continuous_of_discreteTopology (f := monomialHom n S)).quotient_lift _⟩

public theorem monomial_mk (n : ℕ) (S : Finset (Fin n)) (x : Cube n) : monomial n S (QuotientGroup.mk x) = ∏ i ∈ S, bitSign (x.toAdd i) := rfl

/-- One bit set. -/
private def unit (n : ℕ) (i : Fin n) : Cube n := Multiplicative.ofAdd (Pi.single i 1)

private theorem neg_one_ne : (-1 : Circle) ≠ 1 := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ)) h
  simp only [Circle.coe_neg, Circle.coe_one] at this
  norm_num at this

private theorem monomial_unit (n : ℕ) (S : Finset (Fin n)) (i : Fin n) : monomial n S (QuotientGroup.mk (unit n i)) = if i ∈ S then -1 else 1 := by
  classical
  rw [monomial_mk]
  have (j : Fin n) : bitSign ((unit n i).toAdd j) = if i = j then -1 else 1 := by
    by_cases h : i = j
    · subst h; simp [unit, bitSign]
    · simp [unit, bitSign, h, Ne.symm h]
  simp only [this, prod_ite_eq]

private theorem decompose (n : ℕ) (x : Cube n) : x = ∏ i, if x.toAdd i = 0 then 1 else unit n i := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rcases zmod_two (x.toAdd j) with h | h <;> simp [h, unit]
  · intro b _ hb
    split_ifs <;> simp [unit, Ne.symm hb]
  · simp

private theorem hom_ext (n : ℕ) {φ₁ φ₂ : Cube n →* Circle} (h : ∀ i, φ₁ (unit n i) = φ₂ (unit n i)) : φ₁ = φ₂ := MonoidHom.ext fun x => by
  rw [decompose n x, map_prod, map_prod]
  exact prod_congr rfl fun i _ => by split_ifs <;> simp [h]

private theorem unit_mul_self (n : ℕ) (i : Fin n) : unit n i * unit n i = 1 := by
  apply Multiplicative.toAdd.injective
  simp only [unit, toAdd_mul, toAdd_ofAdd, toAdd_one, ← Pi.single_add]
  rw [show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero]

private theorem monomial_surjective (n : ℕ) (χ : (Cube n ⧸ (⊥ : Subgroup (Cube n))) →ₜ* Circle) : ∃ S, monomial n S = χ := by
  classical
  let S : Finset (Fin n) := univ.filter fun i => χ (QuotientGroup.mk (unit n i)) ≠ 1
  refine ⟨S, ?_⟩
  have e := hom_ext n (φ₁ := (monomial n S).toMonoidHom.comp (QuotientGroup.mk' ⊥)) (φ₂ := χ.toMonoidHom.comp (QuotientGroup.mk' ⊥)) fun i => by
    change monomial n S (QuotientGroup.mk (unit n i)) = χ (QuotientGroup.mk (unit n i))
    rw [monomial_unit]
    have sq : χ (QuotientGroup.mk (unit n i)) * χ (QuotientGroup.mk (unit n i)) = 1 := by rw [← map_mul, ← QuotientGroup.mk_mul, unit_mul_self, QuotientGroup.mk_one, map_one]
    have : ((χ (QuotientGroup.mk (unit n i)) : ℂ) - 1) * ((χ (QuotientGroup.mk (unit n i)) : ℂ) + 1) = 0 := by
      have := congrArg (fun w : Circle => (w : ℂ)) sq
      simp only [Circle.coe_mul, Circle.coe_one] at this
      linear_combination this
    rcases mul_eq_zero.1 this with h | h
    · have : χ (QuotientGroup.mk (unit n i)) = 1 := Circle.coe_eq_one.1 (sub_eq_zero.1 h)
      have m : i ∉ S := by simp [S, this]
      simp [m, this]
    · have : χ (QuotientGroup.mk (unit n i)) = -1 := Circle.coe_inj.1 (by rw [Circle.coe_neg, Circle.coe_one]; linear_combination h)
      have m : i ∈ S := by simp [S, this, neg_one_ne]
      simp [m, this]
  refine ContinuousMonoidHom.ext fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
  exact DFunLike.congr_fun e x

private theorem monomial_injective (n : ℕ) : Function.Injective (monomial n) := fun S T h => by
  ext i
  have := DFunLike.congr_fun h (QuotientGroup.mk (unit n i))
  rw [monomial_unit, monomial_unit] at this
  by_cases a : i ∈ S <;> by_cases b : i ∈ T <;> simp only [a, b, if_true, if_false] at this
  · exact iff_of_true a b
  · exact absurd this neg_one_ne
  · exact absurd this.symm neg_one_ne
  · exact iff_of_false a b

/-- **On the cube the parts are the monomials** (Example 5 of the note). The group of `n` bits with the trivial subgroup is a Gelfand pair, and each part is the line of one monomial `x_S`: up to a null set, the function that sends the class of `x` to the product of the signs of the bits of `x` in `S`. -/
public theorem cube_monomials (n : ℕ) [MeasurableSpace (Cube n ⧸ (⊥ : Subgroup (Cube n)))] [BorelSpace (Cube n ⧸ (⊥ : Subgroup (Cube n)))] :
    IsGelfandDecomposition (cubeMeasure n) ⊥ (fun S : Finset (Fin n) => ℂ ∙ character (cubeMeasure n) ⊥ (monomial n S)) ∧
      ∀ S : Finset (Fin n), character (cubeMeasure n) ⊥ (monomial n S) =ᵐ[quotientMeasure (cubeMeasure n) ⊥] fun y => (monomial n S y : ℂ) :=
  ⟨IsMultiplicityFree.comp_equiv (isGelfandDecomposition_characters (ρ := cubeMeasure n) (H := ⊥) (by rw [Subgroup.coe_bot]; exact isClosed_singleton)) (Equiv.ofBijective _ ⟨monomial_injective n, monomial_surjective n⟩),
    fun S => character_ae (monomial n S)⟩

/-- **The kernel of a product of unbounded functions** (eq. (3) of the note). The random functions are lines through the origin with independent standard normal slopes. Their mean squares have no common bound over the inputs. For two inputs `x` and `y` the second moment of the product of `k` of them is `(x y) ^ k`. -/
public theorem random_lines_kernel (k : ℕ) (x y : ℝ) :
    secondMoment (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) (fun ω x => ∏ i ∈ range k, ω i * x) x y = (x * y) ^ k := by
  have prod := AISafetyAtlas.Learning.CommutingKernels.secondMoment_prod_of_iIndepFun (μ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) (f := fun _ (θ x : ℝ) => θ * x) (V := fun i ω => ω i)
    (fun _ x => measurable_id.mul_const x) (fun i => measurable_pi_apply i) (iIndepFun_infinitePi (X := fun _ θ => θ) fun _ => measurable_id) k x y
  refine prod.trans ?_
  have one (i : ℕ) : secondMoment (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) (fun ω x => ω i * x) x y = x * y := by
    have v : ∫ θ, θ ^ 2 ∂gaussianReal 0 1 = 1 := by
      have := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral aemeasurable_id] at this
      simpa [integral_id_gaussianReal] using this
    have m : ∫ ω : ℕ → ℝ, ω i ^ 2 ∂Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) = 1 := by
      have e : (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).map (fun ω : ℕ → ℝ => ω i) = gaussianReal 0 1 :=
        (measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i).map_eq
      have h := integral_map (μ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) (φ := fun ω : ℕ → ℝ => ω i) (f := fun θ : ℝ => θ ^ 2)
        (measurable_pi_apply i).aemeasurable (by fun_prop)
      rw [e, v] at h
      exact h.symm
    simp only [secondMoment, conj_trivial]
    rw [show (fun ω : ℕ → ℝ => ω i * x * (ω i * y)) = fun ω => ω i ^ 2 * (x * y) by funext ω; ring, integral_mul_const, m, one_mul]
  simp [one]

/-- **The lines of the monomials without their angles** (Lemma 3 of the note). That they are irreducible, that no two are isomorphic and that their sum is dense is enough for a Gelfand decomposition; that they are orthogonal is a conclusion. -/
public theorem cube_monomials_orthogonal (n : ℕ) [MeasurableSpace (Cube n ⧸ (⊥ : Subgroup (Cube n)))] [BorelSpace (Cube n ⧸ (⊥ : Subgroup (Cube n)))] (S T : Finset (Fin n)) (ne : S ≠ T) :
    ℂ ∙ character (cubeMeasure n) ⊥ (monomial n S) ⟂ ℂ ∙ character (cubeMeasure n) ⊥ (monomial n T) := by
  have D := (cube_monomials n).1
  have E := AISafetyAtlas.Learning.GelfandPairs.isGelfandDecomposition_of_irreducible (ρ := cubeMeasure n) (H := ⊥) (by rw [Subgroup.coe_bot]; exact isClosed_singleton)
    D.closed D.ne_bot D.stable D.irreducible D.dense D.noniso
  exact E.orth S T ne

end AISafetyAtlas.Examples.Learning.GelfandPairs
