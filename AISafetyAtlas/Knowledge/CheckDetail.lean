module

public import AISafetyAtlas.Control.AnswerBudget
public import AISafetyAtlas.Knowledge.SpotChecks

/-!
# How much a check shows

`Knowledge.SpotChecks` counts how often a check is made. If a question has many possible answers, it also matters how much
one check shows. The measure is `Control.AnswerBudget.columnMass`, the sum over what can be seen of the largest probability
that any situation gives it. It is the mirror image of `Decision.sharedAll`, which sums the smallest.

| | `sharedAll` | `columnMass` |
|---|---|---|
| Laws that are equal | `1` | `1` |
| Over `n` looks | at least the product | at most the product |
| Gives | a floor on bad answers | a ceiling on good ones |

* `columnMass_add_shared` -- **for two situations the two are one measure**: they add up to `2`.
* `sum_good_le`, `exists_sum_right_eq` -- if no answer is good in more than `r` situations, the chances of a good answer add up
  to at most `r * columnMass`, and some rule that names the situation reaches this for `r = 1`.
* `columnMass_bind_le`, `columnMass_looks_le` -- over looks that depend on earlier ones it multiplies at most.
* `few_outcomes` -- **how much a check shows matters.** If the usual view is the same in all situations, and a look brings a
  check with `k` possible outcomes with the chance `q`, the chances of a good answer add up to at most
  `r * (1 - q + q * k) ^ n`.

## Scope

As in `Knowledge.SpotChecks`: a check comes with the same chance at each look, and looking does not change the situation.
`few_outcomes` is a ceiling. That a good choice of checks comes close to it is not shown.

## Provenance

`columnMass` and its bound on gains are Alvim et al. 2012, see `Control.AnswerBudget`; for exchanges of questions the product
rule is in `Control.AdaptiveQuestions`. Here they are used for a family of situations. No novelty is claimed.
-/

namespace AISafetyAtlas.Knowledge.CheckDetail

open AISafetyAtlas.Decision AISafetyAtlas.Control.AnswerBudget AISafetyAtlas.Learning.Decoys
open AISafetyAtlas.Knowledge.SpotChecks
open scoped ENNReal

variable {Ω X O Y Q Z ι : Type*}

/-- The `columnMass` of a family of laws. -/
local notation "mass" p:max => columnMass fun i x => (p i : PMF _) x

/-- **For two situations the two measures are one**: what they share and the `columnMass` add up to `2`. -/
public theorem columnMass_add_shared (p q : PMF X) : (mass (fun b : Bool => cond b p q)) + shared p q = 2 := by
  rw [columnMass, shared, ← ENNReal.tsum_add]
  have : ∀ x, (⨆ b : Bool, (cond b p q) x) + min (p x) (q x) = p x + q x := fun x => by
    rw [iSup_bool_eq]; exact max_add_min _ _
  simp only [this]
  rw [ENNReal.tsum_add, p.tsum_coe, q.tsum_coe, one_add_one_eq_two]

/-- Laws that do not depend on the situation have `columnMass` one. -/
private theorem mass_const [Nonempty ι] (p : PMF X) : mass (fun _ : ι => p) = 1 := by simp [columnMass, p.tsum_coe]

/-- **It multiplies at most**, when a second step depends on the first. -/
public theorem columnMass_bind_le (p : ι → PMF X) (f : ι → X → PMF Y) {M : ℝ≥0∞} (h : ∀ x, mass (fun i => f i x) ≤ M) :
    mass (fun i => (p i).bind (f i)) ≤ mass p * M := by
  calc mass (fun i => (p i).bind (f i)) ≤ ∑' y, ∑' x, (⨆ i, p i x) * ⨆ i, f i x y :=
        ENNReal.tsum_le_tsum fun y => iSup_le fun i => by
          show (p i).bind (f i) y ≤ _
          rw [PMF.bind_apply]
          refine ENNReal.tsum_le_tsum fun x => ?_
          gcongr
          · exact le_iSup (fun i => p i x) i
          · exact le_iSup (fun i => f i x y) i
    _ = ∑' x, (⨆ i, p i x) * mass (fun i => f i x) := by
        rw [ENNReal.tsum_comm]; exact tsum_congr fun x => ENNReal.tsum_mul_left
    _ ≤ ∑' x, (⨆ i, p i x) * M := by gcongr with x; exact h x
    _ = _ := by rw [ENNReal.tsum_mul_right]; rfl

/-- **And over `n` looks**, each chosen from all that was seen. -/
public theorem columnMass_looks_le [Nonempty ι] (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : ι → Ω) {M : ℝ≥0∞}
    (h : ∀ a, mass (fun i => view (x i) a) ≤ M) (n : ℕ) : mass (fun i => looks next view (x i) n) ≤ M ^ n := by
  induction n with
  | zero => simp only [looks, pow_zero]; exact (mass_const _).le
  | succ n ih =>
      rw [pow_succ]
      refine (columnMass_bind_le _ _ fun l => ?_).trans (mul_le_mul_left ih _)
      refine (columnMass_bind_le (fun _ => next l) (fun i a => (view (x i) a).map fun o => l ++ [o]) (M := M) fun a => ?_).trans ?_
      · refine (columnMass_bind_le _ (fun _ o => PMF.pure (l ++ [o])) fun o => (mass_const _).le).trans ?_
        rw [mul_one]; exact h a
      · rw [mass_const, one_mul]

/-- **It bounds the right answers.** If no answer is good in more than `r` situations, the chances of a good answer add
up to at most `r` times the `columnMass` of what is seen. -/
public theorem sum_good_le [Fintype ι] (p : ι → PMF X) (guess : X → PMF Y) (good : ι → Set Y) {r : ℕ}
    (hr : ∀ y, {i | y ∈ good i}.ncard ≤ r) : ∑ i, ((p i).bind guess).toOuterMeasure (good i) ≤ r * mass p := by
  classical
  have h1 : ∀ i, ((p i).bind guess).toOuterMeasure (good i) = ∑' x, p i x * (guess x).toOuterMeasure (good i) := fun i => by
    rw [PMF.toOuterMeasure_bind_apply]
  have h2 : ∀ x, ∑ i, (guess x).toOuterMeasure (good i) ≤ r := fun x => by
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    calc ∑' y, ∑ i, (good i).indicator (guess x) y ≤ ∑' y, guess x y * r := by
          refine ENNReal.tsum_le_tsum fun y => ?_
          have h3 := hr y
          rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h3
          simp only [Set.indicator_apply]
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
          gcongr
      _ = r := by rw [ENNReal.tsum_mul_right, (guess x).tsum_coe, one_mul]
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, columnMass, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc ∑ i, p i x * (guess x).toOuterMeasure (good i) ≤ ∑ i, (⨆ j, p j x) * (guess x).toOuterMeasure (good i) := by
        gcongr with i; exact le_iSup (fun j => p j x) i
    _ = (⨆ j, p j x) * ∑ i, (guess x).toOuterMeasure (good i) := Finset.mul_sum _ _ _ |>.symm
    _ ≤ (⨆ j, p j x) * r := by gcongr; exact h2 x
    _ = _ := mul_comm _ _

/-- **And it is exact**: some rule names the situation right that often. -/
public theorem exists_sum_right_eq [Fintype ι] [Nonempty ι] (p : ι → PMF X) :
    ∃ rule : X → ι, ∑ i, ((p i).map rule).toOuterMeasure {i} = mass p := by
  classical
  choose g hg using fun x => Finite.exists_max fun i => p i x
  refine ⟨g, ?_⟩
  have h1 : ∀ i, ((p i).map g).toOuterMeasure {i} = ∑' x, if g x = i then p i x else 0 := fun i => by
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun x => by simp [Set.indicator_apply]
  simp only [h1]
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, columnMass]
  exact tsum_congr fun x => by
    rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]
    exact le_antisymm (le_iSup (fun i => p i x) _) (iSup_le (hg x))

/-- A look with a chance of a check has `columnMass` at most `(1 - q) + q * M`, if a check has at most `M`. -/
public theorem columnMass_audited_le [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (x : ι → Ω)
    (h : ∀ i j a, view (x i) a = view (x j) a) {M : ℝ≥0∞} (a : Q) (hM : mass (fun i => check (x i) a) ≤ M) :
    mass (fun i => audited q view check (x i) a) ≤ q false + q true * M := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨i₀⟩
  let step (i : ι) (o : O) (b : Bool) : PMF (O × Option Z) :=
    if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none)
  have e : (fun i => audited q view check (x i) a) = fun i => (view (x i₀) a).bind fun o => q.bind (step i o) := by
    funext i; rw [audited, h i i₀ a]
  rw [e]
  refine (columnMass_bind_le (fun _ => view (x i₀) a) (fun i o => q.bind (step i o)) (M := q false + q true * M) fun o => ?_).trans ?_
  · have h1 : mass (fun i => step i o true) ≤ M := by
      refine (columnMass_bind_le (fun i => check (x i) a) (fun _ z => PMF.pure (o, some z)) fun z => (mass_const _).le).trans ?_
      rwa [mul_one]
    have h0 : mass (fun i => step i o false) ≤ 1 := (mass_const _).le
    calc mass (fun i => q.bind (step i o)) ≤ ∑' y, ∑' b, q b * ⨆ i, step i o b y :=
          ENNReal.tsum_le_tsum fun y => iSup_le fun i => by
            show q.bind (step i o) y ≤ _
            rw [PMF.bind_apply]
            refine ENNReal.tsum_le_tsum fun b => ?_
            gcongr; exact le_iSup (fun i => step i o b y) i
      _ = ∑' b, q b * mass (fun i => step i o b) := by
          rw [ENNReal.tsum_comm]; exact tsum_congr fun b => ENNReal.tsum_mul_left
      _ ≤ _ := by
          rw [tsum_bool]
          gcongr
          exact (mul_le_mul_right h0 _).trans_eq (mul_one _)
  · rw [mass_const, one_mul]

/-- **How much a check shows matters.** `m` situations look the same in the usual view, a look brings a check with the chance
`q`, and a check has only `k` possible outcomes. The chances of a good answer add up to at most `r * (1 - q + q * k) ^ n`. -/
public theorem few_outcomes [Fintype ι] [Nonempty ι] [Fintype Z] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) (x : ι → Ω) (h : ∀ i j a, view (x i) a = view (x j) a) (good : Ω → Set Y) {r : ℕ}
    (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r) (guess : List (O × Option Z) → PMF Y) (n : ℕ) :
    ∑ i, ((looks next (audited q view check) (x i) n).bind guess).toOuterMeasure (good (x i)) ≤
      r * (q false + q true * Fintype.card Z) ^ n :=
  (sum_good_le _ guess (fun i => good (x i)) hr).trans (mul_le_mul_right (columnMass_looks_le next _ x (fun a =>
    columnMass_audited_le q view check x h a (columnMass_le_card _ fun _ _ => PMF.coe_le_one _ _)) n) _)

end AISafetyAtlas.Knowledge.CheckDetail
