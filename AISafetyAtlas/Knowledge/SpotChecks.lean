module

public import AISafetyAtlas.Knowledge
public import AISafetyAtlas.Learning.Decoys.Audited

/-!
# What cannot be known, with spot checks

`Knowable` says yes or no: either the observation settles the question or it does not. If now and then somebody also looks
more closely, there is a number: how often is the answer still wrong after `n` looks?

* `not_knowable_iff_shared` -- **`Knowable` is the end of a scale.** It fails exactly if two situations with different answers
  share all of their mass (`Decision.shared`) as seen through the observation.
* `error_ge_of_alike` -- if some situations share the mass `κ` at each look, and an answer is good in at most `r` of them, then
  after `n` looks the chances of a bad answer add up to at least `(m - r) * κ ^ n` over the `m` situations.
* `spot_checks_needed` -- **what the observation does not settle stays open as long as no spot check was made.** With a spot
  check at each look with the chance `q`, this holds with `κ = 1 - q`, whatever the check shows and however it is steered.
* `spot_checks_needed_varying` -- the same if the chance of a check changes from look to look: a product takes the place of the power.
* `spot_checks_needed_of_not_knowable` -- so each `¬ Knowable` gives two situations in which the chances of a wrong answer add
  up to at least `(1 - q) ^ n`.
* `spot_checks_exact` -- if a check shows the answer, one rule is never wrong where the answer is `y`, and wrong with the
  chance `(1 - q) ^ n` elsewhere. Over `m` situations with different answers, one of them `y`, this adds up to
  `(m - 1) * (1 - q) ^ n`, the least that `spot_checks_needed` allows.

## Scope

* In the results with a power the spot check comes with the same chance at each look. `spot_checks_needed_varying` needs only a limit
  for the chance at each look. A fixed number of checks that are aimed at will is in `Knowledge.AimedChecks`.
* Looking does not change the situation.
* The lower bounds are on the sum over the situations, so they bound the worst of them, not a given one.

The method is the textbook two-point method, and no novelty is claimed. See `AISafetyAtlas.Decision.RunOverlap`.
-/

namespace AISafetyAtlas.Knowledge.SpotChecks

open AISafetyAtlas.Decision AISafetyAtlas.Learning.Decoys
open scoped ENNReal

universe u v w

variable {Ω : Type u} {O : Type v} {Y : Type w} {Q Z ι : Type*}

/-! ## `Knowable` on the scale -/

private theorem shared_pure_eq_zero {a b : O} (h : a ≠ b) : shared (PMF.pure a) (PMF.pure b) = 0 := by
  classical
  rw [shared, ENNReal.tsum_eq_zero]
  intro o
  rw [PMF.pure_apply, PMF.pure_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) h
  all_goals simp

/-- **`Knowable` is the end of a scale**: it fails exactly if two situations with different answers share all of their mass,
seen through the observation. -/
public theorem not_knowable_iff_shared [Nonempty Y] (obs : Ω → O) (ask : Ω → Y) :
    ¬ Knowable obs ask ↔ ∃ x y, ask x ≠ ask y ∧ shared (PMF.pure (obs x)) (PMF.pure (obs y)) = 1 := by
  constructor
  · intro h
    obtain ⟨w⟩ := exists_witness_of_not_knowable h
    exact ⟨w.left, w.right, w.propertyDiffers, by rw [w.sameObservation, shared_self]⟩
  · rintro ⟨x, y, hne, h⟩
    refine not_knowable_of_collision (ω₁ := x) (ω₂ := y) ?_ hne
    by_contra hxy
    rw [shared_pure_eq_zero hxy] at h
    exact zero_ne_one h

/-! ## Many looks -/

/-- What is seen in `n` looks at the situation `x`. The next look is chosen, perhaps at random, from all that was seen. -/
@[expose] public noncomputable def looks (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : Ω) : ℕ → PMF (List O)
  | 0 => PMF.pure []
  | n + 1 => (looks next view x n).bind fun l => (next l).bind fun a => (view x a).map fun o => l ++ [o]

/-- After `n` looks the record has `n` entries. -/
private theorem length_of_looks (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : Ω) (n : ℕ) :
    ∀ l, looks next view x n l ≠ 0 → l.length = n := by
  induction n with
  | zero => intro l hl; simp [looks] at hl; simp [hl]
  | succ n ih =>
    intro l hl
    rw [← PMF.mem_support_iff, looks, PMF.mem_support_bind_iff] at hl
    obtain ⟨l', h1, h2⟩ := hl
    rw [PMF.mem_support_bind_iff] at h2
    obtain ⟨a, -, h3⟩ := h2
    rw [PMF.mem_support_map_iff] at h3
    obtain ⟨o, -, rfl⟩ := h3
    simp [ih l' ((PMF.mem_support_iff _ _).1 h1)]

/-- **The mass that situations share multiplies over looks.** `κ t` is a bound for the look `t`, for all that can be looked at then. -/
public theorem sharedAll_looks_ge_prod [Nonempty ι] (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : ι → Ω) {κ : ℕ → ℝ≥0∞}
    (h : ∀ l, ∀ a, next l a ≠ 0 → κ l.length ≤ sharedAll fun i => view (x i) a) (n : ℕ) :
    ∏ t ∈ Finset.range n, κ t ≤ sharedAll fun i => looks next view (x i) n := by
  induction n with
  | zero => simp [looks]
  | succ n ih =>
      rw [Finset.prod_range_succ]
      refine (mul_le_mul_left ih _).trans (sharedAll_bind_ge_of_support _ _ fun l hl => ?_)
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have len := length_of_looks next view (x i₀) n l (hl i₀)
      have : Nonempty ι := ⟨i₀⟩
      refine le_trans ?_ (sharedAll_bind_ge_of_support (fun _ => next l) (fun i a => (view (x i) a).map fun o => l ++ [o]) (κ := κ n) fun a ha => ?_)
      · rw [sharedAll_const, one_mul]
      · refine (len ▸ h l a (ha i₀)).trans ((mul_one _).symm.le.trans ?_)
        exact sharedAll_bind_ge _ (fun _ o => PMF.pure (l ++ [o])) fun o => (sharedAll_const _).ge

/-- **Situations that look alike leave errors.** They share the mass `κ t` at the look `t`, and no answer is good in more than `r`
of them. Then the chances of a bad answer add up to at least `m - r` times the product of the `κ t`, where `m` is their number. -/
public theorem error_ge_of_alike_prod [Fintype ι] [Nonempty ι] (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : ι → Ω)
    {κ : ℕ → ℝ≥0∞} (h : ∀ l, ∀ a, next l a ≠ 0 → κ l.length ≤ sharedAll fun i => view (x i) a) (good : Ω → Set Y) {r : ℕ}
    (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r) (guess : List O → PMF Y) (n : ℕ) :
    ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * ∏ t ∈ Finset.range n, κ t ≤
      ∑ i, ((looks next view (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ := by
  classical
  have h1 : ∏ t ∈ Finset.range n, κ t ≤ sharedAll fun i => (looks next view (x i) n).bind guess := by
    refine (sharedAll_looks_ge_prod next view x h n).trans ((mul_one _).symm.le.trans ?_)
    exact sharedAll_bind_ge _ (fun _ => guess) fun l => (sharedAll_const _).ge
  refine (mul_le_mul_right h1 _).trans ((mul_sharedAll_le_sum_lexp _
    (f := fun i y => (good (x i))ᶜ.indicator 1 y) fun y => ?_).trans_eq ?_)
  · have h2 : Fintype.card ι - r ≤ (Finset.univ.filter fun i => y ∉ good (x i)).card := by
      have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => y ∈ good (x i)
      have h4 := hr y
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] at h4
      rw [Finset.card_univ] at h3
      omega
    simp only [Set.indicator_apply, Set.mem_compl_iff, Pi.one_apply, Finset.sum_boole]
    exact_mod_cast h2
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [PMF.toOuterMeasure_apply, lexp]
    exact tsum_congr fun y => by simp [Set.indicator_apply]

/-- The same with one bound for all looks: at least `(m - r) * κ ^ n`. -/
public theorem error_ge_of_alike [Fintype ι] [Nonempty ι] (next : List O → PMF Q) (view : Ω → Q → PMF O) (x : ι → Ω)
    {κ : ℝ≥0∞} (h : ∀ a, κ ≤ sharedAll fun i => view (x i) a) (good : Ω → Set Y) {r : ℕ}
    (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r) (guess : List O → PMF Y) (n : ℕ) :
    ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * κ ^ n ≤
      ∑ i, ((looks next view (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ := by
  simpa using error_ge_of_alike_prod next view x (κ := fun _ => κ) (fun _ a _ => h a) good hr guess n

/-! ## Spot checks -/

/-- **How much is left alike by a look with a chance of a spot check.** -/
private theorem audited_ge [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z) (x : ι → Ω)
    (h : ∀ i j a, view (x i) a = view (x j) a) (a : Q) : q false ≤ sharedAll fun i => audited q view check (x i) a := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nonempty ι := ⟨i₀⟩
  have e : (fun i => audited q view check (x i) a) = fun i => (view (x i₀) a).bind fun o =>
      q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none) := by
    funext i; rw [audited, h i i₀ a]
  rw [e]
  refine le_trans ?_ (sharedAll_bind_ge (fun _ => view (x i₀) a) (fun i o =>
    q.bind fun b => if b then (check (x i) a).map fun z => (o, some z) else PMF.pure (o, none)) (κ := q false) fun o => ?_)
  · rw [sharedAll_const, one_mul]
  · refine le_trans (le_iInf fun i => ?_) (ENNReal.le_tsum (o, (none : Option Z)))
    rw [PMF.bind_apply]
    exact le_trans (by simp) (ENNReal.le_tsum false)

/-- **What the usual view does not settle stays open as long as no spot check was made.** The situations `x i` look the same
in the usual view, whatever is looked at. With the chance `q true` a look also brings a spot check. No answer is good in
more than `r` of the `m` situations. Then the chances of a bad answer add up to at least `(m - r) * (1 - q) ^ n`, whatever a
check shows, however looks are steered and whoever draws the conclusion. -/
public theorem spot_checks_needed [Fintype ι] [Nonempty ι] (q : PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) (x : ι → Ω) (h : ∀ i j a, view (x i) a = view (x j) a) (good : Ω → Set Y) {r : ℕ}
    (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r) (guess : List (O × Option Z) → PMF Y) (n : ℕ) :
    ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * q false ^ n ≤
      ∑ i, ((looks next (audited q view check) (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ :=
  error_ge_of_alike next _ x (audited_ge q view check x h) good hr guess n

/-- **The chance of a spot check may change** from look to look, and with what was seen and what is looked at. If the chance that no check comes
is at least `b t` at the look `t`, the chances of a bad answer add up to at least `m - r` times the product of the `b t`. -/
public theorem spot_checks_needed_varying [Fintype ι] [Nonempty ι] (q : Q → PMF Bool) (view : Ω → Q → PMF O) (check : Ω → Q → PMF Z)
    (next : List (O × Option Z) → PMF Q) {b : ℕ → ℝ≥0∞} (hb : ∀ l a, next l a ≠ 0 → b l.length ≤ q a false) (x : ι → Ω)
    (h : ∀ i j a, view (x i) a = view (x j) a) (good : Ω → Set Y) {r : ℕ} (hr : ∀ y, {i | y ∈ good (x i)}.ncard ≤ r)
    (guess : List (O × Option Z) → PMF Y) (n : ℕ) :
    ((Fintype.card ι - r : ℕ) : ℝ≥0∞) * ∏ t ∈ Finset.range n, b t ≤
      ∑ i, ((looks next (fun x a => audited (q a) view check x a) (x i) n).bind guess).toOuterMeasure (good (x i))ᶜ :=
  error_ge_of_alike_prod next _ x (fun l a ha => (hb l a ha).trans (audited_ge (q a) view check x h a)) good hr guess n

/-- **Every "cannot be known" with a number.** If the observation does not settle the question, then with spot checks at the
chance `q true` there are two situations with different answers in which the chances of a wrong answer add up to at least
`(1 - q) ^ n` after `n` looks. -/
public theorem spot_checks_needed_of_not_knowable [Nonempty Y] {obs : Ω → O} {ask : Ω → Y} (h : ¬ Knowable obs ask)
    (q : PMF Bool) (check : Ω → Q → PMF Z) (next : List (O × Option Z) → PMF Q) (guess : List (O × Option Z) → PMF Y)
    (n : ℕ) : ∃ x y, ask x ≠ ask y ∧ q false ^ n ≤
      ((looks next (audited q (fun x _ => PMF.pure (obs x)) check) x n).bind guess).toOuterMeasure {ask x}ᶜ
      + ((looks next (audited q (fun x _ => PMF.pure (obs x)) check) y n).bind guess).toOuterMeasure {ask y}ᶜ := by
  obtain ⟨w⟩ := exists_witness_of_not_knowable h
  refine ⟨w.left, w.right, w.propertyDiffers, ?_⟩
  have := spot_checks_needed q (fun x _ => PMF.pure (obs x)) check next (fun b : Bool => cond b w.left w.right)
    (fun i j a => by cases i <;> cases j <;> simp [w.sameObservation]) (fun x => {ask x}) (r := 1) (fun y => ?_) guess n
  · simpa using this
  · refine (Set.ncard_le_one_iff).2 fun {i j} hi hj => ?_
    have := w.propertyDiffers
    cases i <;> cases j <;> simp_all

/-- **One rule reaches the least error.** If a check shows the answer, the rule "say what the last check showed, and `y` if
there was none" is never wrong where the answer is `y`, and is wrong with the chance `(1 - q) ^ n` elsewhere. -/
public theorem spot_checks_exact (q : PMF Bool) (view : Ω → Q → PMF O) (ask : Ω → Y)
    (next : List (O × Option Y) → PMF Q) (y : Y) : ∃ rule : List (O × Option Y) → Y, ∀ x n,
      ((looks next (audited q view fun x _ => PMF.pure (ask x)) x n).map rule).toOuterMeasure {ask x}ᶜ =
        open Classical in if ask x = y then 0 else q false ^ n := by
  classical
  let g : List (O × Option Y) → Y := fun l => l.foldl (fun y o => o.2.getD y) y
  refine ⟨g, fun x n => ?_⟩
  have e : ∀ p : PMF (List (O × Option Y)), (p.map g).toOuterMeasure {ask x}ᶜ = lexp p fun l => if g l = ask x then 0 else 1 := by
    intro p
    rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, lexp]
    exact tsum_congr fun l => by by_cases h : g l = ask x <;> simp [h]
  rw [e]
  induction n with
  | zero => simp [looks, lexp_pure, g, eq_comm]
  | succ n ih =>
      have s : ∀ l, lexp ((next l).bind fun a => ((audited q view fun x _ => PMF.pure (ask x)) x a).map fun o => l ++ [o])
          (fun l => if g l = ask x then 0 else 1) = q false * (if g l = ask x then 0 else 1) := fun l => by
        have t : ∀ a, lexp (((audited q view fun x _ => PMF.pure (ask x)) x a).map fun o => l ++ [o])
            (fun l => if g l = ask x then 0 else 1) = q false * (if g l = ask x then 0 else 1) := fun a => by
          rw [lexp_map, audited, lexp_bind]
          have : ∀ o, lexp (q.bind fun b => if b then (PMF.pure (ask x)).map fun z => (o, some z) else PMF.pure (o, none))
              (fun o => if g (l ++ [o]) = ask x then 0 else 1) = q false * (if g l = ask x then 0 else 1) := fun o => by
            rw [lexp_bind, lexp, tsum_bool]
            simp [lexp_pure, g, List.foldl_append, PMF.pure_map]
          simp only [this, lexp_const]
        rw [lexp_bind]
        simp only [t, lexp_const]
      rw [looks, lexp_bind]
      simp only [s]
      rw [lexp_const_mul, ih, pow_succ]
      split_ifs <;> simp [mul_comm]

end AISafetyAtlas.Knowledge.SpotChecks
