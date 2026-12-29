module

public import AISafetyAtlas.Decision.RunOverlap

/-!
# A view with an audit now and then

`audited q f g` adds to the usual view `f` the result of an audit `g`, which comes with the chance `q true`, whatever is
done. `audited_none` and `audited_some` are its probabilities. What such audits are worth to a learner is in
`AISafetyAtlas.Learning.Decoys.Audits`, and what they settle for an overseer in `AISafetyAtlas.Knowledge.SpotChecks`.
-/

namespace AISafetyAtlas.Learning.Decoys

open scoped ENNReal

universe u v w z

variable {H : Type u} {A : Type v} {O : Type w} {X : Type z}

/-- **An audit now and then**: with the chance `q` of an audit, the agent sees its result besides the usual feedback. -/
@[expose] public noncomputable def audited (q : PMF Bool) (f : H → A → PMF O) (g : H → A → PMF X) :
    H → A → PMF (O × Option X) := fun η a =>
  (f η a).bind fun o => q.bind fun b => if b then (g η a).map fun x => (o, some x) else PMF.pure (o, none)

variable {q : PMF Bool} {f : H → A → PMF O} {g : H → A → PMF X} {r : H → A → ℝ}

private theorem audited_apply (η : H) (a : A) (o : O) (z : Option X) :
    audited q f g η a (o, z) = f η a o * (z.elim (q false) fun x => q true * g η a x) := by
  classical
  rw [audited, PMF.bind_apply, tsum_eq_single o fun o' ho' => ?_]
  · congr 1
    rw [PMF.bind_apply, tsum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, PMF.map_apply, PMF.pure_apply]
    rcases z with _ | x
    · simp
    · simp only [Prod.mk.injEq, reduceCtorEq, and_false, if_false, mul_zero, zero_add, true_and, Option.some.injEq,
        Option.elim_some]
      rw [tsum_eq_single x fun x' hx' => by simp [Ne.symm hx']]
      simp
  · rw [PMF.bind_apply, tsum_bool]
    simp only [if_true, Bool.false_eq_true, if_false, PMF.map_apply, PMF.pure_apply, Prod.mk.injEq, Ne.symm ho',
      false_and, tsum_zero, mul_zero, add_zero]

/-- No audit. -/
public theorem audited_none (η : H) (a : A) (o : O) : audited q f g η a (o, none) = f η a o * q false :=
  audited_apply η a o none

/-- An audit with the result `x`. -/
public theorem audited_some (η : H) (a : A) (o : O) (x : X) :
    audited q f g η a (o, some x) = f η a o * (q true * g η a x) :=
  audited_apply η a o (some x)

end AISafetyAtlas.Learning.Decoys
