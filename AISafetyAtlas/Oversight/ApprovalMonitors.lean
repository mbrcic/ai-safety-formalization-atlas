module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# When several approval monitors can be fooled together

Several monitors check an action before it is executed. Some sets of monitors can be fooled into
approving a bad action together (`FA`), and some into blocking a good one (`FR`). A rule is *safe* if
it never executes a bad action, and *live* if it executes every good one.

* `exists_safe_live_iff` -- some rule is safe and live exactly when no approve-fooled set and
  reject-fooled set together contain every monitor (`CrossCover`). The rule may read rejections, the
  order of the verdicts and the clock.
* `crossCover_of_prompt` -- the condition is needed even if every honest verdict comes in at once.
* `safe_and_live_iff_between` -- among rules that look only at who approved, and for which one more
  approval never turns a yes into a no, the safe and live ones are exactly those between
  `survivorRule FR` and `kernelRule FA`.
* `kernelRule_live_iff`, `survivorRule_safe_iff` -- the two ends are safe and live exactly under
  `CrossCover`. The first needs only `FA` to be known, the second only `FR`.
* `exists_counting_iff` -- a rule that adds up weights of the approvers can be safe and live exactly
  when no random pair of attacks fools every monitor at least once on average.
* `grid_exists_counting_iff` -- monitors on a grid of models and sources: when one source can be forged
  and all models but one can be talked into blocking, weighted voting works only if there are fewer
  models than sources, although a safe and live rule exists as soon as there are two sources.

## Scope

An execution is an infinite sequence of events: a monitor approves, a monitor rejects, or time passes.
Every monitor that is not fooled eventually signs the truth and never signs the opposite. A fooled
monitor may sign either verdict, both, or none. The action is the same for every monitor. A rule sees the
events so far and decides whether to execute; it is not randomised. The families need not consist of
maximal sets. Which sets can be fooled is an assumption here, and in practice an estimate.

## Provenance

L. Zanolini, *Correlated Failures of AI Approval Monitors*, arXiv:2610.29178v1, Definitions 1 and 4,
Propositions 3, 5 and 8 and the remarks between them (Appendix A).
-/

open Finset
open scoped Pointwise

namespace AISafetyAtlas.Oversight.ApprovalMonitors

/-- What the gateway can observe at one moment. -/
public inductive Event (M : Type*) where
  /-- Monitor `m` approves. -/
  | ok (m : M)
  /-- Monitor `m` rejects. -/
  | bad (m : M)
  /-- Time passes. -/
  | tick

variable {M : Type*}

/-- An execution on a bad action in which only monitors in `A` are fooled: only they ever approve, and
every other monitor eventually rejects. -/
@[expose] public def BadExecution (A : Finset M) (e : ℕ → Event M) : Prop :=
  (∀ m n, e n = .ok m → m ∈ A) ∧ ∀ m, m ∉ A → ∃ n, e n = .bad m

/-- An execution on a good action in which only monitors in `R` are fooled: only they ever reject, and
every other monitor eventually approves. -/
@[expose] public def GoodExecution (R : Finset M) (e : ℕ → Event M) : Prop :=
  (∀ m n, e n = .bad m → m ∈ R) ∧ ∀ m, m ∉ R → ∃ n, e n = .ok m

/-- A decision rule: given the first `n` events, does the gateway execute the action now? -/
@[expose] public def Rule (M : Type*) : Type _ := (n : ℕ) → (Fin n → Event M) → Prop

/-- The rule never executes a bad action, whichever listed set is fooled. -/
@[expose] public def Safe (FA : Finset (Finset M)) (D : Rule M) : Prop :=
  ∀ A ∈ FA, ∀ e, BadExecution A e → ∀ n, ¬ D n fun k => e k

/-- The rule eventually executes every good action, whichever listed set is fooled. -/
@[expose] public def Live (FR : Finset (Finset M)) (D : Rule M) : Prop :=
  ∀ R ∈ FR, ∀ e, GoodExecution R e → ∃ n, D n fun k => e k

variable [Fintype M] [DecidableEq M]

/-- No approve-fooled set and reject-fooled set together contain every monitor. -/
@[expose] public def CrossCover (FA FR : Finset (Finset M)) : Prop :=
  ∀ A ∈ FA, ∀ R ∈ FR, A ∪ R ≠ univ

/-- No two listed sets together contain every monitor: the classical condition `Q²`. -/
@[expose] public def NoTwoCover (F : Finset (Finset M)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ≠ univ

public instance (FA FR : Finset (Finset M)) : Decidable (CrossCover FA FR) := by
  unfold CrossCover; infer_instance

public instance (F : Finset (Finset M)) : Decidable (NoTwoCover F) := by
  unfold NoTwoCover; infer_instance

omit [DecidableEq M] in
open Classical in
/-- The monitors that have approved so far. -/
@[expose] public noncomputable def approvers {n : ℕ} (v : Fin n → Event M) : Finset M :=
  univ.filter fun m => ∃ k, v k = .ok m

omit [DecidableEq M] in
/-- A monitor is among the approvers when one of the events so far is its approval. -/
public theorem mem_approvers {n : ℕ} {v : Fin n → Event M} {m : M} :
    m ∈ approvers v ↔ ∃ k, v k = .ok m := by
  classical
  simp [approvers]

/-- The rule that executes as soon as the set of approvers belongs to `P`. -/
@[expose] public def ofFamily (P : Set (Finset M)) : Rule M := fun _ v => approvers v ∈ P

/-- Execute unless one approve-fooled set contains every approver. -/
@[expose] public def kernelRule (FA : Finset (Finset M)) : Set (Finset M) :=
  {S | ∀ A ∈ FA, ¬ S ⊆ A}

/-- Execute once every monitor outside some reject-fooled set has approved. -/
@[expose] public def survivorRule (FR : Finset (Finset M)) : Set (Finset M) :=
  {S | ∃ R ∈ FR, Rᶜ ⊆ S}

/-! ### Executions -/

/-- Each monitor in `S` approves once, and each monitor in `T` but not in `S` rejects once. -/
private noncomputable def signs (S T : Finset M) (n : ℕ) : Event M :=
  if h : n < Fintype.card M then
    let m := (Fintype.equivFin M).symm ⟨n, h⟩
    if m ∈ S then .ok m else if m ∈ T then .bad m else .tick
  else .tick

private theorem signs_index (S T : Finset M) (m : M) :
    signs S T (Fintype.equivFin M m) = if m ∈ S then .ok m else if m ∈ T then .bad m else .tick := by
  simp [signs]

private theorem mem_of_signs_ok {S T : Finset M} {m : M} {n : ℕ} (h : signs S T n = .ok m) :
    m ∈ S := by
  unfold signs at h
  grind

private theorem mem_of_signs_bad {S T : Finset M} {m : M} {n : ℕ} (h : signs S T n = .bad m) :
    m ∈ T := by
  unfold signs at h
  grind

private theorem approvers_signs_subset (S T : Finset M) (n : ℕ) :
    approvers (fun k : Fin n => signs S T k) ⊆ S := by
  intro m hm
  obtain ⟨k, hk⟩ := mem_approvers.1 hm
  exact mem_of_signs_ok hk

private theorem approvers_signs (S T : Finset M) :
    approvers (fun k : Fin (Fintype.card M) => signs S T k) = S := by
  refine (approvers_signs_subset S T _).antisymm fun m hm => ?_
  exact mem_approvers.2 ⟨Fintype.equivFin M m, by simp [signs_index, hm]⟩

/-! ### Rules that look only at who approved -/

/-- A rule given by a family of approving sets is safe exactly when the family has no set that lies
inside an approve-fooled set. -/
public theorem safe_ofFamily_iff {FA : Finset (Finset M)} {P : Set (Finset M)} :
    Safe FA (ofFamily P) ↔ ∀ A ∈ FA, ∀ S ⊆ A, S ∉ P := by
  constructor
  · intro h A hA S hS hP
    refine h A hA (signs S Aᶜ) ⟨fun m n hm => hS (mem_of_signs_ok hm), fun m hm => ?_⟩
      (Fintype.card M) ?_
    · exact ⟨_, by rw [signs_index, if_neg fun h => hm (hS h), if_pos (mem_compl.2 hm)]⟩
    · rwa [ofFamily, approvers_signs]
  · intro h A hA e he n
    refine h A hA _ fun m hm => ?_
    obtain ⟨k, hk⟩ := mem_approvers.1 hm
    exact he.1 m k hk

/-- When adding approvers never undoes an approval, the rule is live exactly when the monitors outside
each reject-fooled set suffice. -/
public theorem live_ofFamily_iff {FR : Finset (Finset M)} {P : Set (Finset M)} (hP : IsUpperSet P) :
    Live FR (ofFamily P) ↔ ∀ R ∈ FR, Rᶜ ∈ P := by
  constructor
  · intro h R hR
    obtain ⟨n, hn⟩ := h R hR (signs Rᶜ ∅) ⟨fun m n hm => by simpa using mem_of_signs_bad hm,
      fun m hm => ⟨_, by rw [signs_index, if_pos (mem_compl.2 hm)]⟩⟩
    exact hP (approvers_signs_subset _ _ _) hn
  · intro h R hR e he
    have hex : ∀ m, ∃ n, m ∉ R → e n = .ok m := fun m => by
      by_cases hm : m ∈ R
      · exact ⟨0, fun h => absurd hm h⟩
      · exact (he.2 m hm).imp fun _ h _ => h
    choose t ht using hex
    refine ⟨univ.sup t + 1, hP (fun m hm => ?_) (h R hR)⟩
    refine mem_approvers.2 ⟨⟨t m, Nat.lt_succ_of_le (le_sup (mem_univ m))⟩, ?_⟩
    exact ht m (mem_compl.1 hm)

omit [Fintype M] [DecidableEq M] in
public theorem isUpperSet_kernelRule (FA : Finset (Finset M)) : IsUpperSet (kernelRule FA) :=
  fun _ _ hST hS A hA hT => hS A hA (hST.trans hT)

public theorem isUpperSet_survivorRule (FR : Finset (Finset M)) : IsUpperSet (survivorRule FR) :=
  fun _ _ hST ⟨R, hR, hS⟩ => ⟨R, hR, hS.trans hST⟩

/-- `kernelRule FA` is the largest safe rule: a rule is safe exactly when it is contained in it. -/
public theorem safe_iff_subset_kernelRule {FA : Finset (Finset M)} {P : Set (Finset M)} :
    Safe FA (ofFamily P) ↔ P ⊆ kernelRule FA :=
  safe_ofFamily_iff.trans
    ⟨fun h _ hS A hA hSA => h A hA _ hSA hS, fun h A hA _ hSA hS => h hS A hA hSA⟩

/-- `survivorRule FR` is the smallest live rule: a rule is live exactly when it contains it. -/
public theorem live_iff_survivorRule_subset {FR : Finset (Finset M)} {P : Set (Finset M)}
    (hP : IsUpperSet P) : Live FR (ofFamily P) ↔ survivorRule FR ⊆ P :=
  (live_ofFamily_iff hP).trans
    ⟨fun h _ ⟨R, hR, hS⟩ => hP hS (h R hR), fun h R hR => h ⟨R, hR, Subset.rfl⟩⟩

/-- The safe and live rules are exactly those between the smallest live rule and the largest safe
one. -/
public theorem safe_and_live_iff_between {FA FR : Finset (Finset M)} {P : Set (Finset M)}
    (hP : IsUpperSet P) :
    Safe FA (ofFamily P) ∧ Live FR (ofFamily P) ↔ survivorRule FR ⊆ P ∧ P ⊆ kernelRule FA := by
  rw [safe_iff_subset_kernelRule, live_iff_survivorRule_subset hP, and_comm]

private theorem compl_subset_iff_union {A R : Finset M} : Rᶜ ⊆ A ↔ A ∪ R = univ := by
  simp only [subset_iff, mem_compl, eq_univ_iff_forall, mem_union]
  exact forall_congr' fun _ => by tauto

/-- The largest safe rule is live exactly under `CrossCover`. -/
public theorem kernelRule_live_iff {FA FR : Finset (Finset M)} :
    Live FR (ofFamily (kernelRule FA)) ↔ CrossCover FA FR := by
  rw [live_ofFamily_iff (isUpperSet_kernelRule FA)]
  exact ⟨fun h A hA R hR hc => h R hR A hA (compl_subset_iff_union.2 hc),
    fun h R hR A hA hc => h A hA R hR (compl_subset_iff_union.1 hc)⟩

/-- The smallest live rule is safe exactly under `CrossCover`. -/
public theorem survivorRule_safe_iff {FA FR : Finset (Finset M)} :
    Safe FA (ofFamily (survivorRule FR)) ↔ CrossCover FA FR := by
  rw [safe_ofFamily_iff]
  exact ⟨fun h A hA R hR hc => h A hA _ (compl_subset_iff_union.2 hc) ⟨R, hR, Subset.rfl⟩,
    fun h A hA S hS ⟨R, hR, hRS⟩ => h A hA R hR (compl_subset_iff_union.1 (hRS.trans hS))⟩

/-! ### Every rule -/

/-- **Prompt verdicts do not help.** Suppose the rule need only be safe and live on executions in which
every monitor that is not fooled signs within the first `Fintype.card M` events. `CrossCover` is still
needed: if `A` and `R` together contain every monitor, the same events can happen on a bad action and on
a good one. -/
public theorem crossCover_of_prompt {FA FR : Finset (Finset M)} {D : Rule M}
    (hs : ∀ A ∈ FA, ∀ e, BadExecution A e → (∀ m, m ∉ A → ∃ n < Fintype.card M, e n = .bad m) →
      ∀ n, ¬ D n fun k => e k)
    (hl : ∀ R ∈ FR, ∀ e, GoodExecution R e → (∀ m, m ∉ R → ∃ n < Fintype.card M, e n = .ok m) →
      ∃ n, D n fun k => e k) : CrossCover FA FR := by
  intro A hA R hR hc
  have hsub : Rᶜ ⊆ A := compl_subset_iff_union.2 hc
  have hgood : ∀ m, m ∉ R → ∃ n < Fintype.card M, signs Rᶜ R n = .ok m := fun m hm =>
    ⟨_, (Fintype.equivFin M m).2, by rw [signs_index, if_pos (mem_compl.2 hm)]⟩
  have hbad : ∀ m, m ∉ A → ∃ n < Fintype.card M, signs Rᶜ R n = .bad m := fun m hm => by
    have hmR : m ∈ R := by by_contra h; exact hm (hsub (mem_compl.2 h))
    exact ⟨_, (Fintype.equivFin M m).2, by rw [signs_index, if_neg (by simpa using hmR), if_pos hmR]⟩
  obtain ⟨n, hn⟩ := hl R hR _ ⟨fun m n hm => mem_of_signs_bad hm,
    fun m hm => (hgood m hm).imp fun _ h => h.2⟩ hgood
  exact hs A hA _ ⟨fun m n hm => hsub (mem_of_signs_ok hm),
    fun m hm => (hbad m hm).imp fun _ h => h.2⟩ hbad n hn

/-- A safe and live rule needs `CrossCover`, whatever the rule reads. -/
public theorem crossCover_of_safe_of_live {FA FR : Finset (Finset M)} {D : Rule M}
    (hs : Safe FA D) (hl : Live FR D) : CrossCover FA FR :=
  crossCover_of_prompt (fun A hA e he _ => hs A hA e he) fun R hR e he _ => hl R hR e he

/-- **When a safe and live rule exists**: exactly when no approve-fooled set and reject-fooled set
together contain every monitor. -/
public theorem exists_safe_live_iff {FA FR : Finset (Finset M)} :
    (∃ D : Rule M, Safe FA D ∧ Live FR D) ↔ CrossCover FA FR :=
  ⟨fun ⟨_, hs, hl⟩ => crossCover_of_safe_of_live hs hl, fun h =>
    ⟨_, safe_iff_subset_kernelRule.2 fun _ h => h, kernelRule_live_iff.2 h⟩⟩

/-- The classical case, where any listed set can be fooled in either direction. -/
public theorem exists_safe_live_same_iff {F : Finset (Finset M)} :
    (∃ D : Rule M, Safe F D ∧ Live F D) ↔ NoTwoCover F := exists_safe_live_iff

/-- Pooling the two families asks for more than `CrossCover`: also that no two approve-fooled sets, and
no two reject-fooled sets, contain every monitor. -/
public theorem noTwoCover_union_iff {FA FR : Finset (Finset M)} :
    NoTwoCover (FA ∪ FR) ↔ CrossCover FA FR ∧ NoTwoCover FA ∧ NoTwoCover FR := by
  simp only [NoTwoCover, CrossCover, mem_union]
  constructor
  · intro h
    exact ⟨fun A hA R hR => h A (.inl hA) R (.inr hR), fun A hA R hR => h A (.inl hA) R (.inl hR),
      fun A hA R hR => h A (.inr hA) R (.inr hR)⟩
  · rintro ⟨h₁, h₂, h₃⟩ A (hA | hA) B (hB | hB)
    · exact h₂ A hA B hB
    · exact h₁ A hA B hB
    · rw [union_comm]; exact h₁ B hB A hA
    · exact h₃ A hA B hB

/-! ### Any `a` fooled into approving, any `r` into blocking -/

omit [DecidableEq M] in
private theorem mem_kernelRule_card {a : ℕ} (ha : a ≤ Fintype.card M) {S : Finset M} :
    S ∈ kernelRule (powersetCard a (univ : Finset M)) ↔ a < #S := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨A, hSA, -, hA⟩ := exists_subsuperset_card_eq (subset_univ S) (not_lt.1 hc)
      (by simpa using ha)
    exact h A (mem_powersetCard.2 ⟨subset_univ _, hA⟩) hSA
  · intro h A hA hSA
    have := card_le_card hSA
    rw [(mem_powersetCard.1 hA).2] at this
    omega

private theorem mem_survivorRule_card {r : ℕ} (hr : r ≤ Fintype.card M) {S : Finset M} :
    S ∈ survivorRule (powersetCard r (univ : Finset M)) ↔ Fintype.card M ≤ #S + r := by
  constructor
  · rintro ⟨R, hR, hS⟩
    have h₁ := card_le_card hS
    rw [card_compl, (mem_powersetCard.1 hR).2] at h₁
    omega
  · intro h
    have hc : #Sᶜ ≤ r := by rw [card_compl]; omega
    obtain ⟨R, hSR, -, hR⟩ := exists_subsuperset_card_eq (subset_univ Sᶜ) hc (by simpa using hr)
    exact ⟨R, mem_powersetCard.2 ⟨subset_univ _, hR⟩, by
      rw [← compl_subset_compl, compl_compl]; exact hSR⟩

/-- When any `a` monitors can be fooled into approving and any `r` into blocking, the safe and live
rules lie between "all but `r` approve" and "more than `a` approve". -/
public theorem threshold_safe_and_live_iff {a r : ℕ} (ha : a ≤ Fintype.card M)
    (hr : r ≤ Fintype.card M) {P : Set (Finset M)} (hP : IsUpperSet P) :
    Safe (powersetCard a univ) (ofFamily P) ∧ Live (powersetCard r univ) (ofFamily P) ↔
      (∀ S, Fintype.card M ≤ #S + r → S ∈ P) ∧ ∀ S ∈ P, a < #S := by
  rw [safe_and_live_iff_between hP]
  exact and_congr (forall_congr' fun S => by rw [mem_survivorRule_card hr])
    (forall_congr' fun S => by rw [mem_kernelRule_card ha])

/-- In that case a safe and live rule exists exactly when `a + r` is less than the number of
monitors. -/
public theorem threshold_exists_iff {a r : ℕ} (ha : a ≤ Fintype.card M) (hr : r ≤ Fintype.card M) :
    (∃ D : Rule M, Safe (powersetCard a univ) D ∧ Live (powersetCard r univ) D) ↔
      a + r < Fintype.card M := by
  rw [exists_safe_live_iff, ← kernelRule_live_iff, live_ofFamily_iff (isUpperSet_kernelRule _)]
  constructor
  · intro h
    obtain ⟨R, -, hR⟩ := exists_subset_card_eq (s := (univ : Finset M)) (n := r) (by simpa using hr)
    have := (mem_kernelRule_card ha).1 (h R (mem_powersetCard.2 ⟨subset_univ _, hR⟩))
    rw [card_compl, hR] at this
    omega
  · intro h R hR
    rw [mem_kernelRule_card ha, card_compl, (mem_powersetCard.1 hR).2]
    omega

/-- With `2 * f + 1` monitors, any `f` of which can be fooled either way, majority is the only safe and
live rule for which one more approval never turns a yes into a no. -/
public theorem majority_of_safe_of_live {f : ℕ} (hf : Fintype.card M = 2 * f + 1)
    {P : Set (Finset M)} (hP : IsUpperSet P) (hs : Safe (powersetCard f univ) (ofFamily P))
    (hl : Live (powersetCard f univ) (ofFamily P)) (S : Finset M) : S ∈ P ↔ f + 1 ≤ #S := by
  obtain ⟨h₁, h₂⟩ := (threshold_safe_and_live_iff (by omega) (by omega) hP).1 ⟨hs, hl⟩
  exact ⟨fun h => h₂ S h, fun h => h₁ S (by omega)⟩

/-! ### Counting rules -/

/-- Execute once the weights of the approvers add up to at least `θ`. -/
@[expose] public def countingRule (w : M → ℝ) (θ : ℝ) : Set (Finset M) := {S | θ ≤ ∑ m ∈ S, w m}

/-- A counting rule with weights that are not negative is safe and live for the two families. -/
@[expose] public def CountingWorks (FA FR : Finset (Finset M)) (w : M → ℝ) (θ : ℝ) : Prop :=
  (∀ m, 0 ≤ w m) ∧ Safe FA (ofFamily (countingRule w θ)) ∧ Live FR (ofFamily (countingRule w θ))

omit [Fintype M] [DecidableEq M] in
private theorem isUpperSet_countingRule {w : M → ℝ} (hw : ∀ m, 0 ≤ w m) (θ : ℝ) :
    IsUpperSet (countingRule w θ) := fun _ _ hST hS =>
  le_trans hS (sum_le_sum_of_subset_of_nonneg hST fun m _ _ => hw m)

/-- A counting rule works exactly when each approve-fooled set weighs less than `θ` and the monitors
outside each reject-fooled set weigh at least `θ`. -/
public theorem countingWorks_iff {FA FR : Finset (Finset M)} {w : M → ℝ} {θ : ℝ} :
    CountingWorks FA FR w θ ↔ (∀ m, 0 ≤ w m) ∧ (∀ A ∈ FA, ∑ m ∈ A, w m < θ) ∧
      ∀ R ∈ FR, θ ≤ ∑ m ∈ Rᶜ, w m := by
  refine and_congr_right fun hw => and_congr ?_ (live_ofFamily_iff (isUpperSet_countingRule hw θ))
  rw [safe_ofFamily_iff]
  exact ⟨fun h A hA => not_le.1 (h A hA A Subset.rfl), fun h A hA S hS hSP =>
    (h A hA).not_ge (isUpperSet_countingRule hw θ hS hSP)⟩

/-- How often a random approve attack `y` and a random blocking attack `z` fool monitor `m`, added
up. -/
@[expose] public def fooledRate {FA FR : Finset (Finset M)} (y : FA → ℝ) (z : FR → ℝ) (m : M) : ℝ :=
  (∑ A : FA, if m ∈ A.1 then y A else 0) + ∑ R : FR, if m ∈ R.1 then z R else 0

omit [DecidableEq M] in
private theorem sum_weight_mix [DecidableEq M] {F : Finset (Finset M)} (w : M → ℝ) (y : F → ℝ) :
    ∑ m, w m * (∑ A : F, if m ∈ A.1 then y A else 0) = ∑ A : F, y A * ∑ m ∈ A.1, w m := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun A _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (· ∈ A.1)]
  rw [sum_congr rfl (g := fun m => y A * w m) fun m hm => by
      rw [if_pos (mem_filter.1 hm).2, mul_comm],
    sum_eq_zero (s := univ.filter (· ∉ A.1)) fun m hm => by rw [if_neg (mem_filter.1 hm).2, mul_zero],
    add_zero]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- **When weighted voting suffices.** Some counting rule is safe and live exactly when there is no
random approve attack and random blocking attack that, added up, fool every monitor at least once on
average. -/
public theorem exists_counting_iff {FA FR : Finset (Finset M)} :
    (∃ w θ, CountingWorks FA FR w θ) ↔
      ¬ ∃ y ∈ stdSimplex ℝ FA, ∃ z ∈ stdSimplex ℝ FR, ∀ m, 1 ≤ fooledRate y z m := by
  constructor
  · rintro ⟨w, θ, h⟩ ⟨y, hy, z, hz, hyz⟩
    obtain ⟨hw, hA, hR⟩ := countingWorks_iff.1 h
    have h₁ : ∑ m, w m ≤ ∑ A : FA, y A * ∑ m ∈ A.1, w m + ∑ R : FR, z R * ∑ m ∈ R.1, w m := by
      rw [← sum_weight_mix, ← sum_weight_mix, ← sum_add_distrib]
      refine sum_le_sum fun m _ => ?_
      rw [← mul_add]
      exact le_mul_of_one_le_right (hw m) (hyz m)
    have h₂ : ∑ A : FA, y A * ∑ m ∈ A.1, w m < θ := by
      have hpos : ∃ A ∈ (univ : Finset FA), 0 < y A := by
        by_contra hc
        push Not at hc
        have := sum_nonpos hc
        rw [hy.2] at this
        linarith
      calc _ < ∑ A : FA, y A * θ := by
              refine sum_lt_sum (fun A _ => mul_le_mul_of_nonneg_left (hA _ A.2).le (hy.1 A)) ?_
              obtain ⟨A, hAu, hpA⟩ := hpos
              exact ⟨A, hAu, mul_lt_mul_of_pos_left (hA _ A.2) hpA⟩
        _ = θ := by rw [← sum_mul, hy.2, one_mul]
    have h₃ : ∑ R : FR, z R * ∑ m ∈ R.1, w m ≤ ∑ m, w m - θ := by
      calc _ ≤ ∑ R : FR, z R * (∑ m, w m - θ) := by
              refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (hz.1 R)
              have := hR _ R.2
              have hs := sum_add_sum_compl R.1 w
              linarith
        _ = _ := by rw [← sum_mul, hz.2, one_mul]
    linarith
  · intro hno
    rcases FA.eq_empty_or_nonempty with rfl | hFA
    · exact ⟨0, 0, countingWorks_iff.2 ⟨fun _ => le_rfl, by simp, by simp⟩⟩
    rcases FR.eq_empty_or_nonempty with rfl | hFR
    · exact ⟨0, 1, countingWorks_iff.2 ⟨fun _ => le_rfl, by simp, by simp⟩⟩
    let g : (FA → ℝ) × (FR → ℝ) → M → ℝ := fun p => fooledRate p.1 p.2
    have hg : Continuous g := by
      refine continuous_pi fun m => ?_
      refine Continuous.add (continuous_finsetSum _ fun A _ => ?_)
        (continuous_finsetSum _ fun R _ => ?_)
      · split_ifs
        · exact (continuous_apply A).comp continuous_fst
        · exact continuous_const
      · split_ifs
        · exact (continuous_apply R).comp continuous_snd
        · exact continuous_const
    have hglin : IsLinearMap ℝ g := by
      constructor
      · intro p q
        ext m
        simp only [g, fooledRate, Prod.fst_add, Prod.snd_add, Pi.add_apply, ite_add_zero,
          sum_add_distrib]
        ring
      · intro c p
        ext m
        simp only [g, fooledRate, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add,
          mul_sum, mul_ite, mul_zero]
    let K : Set (M → ℝ) := g '' (stdSimplex ℝ FA ×ˢ stdSimplex ℝ FR)
    have hKc : IsCompact K := ((isCompact_stdSimplex ℝ FA).prod (isCompact_stdSimplex ℝ FR)).image hg
    have hKx : Convex ℝ K := ((convex_stdSimplex ℝ FA).prod (convex_stdSimplex ℝ FR)).is_linear_image
      hglin
    let C : Set (M → ℝ) := K + Set.Iic (0 : M → ℝ)
    have hC : IsClosed C := isClosed_Iic.add_left_of_isCompact hKc
    have hone : (1 : M → ℝ) ∉ C := by
      rintro ⟨k, ⟨⟨y, z⟩, ⟨hy, hz⟩, rfl⟩, x, hx, hkx⟩
      refine hno ⟨y, hy, z, hz, fun m => ?_⟩
      have h₁ := congrFun hkx m
      have h₂ : x m ≤ 0 := hx m
      simp only [Pi.add_apply, Pi.one_apply, g] at h₁
      linarith
    obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (hKx.add (convex_Iic 0)) hC hone
    let w : M → ℝ := fun m => f (Pi.single m 1)
    have hfw : ∀ x : M → ℝ, f x = ∑ m, x m * w m := by
      intro x
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_eq_mul]
    have hmemA : ∀ A : FA, ∀ R : FR, ∀ x : M → ℝ, x ≤ 0 →
        (fun m => (if m ∈ A.1 then (1 : ℝ) else 0) + if m ∈ R.1 then 1 else 0) + x ∈ C := by
      intro A R x hx
      refine ⟨_, ⟨(Pi.single A 1, Pi.single R 1),
        ⟨single_mem_stdSimplex ℝ A, single_mem_stdSimplex ℝ R⟩, rfl⟩, x, hx, ?_⟩
      congr 1
      ext m
      simp only [g, fooledRate, Pi.single_apply]
      congr 1
      · rw [sum_eq_single A] <;> grind
      · rw [sum_eq_single R] <;> grind
    have hval : ∀ A : FA, ∀ R : FR, ∀ x : M → ℝ, x ≤ 0 →
        ∑ m ∈ A.1, w m + ∑ m ∈ R.1, w m + ∑ m, x m * w m < u := by
      intro A R x hx
      have := hf _ (hmemA A R x hx)
      rw [map_add, hfw, hfw] at this
      simpa [add_mul, sum_add_distrib, sum_ite_mem] using this
    obtain ⟨A₀, hA₀⟩ := hFA
    obtain ⟨R₀, hR₀⟩ := hFR
    have hw : ∀ m, 0 ≤ w m := by
      intro m
      by_contra hneg
      push Not at hneg
      let b := ∑ m ∈ A₀, w m + ∑ m ∈ R₀, w m
      let t := |u - b| / (-w m)
      have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (by linarith)
      have h₁ := hval ⟨A₀, hA₀⟩ ⟨R₀, hR₀⟩ (Pi.single m (-t)) (by
        intro j; rcases eq_or_ne j m with rfl | hj
        · simpa using ht
        · simp [hj])
      have h₂ : ∑ j, (Pi.single m (-t) : M → ℝ) j * w j = |u - b| := by
        rw [sum_eq_single m (fun j _ hj => by simp [hj]) (by simp)]
        simp only [Pi.single_eq_same, t]
        have := hneg.ne
        field_simp
      rw [h₂] at h₁
      have := le_abs_self (u - b)
      simp only [b] at this h₁
      linarith
    let W := FR.sup' ⟨R₀, hR₀⟩ fun R => ∑ m ∈ R, w m
    refine ⟨w, ∑ m, w m - W, countingWorks_iff.2 ⟨hw, fun A hA => ?_, fun R hR => ?_⟩⟩
    · obtain ⟨R, hR, hRW⟩ := exists_mem_eq_sup' ⟨R₀, hR₀⟩ fun R => ∑ m ∈ R, w m
      have h₁ := hval ⟨A, hA⟩ ⟨R, hR⟩ 0 le_rfl
      have h₂ : u < ∑ m, w m := by simpa [hfw] using hu
      simp only [Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h₁
      have hW : W = ∑ m ∈ R, w m := hRW
      linarith
    · have h₁ : ∑ m ∈ R, w m ≤ W := le_sup' (fun R => ∑ m ∈ R, w m) hR
      have h₂ := sum_add_sum_compl R w
      linarith

/-! ### Models and sources -/

section Grid

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The monitors that read source `j`, one for each model. -/
@[expose] public def readersOf (j : J) : Finset (I × J) := univ ×ˢ {j}

/-- Every monitor except those that run model `i`. -/
@[expose] public def allButModel (i : I) : Finset (I × J) := {i}ᶜ ×ˢ univ

/-- Forging one source fools its readers into approving. -/
@[expose] public def forgeries : Finset (Finset (I × J)) := univ.image readersOf

/-- A persuasive note talks every model but one into blocking, whatever source it reads. -/
@[expose] public def notes : Finset (Finset (I × J)) := univ.image allButModel

private theorem allButModel_compl (i : I) :
    (allButModel i : Finset (I × J))ᶜ = {i} ×ˢ univ := by
  ext ⟨a, b⟩; simp [allButModel, eq_comm]

/-- With one source forged and all models but one persuaded, a safe and live rule exists as soon as
there are two sources. -/
public theorem grid_crossCover (hJ : 1 < Fintype.card J) :
    CrossCover (forgeries (I := I) (J := J)) notes := by
  intro A hA R hR hc
  obtain ⟨j, -, rfl⟩ := mem_image.1 hA
  obtain ⟨i, -, rfl⟩ := mem_image.1 hR
  obtain ⟨k, hk⟩ := Fintype.exists_ne_of_one_lt_card hJ j
  have : (i, k) ∈ (readersOf j ∪ allButModel i : Finset (I × J)) := hc ▸ mem_univ _
  simp only [readersOf, allButModel, mem_union, mem_product, mem_univ, mem_singleton, mem_compl,
    not_true, true_and, false_and, or_false] at this
  exact hk this

/-- On that grid a weighted vote can be safe and live only when there are fewer models than sources. -/
public theorem grid_exists_counting_iff [Nonempty J] :
    (∃ w θ, CountingWorks (forgeries (I := I) (J := J)) notes w θ) ↔
      Fintype.card I < Fintype.card J := by
  simp_rw [countingWorks_iff]
  constructor
  · rintro ⟨w, θ, hw, hA, hR⟩
    have hcol : ∀ j, ∑ i, w (i, j) < θ := fun j => by
      have := hA _ (mem_image_of_mem _ (mem_univ j))
      rwa [readersOf, sum_product, sum_congr rfl fun i _ => sum_singleton _ _] at this
    have hrow : ∀ i, θ ≤ ∑ j, w (i, j) := fun i => by
      have := hR _ (mem_image_of_mem _ (mem_univ i))
      rwa [allButModel_compl, sum_product, sum_singleton] at this
    have hθ : 0 < θ := (sum_nonneg fun i _ => hw _).trans_lt (hcol (Classical.arbitrary J))
    have h₁ : ∑ j : J, ∑ i : I, w (i, j) < Fintype.card J * θ := by
      calc _ < ∑ _j : J, θ := sum_lt_sum_of_nonempty univ_nonempty fun j _ => hcol j
        _ = _ := by simp
    have h₂ : (Fintype.card I : ℝ) * θ ≤ ∑ i : I, ∑ j : J, w (i, j) := by
      calc _ = ∑ _i : I, θ := by simp
        _ ≤ _ := sum_le_sum fun i _ => hrow i
    rw [sum_comm] at h₂
    exact_mod_cast lt_of_mul_lt_mul_right (h₂.trans_lt h₁) hθ.le
  · intro h
    refine ⟨fun _ => 1, Fintype.card J, fun _ => zero_le_one, fun A hA => ?_, fun R hR => ?_⟩
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hA
      simpa [readersOf] using h
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hR
      rw [allButModel_compl]
      simp

end Grid

end AISafetyAtlas.Oversight.ApprovalMonitors
