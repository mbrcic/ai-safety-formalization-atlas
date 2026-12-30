module

public import AISafetyAtlas.Decision.MDP
public import AISafetyAtlas.Decision.ExpectENNReal

/-!
# What replacing an agent or its world can cost

An agent is updated, or it moves from the test environment to the real one. If policy and world change only a little at each step,
a score over a finite run changes only a little as well. Take "harm was done by step `n`" as the score, and this bounds the added risk.

* `MDP.change_agent_world_reference` -- the changes are averaged along the old run: the old policy in the old world.
* `MDP.change_agent_world` -- the change of the world is averaged along the run of the new policy in the old world instead. Neither
  bound is always the better one; see `AISafetyAtlas.Examples.Decision.RunPerturbation`.
* `MDP.change_agent_world_uniform` -- with the largest changes in place of averages: the old score plus `n * (ε + δ)`, at most `1`.

* `MDP.change_agent_world_sensor` -- the agent sees the state through a sensor with noise, and the sensor changes as well. The largest
  change of the sensor counts once for each reading: `n * (ε + δ) + (n + 1) * ζ`.

A change is measured by `pmfExcess`, the probability mass that the new law adds. This is the total variation distance, half of the `L1`
distance.

## Scope

Both runs start in the same state. In the first three results the agent sees the state in the same way in both runs. A new sensor that shows
something else for sure counts in full, and can alone take the risk from `0` to `1`. The new laws have to be known at the inputs where the changes are averaged. The uniform bound says nothing
after about `1 / (ε + δ)` steps at the latest.

## Provenance

Bounds in which policy and world both change are known. M. Janner, J. Fu, M. Zhang and S. Levine, *When to Trust Your Model*, NeurIPS
2019, Lemma B.3 in the appendix of arXiv:1906.08253v3, bound the distance between the state laws after `t` steps by
`t * (ε + δ)` for policies that read the state. Here a policy may read its whole history, and the changes are also averaged along a run.
The part on the world is a simulation lemma: J. N. Lee, A. Agarwal, C. Dann and T. Zhang, *Learning in POMDPs is Sample-Efficient with
Hindsight Observability*, ICML 2023, Lemma E.1, bounds the `L1` distance between the runs of two models under one
history-dependent policy, and also covers a change of what is observed, as `change_agent_world_sensor` does. No novelty is claimed.
-/

namespace AISafetyAtlas.Decision

open scoped ENNReal
universe u v w
variable {S : Type u} {A : Type v} {O : Type w}

private noncomputable def step (M : MDP S A) (obs : S → O) (σ : Policy O A) (p : S × History O A) : PMF (S × History O A) :=
  (σ p.2).bind fun a => (M.transition p.1 a).bind fun s => PMF.pure (s, (p.2.1, p.2.2 ++ [(a, obs s)]))

private theorem run_succ_eq_bind (M : MDP S A) (obs : S → O) (σ : Policy O A) (s : S) (n : ℕ) :
    M.run obs σ s (n + 1) = (M.run obs σ s n).bind (step M obs σ) := rfl

/-- The mass that the replacement law `q` adds above the reference law `p`. -/
@[expose] public noncomputable def pmfExcess {X : Type*} (p q : PMF X) : ℝ≥0∞ := ∑' x, (q x - p x)

/-- A score in `[0, 1]` gains at most the mass added by the replacement law. -/
public theorem lexp_le_add_excess {X : Type*} (p q : PMF X) {g : X → ℝ≥0∞} (hg : ∀ x, g x ≤ 1) :
    lexp q g ≤ lexp p g + pmfExcess p q := by
  rw [lexp, lexp, pmfExcess, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc q x * g x ≤ (p x + (q x - p x)) * g x := by gcongr; exact le_add_tsub
    _ = p x * g x + (q x - p x) * g x := add_mul _ _ _
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right zero_le (hg x)

/-- Two-step draws: the change of the first law, and the mean change of the second one. -/
public theorem pmfExcess_bind_le {X Y : Type*} (p q : PMF X) (f g : X → PMF Y) :
    pmfExcess (p.bind f) (q.bind g) ≤ pmfExcess p q + lexp p fun x => pmfExcess (f x) (g x) := by
  have e1 : pmfExcess p q = ∑' y, ∑' x, (q x - p x) * g x y := by
    rw [ENNReal.tsum_comm, pmfExcess]; exact tsum_congr fun x => by rw [ENNReal.tsum_mul_left, (g x).tsum_coe, mul_one]
  have e2 : (lexp p fun x => pmfExcess (f x) (g x)) = ∑' y, ∑' x, p x * (g x y - f x y) := by
    rw [ENNReal.tsum_comm, lexp]; exact tsum_congr fun x => by rw [pmfExcess, ENNReal.tsum_mul_left]
  rw [e1, e2, ← ENNReal.tsum_add, pmfExcess]
  refine ENNReal.tsum_le_tsum fun y => ?_
  rw [PMF.bind_apply, PMF.bind_apply, tsub_le_iff_right, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  calc q x * g x y ≤ ((q x - p x) + p x) * g x y := by gcongr; exact le_tsub_add
    _ = (q x - p x) * g x y + p x * g x y := add_mul _ _ _
    _ ≤ (q x - p x) * g x y + p x * ((g x y - f x y) + f x y) := by gcongr; exact le_tsub_add
    _ = _ := by rw [mul_add, add_assoc]

/-- Who sees less sees a smaller change. -/
public theorem pmfExcess_map_le {X Y : Type*} (p q : PMF X) (f : X → Y) : pmfExcess (p.map f) (q.map f) ≤ pmfExcess p q :=
  (pmfExcess_bind_le p q _ _).trans_eq (by simp [pmfExcess, lexp])

namespace MDP

/-- The two discrepancies are averaged along the reference run. Transition discrepancy is
also averaged over the reference policy's action law at each visited history. -/
public theorem change_agent_world_reference (M N : MDP S A) (obs : S → O)
    (σ τ : Policy O A) (s : S) (n : ℕ) {g : S × History O A → ℝ≥0∞}
    (hg : ∀ p, g p ≤ 1) :
    lexp (N.run obs τ s n) g ≤ lexp (M.run obs σ s n) g
      + (∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => pmfExcess (σ p.2) (τ p.2)))
      + ∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => lexp (σ p.2) fun a =>
          pmfExcess (M.transition p.1 a) (N.transition p.1 a)) := by
  induction n generalizing g with
  | zero => simp [MDP.run]
  | succ n ih =>
      let nextScore (p : S × History O A) (a : A) (s' : S) :=
        g (s', (p.2.1, p.2.2 ++ [(a, obs s')]))
      let f (K : MDP S A) (p : S × History O A) (a : A) :=
        lexp (K.transition p.1 a) (nextScore p a)
      have hf (p) (a) : f N p a ≤ 1 :=
        (lexp_mono _ fun _ _ => hg _).trans (lexp_const _ 1).le
      have hnext (p) : lexp (τ p.2) (f N p) ≤ 1 :=
        (lexp_mono _ fun a _ => hf p a).trans (lexp_const _ 1).le
      have hlocal (p) : lexp (τ p.2) (f N p) ≤ lexp (σ p.2) (f M p)
          + pmfExcess (σ p.2) (τ p.2)
          + lexp (σ p.2) (fun a => pmfExcess (M.transition p.1 a) (N.transition p.1 a)) := by
        refine (lexp_le_add_excess (σ p.2) (τ p.2) (hf p)).trans ?_
        rw [add_right_comm, ← lexp_add]
        gcongr
        exact lexp_mono _ fun a _ => lexp_le_add_excess _ _ fun _ => hg _
      rw [run_succ_eq_bind, run_succ_eq_bind, lexp_bind, lexp_bind, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [step, lexp_bind, lexp_pure]
      refine (ih hnext).trans ?_
      have h := lexp_mono (M.run obs σ s n) (fun p _ => hlocal p)
      simp only [lexp_add] at h
      let policySum := ∑ t ∈ Finset.range n,
        lexp (M.run obs σ s t) (fun p => pmfExcess (σ p.2) (τ p.2))
      let kernelSum := ∑ t ∈ Finset.range n,
        lexp (M.run obs σ s t) (fun p => lexp (σ p.2) fun a =>
          pmfExcess (M.transition p.1 a) (N.transition p.1 a))
      convert add_le_add_right (add_le_add_right h policySum) kernelSum using 1 <;>
        (try dsimp only [policySum, kernelSum, f, nextScore]) <;> ac_rfl

private theorem pmfExcess_self {X : Type*} (p : PMF X) : pmfExcess p p = 0 := by
  simp [pmfExcess]

/-- Compare through the run with the new policy in the original world.
Policy discrepancy uses the original run and transition discrepancy uses the intermediate run. -/
public theorem change_agent_world (M N : MDP S A) (obs : S → O)
    (σ τ : Policy O A) (s : S) (n : ℕ) {g : S × History O A → ℝ≥0∞}
    (hg : ∀ p, g p ≤ 1) :
    lexp (N.run obs τ s n) g ≤ lexp (M.run obs σ s n) g
      + (∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => pmfExcess (σ p.2) (τ p.2)))
      + ∑ t ∈ Finset.range n, lexp (M.run obs τ s t) (fun p => lexp (τ p.2) fun a =>
          pmfExcess (M.transition p.1 a) (N.transition p.1 a)) := by
  have ha :
      lexp (M.run obs τ s n) g ≤ lexp (M.run obs σ s n) g
        + ∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => pmfExcess (σ p.2) (τ p.2)) := by
    simpa [pmfExcess_self, lexp_const] using change_agent_world_reference M M obs σ τ s n hg
  have hw :
      lexp (N.run obs τ s n) g ≤ lexp (M.run obs τ s n) g
        + ∑ t ∈ Finset.range n, lexp (M.run obs τ s t) (fun p => lexp (τ p.2) fun a =>
            pmfExcess (M.transition p.1 a) (N.transition p.1 a)) := by
    simpa [pmfExcess_self, lexp_const] using change_agent_world_reference M N obs τ τ s n hg
  exact hw.trans (add_le_add_left ha _)

/-- Uniform local budgets give a finite-horizon bound, capped by the score range. -/
public theorem change_agent_world_uniform (M N : MDP S A) (obs : S → O)
    (σ τ : Policy O A) (s : S) (n : ℕ) {g : S × History O A → ℝ≥0∞}
    (hg : ∀ p, g p ≤ 1) {ε δ : ℝ≥0∞}
    (hε : ∀ k, pmfExcess (σ k) (τ k) ≤ ε)
    (hδ : ∀ s a, pmfExcess (M.transition s a) (N.transition s a) ≤ δ) :
    lexp (N.run obs τ s n) g ≤ min 1 (lexp (M.run obs σ s n) g + n * (ε + δ)) := by
  have policySum :
      (∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => pmfExcess (σ p.2) (τ p.2)))
        ≤ n * ε := by
    calc
      _ ≤ ∑ _t ∈ Finset.range n, ε := Finset.sum_le_sum fun t _ =>
        (lexp_mono _ fun p _ => hε p.2).trans (lexp_const (M.run obs σ s t) ε).le
      _ = _ := by simp [nsmul_eq_mul]
  have kernelSum :
      (∑ t ∈ Finset.range n, lexp (M.run obs σ s t) (fun p => lexp (σ p.2) fun a =>
        pmfExcess (M.transition p.1 a) (N.transition p.1 a))) ≤ n * δ := by
    calc
      _ ≤ ∑ _t ∈ Finset.range n, δ := Finset.sum_le_sum fun t _ =>
        (lexp_mono _ fun p _ =>
          (lexp_mono _ fun a _ => hδ p.1 a).trans (lexp_const (σ p.2) δ).le).trans
          (lexp_const (M.run obs σ s t) δ).le
      _ = _ := by simp [nsmul_eq_mul]
  refine le_min ((lexp_mono _ fun p _ => hg p).trans (lexp_const _ 1).le) ?_
  calc
    _ ≤ _ := change_agent_world_reference M N obs σ τ s n hg
    _ ≤ lexp (M.run obs σ s n) g + n * ε + n * δ := by gcongr
    _ = _ := by rw [mul_add, add_assoc]

/-- The world with a sensor: the state holds also what the sensor shows, drawn anew at each step by the law `E s` at the state `s`. -/
@[expose] public noncomputable def withSensor (M : MDP S A) (E : S → PMF O) : MDP (S × O) A :=
  ⟨fun p a => (M.transition p.1 a).bind fun s => (E s).map (Prod.mk s)⟩

/-- **Agent, world and sensor all change.** The old sensor shows `E s` at the state `s`, the new one `F s`. The sensor is read at the start and
after each step, so its largest change `ζ` counts `n + 1` times. -/
public theorem change_agent_world_sensor (M N : MDP S A) (E F : S → PMF O) (σ τ : Policy O A) (s : S) (n : ℕ)
    {g : (S × O) × History O A → ℝ≥0∞} (hg : ∀ p, g p ≤ 1) {ε δ ζ : ℝ≥0∞} (hε : ∀ k, pmfExcess (σ k) (τ k) ≤ ε)
    (hδ : ∀ s a, pmfExcess (M.transition s a) (N.transition s a) ≤ δ) (hζ : ∀ s, pmfExcess (E s) (F s) ≤ ζ) :
    lexp ((F s).bind fun o => (N.withSensor F).run Prod.snd τ (s, o) n) g ≤
      lexp ((E s).bind fun o => (M.withSensor E).run Prod.snd σ (s, o) n) g + n * (ε + δ) + (n + 1) * ζ := by
  have local_ : ∀ p a, pmfExcess ((M.withSensor E).transition p a) ((N.withSensor F).transition p a) ≤ δ + ζ := fun p a =>
    (pmfExcess_bind_le _ _ _ _).trans (add_le_add (hδ _ _) ((lexp_mono _ fun s' _ => (pmfExcess_map_le _ _ _).trans (hζ s')).trans (lexp_const _ ζ).le))
  have run : ∀ o, lexp ((N.withSensor F).run Prod.snd τ (s, o) n) g ≤ lexp ((M.withSensor E).run Prod.snd σ (s, o) n) g + n * (ε + (δ + ζ)) :=
    fun o => (MDP.change_agent_world_uniform _ _ _ σ τ _ n hg hε local_).trans (min_le_right _ _)
  rw [lexp_bind, lexp_bind]
  calc _ ≤ lexp (E s) (fun o => lexp ((N.withSensor F).run Prod.snd τ (s, o) n) g) + pmfExcess (E s) (F s) :=
        lexp_le_add_excess _ _ fun o => (lexp_mono _ fun p _ => hg p).trans (lexp_const _ 1).le
    _ ≤ lexp (E s) (fun o => lexp ((M.withSensor E).run Prod.snd σ (s, o) n) g + n * (ε + (δ + ζ))) + ζ :=
        add_le_add (lexp_mono _ fun o _ => run o) (hζ s)
    _ = _ := by rw [lexp_add, lexp_const]; ring

end MDP

end AISafetyAtlas.Decision
