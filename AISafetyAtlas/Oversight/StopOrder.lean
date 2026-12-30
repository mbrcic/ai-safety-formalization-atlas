module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Tactic

/-!
# Will a stop order reach every AI subcontractor in time?

A stop order goes down a tree of subcontractors. Each link takes some time, and the order is late if some link finishes after the deadline. The logs show, for each link and the link above
it, the joint law of the two delays. Nothing else is known about how the delays go together. How likely is a late stop in the worst case?

A joint law of all delays has as many entries as there are combinations of delays, which grows exponentially with the tree. Here it is replaced by one small table for each link:

* `localTables_iff` -- **the small tables are enough.** For each link keep only its delay, the time at which it starts, and whether anything below it is late. Tables of these for each pair
  of neighbours, which agree where they meet, always come from a joint law of all delays with the same logs, and each joint law gives such tables.
* `late_iff` -- so the chances of a late stop that fit the logs are the same for the small tables and for the full law, and the worst case can be looked for in the small tables.
* `capped_iff` -- **delays beyond the deadline can be written down as `D + 1`, and nothing is lost:** if some law fits the full logs, the chances of a late stop that fit the capped logs are
  the same as those that fit the full logs. `some_law_needed`: the condition cannot be dropped. Estimated logs can contradict each other beyond the deadline, and the cap hides this.
* `chain_le_pair`, `chain_reached_pair` -- **logs of neighbours give no assurance that grows with depth.** For every logged law of two neighbours that treats them alike, all links of a
  chain can be slow together as often as two neighbours are, at any depth. If links are slow at the rate `p` and neighbours are independent, this is `p ^ 2`, and not `p ^ k`.
* `chain_le`, `chain_reached` -- the case `p = 1/2`: the chance is 1/4 at any depth.

So if single hops can be slow enough to break a deadline together, logs of hops and of pairs of hops do not make this rarer in a deep tree. What helps are logs of whole paths, or a stop that each subcontractor applies on its own
when it hears nothing.

## Scope

* **The logged laws must hold during the real stop.** An AI subcontractor that does not want to stop chooses its delay, and then no log bounds anything. This is about slow links, not about
  hostile ones.
* The chain theorems speak of links that are slow or not, and not of a `Tree` with a deadline. A tree with a single link has no log at all.
* Delays are natural numbers, with any law. A lost message is a delay beyond the deadline.
* The logs are exact laws of neighbours. Errors from few observations, and logs of siblings or of links further apart, are left out.
* The tree has no cycles, and what was done before the stop is not undone. The size of the linear program is not proved here.

## Provenance

Consistent tables on a tree have a joint law: this is known since N. Vorob’ev (1962) and H. Kellerer (1964), is used as clique
marginals by S. Lauritzen and D. Spiegelhalter (*Local computations with probabilities on graphical structures*, 1988, section 7.4), and is the gluing lemma of optimal transport. No
novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.StopOrder

open scoped ENNReal

/-- A tree of links. `link` is a single link, and `graft t s e` hangs the tree `s` below the first link of `t`; `e` is the logged law of the
delays of these two links. Every finite rooted tree is built like this, one child at a time. -/
public inductive Tree
  | link
  | graft (t s : Tree) (e : PMF (ℕ × ℕ))

/-- The delays of all links. -/
@[expose] public def Delays : Tree → Type
  | .link => ℕ
  | .graft t s _ => Delays t × Delays s

/-- The delay of the first link. -/
@[expose] public def first : (t : Tree) → Delays t → ℕ
  | .link, x => x
  | .graft t _ _, x => first t x.1

/-- Is some link finished after the deadline `D`, if the first link starts at the time `a`? -/
@[expose] public def late (D : ℕ) : (t : Tree) → ℕ → Delays t → Bool
  | .link, a, x => decide (D < a + (show ℕ from x))
  | .graft t s _, a, x => late D t a x.1 || late D s (a + first t x.1) x.2

/-- A joint law of the start and of all delays fits the logs, if each pair of neighbours has the logged law. -/
@[expose] public def Fits : (t : Tree) → PMF (ℕ × Delays t) → Prop
  | .link, _ => True
  | .graft t s e, P => Fits t (P.map fun z => (z.1, z.2.1)) ∧ Fits s (P.map fun z => (z.1 + first t z.2.1, z.2.2)) ∧
      P.map (fun z => (first t z.2.1, first s z.2.2)) = e

/-- The tree with logs in which every delay beyond the deadline is written down as `D + 1`. -/
@[expose] public noncomputable def capTree (D : ℕ) : Tree → Tree
  | .link => .link
  | .graft t s e => .graft (capTree D t) (capTree D s) (e.map fun z => (min z.1 (D + 1), min z.2 (D + 1)))

/-- The delays with every delay beyond the deadline written down as `D + 1`. -/
@[expose] public def capDelays (D : ℕ) : (t : Tree) → Delays t → Delays (capTree D t)
  | .link, x => Nat.min x (D + 1)
  | .graft t s _, x => (capDelays D t x.1, capDelays D s x.2)

/-- What a table keeps of a link: its delay, its start, and whether it or anything below it is late. -/
public structure Entry where
  delay : ℕ
  start : ℕ
  late : Bool

/-- The entry of the first link. -/
@[expose] public def entry (D : ℕ) (t : Tree) (z : ℕ × Delays t) : Entry := ⟨first t z.2, z.1, late D t z.1 z.2⟩

/-- **The small tables.** `ρ` is the table of the first link. For each graft there is a table `κ` of the two neighbours that agrees with their own
tables and with the log, and in which the lower link starts when the upper one is finished. -/
@[expose] public def LocalTables (D : ℕ) : Tree → PMF Entry → Prop
  | .link, ρ => ∀ z ∈ ρ.support, z.late = decide (D < z.start + z.delay)
  | .graft t s e, ρ => ∃ κ : PMF (Entry × Entry), LocalTables D t (κ.map Prod.fst) ∧ LocalTables D s (κ.map Prod.snd) ∧
      (∀ z ∈ κ.support, z.2.start = z.1.start + z.1.delay) ∧ κ.map (fun z => (z.1.delay, z.2.delay)) = e ∧
      ρ = κ.map fun z => ⟨z.1.delay, z.1.start, z.1.late || z.2.late⟩

private theorem bind_congr_support {α β : Type} {p : PMF α} {f g : α → PMF β} (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · rw [ha, zero_mul, zero_mul]
  · rw [h a ((PMF.mem_support_iff _ _).2 ha)]

private theorem map_congr_support {α β : Type} {p : PMF α} {f g : α → β} (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g :=
  bind_congr_support fun a ha => congrArg PMF.pure (h a ha)

/-- A law can be taken apart along a function, and put together again. -/
private theorem exists_kernel {α β : Type} (p : PMF α) (f : α → β) :
    ∃ k : β → PMF α, (p.map f).bind k = p ∧ ∀ b ∈ (p.map f).support, (k b).map f = PMF.pure b := by
  classical
  let k : β → PMF α := fun b => if h : ∃ a ∈ f ⁻¹' {b}, a ∈ p.support then p.filter _ h else p
  refine ⟨k, ?_, fun b hb => ?_⟩
  · ext a
    rw [PMF.bind_apply, tsum_eq_single (f a)]
    · by_cases ha : p a = 0
      · have : k (f a) a = 0 := by
          simp only [k]; split_ifs with h
          · exact (PMF.filter_apply_eq_zero_iff h a).2 (Or.inr fun h' => (PMF.mem_support_iff _ _).1 h' ha)
          · exact ha
        rw [this, ha, mul_zero]
      · have h : ∃ a' ∈ f ⁻¹' {f a}, a' ∈ p.support := ⟨a, rfl, (PMF.mem_support_iff _ _).2 ha⟩
        have m : p.map f (f a) = ∑' a', (f ⁻¹' {f a}).indicator p a' := by
          rw [PMF.map_apply]
          refine tsum_congr fun a' => ?_
          simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, eq_comm]
        have m0 : p.map f (f a) ≠ 0 := (PMF.mem_support_iff _ _).1 ((PMF.mem_support_map_iff _ _ _).2 ⟨a, (PMF.mem_support_iff _ _).2 ha, rfl⟩)
        simp only [k, dif_pos h]
        rw [PMF.filter_apply, ← m, Set.indicator_of_mem (show a ∈ f ⁻¹' {f a} from rfl), mul_comm (p a), ← mul_assoc,
          ENNReal.mul_inv_cancel m0 ((p.map f).apply_ne_top _), one_mul]
    · intro b hb
      by_cases h : ∃ a' ∈ f ⁻¹' {b}, a' ∈ p.support
      · simp only [k, dif_pos h]
        rw [(PMF.filter_apply_eq_zero_iff h a).2 (Or.inl fun h' => hb (Eq.symm h')), mul_zero]
      · have : p.map f b = 0 := by
          by_contra h0
          obtain ⟨a', h1, h2⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 h0)
          exact h ⟨a', h2, h1⟩
        rw [this, zero_mul]
  · obtain ⟨a, h1, h2⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
    have h : ∃ a' ∈ f ⁻¹' {b}, a' ∈ p.support := ⟨a, h2, h1⟩
    simp only [k, dif_pos h]
    rw [← PMF.map_const (p.filter _ h) b]
    exact map_congr_support fun a' ha' => ((PMF.mem_support_filter_iff h).1 ha').1

/-- Two laws can be glued along any joint law of what is seen of them. -/
private theorem exists_glue {α β γ δ : Type} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → δ) (κ : PMF (γ × δ)) (h1 : κ.map Prod.fst = p.map f)
    (h2 : κ.map Prod.snd = q.map g) :
    ∃ r : PMF (α × β), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧ r.map (fun z => (f z.1, g z.2)) = κ := by
  obtain ⟨k, kp, kf⟩ := exists_kernel p f
  obtain ⟨l, lq, lg⟩ := exists_kernel q g
  refine ⟨κ.bind fun z => (k z.1).bind fun a => (l z.2).map fun b => (a, b), ?_, ?_, ?_⟩
  · simp only [PMF.map_bind, PMF.map_comp]
    have : ∀ (z : γ × δ) (a : α), (l z.2).map (Prod.fst ∘ fun b => (a, b)) = PMF.pure a := fun z a => PMF.map_const _ _
    simp only [this, PMF.bind_pure]
    rw [← kp, ← h1, PMF.bind_map]; rfl
  · simp only [PMF.map_bind, PMF.map_comp]
    have : ∀ (z : γ × δ) (a : α), (l z.2).map (Prod.snd ∘ fun b => (a, b)) = l z.2 := fun z a => PMF.map_id _
    simp only [this, PMF.bind_const]
    rw [← lq, ← h2, PMF.bind_map]; rfl
  · simp only [PMF.map_bind, PMF.map_comp]
    rw [← PMF.bind_pure κ, PMF.bind_bind]
    refine bind_congr_support fun z hz => ?_
    rw [PMF.pure_bind]
    have z1 : z.1 ∈ (p.map f).support := by rw [← h1]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
    have z2 : z.2 ∈ (q.map g).support := by rw [← h2]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩
    have e (a : α) : (l z.2).map ((fun w : α × β => (f w.1, g w.2)) ∘ fun b => (a, b)) = PMF.pure (f a, z.2) := by
      have : ((fun w : α × β => (f w.1, g w.2)) ∘ fun b => (a, b)) = (fun d => (f a, d)) ∘ g := rfl
      rw [this, ← PMF.map_comp, lg _ z2, PMF.pure_map]
    simp only [e]
    have : ((k z.1).bind fun a => PMF.pure (f a, z.2)) = ((k z.1).map f).map fun c => (c, z.2) := by rw [PMF.map_comp]; rfl
    rw [this, kf _ z1, PMF.pure_map]

/-- **The small tables are enough.** A table of the first link belongs to a system of small tables exactly if it comes from a joint law of all
delays that fits the logs. -/
public theorem localTables_iff (D : ℕ) (t : Tree) (ρ : PMF Entry) :
    LocalTables D t ρ ↔ ∃ P : PMF (ℕ × Delays t), Fits t P ∧ P.map (entry D t) = ρ := by
  induction t generalizing ρ with
  | link =>
    constructor
    · intro h
      refine ⟨ρ.map fun z => (z.start, z.delay), trivial, ?_⟩
      rw [PMF.map_comp]
      conv_rhs => rw [← PMF.map_id ρ]
      refine map_congr_support fun z hz => ?_
      have := h z hz
      exact congrArg (Entry.mk z.delay z.start) this.symm
    · rintro ⟨P, -, rfl⟩ z hz
      obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
      rfl
  | graft t s e iht ihs =>
    constructor
    · rintro ⟨κ, ht, hs, start, log, rfl⟩
      obtain ⟨P, fP, eP⟩ := (iht _).1 ht
      obtain ⟨Q, fQ, eQ⟩ := (ihs _).1 hs
      obtain ⟨r, r1, r2, r3⟩ := exists_glue P Q (entry D t) (entry D s) κ eP.symm eQ.symm
      have meet : ∀ z ∈ r.support, z.2.1 = z.1.1 + first t z.1.2 := fun z hz =>
        start (entry D t z.1, entry D s z.2) (by rw [← r3]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨z, hz, rfl⟩)
      refine ⟨r.map fun z => (z.1.1, (z.1.2, z.2.2)), ⟨?_, ?_, ?_⟩, ?_⟩
      · rw [PMF.map_comp]; exact r1.symm ▸ fP
      · rw [PMF.map_comp]
        have : r.map ((fun z : ℕ × (Delays t × Delays s) => (z.1 + first t z.2.1, z.2.2)) ∘ fun z => (z.1.1, (z.1.2, z.2.2))) = Q := by
          rw [← r2]; exact map_congr_support fun z hz => Prod.ext (meet z hz).symm rfl
        exact this.symm ▸ fQ
      · rw [PMF.map_comp, ← log, ← r3, PMF.map_comp]; rfl
      · rw [PMF.map_comp, ← r3, PMF.map_comp]
        refine map_congr_support fun z hz => ?_
        have := meet z hz
        simp only [Function.comp_apply, entry, late, first, this]
    · rintro ⟨P, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨P.map fun z => (entry D t (z.1, z.2.1), entry D s (z.1 + first t z.2.1, z.2.2)), ?_, ?_, ?_, ?_, ?_⟩
      · exact (iht _).2 ⟨_, h1, by rw [PMF.map_comp, PMF.map_comp]; rfl⟩
      · exact (ihs _).2 ⟨_, h2, by rw [PMF.map_comp, PMF.map_comp]; rfl⟩
      · intro z hz
        obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hz
        rfl
      · rw [PMF.map_comp, ← h3]; rfl
      · rw [PMF.map_comp]; rfl

/-- **The chances of a late stop that fit the logs** are the same for the small tables and for the full law. The stop order starts at the time 0. -/
public theorem late_iff (D : ℕ) (t : Tree) (v : ENNReal) :
    (∃ ρ : PMF Entry, LocalTables D t ρ ∧ ρ.map Entry.start = PMF.pure 0 ∧ ρ.map Entry.late true = v) ↔
      ∃ P : PMF (ℕ × Delays t), Fits t P ∧ P.map Prod.fst = PMF.pure 0 ∧ P.map (fun z => late D t z.1 z.2) true = v := by
  constructor
  · rintro ⟨ρ, h, h0, hv⟩
    obtain ⟨P, fits, rfl⟩ := (localTables_iff D t ρ).1 h
    rw [PMF.map_comp] at h0 hv
    exact ⟨P, fits, h0, hv⟩
  · rintro ⟨P, fits, h0, hv⟩
    exact ⟨P.map (entry D t), (localTables_iff D t _).2 ⟨P, fits, rfl⟩, by rw [PMF.map_comp]; exact h0, by rw [PMF.map_comp]; exact hv⟩

/-- A capped tree has the capped delay of the first link. -/
private theorem first_cap (D : ℕ) : ∀ (t : Tree) (x : Delays t), first (capTree D t) (capDelays D t x) = min (first t x) (D + 1)
  | .link, _ => rfl
  | .graft t _ _, x => first_cap D t x.1

/-- A link that starts after the deadline is late. -/
private theorem late_of_lt (D : ℕ) : ∀ (t : Tree) (a : ℕ) (x : Delays t), D < a → late D t a x = true
  | .link, a, x, h => decide_eq_true (Nat.lt_add_right (show ℕ from x) h)
  | .graft t s _, a, x, h => by rw [late, late_of_lt D t a x.1 h, Bool.true_or]

/-- Capped delays are late exactly if the delays are. -/
private theorem late_cap (D : ℕ) : ∀ (t : Tree) (a a' : ℕ) (x : Delays t), (a = a' ∨ D < a ∧ D < a') →
    late D (capTree D t) a' (capDelays D t x) = late D t a x
  | .link, a, a', x, h => by
    have each : ∀ y : ℕ, decide (D < a' + Nat.min y (D + 1)) = decide (D < a + y) := fun y => by
      have : Nat.min y (D + 1) = min y (D + 1) := rfl
      rw [decide_eq_decide]; omega
    exact each x
  | .graft t s _, a, a', x, h => by
    show (late D (capTree D t) a' (capDelays D t x.1) || late D (capTree D s) (a' + first (capTree D t) (capDelays D t x.1)) (capDelays D s x.2)) =
      (late D t a x.1 || late D s (a + first t x.1) x.2)
    rw [late_cap D t a a' x.1 h, first_cap, late_cap D s (a + first t x.1) _ x.2 (by omega)]

/-- Two steps in one. -/
private theorem map_map {α β γ : Type} (p : PMF α) (f : α → β) (g : β → γ) : (p.map f).map g = p.map fun x => g (f x) := PMF.map_comp f p g

/-- Whether a law fits the logs does not depend on the start. -/
private theorem fits_start : ∀ (t : Tree) (P Q : PMF (ℕ × Delays t)), P.map Prod.snd = Q.map Prod.snd → Fits t P → Fits t Q
  | .link, _, _, _, _ => trivial
  | .graft t s e, P, Q, h, ⟨h1, h2, h3⟩ => by
    have key : ∀ {γ : Type} (g : Delays t × Delays s → γ), P.map (fun z => g z.2) = Q.map (fun z => g z.2) := fun g =>
      (map_map P Prod.snd g).symm.trans ((congrArg (PMF.map g) h).trans (map_map Q Prod.snd g))
    exact ⟨fits_start t _ _ ((map_map P (fun z => (z.1, z.2.1)) Prod.snd).trans ((key fun w => w.1).trans
        (map_map Q (fun z => (z.1, z.2.1)) Prod.snd).symm)) h1,
      fits_start s _ _ ((map_map P (fun z => (z.1 + first t z.2.1, z.2.2)) Prod.snd).trans ((key fun w => w.2).trans
        (map_map Q (fun z => (z.1 + first t z.2.1, z.2.2)) Prod.snd).symm)) h2,
      (key fun w => (first t w.1, first s w.2)).symm.trans h3⟩

/-- Capping and looking at the upper part can be done in any order. -/
private theorem cap_up {X Y X' Y' : Type} (P : PMF (ℕ × (X × Y))) (f : X → X') (g : Y → Y') :
    ((P.map fun z => (z.1, z.2.1)).map fun z => (z.1, f z.2)).map Prod.snd =
      ((P.map fun z => (z.1, (f z.2.1, g z.2.2))).map fun z => (z.1, z.2.1)).map Prod.snd := by
  simp only [map_map]

/-- Capping and looking at the lower part can be done in any order. -/
private theorem cap_low {X Y X' Y' : Type} (P : PMF (ℕ × (X × Y))) (f : X → X') (g : Y → Y') (u : X → ℕ) (u' : X' → ℕ) :
    ((P.map fun z => (z.1 + u z.2.1, z.2.2)).map fun z => (z.1, g z.2)).map Prod.snd =
      ((P.map fun z => (z.1, (f z.2.1, g z.2.2))).map fun z => (z.1 + u' z.2.1, z.2.2)).map Prod.snd := by
  simp only [map_map]

/-- A law that fits the logs fits the capped logs when its delays are capped. -/
private theorem fits_cap (D : ℕ) : ∀ (t : Tree) (P : PMF (ℕ × Delays t)), Fits t P → Fits (capTree D t) (P.map fun z => (z.1, capDelays D t z.2))
  | .link, _, _ => trivial
  | .graft t s e, P, ⟨h1, h2, h3⟩ => by
    have k : P.map (fun z => (first (capTree D t) (capDelays D t z.2.1), first (capTree D s) (capDelays D s z.2.2))) =
        P.map (fun z => (min (first t z.2.1) (D + 1), min (first s z.2.2) (D + 1))) :=
      congrArg (fun F => P.map F) (funext fun z => Prod.ext (first_cap D t z.2.1) (first_cap D s z.2.2))
    have up := cap_up P (capDelays D t) (capDelays D s)
    have low := cap_low P (capDelays D t) (capDelays D s) (first t) (first (capTree D t))
    exact ⟨fits_start _ _ _ up (fits_cap D t _ h1), fits_start _ _ _ low (fits_cap D s _ h2),
      (map_map _ _ _).trans (k.trans ((map_map P (fun z => (first t z.2.1, first s z.2.2)) fun z : ℕ × ℕ => (min z.1 (D + 1), min z.2 (D + 1))).symm.trans
        (congrArg (PMF.map fun z : ℕ × ℕ => (min z.1 (D + 1), min z.2 (D + 1))) h3)))⟩

/-- **Delays beyond the deadline can be counted as one.** Each chance of a late stop that fits the logs also fits the capped logs, in which no delay is
above `D + 1`. So the worst case of the capped logs, which have finite tables, is a safe bound. -/
private theorem late_capped (D : ℕ) (t : Tree) {P : PMF (ℕ × Delays t)} (fits : Fits t P) (start : P.map Prod.fst = PMF.pure 0) :
    ∃ Q : PMF (ℕ × Delays (capTree D t)), Fits (capTree D t) Q ∧ Q.map Prod.fst = PMF.pure 0 ∧
      Q.map (fun z => late D (capTree D t) z.1 z.2) = P.map fun z => late D t z.1 z.2 := by
  refine ⟨_, fits_cap D t P fits, ?_, ?_⟩
  · rw [PMF.map_comp]; exact start
  · rw [PMF.map_comp]
    congr 1; funext z
    exact late_cap D t z.1 z.1 z.2 (Or.inl rfl)

/-- What is known of a link once late links count as one: nothing if it ends after the deadline, else its start, its delay, and whether anything below it is late. -/
@[expose] public def red (D : ℕ) (t : Tree) (z : ℕ × Delays t) : Option (ℕ × ℕ × Bool) :=
  if D < z.1 + first t z.2 then none else some (z.1, first t z.2, late D t z.1 z.2)

/-- The capped delay, and what is known. -/
@[expose] public def tag (D : ℕ) (t : Tree) (z : ℕ × Delays t) : ℕ × Option (ℕ × ℕ × Bool) := (min (first t z.2) (D + 1), red D t z)

/-- What is known of two neighbours together. -/
@[expose] public def comb (u v : Option (ℕ × ℕ × Bool)) : Option (ℕ × ℕ × Bool) := u.map fun w => (w.1, w.2.1, w.2.2 || v.elim true fun w' => w'.2.2)

private theorem late_first (D : ℕ) : ∀ (t : Tree) (a : ℕ) (x : Delays t), D < a + first t x → late D t a x = true
  | .link, _, _, h => decide_eq_true h
  | .graft t s _, a, x, h => by
    have h' : late D t a x.1 = true := late_first D t a x.1 h
    rw [late, h', Bool.true_or]

private theorem red_late (D : ℕ) (t : Tree) (z : ℕ × Delays t) : ((red D t z).elim true fun w => w.2.2) = late D t z.1 z.2 := by
  rw [red]; split_ifs with h
  · exact (late_first D t _ _ h).symm
  · rfl

private theorem red_graft (D : ℕ) (t s : Tree) (e : PMF (ℕ × ℕ)) (a : ℕ) (x : Delays t) (y : Delays s) :
    red D (.graft t s e) (a, (x, y)) = comb (red D t (a, x)) (red D s (a + first t x, y)) := by
  have f : first (.graft t s e) (x, y) = first t x := rfl
  have l : late D (.graft t s e) a (x, y) = (late D t a x || late D s (a + first t x) y) := rfl
  rw [comb, red_late]
  simp only [red]
  rw [f, l]
  split_ifs <;> rfl

/-- The start can be replaced by the true one, if it is not after the deadline. -/
private theorem red_start (D : ℕ) (t t' : Tree) {a b : ℕ} {y : Delays t} {y' : Delays t'} (h : tag D t (a, y) = tag D t' (b, y')) :
    red D t (b, y) = red D t' (b, y') := by
  have h1 : min (first t y) (D + 1) = min (first t' y') (D + 1) := congrArg Prod.fst h
  have h2 : red D t (a, y) = red D t' (b, y') := congrArg Prod.snd h
  by_cases k : D < b + first t' y'
  · have k' : D < b + first t y := by omega
    rw [red, red, if_pos k, if_pos k']
  · have h3 := h2
    simp only [red] at h2
    rw [if_neg k] at h2
    split_ifs at h2
    have : a = b := congrArg Prod.fst (Option.some.inj h2)
    rw [← this] at h3 ⊢
    exact h3

private theorem mem_map {α β : Type} {p : PMF α} {f : α → β} {b : β} (h : b ∈ (p.map f).support) : ∃ a ∈ p.support, f a = b := (PMF.mem_support_map_iff _ _ _).1 h

private theorem map_mem {α β : Type} {p : PMF α} (f : α → β) {a : α} (h : a ∈ p.support) : f a ∈ (p.map f).support := (PMF.mem_support_map_iff _ _ _).2 ⟨a, h, rfl⟩

private theorem map_single {α β : Type} {p : PMF α} {f : α → β} {a : α} (h : ∀ a' ∈ p.support, f a' = f a → a' = a) : p.map f (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ne
    split_ifs with e
    · by_contra h0
      exact ne (h a' ((PMF.mem_support_iff _ _).2 h0) e.symm)
    · rfl

/-- Two laws with the same view can be put together so that the views agree. -/
private theorem exists_same {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → γ) (g : β → γ) (h : p.map f = q.map g) :
    ∃ r : PMF (α × β), r.map Prod.fst = p ∧ r.map Prod.snd = q ∧ ∀ z ∈ r.support, f z.1 = g z.2 := by
  obtain ⟨r, h1, h2, h3⟩ := exists_glue p q f g ((p.map f).map fun c => (c, c)) (by rw [map_map]; exact PMF.map_id _) (by rw [map_map]; exact (PMF.map_id _).trans h)
  refine ⟨r, h1, h2, fun z hz => ?_⟩
  have m := map_mem (fun z => (f z.1, g z.2)) hz
  rw [h3] at m
  obtain ⟨c, -, e⟩ := mem_map m
  exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)

/-- As nothing is known of a link that ends after the deadline, the law of its delay and the law of its tag fix the law of both. -/
private theorem determined {D : ℕ} {R : Type} {A B : PMF (ℕ × (ℕ × Option R))}
    (hA : ∀ z ∈ A.support, min z.1 (D + 1) = z.2.1 ∧ (D < z.1 → z.2.2 = none)) (hB : ∀ z ∈ B.support, min z.1 (D + 1) = z.2.1 ∧ (D < z.1 → z.2.2 = none))
    (h1 : A.map Prod.fst = B.map Prod.fst) (h2 : A.map Prod.snd = B.map Prod.snd) : A = B := by
  ext z
  by_cases ok : min z.1 (D + 1) = z.2.1 ∧ (D < z.1 → z.2.2 = none)
  · by_cases big : D < z.1
    · have key : ∀ C : PMF (ℕ × (ℕ × Option R)), (∀ z ∈ C.support, min z.1 (D + 1) = z.2.1 ∧ (D < z.1 → z.2.2 = none)) → C.map Prod.fst z.1 = C z := fun C hC =>
        map_single (f := Prod.fst) fun w hw e => by
          have c := hC w hw
          rw [e] at c
          exact Prod.ext e (Prod.ext (c.1.symm.trans ok.1) ((c.2 big).trans (ok.2 big).symm))
      rw [← key A hA, ← key B hB, h1]
    · have key : ∀ C : PMF (ℕ × (ℕ × Option R)), (∀ z ∈ C.support, min z.1 (D + 1) = z.2.1 ∧ (D < z.1 → z.2.2 = none)) → C.map Prod.snd z.2 = C z := fun C hC =>
        map_single (f := Prod.snd) fun w hw e => by
          have c := (hC w hw).1
          rw [e, ← ok.1] at c
          exact Prod.ext (by omega) e
      rw [← key A hA, ← key B hB, h2]
  · rw [(PMF.apply_eq_zero_iff _ _).2 fun h => ok (hA z h), (PMF.apply_eq_zero_iff _ _).2 fun h => ok (hB z h)]

/-- One link: full delays for a law with capped ones. -/
private theorem link_step (D : ℕ) (P₀ Q : PMF (ℕ × ℕ)) (h : (P₀.map fun z => min z.2 (D + 1)) = Q.map fun z => min z.2 (D + 1)) :
    ∃ P : PMF (ℕ × ℕ), (P.map fun z => z.2) = (P₀.map fun z => z.2) ∧
      (P.map fun z => (min z.2 (D + 1), if D < z.1 + z.2 then none else some (z.1, z.2, decide (D < z.1 + z.2)))) =
        Q.map fun z => (min z.2 (D + 1), if D < z.1 + z.2 then none else some (z.1, z.2, decide (D < z.1 + z.2))) := by
  obtain ⟨r, h1, h2, h3⟩ := exists_same (P₀.map fun z => z.2) Q (fun d => min d (D + 1)) (fun z => min z.2 (D + 1)) (by rw [map_map]; exact h)
  refine ⟨r.map fun z => (z.2.1, z.1), by rw [map_map]; exact h1, ?_⟩
  rw [← h2, map_map, map_map]
  refine map_congr_support fun z hz => ?_
  have c := h3 z hz
  by_cases k : D < z.2.1 + z.1
  · have k' : D < z.2.1 + z.2.2 := by omega
    simp only [if_pos k, if_pos k', c]
  · have : z.1 = z.2.2 := by omega
    simp only [this]

/-- One graft: the full laws of the two parts are put together. -/
private theorem graft_step (D : ℕ) (t s t' s' : Tree) (e : PMF (ℕ × ℕ)) (P₀ : PMF (ℕ × (Delays t × Delays s))) (Q : PMF (ℕ × (Delays t' × Delays s')))
    (a3 : (P₀.map fun z => (first t z.2.1, first s z.2.2)) = e)
    (b3 : (Q.map fun z => (first t' z.2.1, first s' z.2.2)) = e.map fun z => (min z.1 (D + 1), min z.2 (D + 1)))
    (iht : ((P₀.map fun z => (z.1, z.2.1)).map fun z => min (first t z.2) (D + 1)) = ((Q.map fun z => (z.1, z.2.1)).map fun z => min (first t' z.2) (D + 1)) →
      ∃ P : PMF (ℕ × Delays t), Fits t P ∧ (P.map fun z => first t z.2) = ((P₀.map fun z => (z.1, z.2.1)).map fun z => first t z.2) ∧
        P.map (tag D t) = (Q.map fun z => (z.1, z.2.1)).map (tag D t'))
    (ihs : ((P₀.map fun z => (z.1 + first t z.2.1, z.2.2)).map fun z => min (first s z.2) (D + 1)) =
        ((Q.map fun z => (z.1 + first t' z.2.1, z.2.2)).map fun z => min (first s' z.2) (D + 1)) →
      ∃ P : PMF (ℕ × Delays s), Fits s P ∧ (P.map fun z => first s z.2) = ((P₀.map fun z => (z.1 + first t z.2.1, z.2.2)).map fun z => first s z.2) ∧
        P.map (tag D s) = (Q.map fun z => (z.1 + first t' z.2.1, z.2.2)).map (tag D s')) :
    ∃ P : PMF (ℕ × (Delays t × Delays s)), (Fits t (P.map fun z => (z.1, z.2.1)) ∧ Fits s (P.map fun z => (z.1 + first t z.2.1, z.2.2)) ∧
      (P.map fun z => (first t z.2.1, first s z.2.2)) = e) ∧ (P.map fun z => first t z.2.1) = (P₀.map fun z => first t z.2.1) ∧
      (P.map fun z => (min (first t z.2.1) (D + 1), comb (red D t (z.1, z.2.1)) (red D s (z.1 + first t z.2.1, z.2.2)))) =
        Q.map fun z => (min (first t' z.2.1) (D + 1), comb (red D t' (z.1, z.2.1)) (red D s' (z.1 + first t' z.2.1, z.2.2))) := by
  let cap : ℕ × ℕ → ℕ × ℕ := fun z => (min z.1 (D + 1), min z.2 (D + 1))
  have caps : (Q.map fun z => (min (first t' z.2.1) (D + 1), min (first s' z.2.2) (D + 1))) = e.map cap := by
    have := congrArg (PMF.map cap) b3
    rw [map_map, map_map] at this
    refine Eq.trans this (congrArg (fun F => e.map F) (funext fun z => ?_))
    simp only [cap, min_assoc, min_self]
  have m1 : (P₀.map fun z => first t z.2.1) = e.map Prod.fst := by rw [← a3, map_map]
  have m2 : (P₀.map fun z => first s z.2.2) = e.map Prod.snd := by rw [← a3, map_map]
  obtain ⟨Pt, ft, dt, gt⟩ := iht (by
    have l := congrArg (PMF.map fun d => min d (D + 1)) m1
    have q := congrArg (PMF.map Prod.fst) caps
    rw [map_map, map_map] at l q
    rw [map_map, map_map]
    exact l.trans q.symm)
  obtain ⟨Ps, fs, ds, gs⟩ := ihs (by
    have l := congrArg (PMF.map fun d => min d (D + 1)) m2
    have q := congrArg (PMF.map Prod.snd) caps
    rw [map_map, map_map] at l q
    rw [map_map, map_map]
    exact l.trans q.symm)
  -- the tags of the two neighbours in the capped law, and full delays for them
  let K : PMF ((ℕ × Option (ℕ × ℕ × Bool)) × (ℕ × Option (ℕ × ℕ × Bool))) := Q.map fun z => (tag D t' (z.1, z.2.1), tag D s' (z.1 + first t' z.2.1, z.2.2))
  obtain ⟨r, r1, r2, r3⟩ := exists_same e K cap (fun w => (w.1.1, w.2.1)) (by rw [map_map]; exact caps.symm)
  have none_of : ∀ (u : Tree) (z : ℕ × Delays u), D < first u z.2 → (tag D u z).2 = none := fun u z h => if_pos (by omega)
  have K1 : ∀ w ∈ K.support, (D < w.1.1 → w.1.2 = none) ∧ (D < w.2.1 → w.2.2 = none) := fun w hw => by
    obtain ⟨z, -, rfl⟩ := mem_map hw
    exact ⟨fun h => none_of t' (z.1, z.2.1) (lt_of_lt_of_le h (min_le_left _ _)), fun h => none_of s' (z.1 + first t' z.2.1, z.2.2) (lt_of_lt_of_le h (min_le_left _ _))⟩
  have rK : ∀ z ∈ r.support, z.2 ∈ K.support := fun z hz => by rw [← r2]; exact map_mem Prod.snd hz
  have J1 : (r.map fun z => (z.1.1, z.2.1)) = Pt.map fun z => (first t z.2, tag D t z) := by
    refine determined (D := D) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
    · obtain ⟨w, hw, rfl⟩ := mem_map hz
      have c : min w.1.1 (D + 1) = w.2.1.1 := congrArg Prod.fst (r3 w hw)
      exact ⟨c, fun h => (K1 _ (rK w hw)).1 (by rw [← c]; exact lt_min h (Nat.lt_succ_self D))⟩
    · obtain ⟨w, -, rfl⟩ := mem_map hz
      exact ⟨rfl, none_of t w⟩
    · rw [map_map, map_map]
      refine Eq.trans ?_ (dt.trans ((map_map _ _ _).trans m1)).symm
      rw [← r1, map_map]
    · rw [map_map, map_map]
      refine Eq.trans ?_ gt.symm
      rw [map_map, ← map_map r Prod.snd Prod.fst, r2, map_map]
  have J2 : (r.map fun z => (z.1.2, z.2.2)) = Ps.map fun z => (first s z.2, tag D s z) := by
    refine determined (D := D) (fun z hz => ?_) (fun z hz => ?_) ?_ ?_
    · obtain ⟨w, hw, rfl⟩ := mem_map hz
      have c : min w.1.2 (D + 1) = w.2.2.1 := congrArg Prod.snd (r3 w hw)
      exact ⟨c, fun h => (K1 _ (rK w hw)).2 (by rw [← c]; exact lt_min h (Nat.lt_succ_self D))⟩
    · obtain ⟨w, -, rfl⟩ := mem_map hz
      exact ⟨rfl, none_of s w⟩
    · rw [map_map, map_map]
      refine Eq.trans ?_ (ds.trans ((map_map _ _ _).trans m2)).symm
      rw [← r1, map_map]
    · rw [map_map, map_map]
      refine Eq.trans ?_ gs.symm
      rw [map_map, ← map_map r Prod.snd Prod.snd, r2, map_map]
  obtain ⟨R, R1, R2, R3⟩ := exists_glue Pt Ps (fun z => (first t z.2, tag D t z)) (fun z => (first s z.2, tag D s z))
    (r.map fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))) ((map_map _ _ _).trans J1) ((map_map _ _ _).trans J2)
  let Φ : (ℕ × Option (ℕ × ℕ × Bool)) × (ℕ × Option (ℕ × ℕ × Bool)) → ℕ × Option (ℕ × ℕ × Bool) := fun w => (w.1.1, comb w.1.2 w.2.2)
  have tags : (R.map fun z => (tag D t z.1, tag D s z.2)) = K := by
    have h := congrArg (PMF.map fun w : (ℕ × (ℕ × Option (ℕ × ℕ × Bool))) × (ℕ × (ℕ × Option (ℕ × ℕ × Bool))) => (w.1.2, w.2.2)) R3
    rw [map_map, map_map] at h
    exact h.trans r2
  refine ⟨R.map fun z => (z.1.1, (z.1.2, z.2.2)), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [map_map]; exact R1.symm ▸ ft
  · rw [map_map]
    refine fits_start s Ps _ ?_ fs
    rw [← R2, map_map, map_map]
  · rw [map_map]
    have h := congrArg (PMF.map fun w : (ℕ × (ℕ × Option (ℕ × ℕ × Bool))) × (ℕ × (ℕ × Option (ℕ × ℕ × Bool))) => (w.1.1, w.2.1)) R3
    rw [map_map, map_map] at h
    exact h.trans r1
  · rw [map_map]
    have h := dt.trans (map_map _ _ _)
    rw [← R1, map_map] at h
    exact h
  · have qs : (Q.map fun z => (min (first t' z.2.1) (D + 1), comb (red D t' (z.1, z.2.1)) (red D s' (z.1 + first t' z.2.1, z.2.2)))) = K.map Φ := by
      rw [map_map]; rfl
    rw [qs, ← tags, map_map, map_map]
    refine map_congr_support fun z hz => Prod.ext rfl ?_
    have m := map_mem (fun z => (tag D t z.1, tag D s z.2)) hz
    rw [tags] at m
    obtain ⟨q, -, hq⟩ := mem_map m
    have q1 : tag D t' (q.1, q.2.1) = tag D t z.1 := congrArg Prod.fst hq
    have q2 : tag D s' (q.1 + first t' q.2.1, q.2.2) = tag D s z.2 := congrArg Prod.snd hq
    show comb (red D t z.1) (red D s (z.1.1 + first t z.1.2, z.2.2)) = comb (red D t z.1) (red D s z.2)
    by_cases k : D < z.1.1 + first t z.1.2
    · rw [show red D t z.1 = none from if_pos k]; rfl
    · have q3 : red D t' (q.1, q.2.1) = red D t z.1 := congrArg Prod.snd q1
      simp only [red] at q3
      rw [if_neg k] at q3
      split_ifs at q3
      have q4 := Option.some.inj q3
      have q5 : q.1 = z.1.1 := congrArg Prod.fst q4
      have q6 : first t' q.2.1 = first t z.1.2 := congrArg (fun w => w.2.1) q4
      rw [q5, q6] at q2
      rw [red_start D s s' (a := z.2.1) q2.symm]
      exact congrArg (comb _) (congrArg Prod.snd q2)

/-- A law of the capped logs can be turned into one of the full logs with the same tags. -/
private theorem uncap (D : ℕ) : ∀ (t : Tree) (P₀ : PMF (ℕ × Delays t)) (Q : PMF (ℕ × Delays (capTree D t))), Fits t P₀ → Fits (capTree D t) Q →
    (P₀.map fun z => min (first t z.2) (D + 1)) = (Q.map fun z => min (first (capTree D t) z.2) (D + 1)) →
    ∃ P : PMF (ℕ × Delays t), Fits t P ∧ (P.map fun z => first t z.2) = (P₀.map fun z => first t z.2) ∧ P.map (tag D t) = Q.map (tag D (capTree D t))
  | .link, P₀, Q, _, _, h => by
    obtain ⟨P, h1, h2⟩ := link_step D P₀ Q h
    exact ⟨P, trivial, h1, h2⟩
  | .graft t s e, P₀, Q, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, _ => by
    obtain ⟨P, h1, h2, h3⟩ := graft_step D t s (capTree D t) (capTree D s) e P₀ Q a3 b3 (uncap D t _ _ a1 b1) (uncap D s _ _ a2 b2)
    refine ⟨P, h1, h2, ?_⟩
    have e1 : tag D (.graft t s e) = fun z => (min (first t z.2.1) (D + 1), comb (red D t (z.1, z.2.1)) (red D s (z.1 + first t z.2.1, z.2.2))) :=
      funext fun z => Prod.ext rfl (red_graft D t s e z.1 z.2.1 z.2.2)
    have e2 : tag D (capTree D (.graft t s e)) = fun z => (min (first (capTree D t) z.2.1) (D + 1),
        comb (red D (capTree D t) (z.1, z.2.1)) (red D (capTree D s) (z.1 + first (capTree D t) z.2.1, z.2.2))) :=
      funext fun z => Prod.ext rfl (red_graft D (capTree D t) (capTree D s) _ z.1 z.2.1 z.2.2)
    exact (congrArg (fun F => P.map F) e1).trans (h3.trans (congrArg (fun F => Q.map F) e2).symm)

/-- Laws with the same tags are late equally often, once the start is put to 0. -/
private theorem same_late (D : ℕ) (t t' : Tree) (P : PMF (ℕ × Delays t)) (Q : PMF (ℕ × Delays t')) (tags : P.map (tag D t) = Q.map (tag D t')) (sQ : Q.map Prod.fst = PMF.pure 0) :
    (P.map fun z => late D t 0 z.2) = Q.map fun z => late D t' z.1 z.2 := by
  obtain ⟨r, r1, r2, r3⟩ := exists_same P Q _ _ tags
  rw [← r1, ← r2, map_map, map_map]
  refine map_congr_support fun z hz => ?_
  have z0 : z.2.1 = 0 := by
    have m : z.2.1 ∈ (Q.map Prod.fst).support := map_mem Prod.fst (by rw [← r2]; exact map_mem Prod.snd hz)
    rw [sQ] at m
    simpa using m
  have h := r3 z hz
  have e2 : z.2 = (0, z.2.2) := Prod.ext z0 rfl
  rw [e2] at h
  have k := red_start D t t' (a := z.1.1) h
  have k1 := red_late D t ((0 : ℕ), z.1.2)
  have k2 := red_late D t' ((0 : ℕ), z.2.2)
  rw [k] at k1
  rw [z0]
  exact k1.symm.trans k2

/-- The first of two neighbours in the full and in the capped law. -/
private theorem first_step {X Y X' Y' : Type} (D : ℕ) (f : X → ℕ) (g : Y → ℕ) (f' : X' → ℕ) (g' : Y' → ℕ) (e : PMF (ℕ × ℕ)) (P₀ : PMF (ℕ × (X × Y))) (Q : PMF (ℕ × (X' × Y')))
    (a3 : (P₀.map fun z => (f z.2.1, g z.2.2)) = e) (b3 : (Q.map fun z => (f' z.2.1, g' z.2.2)) = e.map fun z => (min z.1 (D + 1), min z.2 (D + 1))) :
    (P₀.map fun z => min (f z.2.1) (D + 1)) = Q.map fun z => min (f' z.2.1) (D + 1) := by
  have q := congrArg (PMF.map fun z : ℕ × ℕ => min z.1 (D + 1)) b3
  rw [← a3, map_map, map_map, map_map] at q
  simp only [min_assoc, min_self] at q
  exact q.symm

/-- **Nothing is lost by the cap.** If some law fits the full logs, then each chance of a late stop that fits the capped logs also fits the full logs, and the other way round. -/
public theorem capped_iff (D : ℕ) (t : Tree) (some_law : ∃ P₀, Fits t P₀) (v : ENNReal) :
    (∃ Q : PMF (ℕ × Delays (capTree D t)), Fits (capTree D t) Q ∧ Q.map Prod.fst = PMF.pure 0 ∧ Q.map (fun z => late D (capTree D t) z.1 z.2) true = v) ↔
      ∃ P : PMF (ℕ × Delays t), Fits t P ∧ P.map Prod.fst = PMF.pure 0 ∧ P.map (fun z => late D t z.1 z.2) true = v := by
  constructor
  · rintro ⟨Q, fQ, sQ, hv⟩
    obtain ⟨P₀, f₀⟩ := some_law
    cases t with
    | link => exact ⟨Q, trivial, sQ, hv⟩
    | graft t s e =>
      obtain ⟨P, fP, -, tags⟩ := uncap D (.graft t s e) P₀ Q f₀ fQ
        (first_step D (first t) (first s) (first (capTree D t)) (first (capTree D s)) e P₀ Q f₀.2.2 fQ.2.2)
      refine ⟨P.map fun z => (0, z.2), fits_start _ P _ ((map_map _ _ _).symm ▸ rfl) fP, (map_map _ _ _).trans (PMF.map_const _ _), ?_⟩
      rw [← hv, ← same_late D _ _ P Q tags sQ]
      exact congrArg (fun p : PMF Bool => p true) (map_map _ _ _)
  · rintro ⟨P, fP, sP, hv⟩
    obtain ⟨Q, fQ, sQ, e⟩ := late_capped D t fP sP
    exact ⟨Q, fQ, sQ, by rw [e]; exact hv⟩

private theorem quarter : ((Fintype.card (Bool × Bool) : ENNReal))⁻¹ = 1 / 4 := by
  rw [show Fintype.card (Bool × Bool) = 4 from rfl, one_div]; norm_num

/-- In a chain in which two links are slow independently, half of the time each, all links are slow together with a chance of at most 1/4. -/
public theorem chain_le {k : ℕ} (P : PMF (Fin (k + 2) → Bool)) (pair : P.map (fun x => (x 0, x 1)) = PMF.uniformOfFintype (Bool × Bool)) :
    P (fun _ => true) ≤ 1 / 4 := by
  classical
  have h := congrArg (fun q : PMF (Bool × Bool) => q (true, true)) pair
  simp only [PMF.uniformOfFintype_apply] at h
  rw [← quarter, ← h, PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum fun _ => true)
  simp

/-- **Logs of neighbours give no assurance that grows with depth.** For each length of a chain there is a law with independent neighbours, each slow
half of the time, in which all links are slow together with the chance 1/4. -/
public theorem chain_reached (k : ℕ) : ∃ P : PMF (Fin (k + 2) → Bool),
    (∀ i : Fin (k + 1), P.map (fun x => (x i.castSucc, x i.succ)) = PMF.uniformOfFintype (Bool × Bool)) ∧ P (fun _ => true) = 1 / 4 := by
  classical
  refine ⟨(PMF.uniformOfFintype (Bool × Bool)).map fun c i => if i.val % 2 = 0 then c.1 else c.2, fun i => ?_, ?_⟩
  · rw [PMF.map_comp]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · have h' : (i.val + 1) % 2 ≠ 0 := by omega
      conv_rhs => rw [← PMF.map_id (PMF.uniformOfFintype (Bool × Bool))]
      congr 1; funext c; simp [h, h']
    · have h' : (i.val + 1) % 2 = 0 := by omega
      have : ((fun x : Fin (k + 2) → Bool => (x i.castSucc, x i.succ)) ∘ fun c i => if i.val % 2 = 0 then c.1 else c.2) = Prod.swap := by
        funext c; simp [h, h', Prod.swap]
      rw [this]
      ext b
      rw [PMF.map_apply, tsum_eq_single b.swap]
      · simp
      · intro c hc
        rw [if_neg]; rintro rfl; exact hc (by simp)
  · rw [PMF.map_apply, tsum_eq_single (true, true)]
    · rw [← quarter]; simp
    · rintro ⟨a, b⟩ hc
      rw [if_neg]
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact hc (Prod.ext h0 h1)

/-- All links of a chain are slow together at most as often as the first two. -/
public theorem chain_le_pair {k : ℕ} (e : PMF (Bool × Bool)) (P : PMF (Fin (k + 2) → Bool)) (pair : P.map (fun x => (x 0, x 1)) = e) :
    P (fun _ => true) ≤ e (true, true) := by
  classical
  rw [← pair, PMF.map_apply]
  refine le_trans ?_ (ENNReal.le_tsum fun _ => true)
  simp

/-- **And this happens at any depth,** for each law `e` of two neighbours that treats them alike. If links are slow at the rate `p` and neighbours are
independent, all links can be slow together with the chance `p ^ 2`. -/
public theorem chain_reached_pair (k : ℕ) (e : PMF (Bool × Bool)) (alike : e.map Prod.swap = e) : ∃ P : PMF (Fin (k + 2) → Bool),
    (∀ i : Fin (k + 1), P.map (fun x => (x i.castSucc, x i.succ)) = e) ∧ P (fun _ => true) = e (true, true) := by
  classical
  refine ⟨e.map fun c i => if i.val % 2 = 0 then c.1 else c.2, fun i => ?_, ?_⟩
  · rw [PMF.map_comp]
    rcases Nat.mod_two_eq_zero_or_one i.val with h | h
    · have h' : (i.val + 1) % 2 ≠ 0 := by omega
      conv_rhs => rw [← PMF.map_id e]
      congr 1; funext c; simp [h, h']
    · have h' : (i.val + 1) % 2 = 0 := by omega
      conv_rhs => rw [← alike]
      congr 1; funext c; simp [h, h', Prod.swap]
  · rw [PMF.map_apply, tsum_eq_single (true, true)]
    · simp
    · rintro ⟨a, b⟩ hc
      rw [if_neg]
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      exact hc (Prod.ext h0 h1)

/-- One link with two links below it. Its delay is always 5 in the first log and always 6 in the second. -/
@[expose] public noncomputable def clash : Tree := .graft (.graft .link .link (PMF.pure (5, 0))) .link (PMF.pure (6, 0))

private theorem no_clash (P : PMF (ℕ × ((ℕ × ℕ) × ℕ))) (h1 : (P.map fun z => (z.1, z.2.1)).map (fun z => (z.2.1, z.2.2)) = PMF.pure (5, 0))
    (h2 : P.map (fun z => (z.2.1.1, z.2.2)) = PMF.pure (6, 0)) : False := by
  have a := congrArg (PMF.map Prod.fst) h1
  have b := congrArg (PMF.map Prod.fst) h2
  rw [PMF.map_comp, PMF.map_comp, PMF.pure_map] at a
  rw [PMF.map_comp, PMF.pure_map] at b
  have c : (PMF.pure 5 : PMF ℕ) = PMF.pure 6 := a.symm.trans b
  have d := congrArg (fun p : PMF ℕ => p 5) c
  simp [PMF.pure_apply] at d

/-- The condition in `capped_iff` is needed: no law fits these logs, but one fits them after the cap. -/
public theorem some_law_needed : (¬ ∃ P, Fits clash P) ∧ ∃ Q : PMF (ℕ × Delays (capTree 1 clash)), Fits (capTree 1 clash) Q ∧ Q.map Prod.fst = PMF.pure 0 ∧
    Q.map (fun z => late 1 (capTree 1 clash) z.1 z.2) true = 1 := by
  let Q : PMF (ℕ × ((ℕ × ℕ) × ℕ)) := PMF.pure (0, ((2, 0), 0))
  have q1 : (Q.map fun z => (z.1, z.2.1)).map (fun z => (z.2.1, z.2.2)) = (PMF.pure (5, 0) : PMF (ℕ × ℕ)).map fun z => (min z.1 (1 + 1), min z.2 (1 + 1)) := by
    simp only [Q, PMF.pure_map]; rfl
  have q2 : Q.map (fun z => (z.2.1.1, z.2.2)) = (PMF.pure (6, 0) : PMF (ℕ × ℕ)).map fun z => (min z.1 (1 + 1), min z.2 (1 + 1)) := by
    simp only [Q, PMF.pure_map]; rfl
  have q3 : Q.map (fun z => (decide (1 < z.1 + z.2.1.1) || decide (1 < z.1 + z.2.1.1 + z.2.1.2)) || decide (1 < z.1 + z.2.1.1 + z.2.2)) true = 1 := by
    simp [Q, PMF.pure_map]
  exact ⟨fun ⟨P, ⟨_, _, h1⟩, _, h2⟩ => no_clash P h1 h2, Q, ⟨⟨trivial, trivial, q1⟩, trivial, q2⟩, PMF.pure_map _ _, q3⟩

end AISafetyAtlas.Oversight.StopOrder
