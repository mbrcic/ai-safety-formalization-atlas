module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AISafetyAtlas.Oversight.WorstRisk
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Real.Basic

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic

/-!
# When is it worst that everything fails together?

Suppliers fail at known rates, but it is not known how their failures go together. `f A` is the harm if exactly the suppliers in `A` are out. How large can the
harm be ON AVERAGE?

* `mean_le_nested`, `nested_law` -- **if each further outage hurts at least as much when more is out already, the worst case is known:** the outages are nested.
  Whenever a supplier is out, all suppliers with higher rates are out as well. The mean harm is then a sum with one term for each supplier (`nested`), and the
  linear program over all sets of outages is not needed.
* `loss_supermodular` -- **this holds for tasks that depend on suppliers.** Each task can use some slots, a slot serves one task, and behind each slot is one supplier.
  The tasks are assigned again after an outage, and the harm is the number of tasks without a slot.
* `unserved_eq` -- that number is the largest shortage of any group of tasks: its size less the slots that it can use.
* `worst_le`, `worst_reached` -- so for such tasks the nested outages are the worst case on average.
* `two_suppliers` -- **it fails if a slot needs two suppliers.** Then outages that never happen together can be worse.
* `somebody_stranded` -- **and for the chance that anybody is stranded it can be the opposite.** Two tasks with one slot each, from two suppliers that are out half of
  the time: the mean is 1 in any case, but somebody is stranded half of the time if the outages are nested, and always if they never happen together.

So to know how many tasks are stranded on average, let the least reliable suppliers fail together. To know how likely it is that everyone can leave a provider, use
`AISafetyAtlas.Oversight.WorstRisk`.

## Scope

* The assignment is made after the outages are known, and any task can be moved to any slot that it can use. Unserved tasks count the same.
* The rates are true rates, sorted from the largest to the smallest in `nested_law`.
* One supplier for each slot. Real slots often share a cloud or a chip maker below the supplier, and then `two_suppliers` applies.

## Provenance

The nested law as the worst case for a supermodular loss is a known fact: L. Lovász, *Submodular functions and convexity* (1983), for the extension, S. Dughmi
(arXiv:0912.0322, section 3.1) for the laws, and comonotone
risks in insurance. The number of unserved tasks is Hall's theorem with a deficit. No novelty is claimed.
-/

namespace AISafetyAtlas.Oversight.NestedFailures

open Finset AISafetyAtlas.Oversight.WorstRisk

variable {T S : Type*} [Fintype T] [DecidableEq T] [DecidableEq S]

/-- An assignment of tasks to slots: each task gets a slot that it can use and that is not down, or none, and no slot is used twice. -/
@[expose] public def Serves (N : T → Finset S) (down : Finset S) (g : T → Option S) : Prop :=
  (∀ t s, g t = some s → s ∈ N t ∧ s ∉ down) ∧ ∀ t t' s, g t = some s → g t' = some s → t = t'

/-- The least number of tasks without a slot. -/
@[expose] public noncomputable def unserved (N : T → Finset S) (down : Finset S) : ℕ := sInf {n | ∃ g, Serves N down g ∧ #{t | g t = none} = n}

omit [DecidableEq T] in
/-- **Hall's theorem with a deficit:** the number of unserved tasks is the largest shortage of any group of tasks. -/
public theorem unserved_eq (N : T → Finset S) (down : Finset S) :
    unserved N down = univ.sup fun X : Finset T => #X - #(X.biUnion N \ down) := by
  set d := univ.sup fun X : Finset T => #X - #(X.biUnion N \ down) with hd
  apply le_antisymm
  · -- `d` more slots that every task can use make Hall's condition true
    let N' : T → Finset (S ⊕ Fin d) := fun t => (N t \ down).disjSum univ
    have hall : ∀ X : Finset T, #X ≤ #(X.biUnion N') := fun X => by
      rcases X.eq_empty_or_nonempty with rfl | ⟨t₀, h₀⟩
      · simp
      · have e : (X.biUnion N \ down).disjSum univ ⊆ X.biUnion N' := by
          rintro (s | i) h
          · obtain ⟨h1, h2⟩ := mem_sdiff.1 (inl_mem_disjSum.1 h)
            obtain ⟨t, ht, hs⟩ := mem_biUnion.1 h1
            exact mem_biUnion.2 ⟨t, ht, inl_mem_disjSum.2 (mem_sdiff.2 ⟨hs, h2⟩)⟩
          · exact mem_biUnion.2 ⟨t₀, h₀, inr_mem_disjSum.2 (mem_univ i)⟩
        have := card_le_card e
        rw [card_disjSum, card_univ, Fintype.card_fin] at this
        have := le_sup (f := fun X : Finset T => #X - #(X.biUnion N \ down)) (mem_univ X)
        rw [← hd] at this
        omega
    obtain ⟨f, inj, mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' N').1 hall
    have serves : Serves N down fun t => (f t).getLeft? := by
      refine ⟨fun t s h => ?_, fun t t' s h h' => ?_⟩
      · have := mem t
        rw [Sum.getLeft?_eq_some_iff.1 h] at this
        exact mem_sdiff.1 (inl_mem_disjSum.1 this)
      · exact inj ((Sum.getLeft?_eq_some_iff.1 h).trans (Sum.getLeft?_eq_some_iff.1 h').symm)
    have few : #{t | (f t).getLeft? = none} ≤ d := by
      calc _ ≤ #((univ : Finset (Fin d)).image (Sum.inr : Fin d → S ⊕ Fin d)) := by
            refine card_le_card_of_injOn f (fun t ht => ?_) inj.injOn
            have ht : (f t).getLeft? = none := by simpa using ht
            rcases hf : f t with s | i
            · simp [hf] at ht
            · simp
        _ ≤ d := card_image_le.trans (by simp)
    have mem : #{t | (f t).getLeft? = none} ∈ {n | ∃ g, Serves N down g ∧ #{t | g t = none} = n} := ⟨_, serves, rfl⟩
    exact (Nat.sInf_le mem).trans few
  · refine le_csInf ⟨_, fun _ => none, ⟨by simp, by simp⟩, rfl⟩ ?_
    rintro _ ⟨g, ⟨ok, once⟩, rfl⟩
    refine Finset.sup_le fun X _ => ?_
    have a : #(X.filter fun t => g t ≠ none) ≤ #(X.biUnion N \ down) := by
      rw [← card_image_of_injective (X.biUnion N \ down) (Option.some_injective S)]
      refine card_le_card_of_injOn g (fun t ht => ?_) fun t ht t' ht' e => ?_
      · obtain ⟨h1, h2⟩ := mem_filter.1 ht
        obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 h2
        rw [hs]
        exact mem_coe.2 (mem_image_of_mem _ (mem_sdiff.2 ⟨mem_biUnion.2 ⟨t, h1, (ok t s hs).1⟩, (ok t s hs).2⟩))
      · obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 ht).2
        exact once t t' s hs (e ▸ hs)
    have b : #(X.filter fun t => g t = none) ≤ #{t | g t = none} := card_le_card (filter_subset_filter _ (subset_univ X))
    have c := card_filter_add_card_filter_not (s := X) (fun t => g t = none)
    simp only [ne_eq] at a
    omega

/-- Two sets of slots that are down: together with what they share they do at least as much harm as one by one. -/
public theorem unserved_supermodular (N : T → Finset S) (D E : Finset S) :
    unserved N D + unserved N E ≤ unserved N (D ∪ E) + unserved N (D ∩ E) := by
  simp only [unserved_eq]
  set F : Finset S → Finset T → ℕ := fun D X => #X - #(X.biUnion N \ D)
  obtain ⟨X, -, hX⟩ := exists_mem_eq_sup (univ : Finset (Finset T)) univ_nonempty (F D)
  obtain ⟨Y, -, hY⟩ := exists_mem_eq_sup (univ : Finset (Finset T)) univ_nonempty (F E)
  have h3 := le_sup (f := F (D ∪ E)) (mem_univ (X ∪ Y))
  have h4 := le_sup (f := F (D ∩ E)) (mem_univ (X ∩ Y))
  have h5 := le_sup (f := F (D ∪ E)) (mem_univ X)
  have h6 := le_sup (f := F (D ∪ E)) (mem_univ Y)
  have c1 : #(X.biUnion N \ (D ∪ E)) ≤ #(X.biUnion N \ D) := card_le_card (sdiff_subset_sdiff subset_rfl subset_union_left)
  have c2 : #(Y.biUnion N \ (D ∪ E)) ≤ #(Y.biUnion N \ E) := card_le_card (sdiff_subset_sdiff subset_rfl subset_union_right)
  have c3 : #((X ∪ Y).biUnion N \ (D ∪ E)) + #((X ∩ Y).biUnion N \ (D ∩ E)) ≤ #(X.biUnion N \ D) + #(Y.biUnion N \ E) := by
    rw [← card_union_add_card_inter, ← card_union_add_card_inter (X.biUnion N \ D)]
    refine add_le_add (card_le_card fun s h => ?_) (card_le_card fun s h => ?_)
    · simp only [mem_union, mem_sdiff, mem_biUnion, mem_inter] at h ⊢
      rcases h with ⟨⟨t, ht | ht, hs⟩, hn⟩ | ⟨⟨t, ht, hs⟩, hn⟩
      · exact Or.inl ⟨⟨t, ht, hs⟩, fun h => hn (Or.inl h)⟩
      · exact Or.inr ⟨⟨t, ht, hs⟩, fun h => hn (Or.inr h)⟩
      · by_cases hD : s ∈ D
        · exact Or.inr ⟨⟨t, ht.2, hs⟩, fun h => hn ⟨hD, h⟩⟩
        · exact Or.inl ⟨⟨t, ht.1, hs⟩, hD⟩
    · simp only [mem_union, mem_sdiff, mem_biUnion, mem_inter] at h ⊢
      obtain ⟨⟨_, hn⟩, ⟨t, ht, hs⟩, _⟩ := h
      exact ⟨⟨⟨t, ht.1, hs⟩, fun h => hn (Or.inl h)⟩, ⟨t, ht.2, hs⟩, fun h => hn (Or.inr h)⟩
  have c4 := card_union_add_card_inter X Y
  rw [hX, hY]
  simp only [F] at h3 h4 h5 h6 ⊢
  omega

/-- The number of unserved tasks if the suppliers in `out` are out. Slot `s` depends on the supplier `by_ s`. -/
@[expose] public noncomputable def loss [Fintype S] {m : ℕ} (N : T → Finset S) (by_ : S → Fin m) (out : Finset (Fin m)) : ℝ :=
  unserved N {s | by_ s ∈ out}

/-- **Each further outage hurts at least as much when more suppliers are out already.** -/
public theorem loss_supermodular [Fintype S] {m : ℕ} (N : T → Finset S) (by_ : S → Fin m) (A B : Finset (Fin m)) :
    loss N by_ A + loss N by_ B ≤ loss N by_ (A ∪ B) + loss N by_ (A ∩ B) := by
  have h := unserved_supermodular N (({s | by_ s ∈ A} : Finset S)) {s | by_ s ∈ B}
  rw [← filter_or, ← filter_and] at h
  simp only [loss, mem_union, mem_inter]
  exact_mod_cast h

/-- The first `n` suppliers. -/
@[expose] public def leading {m : ℕ} (n : ℕ) : Finset (Fin m) := {i | i.val < n}

/-- The mean of `f` if the outages are nested, `p i` is the rate of supplier `i`, and the rates go down with `i`. -/
@[expose] public def nested {m : ℕ} (f : Finset (Fin m) → ℝ) (p : Fin m → ℝ) : ℝ := f ∅ + ∑ i, p i * (f (leading (i.val + 1)) - f (leading i.val))

/-- A supermodular loss is at most a sum over the suppliers that are out. -/
private theorem le_sum_steps {m : ℕ} {f : Finset (Fin m) → ℝ} (super : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) (A : Finset (Fin m)) :
    f A ≤ f ∅ + ∑ i, if i ∈ A then f (leading (i.val + 1)) - f (leading i.val) else 0 := by
  have main : ∀ n ≤ m, f (A.filter (·.val < n)) ≤ f ∅ + ∑ i : Fin m, if i ∈ A ∧ i.val < n then f (leading (i.val + 1)) - f (leading i.val) else 0 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have ih := ih (by omega)
      let k : Fin m := ⟨n, by omega⟩
      by_cases hk : k ∈ A
      · have s := super (A.filter (·.val < n + 1)) (leading n)
        have u : A.filter (·.val < n + 1) ∪ leading n = leading (n + 1) := by
          ext i; simp only [mem_union, mem_filter, leading, mem_univ, true_and]
          constructor
          · rintro (h | h) <;> omega
          · intro h
            rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
            · exact Or.inr h
            · exact Or.inl ⟨by rwa [show i = k from Fin.ext h], by omega⟩
        have v : A.filter (·.val < n + 1) ∩ leading n = A.filter (·.val < n) := by
          ext i; simp only [mem_inter, mem_filter, leading, mem_univ, true_and]
          constructor
          · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
        rw [u, v] at s
        have e : ∑ i : Fin m, (if i ∈ A ∧ i.val < n + 1 then f (leading (i.val + 1)) - f (leading i.val) else 0) =
            (∑ i : Fin m, if i ∈ A ∧ i.val < n then f (leading (i.val + 1)) - f (leading i.val) else 0) + (f (leading (n + 1)) - f (leading n)) := by
          have one : f (leading (n + 1)) - f (leading n) = ∑ i : Fin m, if i = k then f (leading (i.val + 1)) - f (leading i.val) else 0 := by
            rw [sum_ite_eq' univ k]; simp [k]
          rw [one, ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          by_cases h : i = k
          · subst h; simp [hk, k]
          · have : i.val ≠ n := fun e => h (Fin.ext e)
            have : i.val < n + 1 ↔ i.val < n := by omega
            simp [h, this]
        rw [e]; linarith
      · have same : ∀ i : Fin m, (i ∈ A ∧ i.val < n + 1) ↔ (i ∈ A ∧ i.val < n) := fun i => by
          constructor
          · rintro ⟨h, h'⟩
            have : i.val ≠ n := fun e => hk (by rwa [show k = i from Fin.ext e.symm])
            exact ⟨h, by omega⟩
          · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
        have : A.filter (·.val < n + 1) = A.filter (·.val < n) := by
          ext i; simp only [mem_filter]; exact same i
        rw [this]; simp only [same]; exact ih
  have := main m le_rfl
  simpa using this

/-- For a supermodular loss no law with the rates `p` is worse than the nested one. -/
public theorem mean_le_nested {m : ℕ} {f : Finset (Fin m) → ℝ} (super : ∀ A B, f A + f B ≤ f (A ∪ B) + f (A ∩ B)) {p : Fin m → ℝ} (L : Law p) :
    ∑ A, L.w A * f A ≤ nested f p := by
  calc _ ≤ ∑ A, L.w A * (f ∅ + ∑ i, if i ∈ A then f (leading (i.val + 1)) - f (leading i.val) else 0) :=
        sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (le_sum_steps super A) (L.nonneg A)
    _ = _ := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, L.total, one_mul, nested, mul_sum]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun i _ => ?_
        rw [← L.rate i, sum_mul]
        exact sum_congr rfl fun A _ => by split_ifs <;> simp

/-- Summation by parts. -/
private theorem sum_parts (P F : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n + 1), (P j - P (j + 1)) * F j = P 0 * F 0 - P (n + 1) * F n + ∑ j ∈ range n, P (j + 1) * (F (j + 1) - F j) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ _ n]; ring

/-- The nested law exists, for rates between 0 and 1 that go down. -/
public theorem nested_law {m : ℕ} (f : Finset (Fin m) → ℝ) {p : Fin m → ℝ} (down : Antitone p) (p0 : ∀ i, 0 ≤ p i) (p1 : ∀ i, p i ≤ 1) :
    ∃ L : Law p, (∀ A, L.w A ≠ 0 → ∃ n, A = leading n) ∧ ∑ A, L.w A * f A = nested f p := by
  -- `P j` is the chance that at least `j` suppliers are out
  let P : ℕ → ℝ := fun j => if j = 0 then 1 else if h : j - 1 < m then p ⟨j - 1, h⟩ else 0
  have P0 : P 0 = 1 := by simp [P]
  have Ps (i : Fin m) : P (i.val + 1) = p i := by simp [P]
  have Pe : P (m + 1) = 0 := by simp [P]
  have step (j) : 0 ≤ P j - P (j + 1) := by
    rcases j with _ | j
    · by_cases h : 0 < m
      · have := p1 ⟨0, h⟩; simp [P, h, this]
      · simp [P, h]
    · by_cases h : j + 1 < m
      · have := down (show (⟨j, by omega⟩ : Fin m) ≤ ⟨j + 1, h⟩ from Nat.le_succ j)
        simp [P, h, show j < m by omega, this]
      · by_cases h' : j < m
        · simp [P, h, h', p0]
        · simp [P, h, h']
  let w : Finset (Fin m) → ℝ := fun A => ∑ j ∈ range (m + 1), if A = leading j then P j - P (j + 1) else 0
  have mean (g : Finset (Fin m) → ℝ) : ∑ A, w A * g A = g ∅ + ∑ i : Fin m, p i * (g (leading (i.val + 1)) - g (leading i.val)) := by
    have t0 : (leading 0 : Finset (Fin m)) = ∅ := by simp [leading]
    calc _ = ∑ j ∈ range (m + 1), (P j - P (j + 1)) * g (leading j) := by
          simp only [w, sum_mul]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          simp only [ite_mul, zero_mul]
          rw [sum_ite_eq' univ (leading j)]; simp
      _ = _ := by
          rw [sum_parts P (fun j => g (leading j)) m, P0, Pe, t0, sum_range]
          simp only [Ps]; ring
  refine ⟨⟨w, fun A => sum_nonneg fun j _ => ?_, ?_, fun i => ?_⟩, fun A hA => ?_, mean f⟩
  · split_ifs; exacts [step j, le_rfl]
  · simpa using mean fun _ => 1
  · have := mean fun A => if i ∈ A then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at this
    rw [this]
    have each (k : Fin m) : p k * ((if i ∈ leading (k.val + 1) then (1 : ℝ) else 0) - if i ∈ leading k.val then 1 else 0) = if k = i then p k else 0 := by
      by_cases h : k = i
      · subst h; simp [leading]
      · have : i.val ≠ k.val := fun e => h (Fin.ext e.symm)
        have : i ∈ (leading (k.val + 1) : Finset (Fin m)) ↔ i ∈ (leading k.val : Finset (Fin m)) := by
          simp only [leading, mem_filter, mem_univ, true_and]; omega
        simp [h, this]
    simp [each]
  · by_contra hn
    push Not at hn
    have : w A = 0 := sum_eq_zero fun j _ => if_neg (hn j)
    exact hA this

/-- **The worst case of leaving together.** For every law of the outages with the rates `p`, the mean number of unserved tasks is at most that
of nested outages. -/
public theorem worst_le [Fintype S] {m : ℕ} (N : T → Finset S) (by_ : S → Fin m) {p : Fin m → ℝ} (L : Law p) :
    ∑ A, L.w A * loss N by_ A ≤ nested (loss N by_) p := mean_le_nested (loss_supermodular N by_) L

omit [DecidableEq T] [DecidableEq S] in
/-- **And it happens,** if the suppliers are sorted by their rates. -/
public theorem worst_reached [Fintype S] {m : ℕ} (N : T → Finset S) (by_ : S → Fin m) {p : Fin m → ℝ} (down : Antitone p) (p0 : ∀ i, 0 ≤ p i)
    (p1 : ∀ i, p i ≤ 1) : ∃ L : Law p, ∑ A, L.w A * loss N by_ A = nested (loss N by_) p :=
  (nested_law (loss N by_) down p0 p1).imp fun _ h => h.2

/-- **It fails if a slot needs two suppliers.** One task, one slot that is down if either of two suppliers is out, each at the rate 1/2. If they
are never out together the task is never served; if they are nested it is served half of the time. -/
public theorem two_suppliers : ∃ (f : Finset (Fin 2) → ℝ) (L : Law (fun _ : Fin 2 => (1 / 2 : ℝ))),
    (∀ A, f A = unserved (fun _ : Unit => ({()} : Finset Unit)) (if A = ∅ then ∅ else {()})) ∧
      nested f (fun _ => 1 / 2) = 1 / 2 ∧ ∑ A, L.w A * f A = 1 := by
  have u0 : unserved (fun _ : Unit => ({()} : Finset Unit)) ∅ = 0 := by rw [unserved_eq]; decide
  have u1 : unserved (fun _ : Unit => ({()} : Finset Unit)) {()} = 1 := by rw [unserved_eq]; decide
  have all : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have sum (g : Finset (Fin 2) → ℝ) : ∑ A, g A = g ∅ + g {0} + g {1} + g {0, 1} := by
    rw [all, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  have d1 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have d2 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have d3 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have d4 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have d5 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have d6 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have d7 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have d8 : ({0} : Finset (Fin 2)) ≠ ∅ := by decide
  have d9 : ({1} : Finset (Fin 2)) ≠ ∅ := by decide
  have t0 : (leading 0 : Finset (Fin 2)) = ∅ := by decide
  have t1 : (leading 1 : Finset (Fin 2)) = {0} := by decide
  have t2 : (leading 2 : Finset (Fin 2)) = {0, 1} := by decide
  let f : Finset (Fin 2) → ℝ := fun A => if A = ∅ then 0 else 1
  refine ⟨f, ⟨fun A => if A = {0} ∨ A = {1} then 1 / 2 else 0, fun A => by split_ifs <;> norm_num, ?_, ?_⟩, fun A => ?_, ?_, ?_⟩
  · rw [sum]; simp only [d1, d2, d3, d4, d5, d6, or_self, or_true, true_or, if_true, if_false]; norm_num
  · intro i
    rw [sum]; fin_cases i <;> simp [d1, d2, d3, d4]
  · by_cases h : A = ∅
    · simp [f, h, u0]
    · simp [f, h, u1]
  · simp only [nested, Fin.sum_univ_two, f]
    norm_num [t0, t1, t2, d7, d8]
  · rw [sum]; simp only [f, d1, d2, d3, d4, d5, d6, d7, d8, d9, or_self, or_true, true_or, if_true, if_false]; norm_num

/-- **For the chance that somebody is stranded, nested outages can be the best case.** Two tasks with one slot each, from two suppliers that are out half
of the time. The mean number of unserved tasks is 1 in both laws. If the outages are nested somebody is stranded half of the time, and if they
never happen together somebody is always stranded. -/
public theorem somebody_stranded : ∃ L L' : Law (fun _ : Fin 2 => (1 / 2 : ℝ)), (∀ A, L.w A ≠ 0 → ∃ n, A = leading n) ∧
    ∑ A, L.w A * loss (fun t : Fin 2 => {t}) id A = 1 ∧ ∑ A, L'.w A * loss (fun t : Fin 2 => {t}) id A = 1 ∧
    ∑ A, L.w A * (if 0 < loss (fun t : Fin 2 => {t}) id A then 1 else 0) = 1 / 2 ∧
    ∑ A, L'.w A * (if 0 < loss (fun t : Fin 2 => {t}) id A then 1 else 0) = 1 := by
  have count : ∀ A : Finset (Fin 2), loss (fun t : Fin 2 => {t}) id A = #A := fun A => by
    rw [loss, unserved_eq]
    congr 1
    revert A; decide
  have all : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have sum (g : Finset (Fin 2) → ℝ) : ∑ A, g A = g ∅ + g {0} + g {1} + g {0, 1} := by
    rw [all, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring
  have d1 : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have d2 : ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
  have d3 : ({1} : Finset (Fin 2)) ≠ {0} := by decide
  have d4 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  have d5 : (∅ : Finset (Fin 2)) ≠ {0} := by decide
  have d6 : (∅ : Finset (Fin 2)) ≠ {1} := by decide
  have d7 : ({0, 1} : Finset (Fin 2)) ≠ ∅ := by decide
  have d8 : ({0} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have d9 : ({1} : Finset (Fin 2)) ≠ {0, 1} := by decide
  have d10 : (∅ : Finset (Fin 2)) ≠ {0, 1} := by decide
  have k2 : #({0, 1} : Finset (Fin 2)) = 2 := by decide
  refine ⟨⟨fun A => if A = ∅ ∨ A = {0, 1} then 1 / 2 else 0, fun A => by split_ifs <;> norm_num, ?_, fun i => ?_⟩,
    ⟨fun A => if A = {0} ∨ A = {1} then 1 / 2 else 0, fun A => by split_ifs <;> norm_num, ?_, fun i => ?_⟩, fun A hA => ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum]; norm_num [d7, d8, d9]
  · rw [sum]; fin_cases i <;> norm_num [d7, d8, d9]
  · rw [sum]; norm_num [d1, d2, d3, d4, d5, d6]
  · rw [sum]; fin_cases i <;> norm_num [d1, d2, d3, d4, d5, d6]
  · by_cases h : A = ∅
    · exact ⟨0, by rw [h]; decide⟩
    · by_cases h' : A = {0, 1}
      · exact ⟨2, by rw [h']; decide⟩
      · exact absurd (if_neg (by simp [h, h'])) hA
  · rw [sum]; simp only [count, k2]; norm_num [d7, d8, d9]
  · rw [sum]; simp only [count, k2]; norm_num [d1, d2, d3, d4, d5, d6]
  · rw [sum]; simp only [count, k2]; norm_num [d7, d8, d9]
  · rw [sum]; simp only [count, k2]; norm_num [d1, d2, d3, d4, d5, d6]

end AISafetyAtlas.Oversight.NestedFailures
