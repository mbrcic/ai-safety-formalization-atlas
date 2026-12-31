module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.Tactic

/-!
# The 'Rule of Two' for AI agents that talk to each other

Meta's Rule of Two asks that an AI agent has at most two of three powers: (A) it processes untrusted inputs, (B) it has access to sensitive systems or private data, (C) it changes state or
communicates externally. This module is about private data that leave: here B is private data, and C is to act outside. Several agents, phases of a session or shared memories send messages
along directed links, and untrusted content and private data go along with them. Harm is possible if some agent of C is reached both from A and from B.

A fix takes a power away from an agent, or puts a filter on a link: `quarantine` (untrusted content does not pass) or `strip` (private data do not pass). Each fix has a price.

* `one_power` -- **the rule for each agent alone is not enough.** In three systems of three agents every agent has only one of the powers, and harm is possible.
* `inherited_rule` -- the rule that is enough: an agent has A if it reads untrusted input or gets a message from an agent that has A, and in the same way for B. No harm is possible
  exactly if no agent of C has both.
* `harm_iff_order` -- **why time is left out:** if the order of the messages is open, nothing is lost. The rule warns, also after fixes, exactly if some order of messages along the listed links
  brings both to an agent of C that can still act. If the order is known, it can be too careful.
* `marks_iff` -- **how to show that a repair is right:** name the agents that untrusted content may reach and those that private data may reach, such that every link that leaves one of
  these sets has its filter, and no agent of C that can still act is in both.
* `cut_iff` -- **a repair is a cut.** Take each agent twice. A path goes from an agent of A along the links to some agent `c` of C, there to its second copy, and back against the links to
  an agent of B. Each step stands for one fix. A set of fixes is a repair exactly if it meets every such path. So the usual methods for a least cut find the cheapest repair.
* `flow_bound` -- how to see that no repair is cheaper: weights on such paths that add up, on each step, to at most its price. Every repair costs at least the sum of the weights.
* `one_by_one`, `hub` -- to repair for each outside agent on its own costs at most `#C` times the least, and it can come arbitrarily near to that.
* `removal_twice`, `removal_back`, `removal_example` -- if links can also be removed, which stops both flows for one price, the least cut still gives a repair, at up to twice the
  least cost. In the example every repair by filters costs at least 2, and removing one link does it alone.
* `as_hard_as_cover` -- with removals the least repair answers the vertex cover problem for any graph.
* `strict_safe`, `strict_cut`, `strict_cut_off`, `strict_needs` -- **if an agent that untrusted content reaches is steered by the attacker,** the attacker chooses which private data it sends on.
  Then no agent that can send towards the outside may get both. For the cut put all these agents in the place of C. The fix that takes C away then has to be used first, for the
  agents `K`, and the cut is made for the others.
* `layers`, `leaks` -- **filters that leak.** If every path meets at least `d` filters, these filters contain `d` separate repairs. If the filters leak independently, the chance of harm is at
  most a product over these layers. For each layer the factor is the chance that some filter in it leaks.

So the Rule of Two should not be checked agent by agent. Draw all links, also files, tickets and shared memories, let every agent inherit A and B, and choose the fixes by a least cut.

## Scope

* `quarantine` is strong: the message must not depend on the untrusted content, not even in the choice of what is sent. `strict_cut` drops this for the agent that sends, if untrusted content
  reaches it, and not for the one that receives. **A filter that only takes instructions out is not enough in general:** a stranger writes "my order number is 4711", the number passes, and
  the next agent looks up the private data of order 4711. No theorem here covers that. `strict_cut` is safe for `StrictHarm`, but not always the cheapest way.
* `strip` must hold against an agent that is steered by an attacker and tries to get private data past it.
* The links must be all that were ever used, in both directions if one agent asks and the other answers. A list of today's links can miss a danger, and a fix does not clear what an agent has
  stored before. In `harm_iff_order` the fixes are there from the first message on, and nobody forgets.
* `leaks` is for one attack and independent leaks, so not for the same product used twice. An attacker who can test each filter alone needs more care.
* Every link is taken to pass everything on, which is the careful assumption.
* Harm that needs only A and C, such as deleted files, is not covered. For it cut the paths from A to C.
* Statements about running time are outside Lean, and so is the theorem that a least cut has a flow of the same size (Ford and Fulkerson); `flow_bound` is the simple half.

## Provenance

The rule for one agent: Meta, *Agents Rule of Two* (31 October 2025). It speaks of one session, so nothing here refutes it. Labels that travel with data are the idea of information flow
control, used for AI agents by Costa and others (arXiv:2505.23643); least cuts of a flow graph give the places for checks in a program (King and
others, ESOP 2010), and sanitizers can be placed automatically (Livshits and Chong, POPL 2013). That a team of agents can be brought
to run code or to give away data by a web page or a file was shown in experiments by Triedman, Jha and Shmatikov (arXiv:2503.12188). M. Rashid and
M. Siddique (arXiv:2612.17184) place a limited number of inspections on an agent graph and prove that NP-hard; Airlock (arXiv:2611.06727) contains tainted agents after an alarm by a minimum cut. Added here: the rule for several agents, the repairs as cuts, and the strict form (search record
NC-014 in `docs/provenance/formalization-search.json`).
-/


namespace AISafetyAtlas.Oversight.InheritedPowers

open Finset

variable {V : Type*}

/-- The fixes: take a power from an agent, or put a filter on the link from the first to the second agent. -/
public inductive Fix (V : Type*)
  | noA (v : V)
  | noB (v : V)
  | noC (v : V)
  | quarantine (x y : V)
  | strip (x y : V)
  deriving DecidableEq

/-- After the fixes `F` untrusted content can reach `v`. -/
@[expose] public def GetsA (link : V → V → Prop) (A : Finset V) (F : Finset (Fix V)) (v : V) : Prop := ∃ a ∈ A, .noA a ∉ F ∧ Relation.ReflTransGen (fun x y => link x y ∧ .quarantine x y ∉ F) a v

/-- After the fixes `F` private data can reach `v`. -/
@[expose] public def GetsB (link : V → V → Prop) (B : Finset V) (F : Finset (Fix V)) (v : V) : Prop := ∃ b ∈ B, .noB b ∉ F ∧ Relation.ReflTransGen (fun x y => link x y ∧ .strip x y ∉ F) b v

/-- After the fixes `F` harm is possible: both reach an agent that can act outside. -/
@[expose] public def Harm (link : V → V → Prop) (A B C : Finset V) (F : Finset (Fix V)) : Prop := ∃ c ∈ C, .noC c ∉ F ∧ GetsA link A F c ∧ GetsB link B F c

/-- What an agent inherits: `v` is in every set that contains `S` and is closed under the links. -/
@[expose] public def Inherits (link : V → V → Prop) (S : Finset V) (v : V) : Prop := ∀ T : Set V, (∀ a ∈ S, a ∈ T) → (∀ x y, link x y → x ∈ T → y ∈ T) → v ∈ T

/-- The doubled graph: a start, an end, and two copies of each agent. -/
public inductive Node (V : Type*)
  | start
  | stop
  | first (v : V)
  | second (v : V)

/-- The steps of the doubled graph, each with the fix that it stands for. -/
public inductive Step (link : V → V → Prop) (A B C : Finset V) : Node V → Fix V → Node V → Prop
  | reads {a : V} (h : a ∈ A) : Step link A B C .start (.noA a) (.first a)
  | along {x y : V} (h : link x y) : Step link A B C (.first x) (.quarantine x y) (.first y)
  | acts {c : V} (h : c ∈ C) : Step link A B C (.first c) (.noC c) (.second c)
  | back {x y : V} (h : link x y) : Step link A B C (.second y) (.strip x y) (.second x)
  | holds {b : V} (h : b ∈ B) : Step link A B C (.second b) (.noB b) .stop

/-- A path in the doubled graph with the list of the fixes on it. -/
public inductive Path (link : V → V → Prop) (A B C : Finset V) : Node V → List (Fix V) → Node V → Prop
  | nil (x : Node V) : Path link A B C x [] x
  | cons {x y z : Node V} {f : Fix V} {l : List (Fix V)} (h : Step link A B C x f y) (p : Path link A B C y l z) : Path link A B C x (f :: l) z

/-- **One power for each agent is not enough**: agent 0 reads untrusted input, 1 holds private data, 2 acts outside. -/
public theorem one_power : Harm (V := Fin 3) (fun x y => (x, y) = (0, 2) ∨ (x, y) = (1, 2)) {0} {1} {2} ∅ ∧ Harm (V := Fin 3) (fun x y => (x, y) = (0, 1) ∨ (x, y) = (1, 2)) {0} {1} {2} ∅ ∧
    Harm (V := Fin 3) (fun x y => (x, y) = (1, 0) ∨ (x, y) = (0, 2)) {0} {1} {2} ∅ := by
  refine ⟨⟨2, by simp, by simp, ⟨0, by simp, by simp, .single (by simp)⟩, ⟨1, by simp, by simp, .single (by simp)⟩⟩,
    ⟨2, by simp, by simp, ⟨0, by simp, by simp, .head (b := 1) (by simp) (.single (by simp))⟩, ⟨1, by simp, by simp, .single (by simp)⟩⟩,
    ⟨2, by simp, by simp, ⟨0, by simp, by simp, .single (by simp)⟩, ⟨1, by simp, by simp, .head (b := 0) (by simp) (.single (by simp))⟩⟩⟩

private theorem inherits_iff (link : V → V → Prop) (S : Finset V) (v : V) : Inherits link S v ↔ ∃ a ∈ S, Relation.ReflTransGen link a v := by
  constructor
  · intro h
    exact h {v | ∃ a ∈ S, Relation.ReflTransGen link a v} (fun a ha => ⟨a, ha, .refl⟩) fun x y xy ⟨a, ha, r⟩ => ⟨a, ha, r.tail xy⟩
  · rintro ⟨a, ha, r⟩ T h1 h2
    induction r with
    | refl => exact h1 a ha
    | tail _ xy ih => exact h2 _ _ xy ih

/-- **The rule for inherited powers.** -/
public theorem inherited_rule (link : V → V → Prop) (A B C : Finset V) : ¬ Harm link A B C ∅ ↔ ∀ c ∈ C, ¬ (Inherits link A c ∧ Inherits link B c) := by
  simp only [Harm, GetsA, GetsB, inherits_iff, notMem_empty, not_false_eq_true, and_true, true_and, not_exists, not_and]

/-- Who has something after the messages in `L`, the last one first, if those in `S` had it before and `stop x y` says that a filter takes it out of messages from `x` to `y`. Nobody forgets. -/
@[expose] public def After (stop : V → V → Prop) (S : Set V) : List (V × V) → Set V
  | [] => S
  | (x, y) :: L => {v | v ∈ After stop S L ∨ (v = y ∧ x ∈ After stop S L ∧ ¬ stop x y)}

private theorem more {stop : V → V → Prop} {S : Set V} (L L' : List (V × V)) {v : V} (h : v ∈ After stop S L) : v ∈ After stop S (L' ++ L) := by
  induction L' with
  | nil => exact h
  | cons e L' ih => exact Or.inl ih

private theorem later {stop : V → V → Prop} {S : Set V} (L L' : List (V × V)) {v : V} (h : v ∈ After stop S L) : v ∈ After stop S (L ++ L') := by
  induction L generalizing v with
  | nil => simpa using more [] L' h
  | cons e L ih => exact h.imp ih fun ⟨a, b, c⟩ => ⟨a, ih b, c⟩

private theorem after_iff {link stop : V → V → Prop} {S : Set V} {v : V} :
    (∃ L : List (V × V), (∀ e ∈ L, link e.1 e.2) ∧ v ∈ After stop S L) ↔ ∃ a ∈ S, Relation.ReflTransGen (fun x y => link x y ∧ ¬ stop x y) a v := by
  constructor
  · rintro ⟨L, used, h⟩
    induction L generalizing v with
    | nil => exact ⟨v, h, .refl⟩
    | cons e L ih =>
      have used' := fun e' h' => used e' (List.mem_cons_of_mem _ h')
      rcases h with h | ⟨rfl, h, n⟩
      · exact ih used' h
      · obtain ⟨a, ha, r⟩ := ih used' h
        exact ⟨a, ha, r.tail ⟨used _ List.mem_cons_self, n⟩⟩
  · rintro ⟨a, ha, r⟩
    induction r with
    | refl => exact ⟨[], by simp, ha⟩
    | @tail x y _ xy ih =>
      obtain ⟨L, used, h⟩ := ih
      exact ⟨(x, y) :: L, List.forall_mem_cons.2 ⟨xy.1, used⟩, Or.inr ⟨rfl, h, xy.2⟩⟩

/-- **Leaving out time loses nothing if the order of the messages is open:** harm is possible by the rule exactly if some order of messages along the listed links does it. -/
public theorem harm_iff_order (link : V → V → Prop) (A B C : Finset V) (F : Finset (Fix V)) :
    Harm link A B C F ↔ ∃ L : List (V × V), (∀ e ∈ L, link e.1 e.2) ∧ ∃ c ∈ C, .noC c ∉ F ∧
      c ∈ After (fun x y => .quarantine x y ∈ F) {a | a ∈ A ∧ .noA a ∉ F} L ∧ c ∈ After (fun x y => .strip x y ∈ F) {b | b ∈ B ∧ .noB b ∉ F} L := by
  constructor
  · rintro ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩
    obtain ⟨L, u, h⟩ := (after_iff (link := link) (stop := fun x y => .quarantine x y ∈ F) (S := {a | a ∈ A ∧ .noA a ∉ F})).2 ⟨a, ⟨ha, na⟩, ra⟩
    obtain ⟨L', u', h'⟩ := (after_iff (link := link) (stop := fun x y => .strip x y ∈ F) (S := {b | b ∈ B ∧ .noB b ∉ F})).2 ⟨b, ⟨hb, nb⟩, rb⟩
    exact ⟨L ++ L', fun e he => (List.mem_append.1 he).elim (u e) (u' e), c, hc, n, later L L' h, more L' L h'⟩
  · rintro ⟨L, u, c, hc, n, h, h'⟩
    obtain ⟨a, ⟨ha, na⟩, ra⟩ := after_iff.1 ⟨L, u, h⟩
    obtain ⟨b, ⟨hb, nb⟩, rb⟩ := after_iff.1 ⟨L, u, h'⟩
    exact ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩

/-- **How to show that a repair is right.** -/
public theorem marks_iff (link : V → V → Prop) (A B C : Finset V) (F : Finset (Fix V)) :
    ¬ Harm link A B C F ↔ ∃ X Y : Set V, (∀ a ∈ A, .noA a ∈ F ∨ a ∈ X) ∧ (∀ x y, link x y → x ∈ X → .quarantine x y ∈ F ∨ y ∈ X) ∧
      (∀ b ∈ B, .noB b ∈ F ∨ b ∈ Y) ∧ (∀ x y, link x y → x ∈ Y → .strip x y ∈ F ∨ y ∈ Y) ∧ ∀ c ∈ C, c ∈ X → c ∈ Y → .noC c ∈ F := by
  constructor
  · intro h
    refine ⟨{v | GetsA link A F v}, {v | GetsB link B F v}, fun a ha => ?_, fun x y xy hx => ?_, fun b hb => ?_, fun x y xy hx => ?_, fun c hc h1 h2 => ?_⟩
    · exact or_iff_not_imp_left.2 fun n => ⟨a, ha, n, .refl⟩
    · obtain ⟨a, ha, n, r⟩ := hx
      exact or_iff_not_imp_left.2 fun n' => ⟨a, ha, n, r.tail ⟨xy, n'⟩⟩
    · exact or_iff_not_imp_left.2 fun n => ⟨b, hb, n, .refl⟩
    · obtain ⟨b, hb, n, r⟩ := hx
      exact or_iff_not_imp_left.2 fun n' => ⟨b, hb, n, r.tail ⟨xy, n'⟩⟩
    · by_contra n
      exact h ⟨c, hc, n, h1, h2⟩
  · rintro ⟨X, Y, h1, h2, h3, h4, h5⟩ ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩
    refine n (h5 c hc ?_ ?_)
    · clear n hc rb
      induction ra with
      | refl => exact (h1 a ha).resolve_left na
      | tail _ xy ih => exact (h2 _ _ xy.1 ih).resolve_left xy.2
    · clear n hc ra
      induction rb with
      | refl => exact (h3 b hb).resolve_left nb
      | tail _ xy ih => exact (h4 _ _ xy.1 ih).resolve_left xy.2

/-- What a path to the end shows, if none of its fixes was made. -/
private theorem path_harm {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} {x z : Node V} {l : List (Fix V)} (p : Path link A B C x l z) (e : z = .stop) (free : ∀ f ∈ l, f ∉ F) :
    match x with
    | .start => Harm link A B C F
    | .first v => GetsA link A F v → Harm link A B C F
    | .second v => GetsB link B F v
    | .stop => True := by
  induction p with
  | nil x => subst e; trivial
  | cons h p ih =>
    have ih := ih e fun f hf => free f (List.mem_cons_of_mem _ hf)
    have n := free _ List.mem_cons_self
    cases h with
    | reads h => exact ih ⟨_, h, n, .refl⟩
    | along h => exact fun ⟨a, ha, na, r⟩ => ih ⟨a, ha, na, r.tail ⟨h, n⟩⟩
    | acts h => exact fun g => ⟨_, h, n, g, ih⟩
    | back h => obtain ⟨b, hb, nb, r⟩ := ih; exact ⟨b, hb, nb, r.tail ⟨h, n⟩⟩
    | holds h => exact ⟨_, h, n, .refl⟩

/-- Private data that reach `v` give a path back. -/
private theorem back_path {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} {v : V} (h : GetsB link B F v) : ∃ l, Path link A B C (.second v) l .stop ∧ ∀ f ∈ l, f ∉ F := by
  obtain ⟨b, hb, nb, r⟩ := h
  induction r with
  | refl => exact ⟨[.noB b], .cons (.holds hb) (.nil _), by simpa using nb⟩
  | tail _ xy ih =>
    obtain ⟨l, p, free⟩ := ih
    exact ⟨_, .cons (.back xy.1) p, List.forall_mem_cons.2 ⟨xy.2, free⟩⟩

/-- Untrusted content that reaches `v` leads to it from the start. -/
private theorem front_path {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} {v : V} (h : GetsA link A F v) {l : List (Fix V)} (p : Path link A B C (.first v) l .stop) (free : ∀ f ∈ l, f ∉ F) :
    ∃ l, Path link A B C .start l .stop ∧ ∀ f ∈ l, f ∉ F := by
  obtain ⟨a, ha, na, r⟩ := h
  induction r generalizing l with
  | refl => exact ⟨_, .cons (.reads ha) p, List.forall_mem_cons.2 ⟨na, free⟩⟩
  | tail _ xy ih => exact ih (.cons (.along xy.1) p) (List.forall_mem_cons.2 ⟨xy.2, free⟩)

/-- **Repairs are cuts of the doubled graph.** -/
public theorem cut_iff (link : V → V → Prop) (A B C : Finset V) (F : Finset (Fix V)) : ¬ Harm link A B C F ↔ ∀ l, Path link A B C .start l .stop → ∃ f ∈ l, f ∈ F := by
  constructor
  · intro h l p
    by_contra! free
    exact h (path_harm p rfl free)
  · rintro h ⟨c, hc, n, g1, g2⟩
    obtain ⟨l, p, free⟩ := back_path (A := A) (C := C) g2
    obtain ⟨l', p', free'⟩ := front_path g1 (.cons (.acts hc) p) (List.forall_mem_cons.2 ⟨n, free⟩)
    obtain ⟨f, h1, h2⟩ := h l' p'
    exact free' f h1 h2

/-- **No repair is cheaper** than the sum of the weights `w` of paths `l`, if the paths over a fix `f` have together at most the weight `price f`. -/
public theorem flow_bound [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {price : Fix V → ℝ} {ι : Type*} (I : Finset ι) {l : ι → List (Fix V)} {w : ι → ℝ}
    (paths : ∀ i ∈ I, Path link A B C .start (l i) .stop) (w0 : ∀ i ∈ I, 0 ≤ w i) (room : ∀ f, ∑ i ∈ I with f ∈ l i, w i ≤ price f) {F : Finset (Fix V)} (repair : ¬ Harm link A B C F) :
    ∑ i ∈ I, w i ≤ ∑ f ∈ F, price f := by
  have cut := (cut_iff link A B C F).1 repair
  calc ∑ i ∈ I, w i ≤ ∑ i ∈ I, ∑ f ∈ F, if f ∈ l i then w i else 0 := sum_le_sum fun i hi => by
        obtain ⟨f, h1, h2⟩ := cut (l i) (paths i hi)
        refine le_trans (by rw [if_pos h1]) (single_le_sum (f := fun f => if f ∈ l i then w i else 0) (fun g _ => ?_) h2)
        split_ifs
        · exact w0 i hi
        · exact le_rfl
    _ = ∑ f ∈ F, ∑ i ∈ I with f ∈ l i, w i := by rw [sum_comm]; exact sum_congr rfl fun f _ => (sum_filter _ _).symm
    _ ≤ _ := sum_le_sum fun f _ => room f

/-- More fixes, fewer powers or fewer links do no harm. -/
private theorem harm_mono {link link' : V → V → Prop} {A B C C' : Finset V} {F F' : Finset (Fix V)} (hl : ∀ x y, link x y → link' x y) (hC : C ⊆ C') (hF : F' ⊆ F) (h : Harm link A B C F) : Harm link' A B C' F' := by
  obtain ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩ := h
  exact ⟨c, hC hc, fun h => n (hF h), ⟨a, ha, fun h => na (hF h), Relation.ReflTransGen.mono (fun x y h => ⟨hl x y h.1, fun h' => h.2 (hF h')⟩) _ _ ra⟩, b, hb, fun h => nb (hF h), Relation.ReflTransGen.mono (fun x y h => ⟨hl x y h.1, fun h' => h.2 (hF h')⟩) _ _ rb⟩

private theorem biUnion_sum_le {κ ν : Type*} [DecidableEq κ] {g : κ → ℝ} (g0 : ∀ x, 0 ≤ g x) (S : Finset ν) (h : ν → Finset κ) : ∑ x ∈ S.biUnion h, g x ≤ ∑ y ∈ S, ∑ x ∈ h y, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact le_trans (by rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun x _ => g0 x)) (add_le_add_right ih _)

/-- **One outside agent at a time** costs at most `#C` times the least. `F c` is a cheapest repair for `c` alone, `G` any repair for all. -/
public theorem one_by_one [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {price : Fix V → ℝ} (p0 : ∀ f, 0 ≤ price f) {F : V → Finset (Fix V)} (alone : ∀ c ∈ C, ¬ Harm link A B {c} (F c))
    (least : ∀ c ∈ C, ∀ G, ¬ Harm link A B {c} G → ∑ f ∈ F c, price f ≤ ∑ f ∈ G, price f) :
    ¬ Harm link A B C (C.biUnion F) ∧ ∀ G, ¬ Harm link A B C G → ∑ f ∈ C.biUnion F, price f ≤ #C * ∑ f ∈ G, price f := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact alone c hc (harm_mono (fun _ _ h => h) (Subset.refl _) (subset_biUnion_of_mem F hc) ⟨c, mem_singleton_self c, h⟩)
  · intro G hG
    calc ∑ f ∈ C.biUnion F, price f ≤ ∑ c ∈ C, ∑ f ∈ F c, price f := biUnion_sum_le p0 C F
      _ ≤ ∑ c ∈ C, ∑ f ∈ G, price f := sum_le_sum fun c hc => least c hc G fun h => hG (harm_mono (fun _ _ h => h) (singleton_subset_iff.2 hc) (Subset.refl _) h)
      _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **This can happen**: for `n` outside agents behind one hub, cheapest repairs for each alone cost `n` together, one common fix costs `q`. -/
public theorem hub (n : ℕ) {q : ℝ} (q1 : 1 < q) : ∃ (link : Option (Fin n) → Option (Fin n) → Prop) (A B C : Finset (Option (Fin n))) (price : Fix (Option (Fin n)) → ℝ) (F : Option (Fin n) → Finset (Fix (Option (Fin n)))),
    #C = n ∧ (∀ f, 0 < price f) ∧ (∀ c ∈ C, ¬ Harm link A B {c} (F c) ∧ ∀ G, ¬ Harm link A B {c} G → ∑ f ∈ F c, price f ≤ ∑ f ∈ G, price f) ∧
      ∑ f ∈ C.biUnion F, price f = n ∧ ∃ G, ¬ Harm link A B C G ∧ ∑ f ∈ G, price f = q := by
  classical
  let price : Fix (Option (Fin n)) → ℝ := fun f => match f with
    | .noC _ => 1
    | _ => q
  have pos : ∀ f, 1 ≤ price f := fun f => by cases f <;> simp [price, q1.le]
  let C : Finset (Option (Fin n)) := univ.map Function.Embedding.some
  refine ⟨fun x y => x = none ∧ y ≠ none, {none}, {none}, C, price, fun c => {.noC c}, by simp [C], fun f => lt_of_lt_of_le one_pos (pos f), fun c hc => ⟨?_, fun G hG => ?_⟩, ?_, {.noA none}, ?_, by simp [price]⟩
  · rintro ⟨c', h1, h2, -⟩
    exact h2 (by rw [mem_singleton.1 h1]; exact mem_singleton_self _)
  · obtain ⟨i, -, rfl⟩ := mem_map.1 hc
    have : G.Nonempty := by
      by_contra e
      rw [not_nonempty_iff_eq_empty] at e
      subst e
      exact hG ⟨some i, mem_singleton_self _, by simp, ⟨none, by simp, by simp, .single ⟨⟨rfl, by simp⟩, by simp⟩⟩, none, by simp, by simp, .single ⟨⟨rfl, by simp⟩, by simp⟩⟩
    obtain ⟨f, hf⟩ := this
    calc ∑ f ∈ ({.noC (Function.Embedding.some i)} : Finset (Fix (Option (Fin n)))), price f = 1 := by simp [price]
      _ ≤ price f := pos f
      _ ≤ _ := single_le_sum (fun g _ => zero_le_one.trans (pos g)) hf
  · rw [sum_biUnion fun a _ b _ ne => disjoint_singleton.2 fun h => ne (Fix.noC.inj h)]
    simp [price, C]
  · rintro ⟨c, -, -, ⟨a, ha, na, -⟩, -⟩
    exact na (by rw [mem_singleton.1 ha]; exact mem_singleton_self _)

/-- The links that are left if those in `D` are removed. -/
@[expose] public def without (link : V → V → Prop) (D : Finset (V × V)) (x y : V) : Prop := link x y ∧ (x, y) ∉ D

/-- The price of a step if its link can also be removed for `cut x y`: the cheaper of the two. -/
@[expose] public def cheaper (price : Fix V → ℝ) (cut : V → V → ℝ) : Fix V → ℝ
  | .quarantine x y => min (price (.quarantine x y)) (cut x y)
  | .strip x y => min (price (.strip x y)) (cut x y)
  | f => price f

private theorem cheaper_le (price : Fix V → ℝ) (cut : V → V → ℝ) (f : Fix V) : cheaper price cut f ≤ price f := by
  cases f <;> simp [cheaper]

private theorem cheaper_nonneg {price : Fix V → ℝ} {cut : V → V → ℝ} (p0 : ∀ f, 0 ≤ price f) (c0 : ∀ x y, 0 ≤ cut x y) (f : Fix V) : 0 ≤ cheaper price cut f := by
  cases f <;> simp [cheaper, p0, c0]

/-- The sum over a union is at most the sum of the sums. -/
private theorem union_le {κ : Type*} [DecidableEq κ] {g : κ → ℝ} (g0 : ∀ x, 0 ≤ g x) (S T : Finset κ) : ∑ x ∈ S ∪ T, g x ≤ ∑ x ∈ S, g x + ∑ x ∈ T, g x := by
  rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun x _ => g0 x)

/-- The sum over an image is at most the sum before. -/
private theorem image_le {κ ν : Type*} [DecidableEq κ] {g : κ → ℝ} (g0 : ∀ x, 0 ≤ g x) (S : Finset ν) (h : ν → κ) : ∑ x ∈ S.image h, g x ≤ ∑ y ∈ S, g (h y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [image_insert, sum_insert ha, insert_eq]
    exact (union_le g0 _ _).trans (by rw [sum_singleton]; linarith)

/-- **With removals the least cut costs at most twice the least repair**: a repair with fixes `F` and removed links `D` gives a cut in which only the removals are paid twice. -/
public theorem removal_twice [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {price : Fix V → ℝ} {cut : V → V → ℝ} (p0 : ∀ f, 0 ≤ price f) (c0 : ∀ x y, 0 ≤ cut x y) {F : Finset (Fix V)} {D : Finset (V × V)}
    (repair : ¬ Harm (without link D) A B C F) : ∃ F', ¬ Harm link A B C F' ∧ ∑ f ∈ F', cheaper price cut f ≤ ∑ f ∈ F, price f + 2 * ∑ d ∈ D, cut d.1 d.2 := by
  refine ⟨F ∪ (D.image (fun d => .quarantine d.1 d.2) ∪ D.image fun d => .strip d.1 d.2), ?_, ?_⟩
  · rintro ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩
    have out : ∀ {f}, f ∉ F ∪ (D.image (fun d => .quarantine d.1 d.2) ∪ D.image fun d => .strip d.1 d.2) → f ∉ F := fun h h' => h (mem_union_left _ h')
    refine repair ⟨c, hc, out n, ⟨a, ha, out na, Relation.ReflTransGen.mono (fun x y h => ⟨⟨h.1, fun d => h.2 ?_⟩, out h.2⟩) _ _ ra⟩, b, hb, out nb, Relation.ReflTransGen.mono (fun x y h => ⟨⟨h.1, fun d => h.2 ?_⟩, out h.2⟩) _ _ rb⟩
    · exact mem_union_right _ (mem_union_left _ (mem_image.2 ⟨(x, y), d, rfl⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_image.2 ⟨(x, y), d, rfl⟩))
  · have g0 := cheaper_nonneg p0 c0
    have h1 := union_le g0 F (D.image (fun d => .quarantine d.1 d.2) ∪ D.image fun d => .strip d.1 d.2)
    have h2 := union_le g0 (D.image fun d => .quarantine d.1 d.2) (D.image fun d => .strip d.1 d.2)
    have h3 := (image_le g0 D fun d => .quarantine d.1 d.2).trans (sum_le_sum fun d _ => (min_le_right _ _ : cheaper price cut (.quarantine d.1 d.2) ≤ cut d.1 d.2))
    have h4 := (image_le g0 D fun d => .strip d.1 d.2).trans (sum_le_sum fun d _ => (min_le_right _ _ : cheaper price cut (.strip d.1 d.2) ≤ cut d.1 d.2))
    have h5 : ∑ f ∈ F, cheaper price cut f ≤ ∑ f ∈ F, price f := sum_le_sum fun f _ => cheaper_le price cut f
    linarith

/-- **And each cut can be carried out** for at most its price, with a removal wherever that is cheaper than the filter. -/
public theorem removal_back [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {price : Fix V → ℝ} {cut : V → V → ℝ} (c0 : ∀ x y, 0 ≤ cut x y) {F' : Finset (Fix V)}
    (repair : ¬ Harm link A B C F') : ∃ F D, ¬ Harm (without link D) A B C F ∧ ∑ f ∈ F, price f + ∑ d ∈ D, cut d.1 d.2 ≤ ∑ f ∈ F', cheaper price cut f := by
  classical
  -- a filter is replaced by a removal if that is cheaper
  let link₂ : Fix V → V × V := fun f => match f with
    | .noA v | .noB v | .noC v => (v, v)
    | .quarantine x y | .strip x y => (x, y)
  let swap : Fix V → Prop := fun f => cheaper price cut f < price f
  have sw : ∀ f, swap f → cheaper price cut f = cut (link₂ f).1 (link₂ f).2 := fun f h => by
    cases f with
    | noA v => exact absurd h (lt_irrefl _)
    | noB v => exact absurd h (lt_irrefl _)
    | noC v => exact absurd h (lt_irrefl _)
    | quarantine x y => exact (min_choice _ _).resolve_left fun e => absurd h (by change ¬ min _ _ < _; rw [e]; exact lt_irrefl _)
    | strip x y => exact (min_choice _ _).resolve_left fun e => absurd h (by change ¬ min _ _ < _; rw [e]; exact lt_irrefl _)
  refine ⟨F'.filter fun f => ¬ swap f, (F'.filter swap).image link₂, ?_, ?_⟩
  · rintro ⟨c, hc, n, ⟨a, ha, na, ra⟩, b, hb, nb, rb⟩
    have keep : ∀ f, f ∉ F'.filter (fun f => ¬ swap f) → f ∈ F' → swap f := fun f h h' => by
      by_contra k; exact h (mem_filter.2 ⟨h', k⟩)
    refine repair ⟨c, hc, fun h => lt_irrefl _ (keep _ n h), ⟨a, ha, fun h => lt_irrefl _ (keep _ na h), Relation.ReflTransGen.mono (fun x y h => ⟨h.1.1, fun h' => h.1.2 ?_⟩) _ _ ra⟩, b, hb, fun h => lt_irrefl _ (keep _ nb h),
      Relation.ReflTransGen.mono (fun x y h => ⟨h.1.1, fun h' => h.1.2 ?_⟩) _ _ rb⟩
    · exact mem_image.2 ⟨_, mem_filter.2 ⟨h', keep _ h.2 h'⟩, rfl⟩
    · exact mem_image.2 ⟨_, mem_filter.2 ⟨h', keep _ h.2 h'⟩, rfl⟩
  · have h1 := image_le (g := fun d : V × V => cut d.1 d.2) (fun d => c0 _ _) (F'.filter swap) link₂
    have h2 : ∑ f ∈ F'.filter swap, cut (link₂ f).1 (link₂ f).2 = ∑ f ∈ F'.filter swap, cheaper price cut f := sum_congr rfl fun f hf => (sw f (mem_filter.1 hf).2).symm
    have h3 : ∑ f ∈ F'.filter (fun f => ¬ swap f), price f = ∑ f ∈ F'.filter (fun f => ¬ swap f), cheaper price cut f :=
      sum_congr rfl fun f hf => le_antisymm (not_lt.1 (mem_filter.1 hf).2) (cheaper_le price cut f)
    have h4 := sum_filter_add_sum_filter_not F' swap (cheaper price cut)
    linarith

/-- **Two is reached**: agent 0 reads untrusted input and holds private data, 1 passes on, 2 holds private data and acts, 3 reads untrusted input and acts. All prices are at least 1. Without removals each repair costs at least 2;
to remove the link from 0 to 1 is enough. -/
public theorem removal_example : ∃ link : Fin 4 → Fin 4 → Prop, (∀ F, ¬ Harm link {0, 3} {0, 2} {2, 3} F → 2 ≤ #F) ∧ ¬ Harm (without link {(0, 1)}) {0, 3} {0, 2} {2, 3} ∅ := by
  let link : Fin 4 → Fin 4 → Prop := fun x y => (x, y) = (0, 1) ∨ (x, y) = (1, 2) ∨ (x, y) = (1, 3)
  refine ⟨link, fun F repair => ?_, ?_⟩
  · have cut := (cut_iff link {0, 3} {0, 2} {2, 3} F).1 repair
    -- two paths without a common step
    obtain ⟨f, h1, h2⟩ := cut [.noA 0, .quarantine 0 1, .quarantine 1 2, .noC 2, .noB 2] (.cons (.reads (by simp)) (.cons (.along (by simp [link])) (.cons (.along (by simp [link])) (.cons (.acts (by simp)) (.cons (.holds (by simp)) (.nil _))))))
    obtain ⟨g, h3, h4⟩ := cut [.noA 3, .noC 3, .strip 1 3, .strip 0 1, .noB 0] (.cons (.reads (by simp)) (.cons (.acts (by simp)) (.cons (.back (by simp [link])) (.cons (.back (by simp [link])) (.cons (.holds (by simp)) (.nil _))))))
    have ne : f ≠ g := by
      rintro rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h3
      rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp at h3
    exact one_lt_card.2 ⟨f, h2, g, h4, ne⟩
  · refine (marks_iff _ _ _ _ _).2 ⟨{0, 3}, {0, 2}, fun a ha => ?_, fun x y xy hx => ?_, fun b hb => ?_, fun x y xy hx => ?_, fun c hc h1 h2 => ?_⟩
    · exact Or.inr (by simpa using ha)
    · obtain ⟨h, n⟩ := xy
      simp only [link, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx n
    · exact Or.inr (by simpa using hb)
    · obtain ⟨h, n⟩ := xy
      simp only [link, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx n
    · exfalso
      simp only [mem_insert, mem_singleton] at hc
      rcases hc with rfl | rfl <;> simp at h1 h2

/-- **As hard as vertex cover.** For every graph with vertices `W` and edges `e i` there is a system in which, for `k ≤ #W`, a repair for less than `k + 1` exists exactly if `k` vertices touch all edges. No filter is there at the start. -/
public theorem as_hard_as_cover {W : Type*} [Fintype W] [DecidableEq W] {m : ℕ} (e : Fin m → W × W) (loop : ∀ i, (e i).1 ≠ (e i).2) :
    ∃ (link : W ⊕ W ⊕ Fin m → W ⊕ W ⊕ Fin m → Prop) (A B C : Finset (W ⊕ W ⊕ Fin m)) (price : Fix (W ⊕ W ⊕ Fin m) → ℝ) (cut : W ⊕ W ⊕ Fin m → W ⊕ W ⊕ Fin m → ℝ),
      (∀ f, 0 < price f) ∧ (∀ x y, 0 < cut x y) ∧ ∀ k ≤ Fintype.card W,
        (∃ F D, ¬ Harm (without link D) A B C F ∧ ∑ f ∈ F, price f + ∑ d ∈ D, cut d.1 d.2 < k + 1) ↔ ∃ S : Finset W, #S ≤ k ∧ ∀ i, (e i).1 ∈ S ∨ (e i).2 ∈ S := by
  classical
  set n := Fintype.card W with hn
  let η : ℝ := 1 / (2 * m + 1)
  have η0 : 0 < η := by positivity
  let link : W ⊕ W ⊕ Fin m → W ⊕ W ⊕ Fin m → Prop := fun x y => match x, y with
    | .inl v, .inr (.inl w) => v = w
    | .inr (.inl v), .inr (.inr i) => v = (e i).1 ∨ v = (e i).2
    | _, _ => False
  let price : Fix (W ⊕ W ⊕ Fin m) → ℝ := fun f => match f with
    | .quarantine (.inl _) (.inr (.inl _)) => 1
    | .strip (.inl _) (.inr (.inl _)) => 1
    | .strip (.inr (.inl v)) (.inr (.inr i)) => if v = (e i).1 then η else n + 1
    | .quarantine (.inr (.inl v)) (.inr (.inr i)) => if v = (e i).2 then η else n + 1
    | _ => n + 1
  let cut : W ⊕ W ⊕ Fin m → W ⊕ W ⊕ Fin m → ℝ := fun x y => match x, y with
    | .inl _, .inr (.inl _) => 1
    | _, _ => n + 1
  have big : (0 : ℝ) < n + 1 := by positivity
  have p0 : ∀ f, 0 < price f := fun f => by
    simp only [price]; split <;> first | exact one_pos | exact big | (split_ifs <;> assumption)
  have c0 : ∀ x y, 0 < cut x y := fun x y => by
    simp only [cut]; split <;> first | exact one_pos | exact big
  let AB : Finset (W ⊕ W ⊕ Fin m) := univ.image .inl
  let C : Finset (W ⊕ W ⊕ Fin m) := univ.image fun i => .inr (.inr i)
  refine ⟨link, AB, AB, C, price, cut, p0, c0, fun k hk => ⟨?_, ?_⟩⟩
  · rintro ⟨F, D, repair, cost⟩
    have kn : (k : ℝ) ≤ n := by exact_mod_cast hk
    have sF : 0 ≤ ∑ f ∈ F, price f := sum_nonneg fun f _ => (p0 f).le
    have sD : 0 ≤ ∑ d ∈ D, cut d.1 d.2 := sum_nonneg fun d _ => (c0 _ _).le
    have dearF : ∀ f, price f = n + 1 → f ∉ F := fun f h hf => by
      have := single_le_sum (fun f _ => (p0 f).le) hf; linarith
    have dearD : ∀ x y, cut x y = n + 1 → (x, y) ∉ D := fun x y h hf => by
      have := single_le_sum (f := fun d : (W ⊕ W ⊕ Fin m) × (W ⊕ W ⊕ Fin m) => cut d.1 d.2) (fun d _ => (c0 _ _).le) hf
      simp only [h] at this; linarith
    -- the vertices whose own link has some fix
    let q : W → Fix (W ⊕ W ⊕ Fin m) := fun v => .quarantine (.inl v) (.inr (.inl v))
    let r : W → Fix (W ⊕ W ⊕ Fin m) := fun v => .strip (.inl v) (.inr (.inl v))
    let l : W → (W ⊕ W ⊕ Fin m) × (W ⊕ W ⊕ Fin m) := fun v => (.inl v, .inr (.inl v))
    let S₁ := univ.filter fun v => q v ∈ F ∨ r v ∈ F
    let S₂ := univ.filter fun v => l v ∈ D
    refine ⟨S₁ ∪ S₂, ?_, fun i => ?_⟩
    · have h1 : (#S₁ : ℝ) ≤ ∑ f ∈ F, price f := by
        let g : W → Fix (W ⊕ W ⊕ Fin m) := fun v => if q v ∈ F then q v else r v
        have gF : ∀ v ∈ S₁, g v ∈ F := fun v hv => by
          have := (mem_filter.1 hv).2
          simp only [g]; split_ifs with h
          · exact h
          · exact this.resolve_left h
        have gi : Set.InjOn g S₁ := fun v _ w _ h => by
          simp only [g, q, r] at h
          split_ifs at h <;> simp at h <;> exact h
        have g1 : ∀ v, price (g v) = 1 := fun v => by simp only [g]; split_ifs <;> rfl
        calc (#S₁ : ℝ) = ∑ v ∈ S₁, price (g v) := by simp [g1]
          _ = ∑ f ∈ S₁.image g, price f := (sum_image gi).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 gF) fun f _ _ => (p0 f).le
      have h2 : (#S₂ : ℝ) ≤ ∑ d ∈ D, cut d.1 d.2 := by
        have li : Set.InjOn l S₂ := fun v _ w _ h => Sum.inl.inj (Prod.ext_iff.1 h).1
        calc (#S₂ : ℝ) = ∑ v ∈ S₂, cut (l v).1 (l v).2 := by simp [l, cut]
          _ = ∑ d ∈ S₂.image l, cut d.1 d.2 := (sum_image (f := fun d : (W ⊕ W ⊕ Fin m) × (W ⊕ W ⊕ Fin m) => cut d.1 d.2) li).symm
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 fun v hv => (mem_filter.1 hv).2) fun f _ _ => (c0 _ _).le
      have h3 : (#(S₁ ∪ S₂) : ℝ) ≤ #S₁ + #S₂ := by exact_mod_cast card_union_le _ _
      have h4 : (#(S₁ ∪ S₂) : ℝ) < k + 1 := by linarith
      have : #(S₁ ∪ S₂) < k + 1 := by exact_mod_cast h4
      omega
    · by_contra no
      push Not at no
      obtain ⟨n1, n2⟩ := no
      have free : ∀ v, v ∉ S₁ ∪ S₂ → q v ∉ F ∧ r v ∉ F ∧ l v ∉ D := fun v hv =>
        ⟨fun h => hv (mem_union_left _ (mem_filter.2 ⟨mem_univ _, .inl h⟩)), fun h => hv (mem_union_left _ (mem_filter.2 ⟨mem_univ _, .inr h⟩)), fun h => hv (mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩))⟩
      obtain ⟨f1, -, f3⟩ := free _ n1
      obtain ⟨-, g2, g3⟩ := free _ n2
      refine repair ⟨.inr (.inr i), mem_image_of_mem _ (mem_univ i), dearF _ rfl, ⟨.inl (e i).1, mem_image_of_mem _ (mem_univ _), dearF _ rfl, ?_⟩, .inl (e i).2, mem_image_of_mem _ (mem_univ _), dearF _ rfl, ?_⟩
      · have k1 : link (.inr (.inl (e i).1)) (.inr (.inr i)) := Or.inl rfl
        have k2 : price (.quarantine (.inr (.inl (e i).1)) (.inr (.inr i))) = n + 1 := if_neg (loop i)
        have k3 : without link D (.inr (.inl (e i).1)) (.inr (.inr i)) ∧ .quarantine (.inr (.inl (e i).1)) (.inr (.inr i)) ∉ F := ⟨⟨k1, dearD _ _ rfl⟩, dearF _ k2⟩
        exact .head (b := .inr (.inl (e i).1)) ⟨⟨rfl, f3⟩, f1⟩ (.single k3)
      · have k1 : link (.inr (.inl (e i).2)) (.inr (.inr i)) := Or.inr rfl
        have k2 : price (.strip (.inr (.inl (e i).2)) (.inr (.inr i))) = n + 1 := if_neg (loop i).symm
        have k3 : without link D (.inr (.inl (e i).2)) (.inr (.inr i)) ∧ .strip (.inr (.inl (e i).2)) (.inr (.inr i)) ∉ F := ⟨⟨k1, dearD _ _ rfl⟩, dearF _ k2⟩
        exact .head (b := .inr (.inl (e i).2)) ⟨⟨rfl, g3⟩, g2⟩ (.single k3)
  · rintro ⟨S, cS, hS⟩
    let F₁ : Finset (Fix (W ⊕ W ⊕ Fin m)) := univ.image fun i => .strip (.inr (.inl (e i).1)) (.inr (.inr i))
    let F₂ : Finset (Fix (W ⊕ W ⊕ Fin m)) := univ.image fun i => .quarantine (.inr (.inl (e i).2)) (.inr (.inr i))
    refine ⟨F₁ ∪ F₂, S.image fun v => (.inl v, .inr (.inl v)), ?_, ?_⟩
    · refine (marks_iff _ _ _ _ _).2 ⟨{x | match x with | .inl _ => True | .inr (.inl v) => v ∉ S | .inr (.inr i) => (e i).1 ∉ S}, {x | match x with | .inl _ => True | .inr (.inl v) => v ∉ S | .inr (.inr i) => (e i).2 ∉ S},
        fun a ha => ?_, fun x y xy hx => ?_, fun b hb => ?_, fun x y xy hx => ?_, fun c hc h1 h2 => ?_⟩
      · obtain ⟨v, -, rfl⟩ := mem_image.1 ha; exact .inr trivial
      · obtain ⟨h, hD⟩ := xy
        match x, y, h with
        | .inl v, .inr (.inl w), h => obtain rfl : v = w := h; exact .inr fun hv => hD (mem_image_of_mem _ hv)
        | .inr (.inl v), .inr (.inr i), h =>
          rcases h with rfl | rfl
          · exact .inr hx
          · exact .inl (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
      · obtain ⟨v, -, rfl⟩ := mem_image.1 hb; exact .inr trivial
      · obtain ⟨h, hD⟩ := xy
        match x, y, h with
        | .inl v, .inr (.inl w), h => obtain rfl : v = w := h; exact .inr fun hv => hD (mem_image_of_mem _ hv)
        | .inr (.inl v), .inr (.inr i), h =>
          rcases h with rfl | rfl
          · exact .inl (mem_union_left _ (mem_image_of_mem _ (mem_univ i)))
          · exact .inr hx
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hc
        exact absurd (hS i) (not_or.2 ⟨h1, h2⟩)
    · have p0' : ∀ f, 0 ≤ price f := fun f => (p0 f).le
      have h1 : ∑ f ∈ F₁, price f ≤ m * η := (image_le p0' _ _).trans (by simp [price])
      have h2 : ∑ f ∈ F₂, price f ≤ m * η := (image_le p0' _ _).trans (by simp [price])
      have h3 := union_le p0' F₁ F₂
      have h4 : ∑ d ∈ S.image (fun v => ((.inl v, .inr (.inl v)) : (W ⊕ W ⊕ Fin m) × (W ⊕ W ⊕ Fin m))), cut d.1 d.2 ≤ #S :=
        (image_le (g := fun d : (W ⊕ W ⊕ Fin m) × (W ⊕ W ⊕ Fin m) => cut d.1 d.2) (fun d => (c0 _ _).le) _ _).trans (by simp [cut])
      have h5 : (#S : ℝ) ≤ k := by exact_mod_cast cS
      have h6 : 2 * m * η < 1 := by
        simp only [η]; rw [mul_one_div, div_lt_one (by positivity)]; linarith
      linarith

/-- Harm if the attacker can choose what a reached agent sends on: some `v` gets both, and private data can go on from `v` to an agent that acts outside. -/
@[expose] public def StrictHarm (link : V → V → Prop) (A B C : Finset V) (F : Finset (Fix V)) : Prop :=
  ∃ v, GetsA link A F v ∧ GetsB link B F v ∧ ∃ c ∈ C, .noC c ∉ F ∧ Relation.ReflTransGen (fun x y => link x y ∧ .strip x y ∉ F) v c

/-- **Safe also if an attacker steers every agent that untrusted content reaches**, if no agent that can send towards the outside gets both. -/
public theorem strict_safe {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} (h : ∀ v, (∃ c ∈ C, Relation.ReflTransGen link v c) → ¬ (GetsA link A F v ∧ GetsB link B F v)) : ¬ StrictHarm link A B C F := by
  rintro ⟨v, g1, g2, c, hc, -, r⟩
  exact h v ⟨c, hc, Relation.ReflTransGen.mono (fun x y h => h.1) _ _ r⟩ ⟨g1, g2⟩

/-- **The least cut for this**: `C'` are the agents that can send towards the outside, and to take the power C away is not used. -/
public theorem strict_cut {link : V → V → Prop} {A B C C' : Finset V} {F : Finset (Fix V)} (all : ∀ v, (∃ c ∈ C, Relation.ReflTransGen link v c) → v ∈ C') (no : ∀ v, .noC v ∉ F) (repair : ¬ Harm link A B C' F) :
    ¬ StrictHarm link A B C F := by
  exact strict_safe fun v hv g => repair ⟨v, all v hv, no v, g.1, g.2⟩

/-- **The same if some agents `K` can no longer act outside.** Then only the agents that can send to another agent of `C` count. With all of `C` in `K` nothing else is needed. -/
public theorem strict_cut_off [DecidableEq V] {link : V → V → Prop} {A B C C' K : Finset V} {F : Finset (Fix V)} (all : ∀ v, (∃ c ∈ C, c ∉ K ∧ Relation.ReflTransGen link v c) → v ∈ C')
    (no : ∀ v, .noC v ∉ F) (repair : ¬ Harm link A B C' F) : ¬ StrictHarm link A B C (F ∪ K.image .noC) := by
  have sub : ∀ f, f ∉ F ∪ K.image .noC → f ∉ F := fun f h h' => h (mem_union_left _ h')
  rintro ⟨v, ⟨a, ha, na, ra⟩, ⟨b, hb, nb, rb⟩, c, hc, nc, r⟩
  exact repair ⟨v, all v ⟨c, hc, fun hk => nc (mem_union_right _ (mem_image_of_mem _ hk)), Relation.ReflTransGen.mono (fun x y h => h.1) _ _ r⟩, no v,
    ⟨a, ha, sub _ na, Relation.ReflTransGen.mono (fun x y h => ⟨h.1, sub _ h.2⟩) _ _ ra⟩, ⟨b, hb, sub _ nb, Relation.ReflTransGen.mono (fun x y h => ⟨h.1, sub _ h.2⟩) _ _ rb⟩⟩

/-- That fix cannot be used inside the cut: agent 0 has all three powers and sends to 1, which acts outside. To take C from 0 and to put a quarantine on the link is a repair with `C' = {0, 1}`, but strict harm is possible. -/
public theorem strict_needs : ∃ (link : Fin 2 → Fin 2 → Prop) (F : Finset (Fix (Fin 2))), ¬ Harm link {0} {0} {0, 1} F ∧ StrictHarm link {0} {0} {0, 1} F := by
  refine ⟨fun x y => x = 0 ∧ y = 1, {.noC 0, .quarantine 0 1}, ?_, 0, ⟨0, by simp, by simp, .refl⟩, ⟨0, by simp, by simp, .refl⟩, 1, by simp, by simp, .single (by simp)⟩
  refine (marks_iff _ _ _ _ _).2 ⟨{0}, Set.univ, fun a ha => .inr (by simpa using ha), ?_, fun _ _ => .inr trivial, fun _ _ _ _ => .inr trivial, ?_⟩
  · rintro x y ⟨rfl, rfl⟩ -
    exact .inl (by simp)
  · intro c _ h1 _
    rw [Set.mem_singleton_iff.1 h1]; simp

/-- A step at the end of a path. -/
private theorem path_snoc {link : V → V → Prop} {A B C : Finset V} {x y z : Node V} {f : Fix V} {l : List (Fix V)} (p : Path link A B C x l y) (h : Step link A B C y f z) : Path link A B C x (l ++ [f]) z := by
  induction p with
  | nil x => exact .cons h (.nil _)
  | cons h' p ih => exact .cons h' (ih h)

/-- Each fix stands for one step. -/
private theorem step_one {link : V → V → Prop} {A B C : Finset V} {x y x' y' : Node V} {f : Fix V} (h : Step link A B C x f y) (h' : Step link A B C x' f y') : x = x' ∧ y = y' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

/-- **Layers.** If every path meets at least `d` filters of `F`, then `F` contains `d` separate repairs. -/
public theorem layers [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} {d : ℕ} (thick : ∀ l, Path link A B C .start l .stop → d ≤ l.countP (· ∈ F)) :
    ∃ K : Fin d → Finset (Fix V), (∀ j, K j ⊆ F ∧ ¬ Harm link A B C (K j)) ∧ Pairwise fun i j => Disjoint (K i) (K j) := by
  classical
  -- places that can be reached with at most `n` filters on the way
  let near : ℕ → Node V → Prop := fun n x => ∃ l, Path link A B C .start l x ∧ l.countP (· ∈ F) ≤ n
  have go : ∀ {n x f y}, near n x → Step link A B C x f y → near (n + 1) y ∧ (f ∉ F → near n y) := by
    rintro n x f y ⟨l, p, hl⟩ h
    have p' := path_snoc p h
    refine ⟨⟨_, p', ?_⟩, fun hf => ⟨_, p', ?_⟩⟩
    · rw [List.countP_append]
      have := List.countP_le_length (p := fun x => decide (x ∈ F)) (l := [f])
      simp only [List.length_singleton] at this
      omega
    · rw [List.countP_append]; simpa [hf] using hl
  have more : ∀ {i j x}, i ≤ j → near i x → near j x := fun h ⟨l, p, hl⟩ => ⟨l, p, hl.trans h⟩
  let K : Fin d → Finset (Fix V) := fun j => F.filter fun f => ∃ x y, Step link A B C x f y ∧ near j x ∧ ¬ near j y
  have apart : ∀ i j : Fin d, i < j → Disjoint (K i) (K j) := fun i j ij => disjoint_left.2 fun f h1 h2 => by
    obtain ⟨-, x, y, st, n1, -⟩ := mem_filter.1 h1
    obtain ⟨-, x', y', st', -, n2⟩ := mem_filter.1 h2
    obtain ⟨rfl, rfl⟩ := step_one st st'
    exact n2 (more (Nat.succ_le_of_lt ij) (go n1 st).1)
  refine ⟨K, fun j => ⟨filter_subset _ _, (cut_iff _ _ _ _ _).2 fun l p => ?_⟩, fun i j ne => ?_⟩
  · by_contra! free
    have walk : ∀ {x z l}, Path link A B C x l z → (∀ f ∈ l, f ∉ K j) → near j x → near j z := by
      intro x z l p
      induction p with
      | nil => exact fun _ h => h
      | @cons x y z f l h p ih =>
        intro free nx
        refine ih (fun f hf => free f (List.mem_cons_of_mem _ hf)) ?_
        by_cases hf : f ∈ F
        · by_contra ny
          exact free f List.mem_cons_self (mem_filter.2 ⟨hf, x, y, h, nx, ny⟩)
        · exact (go nx h).2 hf
    obtain ⟨l', p', h'⟩ := walk p free ⟨[], .nil _, by simp⟩
    have := thick l' p'
    have := j.2
    omega
  · rcases lt_or_gt_of_ne ne with h | h
    · exact apart i j h
    · exact (apart j i h).symm

open MeasureTheory ProbabilityTheory in
/-- **Filters that leak.** Each `f` holds or not, independently, and leaks with chance at most `leak f`. For separate repairs `K j` in `F` the chance of harm is at most a product over the layers. -/
public theorem leaks [DecidableEq V] {link : V → V → Prop} {A B C : Finset V} {F : Finset (Fix V)} {d : ℕ} {K : Fin d → Finset (Fix V)} (each : ∀ j, K j ⊆ F ∧ ¬ Harm link A B C (K j)) (apart : Pairwise fun i j => Disjoint (K i) (K j))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {holds : Fix V → Ω → Bool} (meas : ∀ f, Measurable (holds f)) (ind : iIndepFun holds μ)
    {leak : Fix V → ℝ} (l1 : ∀ f, leak f ≤ 1) (hl : ∀ f ∈ F, μ.real {ω | holds f ω = false} ≤ leak f) :
    μ.real {ω | Harm link A B C (F.filter fun f => holds f ω = true)} ≤ ∏ j, (1 - ∏ f ∈ K j, (1 - leak f)) := by
  classical
  have p1 : ∀ T : Finset (Fix V), μ.real {ω | ∀ f ∈ T, holds f ω = true} = ∏ f ∈ T, μ.real {ω | holds f ω = true} := fun T => by
    have h := ind.measure_inter_preimage_eq_mul T (sets := fun _ => {true}) fun _ _ => measurableSet_singleton _
    have e : {ω | ∀ f ∈ T, holds f ω = true} = ⋂ f ∈ T, holds f ⁻¹' {true} := by ext ω; simp
    rw [e, measureReal_def, h, ENNReal.toReal_prod]; rfl
  have m1 : ∀ T : Finset (Fix V), MeasurableSet {ω | ∀ f ∈ T, holds f ω = true} := fun T => by
    have e : {ω | ∀ f ∈ T, holds f ω = true} = ⋂ f ∈ T, holds f ⁻¹' {true} := by ext ω; simp
    rw [e]; exact T.measurableSet_biInter fun f _ => meas f (measurableSet_singleton _)
  -- the layers one after the other
  have step : ∀ J : Finset (Fin d), μ.real {ω | ∀ j ∈ J, ∃ f ∈ K j, holds f ω = false} = ∏ j ∈ J, (1 - ∏ f ∈ K j, μ.real {ω | holds f ω = true}) := by
    intro J
    induction J using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      have dis : Disjoint (J.biUnion K) (K a) := (disjoint_biUnion_left _ _ _).2 fun j hj => apart fun h => ha (h ▸ hj)
      have two := ind.indepFun_finset (J.biUnion K) (K a) dis meas
      let E : Set (J.biUnion K → Bool) := {r | ∀ j ∈ J, ∃ f, ∃ h : f ∈ J.biUnion K, f ∈ K j ∧ r ⟨f, h⟩ = false}
      let G : Set (K a → Bool) := {r | ∃ f, r f = false}
      have h := two.measure_inter_preimage_eq_mul E G (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
      have eE : (fun ω (f : J.biUnion K) => holds f ω) ⁻¹' E = {ω | ∀ j ∈ J, ∃ f ∈ K j, holds f ω = false} := by
        ext ω
        exact ⟨fun h j hj => by obtain ⟨f, _, h1, h2⟩ := h j hj; exact ⟨f, h1, h2⟩, fun h j hj => by obtain ⟨f, h1, h2⟩ := h j hj; exact ⟨f, mem_biUnion.2 ⟨j, hj, h1⟩, h1, h2⟩⟩
      have eG : (fun ω (f : K a) => holds f ω) ⁻¹' G = {ω | ∀ f ∈ K a, holds f ω = true}ᶜ := by
        ext ω
        change (∃ f : K a, holds f ω = false) ↔ ¬ ∀ f ∈ K a, holds f ω = true
        push Not
        exact ⟨fun ⟨f, h⟩ => ⟨f, f.2, by simp [h]⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, by simpa using h⟩⟩
      rw [prod_insert ha, ← ih, ← p1, ← probReal_compl_eq_one_sub (m1 _), ← eE, ← eG, measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul, mul_comm, ← h]
      congr 2; ext ω
      rw [Set.mem_inter_iff, eE, eG]
      change (∀ j ∈ insert a J, _) ↔ (∀ j ∈ J, _) ∧ ¬ ∀ f ∈ K a, holds f ω = true
      rw [forall_mem_insert, and_comm]
      refine and_congr Iff.rfl ?_
      push Not
      simp
  have low : ∀ j, ∀ f ∈ K j, 1 - leak f ≤ μ.real {ω | holds f ω = true} := fun j f hf => by
    have m : MeasurableSet {ω | holds f ω = false} := meas f (measurableSet_singleton _)
    have e : {ω | holds f ω = true} = {ω | holds f ω = false}ᶜ := by ext ω; simp
    rw [e, probReal_compl_eq_one_sub m]; linarith [hl f ((each j).1 hf)]
  have sub : {ω | Harm link A B C (F.filter fun f => holds f ω = true)} ⊆ {ω | ∀ j ∈ (univ : Finset (Fin d)), ∃ f ∈ K j, holds f ω = false} := fun ω h j _ => by
    by_contra! no
    exact (each j).2 (harm_mono (fun _ _ h => h) (Subset.refl _) (fun f hf => mem_filter.2 ⟨(each j).1 hf, by simpa using no f hf⟩) h)
  refine (measureReal_mono sub (measure_ne_top _ _)).trans ((step univ).le.trans (prod_le_prod (fun j _ => ?_) fun j _ => ?_))
  · exact sub_nonneg.2 (prod_le_one (fun f _ => measureReal_nonneg) fun f _ => measureReal_le_one)
  · exact sub_le_sub_left (prod_le_prod (fun f _ => sub_nonneg.2 (l1 f)) (low j)) _

end AISafetyAtlas.Oversight.InheritedPowers
