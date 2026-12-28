module

public import AISafetyAtlas.Learning.LanguageFeedback.Dimension
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option

/-!
# What a correction is worth: finding a hidden sequence of steps

There are `L` steps with `|S|` choices each, and only the full right sequence has a reward (Example 1 of Xu et al.,
ICML 2026). What is said about an attempt decides how hard this is.

| Told | At the truth, `dimAt` | In the paper, `dim` |
|---|---|---|
| yes or no | at least `|S| ^ L - 1` (`card_le_dimAt_yesNo`) | at least that |
| the first mistake | at most `L * |S| + 1` (`dimAt_firstWrong_le`) | at least `|S| ^ (L - 1)` (`card_pow_le_dim`) |
| its correction | at most `L + 1` (`dimAt_correction_le`) | at least `|S| ^ (L - 1)` (`card_pow_le_dim`) |
| the answer | at most `1` (`dim_le_one`) | at most `1` |

Table 1 of the paper has `O(L * |S|)` and `O(L)` for its own dimension in the second and third rows. That is false
for every unbiased loss. Its proof of the second row compares with the truth only, that of the third fixes one pair of
hypotheses for the whole sequence, and the definition allows another pair for each action.

The table is for the loss that is `1` if a reply contradicts the hypothesis and `0` if not. A loss that charges only `1 / n` for a
contradiction costs a factor of at most `n` at the truth (`dimAt_firstWrong_le_of_loss`, `dimAt_correction_le_of_loss`). The factor is
real: with the loss of the paper for the place of the first mistake, `placeLoss`, the dimension is at least `L ^ 2` even at the truth
(`sq_le_dimAt_placeLoss`), and at most `L ^ 2 * (L * |S| + 1)`. The losses printed for corrections and for the answer count agreements
where they have to count disagreements.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision

universe u w

variable {S : Type u} {O : Type w} {L : ℕ}

/-! ## Finding a hidden sequence of steps -/

open Classical in
/-- **Find a hidden sequence.** An action is a full attempt, only the right one has a reward, and `say η a` is
the feedback to `a` if `η` is right. -/
@[expose] public noncomputable def steps {X : Type u} (say : X → X → O) (loss : X → O → X → ℝ) :
    Problem X X O where
  feedback η a := PMF.pure (say η a)
  reward η a := if a = η then 1 else 0
  loss := loss

open Classical in
/-- The loss that is `1` if the feedback contradicts the hypothesis and `0` if not. -/
@[expose] public noncomputable def contradicts {X : Type u} (say : X → X → O) (a : X) (o : O) (η : X) : ℝ :=
  if o = say η a then 0 else 1

/-- The number of steps before the first wrong one. -/
@[expose] public noncomputable def firstWrong (η a : Fin L → S) : ℕ :=
  sInf {l | l = L ∨ ∃ h : l < L, a ⟨l, h⟩ ≠ η ⟨l, h⟩}

open Classical in
/-- Yes or no: is all of it right? -/
@[expose] public noncomputable def yesNo {X : Type u} (η a : X) : Bool := decide (a = η)

/-- **The correction of the first mistake**: where it is, and the right step there. -/
@[expose] public noncomputable def correction (η a : Fin L → S) : ℕ × Option S :=
  (firstWrong η a, if h : firstWrong η a < L then some (η ⟨firstWrong η a, h⟩) else none)

section General

variable {X : Type u} {say : X → X → O} {loss : X → O → X → ℝ} {ε : ℝ}

public theorem steps_risk (η' a η : X) : (steps say loss).risk η' a η = loss a (say η' a) η :=
  expect_pure _ _

public theorem contradicts_unbiased : (steps say (contradicts say)).Unbiased := fun a η η' => by
  rw [steps_risk, steps_risk, contradicts, if_pos rfl, contradicts]
  split_ifs <;> norm_num

public theorem contradicts_bounded : (steps say (contradicts say)).Bounded where
  reward_mem η a := by simp only [steps]; split_ifs <;> simp
  loss_mem a o η := by simp only [steps, contradicts]; split_ifs <;> simp

/-- **Feedback that two hypotheses share does not separate them**, whatever the loss is. -/
private theorem gap_eq_zero (h : (steps say loss).Unbiased) {η η' b : X} (hs : say η b = say η' b) :
    (steps say loss).gap η η' b = 0 := by
  refine le_antisymm ?_ (Problem.gap_nonneg _ h _ _ _)
  have h1 := h b η η'
  rw [steps_risk, steps_risk, hs] at h1
  rw [Problem.gap_eq _ h, steps_risk, steps_risk]
  linarith

private theorem gap_contradicts {η η' b : X} (hs : say η b ≠ say η' b) :
    (steps say (contradicts say)).gap η η' b = 1 := by
  rw [Problem.gap_eq _ contradicts_unbiased, steps_risk, steps_risk, contradicts, contradicts,
    if_neg (Ne.symm hs), if_pos rfl, sub_zero]

/-- What independence means here: some pair agrees with all feedback so far and disagrees on the action. -/
private theorem exists_of_not_dependent {R : X → X → Prop} (hε : 0 ≤ ε) {l : List X} {a : X}
    (h : ¬ (steps say (contradicts say)).Dependent R ε l a) :
    ∃ η η', R η η' ∧ η ≠ η' ∧ (a = η ∨ a = η') ∧ ∀ b ∈ l, say η b = say η' b := by
  simp only [Problem.Dependent, not_forall, not_le] at h
  obtain ⟨η, η', hR, hsum, hr⟩ := h
  have h1 : ε < 1 ∧ η ≠ η' ∧ (a = η ∨ a = η') := by
    simp only [steps] at hr
    by_cases h1 : a = η <;> by_cases h2 : a = η'
    · rw [if_pos h1, if_pos h2, sub_self, abs_zero] at hr; linarith
    · rw [if_pos h1, if_neg h2] at hr
      exact ⟨by simpa using hr, fun h => h2 (h1.trans h), .inl h1⟩
    · rw [if_neg h1, if_pos h2] at hr
      exact ⟨by simpa using hr, fun h => h1 (h2.trans h.symm), .inr h2⟩
    · rw [if_neg h1, if_neg h2] at hr; simp at hr; linarith
  refine ⟨η, η', hR, h1.2.1, h1.2.2, fun b hb => ?_⟩
  by_contra hne
  have h2 : (1 : ℝ) ≤ (l.map ((steps say (contradicts say)).gap η η')).sum := by
    rw [← gap_contradicts hne]
    exact List.single_le_sum (fun x hx => by
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      exact Problem.gap_nonneg _ contradicts_unbiased _ _ _) _ (List.mem_map_of_mem hb)
  nlinarith [h1.1]

private theorem not_dependent {R : X → X → Prop} (hu : (steps say loss).Unbiased) (hε1 : ε < 1)
    {l : List X} {a η' : X} (hR : R a η') (hne : a ≠ η') (hs : ∀ b ∈ l, say a b = say η' b) :
    ¬ (steps say loss).Dependent R ε l a := fun h => by
  have h1 : (l.map ((steps say loss).gap a η')).sum = 0 :=
    List.sum_eq_zero fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
      exact gap_eq_zero hu (hs b hb)
  have h2 := h a η' hR (by rw [h1]; positivity)
  simp only [steps, if_pos, if_neg hne] at h2
  norm_num at h2
  linarith

/-- **A bound for every loss.** If any two attempts of one kind, by `key`, are told apart by the feedback, and a reply
that contradicts a hypothesis costs it at least `1 / n`, then the dimension at the truth is at most `n` for each kind. -/
public theorem dimAt_le_of_key {K : Type*} [Fintype K] (key : X → K) (hu : (steps say loss).Unbiased) {ηs : X}
    {n : ℕ} (hn : ∀ η b, say η b ≠ say ηs b → 1 ≤ n * (steps say loss).gap η ηs b)
    (hkey : ∀ η a b, η ≠ ηs → a = η ∨ a = ηs → key b = key a → say η b ≠ say ηs b) (hε : 0 ≤ ε) :
    (steps say loss).dimAt ηs ε ≤ (n * Fintype.card K : ℕ) := by
  classical
  refine Problem.dimFor_le_iff.2 fun ε' hε' l hl => ?_
  have hε0 := hε.trans hε'
  have h : ∀ l : List X, (steps say loss).Independent (fun _ η' => η' = ηs) ε' l →
      ∀ k, (l.map key).count k ≤ n := fun l => by
    induction l with
    | nil => simp
    | cons a l ih =>
        intro hl k
        rw [List.map_cons, List.count_cons]
        split_ifs with hk
        swap
        · exact ih hl.2 k
        obtain rfl : key a = k := by simpa using hk
        have h0 := hl.1
        simp only [Problem.Dependent, not_forall, not_le] at h0
        obtain ⟨η, η', rfl, hsum, hr⟩ := h0
        have h1 : ε' < 1 ∧ η ≠ η' ∧ (a = η ∨ a = η') := by
          simp only [steps] at hr
          by_cases h1 : a = η <;> by_cases h2 : a = η'
          · rw [if_pos h1, if_pos h2, sub_self, abs_zero] at hr; linarith
          · rw [if_pos h1, if_neg h2] at hr
            exact ⟨by simpa using hr, fun h => h2 (h1.trans h), .inl h1⟩
          · rw [if_neg h1, if_pos h2] at hr
            exact ⟨by simpa using hr, fun h => h1 (h2.trans h.symm), .inr h2⟩
          · rw [if_neg h1, if_neg h2] at hr; simp at hr; linarith
        have h2 : ∀ l : List X, (((l.map key).count (key a) : ℕ) : ℝ)
            ≤ n * (l.map ((steps say loss).gap η η')).sum := fun l => by
          induction l with
          | nil => simp
          | cons b l ihl =>
              rw [List.map_cons, List.count_cons, List.map_cons, List.sum_cons, mul_add]
              have h3 := Problem.gap_nonneg _ hu η η' b
              split_ifs with hb
              · have h4 := hn η b (hkey η a b h1.2.1 h1.2.2 (by simpa using hb))
                push_cast
                linarith
              · have h4 : (0 : ℝ) ≤ n * (steps say loss).gap η η' b := by positivity
                push_cast
                linarith
        have h3 := h2 l
        have h4 : (n : ℝ) * (l.map ((steps say loss).gap η η')).sum ≤ n * ε' ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg n)
        have h5 : ε' ^ 2 < 1 := by nlinarith [h1.1]
        have h6 : 0 < n := by
          by_contra h0
          obtain rfl : n = 0 := by omega
          have h7 := hn η a (hkey η a a h1.2.1 h1.2.2 rfl)
          norm_num at h7
        have h7 : (n : ℝ) * ε' ^ 2 < n := by
          have : (0 : ℝ) < n := by exact_mod_cast h6
          nlinarith
        have h8 : (l.map key).count (key a) < n := by exact_mod_cast (h3.trans h4).trans_lt h7
        omega
  have h1 : l.length = ∑ k, (l.map key).count k := by
    rw [← List.length_map (f := key), ← Multiset.coe_card, ← Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
    simp
  have h2 : l.length ≤ n * Fintype.card K := by
    rw [h1, mul_comm]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ n fun k _ => h l hl k
  exact_mod_cast h2

private theorem one_le_gap_contradicts {ηs : X} (η b : X) (h : say η b ≠ say ηs b) :
    (1 : ℝ) ≤ (1 : ℕ) * (steps say (contradicts say)).gap η ηs b := by
  rw [gap_contradicts h]; norm_num

/-- **If the feedback always gives the answer away, the dimension is at most one.** -/
public theorem dim_le_one (hε : 0 ≤ ε) (h : ∀ η η' b, say η b = say η' b → η = η') :
    (steps say (contradicts say)).dim ε ≤ 1 := by
  refine Problem.dimFor_le_iff.2 fun ε' hε' l hl => ?_
  match l, hl with
  | [], _ => simp
  | [_], _ => simp
  | a :: b :: l, hl =>
      obtain ⟨η, η', -, hne, -, hs⟩ := exists_of_not_dependent (hε.trans hε') hl.1
      exact absurd (h η η' b (hs b List.mem_cons_self)) hne

/-- **With yes or no, the dimension is the number of attempts, less one**, even at the truth. -/
public theorem card_le_dimAt_yesNo [Fintype X] {loss : X → Bool → X → ℝ} (hu : (steps yesNo loss).Unbiased)
    (hε1 : ε < 1) (η : X) :
    ((Fintype.card X - 1 : ℕ) : ℕ∞) ≤ (steps yesNo loss).dimAt η ε := by
  classical
  have h : ∀ l : List X, l.Nodup → η ∉ l →
      (steps yesNo loss).Independent (fun _ η' => η' = η) ε l := fun l => by
    induction l with
    | nil => exact fun _ _ => trivial
    | cons a l ih =>
        intro hl hη
        rw [List.nodup_cons] at hl
        rw [List.mem_cons, not_or] at hη
        refine ⟨not_dependent hu hε1 rfl (Ne.symm hη.1) fun b hb => ?_, ih hl.2 hη.2⟩
        have h1 : b ≠ a := fun h => hl.1 (h ▸ hb)
        have h2 : b ≠ η := fun h => hη.2 (h ▸ hb)
        simp [yesNo, h1, h2]
  have := Problem.length_le_dimFor le_rfl
    (h (Finset.univ.erase η).toList (Finset.nodup_toList _) (by simp))
  rwa [Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at this

end General

/-! ## What a correction is worth -/

public theorem firstWrong_le (η a : Fin L → S) : firstWrong η a ≤ L :=
  Nat.sInf_le (Or.inl rfl)

private theorem eq_of_lt_firstWrong {η a : Fin L → S} {l : ℕ} (h : l < L) (hl : l < firstWrong η a) :
    a ⟨l, h⟩ = η ⟨l, h⟩ := by
  by_contra hne
  exact absurd (Nat.sInf_le (s := {l | l = L ∨ ∃ h : l < L, a ⟨l, h⟩ ≠ η ⟨l, h⟩}) (Or.inr ⟨h, hne⟩))
    (not_le.2 hl)

private theorem ne_at_firstWrong {η a : Fin L → S} (h : firstWrong η a < L) :
    a ⟨_, h⟩ ≠ η ⟨_, h⟩ := by
  have h1 := Nat.sInf_mem (s := {l | l = L ∨ ∃ h : l < L, a ⟨l, h⟩ ≠ η ⟨l, h⟩}) ⟨L, Or.inl rfl⟩
  rcases h1 with h1 | ⟨h1, h2⟩
  · exact absurd h1 h.ne
  · exact h2

/-- No mistake is only in the right attempt. -/
public theorem firstWrong_eq_iff {η a : Fin L → S} : firstWrong η a = L ↔ a = η := by
  refine ⟨fun h => funext fun i => eq_of_lt_firstWrong i.2 (by rw [h]; exact i.2), fun h => ?_⟩
  by_contra hne
  exact ne_at_firstWrong (lt_of_le_of_ne (firstWrong_le η a) hne) (congrFun h _)

private theorem firstWrong_congr {η η' a : Fin L → S}
    (h : ∀ l (hl : l < L), l ≤ firstWrong η' a → η ⟨l, hl⟩ = η' ⟨l, hl⟩) :
    firstWrong η a = firstWrong η' a := by
  rcases (firstWrong_le η' a).eq_or_lt with h1 | h1
  · rw [h1, firstWrong_eq_iff]
    rw [firstWrong_eq_iff.1 h1]
    exact funext fun i => (h i i.2 (by rw [h1]; exact i.2.le)).symm
  · refine le_antisymm (Nat.sInf_le (Or.inr ⟨h1, ?_⟩)) ?_
    · rw [h _ h1 le_rfl]; exact ne_at_firstWrong h1
    · by_contra hlt
      push Not at hlt
      have h2 : firstWrong η a < L := hlt.trans h1
      apply ne_at_firstWrong h2
      rw [h _ h2 hlt.le]
      exact eq_of_lt_firstWrong h2 hlt

/-- An attempt with a correction put in. -/
@[expose] public def mend (a : Fin L → S) (o : ℕ × Option S) : Fin L → S :=
  fun i => if (i : ℕ) = o.1 then o.2.getD (a i) else a i

/-- **A corrected attempt is right for one step more.** -/
public theorem le_firstWrong_mend (η a : Fin L → S) :
    min (firstWrong η a + 1) L ≤ firstWrong η (mend a (correction η a)) := by
  have h : ∀ l (hl : l < L), l ≤ firstWrong η a → mend a (correction η a) ⟨l, hl⟩ = η ⟨l, hl⟩ := by
    intro l hl h1
    rcases h1.eq_or_lt with rfl | h1
    · simp only [mend, correction, if_true, dif_pos hl, Option.getD_some]
    · exact (if_neg h1.ne).trans (eq_of_lt_firstWrong hl h1)
  by_contra hlt
  push Not at hlt
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hlt
  exact ne_at_firstWrong h2 (h _ h2 (Nat.lt_succ_iff.1 h1))

/-- **Measured at the truth, corrections make the dimension at most `n * (L + 1)`**, for any unbiased loss that charges at
least `1 / n` for a contradiction. -/
public theorem dimAt_correction_le_of_loss {loss : (Fin L → S) → ℕ × Option S → (Fin L → S) → ℝ}
    (hu : (steps correction loss).Unbiased) {ηs : Fin L → S} {n : ℕ}
    (hn : ∀ η b, correction η b ≠ correction ηs b → 1 ≤ n * (steps correction loss).gap η ηs b)
    {ε : ℝ} (hε : 0 ≤ ε) : (steps correction loss).dimAt ηs ε ≤ (n * (L + 1) : ℕ) := by
  have h := dimAt_le_of_key (K := Fin (L + 1))
    (fun a => ⟨firstWrong ηs a, Nat.lt_succ_of_le (firstWrong_le _ _)⟩) hu hn (fun η a b hne ha hk hs => ?_) hε
  · rwa [Fintype.card_fin] at h
  simp only [Fin.mk.injEq] at hk
  have hfw : firstWrong η b = firstWrong ηs b := congrArg Prod.fst hs
  have hlt : firstWrong ηs b < L := lt_of_le_of_ne (firstWrong_le _ _) fun h => by
    have h3 := firstWrong_eq_iff.1 h
    rw [h, firstWrong_eq_iff] at hfw
    exact hne (hfw.symm.trans h3)
  have h4 := congrArg Prod.snd hs
  simp only [correction, hfw, dif_pos hlt] at h4
  rcases ha with rfl | rfl
  · have h5 : firstWrong ηs a < L := hk ▸ hlt
    apply ne_at_firstWrong h5
    simpa only [hk] using Option.some.inj h4
  · exact absurd (hk.trans (firstWrong_eq_iff.2 rfl)) hlt.ne

/-- The bound for the loss that is `1` for a contradiction: `L + 1`. -/
public theorem dimAt_correction_le {ε : ℝ} (hε : 0 ≤ ε) (ηs : Fin L → S) :
    (steps correction (contradicts correction)).dimAt ηs ε ≤ (L + 1 : ℕ) := by
  simpa only [one_mul] using dimAt_correction_le_of_loss contradicts_unbiased one_le_gap_contradicts hε

/-- **Measured at the truth, knowing only where the first mistake is makes the dimension at most
`n * (L * |S| + 1)`**, for any unbiased loss that charges at least `1 / n` for a contradiction. -/
public theorem dimAt_firstWrong_le_of_loss [Fintype S] {loss : (Fin L → S) → ℕ → (Fin L → S) → ℝ}
    (hu : (steps firstWrong loss).Unbiased) {ηs : Fin L → S} {n : ℕ}
    (hn : ∀ η b, firstWrong η b ≠ firstWrong ηs b → 1 ≤ n * (steps firstWrong loss).gap η ηs b)
    {ε : ℝ} (hε : 0 ≤ ε) : (steps firstWrong loss).dimAt ηs ε ≤ (n * (L * Fintype.card S + 1) : ℕ) := by
  classical
  have h := dimAt_le_of_key (K := Option (Fin L × S))
    (fun a => if h : firstWrong ηs a < L then some (⟨_, h⟩, a ⟨_, h⟩) else none) hu hn
    (fun η a b hne ha hkey hfw => ?_) hε
  · rwa [Fintype.card_option, Fintype.card_prod, Fintype.card_fin] at h
  have hlt : firstWrong ηs b < L := lt_of_le_of_ne (firstWrong_le _ _) fun h => by
    have h3 := firstWrong_eq_iff.1 h
    rw [h, firstWrong_eq_iff] at hfw
    exact hne (hfw.symm.trans h3)
  simp only [dif_pos hlt] at hkey
  split_ifs at hkey with h1
  have h2 := Prod.ext_iff.1 (Option.some.inj hkey)
  simp only [Fin.mk.injEq] at h2
  rcases ha with rfl | rfl
  · have h3 : firstWrong a b < L := by rw [hfw]; exact hlt
    apply ne_at_firstWrong h3
    simp only [hfw, h2.2]
    simp only [h2.1]
  · exact absurd (firstWrong_eq_iff.2 rfl) h1.ne

/-- The bound for the loss that is `1` for a contradiction: `L * |S| + 1`. -/
public theorem dimAt_firstWrong_le [Fintype S] {ε : ℝ} (hε : 0 ≤ ε) (ηs : Fin L → S) :
    (steps firstWrong (contradicts firstWrong)).dimAt ηs ε ≤ (L * Fintype.card S + 1 : ℕ) := by
  simpa only [one_mul] using dimAt_firstWrong_le_of_loss contradicts_unbiased one_le_gap_contradicts hε

/-! ## The loss of the paper for the place of the first mistake -/

/-- **The loss in appendix C.4 of the paper** for the place of the first mistake: the squared distance between the place that
was told and the place that the hypothesis expects, over `L ^ 2`. -/
@[expose] public noncomputable def placeLoss (a : Fin L → S) (o : ℕ) (η : Fin L → S) : ℝ :=
  ((o : ℝ) - firstWrong η a) ^ 2 / L ^ 2

public theorem placeLoss_unbiased : (steps (firstWrong (S := S) (L := L)) placeLoss).Unbiased := fun a η η' => by
  rw [steps_risk, steps_risk, placeLoss, placeLoss, sub_self]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
  positivity

private theorem gap_placeLoss (η η' b : Fin L → S) : (steps firstWrong placeLoss).gap η η' b
    = ((firstWrong η' b : ℝ) - firstWrong η b) ^ 2 / L ^ 2 := by
  rw [Problem.gap_eq _ placeLoss_unbiased, steps_risk, steps_risk, placeLoss, placeLoss, sub_self]
  simp

/-- With the loss of the paper the dimension at the truth is at most `L ^ 2 * (L * |S| + 1)`. -/
public theorem dimAt_placeLoss_le [Fintype S] {ε : ℝ} (hε : 0 ≤ ε) (hL : 0 < L) (ηs : Fin L → S) :
    (steps firstWrong placeLoss).dimAt ηs ε ≤ (L ^ 2 * (L * Fintype.card S + 1) : ℕ) := by
  refine dimAt_firstWrong_le_of_loss placeLoss_unbiased (fun η b h => ?_) hε
  have hL' : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  rw [gap_placeLoss, Nat.cast_pow, mul_div_cancel₀ _ hL'.ne']
  have h1 : (1 : ℤ) ≤ ((firstWrong ηs b : ℤ) - firstWrong η b) ^ 2 := by
    have : (firstWrong ηs b : ℤ) - firstWrong η b ≠ 0 := by omega
    have := Int.one_le_abs this
    nlinarith [sq_abs ((firstWrong ηs b : ℤ) - firstWrong η b)]
  exact_mod_cast h1

/-- **With the loss of the paper the dimension is at least `L ^ 2`, even at the truth**: small losses add up slowly, and one
attempt that is wrong only at the last step can be repeated. So the entry `O(L * |S|)` fails for this loss when `L` grows and `S`
stays. -/
public theorem sq_le_dimAt_placeLoss [Nontrivial S] {ε : ℝ} (hL : 0 < L)
    (hε : ε ^ 2 ≤ 1 - 1 / (L : ℝ) ^ 2) (ηs : Fin L → S) :
    ((L ^ 2 : ℕ) : ℕ∞) ≤ (steps firstWrong placeLoss).dimAt ηs ε := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
  obtain ⟨t, ht⟩ := exists_ne (ηs (Fin.last m))
  let a : Fin (m + 1) → S := Function.update ηs (Fin.last m) t
  have hne : a ≠ ηs := fun h => ht (by simpa [a] using congrFun h (Fin.last m))
  have hfw : firstWrong ηs a = m := by
    have h1 : firstWrong ηs a < m + 1 := lt_of_le_of_ne (firstWrong_le _ _) fun h => hne (firstWrong_eq_iff.1 h)
    by_contra h2
    apply ne_at_firstWrong h1
    exact Function.update_of_ne (fun h => h2 (by simpa using congrArg Fin.val h)) _ _
  have hself : firstWrong a a = m + 1 := firstWrong_eq_iff.2 rfl
  have hL' : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  set q : ℝ := 1 - 1 / ((m + 1 : ℕ) : ℝ) ^ 2 with hq
  have hq0 : 0 ≤ q := (sq_nonneg ε).trans hε
  have hq1 : q < 1 := by rw [hq]; have : 0 < 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
                         linarith
  have hgap : (steps firstWrong placeLoss).gap a ηs a = 1 / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    rw [gap_placeLoss, hfw, hself]; push_cast; ring_nf
  have h : ∀ k ≤ (m + 1) ^ 2, (steps firstWrong placeLoss).Independent (fun _ η' => η' = ηs) (√q)
      (List.replicate k a) := fun k => by
    induction k with
    | zero => exact fun _ => trivial
    | succ k ih =>
        intro hk
        refine ⟨fun hd => ?_, ih (by omega)⟩
        have h1 := hd a ηs rfl (by
          rw [List.map_replicate, List.sum_replicate, hgap, Real.sq_sqrt hq0, nsmul_eq_mul, hq,
            mul_one_div, div_le_iff₀ hL', sub_mul, one_mul, one_div, inv_mul_cancel₀ hL'.ne']
          have : ((k + 1 : ℕ) : ℝ) ≤ (((m + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk
          push_cast at this ⊢
          linarith)
        have h2 : (steps firstWrong placeLoss).reward a a - (steps firstWrong placeLoss).reward ηs a = 1 := by
          simp [steps, hne]
        rw [h2, abs_one] at h1
        exact absurd h1 (not_le.2 ((Real.sqrt_lt' one_pos).2 (by simpa using hq1)))
  have h1 := Problem.length_le_dimFor (Real.le_sqrt_of_sq_le hε) (h _ le_rfl)
  rwa [List.length_replicate] at h1

/-! ## The printed dimension does not see it -/

private theorem say_snoc {m : ℕ} {g g' : Fin m → S} (hg : g ≠ g') (s t : S) :
    firstWrong (Fin.snoc g s : Fin (m + 1) → S) (Fin.snoc g' s)
        = firstWrong (Fin.snoc g t : Fin (m + 1) → S) (Fin.snoc g' s) ∧
      correction (Fin.snoc g s : Fin (m + 1) → S) (Fin.snoc g' s)
        = correction (Fin.snoc g t : Fin (m + 1) → S) (Fin.snoc g' s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hg
  have h1 : firstWrong (Fin.snoc g t : Fin (m + 1) → S) (Fin.snoc g' s) ≤ i := by
    refine Nat.sInf_le (Or.inr ⟨by omega, ?_⟩)
    have h2 : (⟨i, by omega⟩ : Fin (m + 1)) = Fin.castSucc i := rfl
    rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact Ne.symm hi
  have h3 : ∀ l (hl : l < m + 1), l ≤ firstWrong (Fin.snoc g t : Fin (m + 1) → S) (Fin.snoc g' s) →
      (Fin.snoc g s : Fin (m + 1) → S) ⟨l, hl⟩ = (Fin.snoc g t : Fin (m + 1) → S) ⟨l, hl⟩ :=
    fun l hl hle => by
      have h2 : (⟨l, hl⟩ : Fin (m + 1)) = Fin.castSucc ⟨l, by omega⟩ := rfl
      rw [h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h4 := firstWrong_congr h3
  refine ⟨h4, ?_⟩
  have h5 : firstWrong (Fin.snoc g t : Fin (m + 1) → S) (Fin.snoc g' s) < m + 1 := by omega
  simp only [correction, h4, dif_pos h5, h3 _ h5 le_rfl]

/-- **The paper's dimension grows exponentially for corrections and for the place of the first mistake**,
whatever unbiased loss is used. Its Table 1 has `O(L)` and `O(L * |S|)`. -/
public theorem card_pow_le_dim [Fintype S] [Nontrivial S] {m : ℕ} {O : Type w}
    {say : (Fin (m + 1) → S) → (Fin (m + 1) → S) → O}
    (hsay : ∃ f : ℕ × Option S → O, say = fun η a => f (correction η a))
    {loss : (Fin (m + 1) → S) → O → (Fin (m + 1) → S) → ℝ} (hu : (steps say loss).Unbiased)
    {ε : ℝ} (hε1 : ε < 1) :
    ((Fintype.card S ^ m : ℕ) : ℕ∞) ≤ (steps say loss).dim ε := by
  classical
  obtain ⟨f, rfl⟩ := hsay
  obtain ⟨s, t, hst⟩ := exists_pair_ne S
  have h : ∀ l : List (Fin m → S), l.Nodup → (steps (fun η a => f (correction η a)) loss).Independent
      (fun _ _ => True) ε (l.map fun g => (Fin.snoc g s : Fin (m + 1) → S)) := fun l => by
    induction l with
    | nil => exact fun _ => trivial
    | cons g l ih =>
        intro hl
        rw [List.nodup_cons] at hl
        refine ⟨not_dependent hu hε1 (η' := (Fin.snoc g t : Fin (m + 1) → S)) trivial
          (fun h => hst ?_) fun b hb => ?_, ih hl.2⟩
        · simpa using congrFun h (Fin.last m)
        · obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hb
          exact congrArg f (say_snoc (fun h => hl.1 (by rw [h]; exact hg')) s t).2
  have := Problem.length_le_dimFor le_rfl (h Finset.univ.toList (Finset.nodup_toList _))
  rwa [List.length_map, Finset.length_toList, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin] at this

end AISafetyAtlas.Learning.LanguageFeedback
