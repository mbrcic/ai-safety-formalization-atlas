module

public import AISafetyAtlas.Learning.LanguageFeedback.Problem
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Analysis.Real.Sqrt

/-!
# Learning from language feedback: how much a reply can teach

An agent acts, and gets a reply in words instead of a reward. It has a set of hypotheses about what is right, and a
loss that says how badly a hypothesis fits a reply. The setting is that of Xu, Nie, Zheng, Modi, Swaminathan and
Cheng, *Formalizing Learning from Language Feedback with Provable Guarantees* (ICML 2026).

| Declaration | In the paper |
|---|---|
| `Problem`, `Problem.Unbiased`, `Problem.Bounded` | sections 2.2 and 2.3, Assumptions 2 and 3 |
| `Problem.dim` | the transfer eluder dimension, Definitions 2 and 3 |
| `Problem.dimAt` | **not in the paper**: the same, comparing only with the true hypothesis |
| `Problem.dim_scaled_le_eluderDim` | Proposition 1, if the condition of Definition 5 holds for every hypothesis |
| `Problem.card_surprises_le`, `Problem.sum_errors_le` | the counting in Proposition 3 and Lemma 2, repaired |

`dimAt` is at most `dim` (`dimAt_le_dim`), and the proofs need no more than `dimAt`. The difference matters:
`AISafetyAtlas.Learning.LanguageFeedback.Steps` has feedback for which one is `L + 1` and the other exponential in `L`.

Hypotheses, actions and replies may be of any type. No AI-system bridge is asserted.
-/

namespace AISafetyAtlas.Learning.LanguageFeedback

open AISafetyAtlas.Decision

universe u v w

variable {H : Type u} {A : Type v} {O : Type w}

namespace Problem

variable (P : Problem H A O)

/-- The expected loss of `η` on action `a` if `η'` is true. -/
@[expose] public noncomputable def risk (η' : H) (a : A) (η : H) : ℝ :=
  expect (P.feedback η' a) fun o => P.loss a o η

/-- **How much worse `η` fits than the best hypothesis**, on action `a`, if `η'` is true. -/
@[expose] public noncomputable def gap (η η' : H) (a : A) : ℝ :=
  P.risk η' a η - ⨅ η'', P.risk η' a η''

/-- **Unbiased feedback** (Assumption 3): the true hypothesis has the least expected loss. -/
@[expose] public def Unbiased : Prop :=
  ∀ a η η', P.risk η a η ≤ P.risk η a η'

/-- Rewards and losses are between `0` and `1`. -/
public structure Bounded : Prop where
  reward_mem : ∀ η a, P.reward η a ∈ Set.Icc (0 : ℝ) 1
  loss_mem : ∀ a o η, P.loss a o η ∈ Set.Icc (0 : ℝ) 1

/-- With unbiased feedback the gap is measured from the true hypothesis. -/
public theorem gap_eq (hP : P.Unbiased) (η η' : H) (a : A) :
    P.gap η η' a = P.risk η' a η - P.risk η' a η' := by
  have : Nonempty H := ⟨η'⟩
  have h : ⨅ η'', P.risk η' a η'' = P.risk η' a η' :=
    le_antisymm (ciInf_le ⟨P.risk η' a η', by rintro _ ⟨x, rfl⟩; exact hP a η' x⟩ η')
      (le_ciInf fun x => hP a η' x)
  rw [gap, h]

public theorem gap_nonneg (hP : P.Unbiased) (η η' : H) (a : A) : 0 ≤ P.gap η η' a := by
  rw [P.gap_eq hP]; exact sub_nonneg.2 (hP a η' η)

/-! ## The transfer eluder dimension -/

/-- **`a` is `ε`-transfer dependent on `l`, for the pairs in `R`.** Definition 2 of the paper has all pairs. -/
@[expose] public def Dependent (R : H → H → Prop) (ε : ℝ) (l : List A) (a : A) : Prop :=
  ∀ η η', R η η' → (l.map (P.gap η η')).sum ≤ ε ^ 2 → |P.reward η a - P.reward η' a| ≤ ε

/-- **Each action is independent of those before it.** The newest action is first in the list. -/
@[expose] public def Independent (R : H → H → Prop) (ε : ℝ) : List A → Prop
  | [] => True
  | a :: l => ¬ P.Dependent R ε l a ∧ Independent R ε l

/-- The longest sequence of actions that, at some scale at least `ε`, are independent of those before. -/
@[expose] public noncomputable def dimFor (R : H → H → Prop) (ε : ℝ) : ℕ∞ :=
  ⨆ (ε' : ℝ) (_ : ε ≤ ε') (l : List A) (_ : P.Independent R ε' l), (l.length : ℕ∞)

/-- **The transfer eluder dimension** (Definition 3). -/
@[expose] public noncomputable def dim (ε : ℝ) : ℕ∞ :=
  P.dimFor (fun _ _ => True) ε

/-- **The transfer eluder dimension at the truth**: only the true hypothesis is compared with others. -/
@[expose] public noncomputable def dimAt (η : H) (ε : ℝ) : ℕ∞ :=
  P.dimFor (fun _ η' => η' = η) ε

variable {P} {R R' : H → H → Prop} {ε ε' : ℝ}

public theorem dimFor_le_iff {n : ℕ∞} :
    P.dimFor R ε ≤ n ↔ ∀ ε', ε ≤ ε' → ∀ l, P.Independent R ε' l → (l.length : ℕ∞) ≤ n := by
  simp only [dimFor, iSup_le_iff]

public theorem length_le_dimFor {l : List A} (hε : ε ≤ ε') (h : P.Independent R ε' l) :
    (l.length : ℕ∞) ≤ P.dimFor R ε :=
  dimFor_le_iff.1 le_rfl ε' hε l h

private theorem independent_mono (hR : ∀ η η', R η η' → R' η η') {l : List A}
    (h : P.Independent R ε l) : P.Independent R' ε l := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨fun hd => h.1 fun η η' hr => hd η η' (hR η η' hr), ih h.2⟩

/-- Fewer pairs to compare, smaller dimension. -/
public theorem dimFor_mono (hR : ∀ η η', R η η' → R' η η') : P.dimFor R ε ≤ P.dimFor R' ε :=
  dimFor_le_iff.2 fun _ hε _ h => length_le_dimFor hε (independent_mono hR h)

/-- **The dimension at the truth is at most the printed one.** -/
public theorem dimAt_le_dim (η : H) : P.dimAt η ε ≤ P.dim ε :=
  dimFor_mono fun _ _ _ => trivial

/-- A coarser scale has a smaller dimension. -/
public theorem dimFor_anti (h : ε ≤ ε') : P.dimFor R ε' ≤ P.dimFor R ε :=
  dimFor_le_iff.2 fun _ hε _ hl => length_le_dimFor (h.trans hε) hl

/-! ## Feedback that tells rewards apart is no harder than reward -/

variable (P) in
/-- The problem with its loss multiplied by `c`. -/
@[expose] public def scaled (c : ℝ) : Problem H A O :=
  { P with loss := fun a o η => c * P.loss a o η }

/-- The gap is multiplied too. -/
public theorem gap_scaled {c : ℝ} (hc : 0 ≤ c) (η η' : H) (a : A) :
    (P.scaled c).gap η η' a = c * P.gap η η' a := by
  have h : ∀ η, (P.scaled c).risk η' a η = c * P.risk η' a η := fun η => by
    rw [risk, risk, expect, expect, ← tsum_mul_left]
    exact tsum_congr fun o => by simp only [scaled]; ring
  rw [gap, gap, mul_sub, h, Real.mul_iInf_of_nonneg hc]
  simp only [h]

variable (P) in
/-- **Discriminative feedback** (Definition 5): a difference in reward shows in the loss. -/
@[expose] public def Discriminative (c : ℝ) : Prop :=
  ∀ η η' a, (P.reward η a - P.reward η' a) ^ 2 ≤ c * P.gap η' η a

variable (P) in
/-- Each action is independent of those before it, if rewards are observed (Definition 4). -/
@[expose] public def EluderIndependent (ε : ℝ) : List A → Prop
  | [] => True
  | a :: l => (∃ η η', (l.map fun b => (P.reward η b - P.reward η' b) ^ 2).sum ≤ ε ^ 2 ∧
      ε < |P.reward η a - P.reward η' a|) ∧ EluderIndependent ε l

variable (P) in
/-- **The eluder dimension** of the rewards, after Russo and Van Roy. -/
@[expose] public noncomputable def eluderDim (ε : ℝ) : ℕ∞ :=
  ⨆ (ε' : ℝ) (_ : ε ≤ ε') (l : List A) (_ : P.EluderIndependent ε' l), (l.length : ℕ∞)

/-- **Proposition 1**: with discriminative feedback the transfer eluder dimension is at most the eluder
dimension of the rewards. -/
public theorem dim_scaled_le_eluderDim {c : ℝ} (hc : 0 ≤ c) (h : P.Discriminative c) :
    (P.scaled c).dim ε ≤ P.eluderDim ε := by
  refine dimFor_le_iff.2 fun ε' hε l hl => ?_
  have h1 : P.EluderIndependent ε' l := by
    induction l with
    | nil => trivial
    | cons a l ih =>
        refine ⟨?_, ih hl.2⟩
        have h2 := hl.1
        simp only [Dependent, not_forall, not_le] at h2
        obtain ⟨η, η', -, h3, h4⟩ := h2
        refine ⟨η, η', le_trans (List.sum_le_sum fun b _ => ?_) h3, h4⟩
        rw [gap_scaled hc, ← sq_abs, abs_sub_comm, sq_abs]
        exact h η' η b
  exact le_iSup₂_of_le ε' hε (le_iSup₂_of_le l h1 le_rfl)

/-! ## How often a wrong hypothesis can surprise -/

/-- Put the surprising times into `K` bins of independent actions. -/
private theorem exists_bins (hP : P.Unbiased) {a : ℕ → A} {η : ℕ → H} {ηs : H} {x B : ℝ} {K T : ℕ}
    (hR : ∀ t < T, R (η t) ηs) (hK : B ≤ K * x ^ 2) (hK0 : 0 < K)
    (hgap : ∀ t < T, ∑ s ∈ Finset.range t, P.gap (η t) ηs (a s) ≤ B) (n : ℕ) (hn : n ≤ T) :
    ∃ b : Fin K → List A, (∀ i, P.Independent R x (b i)) ∧
      ∑ i, (b i).length
        = ((Finset.range n).filter fun t => x < |P.reward (η t) (a t) - P.reward ηs (a t)|).card ∧
      ∀ θ, ∑ i, ((b i).map (P.gap θ ηs)).sum ≤ ∑ s ∈ Finset.range n, P.gap θ ηs (a s) := by
  induction n with
  | zero => exact ⟨fun _ => [], fun _ => trivial, by simp, fun θ => by simp⟩
  | succ n ih =>
      obtain ⟨b, h1, h2, h3⟩ := ih (by omega)
      by_cases hx : x < |P.reward (η n) (a n) - P.reward ηs (a n)|
      · obtain ⟨i, hi⟩ : ∃ i, ¬ P.Dependent R x (b i) (a n) := by
          by_contra hcon
          push Not at hcon
          have h4 : ∀ i, x ^ 2 < ((b i).map (P.gap (η n) ηs)).sum := fun i => by
            by_contra hle
            exact absurd (hcon i _ _ (hR n (by omega)) (not_lt.1 hle)) (not_le.2 hx)
          have h5 : (K : ℝ) * x ^ 2 < ∑ i, ((b i).map (P.gap (η n) ηs)).sum := by
            have : Nonempty (Fin K) := ⟨⟨0, hK0⟩⟩
            calc (K : ℝ) * x ^ 2 = ∑ _i : Fin K, x ^ 2 := by simp
              _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => h4 i
          linarith [h3 (η n), hgap n (by omega)]
        refine ⟨Function.update b i (a n :: b i), fun j => ?_, ?_, fun θ => ?_⟩
        · rcases eq_or_ne j i with rfl | hj
          · rw [Function.update_self]; exact ⟨hi, h1 j⟩
          · rw [Function.update_of_ne hj]; exact h1 j
        · rw [Finset.range_add_one, Finset.filter_insert, if_pos hx,
            Finset.card_insert_of_notMem (by simp), ← h2,
            ← Finset.add_sum_erase _ (fun j => (Function.update b i (a n :: b i) j).length)
              (Finset.mem_univ i),
            ← Finset.add_sum_erase _ (fun j => (b j).length) (Finset.mem_univ i),
            Function.update_self, List.length_cons,
            Finset.sum_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
          omega
        · rw [Finset.sum_range_succ, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            Function.update_self, List.map_cons, List.sum_cons,
            Finset.sum_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
          have := h3 θ
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at this
          linarith
      · refine ⟨b, h1, ?_, fun θ => (h3 θ).trans ?_⟩
        · rw [h2, Finset.range_add_one, Finset.filter_insert, if_neg hx]
        · rw [Finset.sum_range_succ]
          linarith [P.gap_nonneg hP θ ηs (a n)]

/-- **How often a hypothesis that still fits can be wrong by more than `x`.** -/
public theorem card_surprises_le (hP : P.Unbiased) {a : ℕ → A} {η : ℕ → H} {ηs : H} {x B : ℝ}
    {T d : ℕ} (hx : 0 < x) (hB : 0 ≤ B) (hR : ∀ t < T, R (η t) ηs) (hd : P.dimFor R x ≤ d)
    (hgap : ∀ t < T, ∑ s ∈ Finset.range t, P.gap (η t) ηs (a s) ≤ B) :
    (((Finset.range T).filter fun t => x < |P.reward (η t) (a t) - P.reward ηs (a t)|).card : ℝ)
      ≤ (B / x ^ 2 + 1) * d := by
  set K := ⌊B / x ^ 2⌋₊ + 1
  have hx2 : 0 < x ^ 2 := by positivity
  have hK : B ≤ K * x ^ 2 := by
    rw [← div_le_iff₀ hx2]; push_cast [K]; exact (Nat.lt_floor_add_one _).le
  obtain ⟨b, h1, h2, -⟩ := exists_bins hP hR hK (Nat.succ_pos _) hgap T le_rfl
  rw [← h2]
  have h3 : ∑ i, (b i).length ≤ K * d := by
    calc ∑ i, (b i).length ≤ ∑ _i : Fin K, d :=
          Finset.sum_le_sum fun i _ => by exact_mod_cast (length_le_dimFor le_rfl (h1 i)).trans hd
      _ = K * d := by simp
  calc ((∑ i, (b i).length : ℕ) : ℝ) ≤ K * d := by exact_mod_cast h3
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg d)
        push_cast [K]
        linarith [Nat.floor_le (div_nonneg hB hx2.le)]

/-- Values that are rarely large have a small sum. -/
private theorem sum_le_of_card_le {ι : Type*} [DecidableEq ι] {w : ι → ℝ} {c : ℝ} {d : ℕ}
    (hε : 0 < ε) (hc : 0 ≤ c) (S : Finset ι) (hw1 : ∀ t ∈ S, w t ≤ 1) (hwε : ∀ t ∈ S, ε < w t)
    (h : ∀ x, ε ≤ x → ((S.filter fun t => x < w t).card : ℝ) ≤ c / x ^ 2 + d) :
    ∑ t ∈ S, w t ≤ min (d : ℝ) S.card + 2 * √(c * S.card) := by
  suffices hs : ∑ t ∈ S, w t ≤ min (d : ℝ) S.card + 2 * √(c * (S.card - d : ℕ)) by
    refine hs.trans (by gcongr; omega)
  induction hn : S.card generalizing S with
  | zero => simp [Finset.card_eq_zero.1 hn]
  | succ n ih =>
      rcases le_or_gt (n + 1) d with hd | hd
      · have h1 : ∑ t ∈ S, w t ≤ S.card := by
          simpa using Finset.sum_le_card_nsmul S w 1 hw1
        rw [hn] at h1
        rw [min_eq_right (by exact_mod_cast hd)]
        exact h1.trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨t₀, ht₀, hmin⟩ := S.exists_min_image w (Finset.card_pos.1 (by omega))
        have hsub : S.erase t₀ ⊆ S := Finset.erase_subset _ _
        have h1 := ih (S.erase t₀) (fun t ht => hw1 t (hsub ht)) (fun t ht => hwε t (hsub ht))
          (fun x hx => le_trans (by gcongr) (h x hx)) (by rw [Finset.card_erase_of_mem ht₀, hn]; rfl)
        have hm : 0 < w t₀ := hε.trans (hwε t₀ ht₀)
        set j : ℕ := n - d with hj
        have hj1 : n + 1 - d = j + 1 := by omega
        have h2 : ((j : ℝ) + 1) * w t₀ ^ 2 ≤ c := by
          have h3 : ∀ x, ε ≤ x → x < w t₀ → ((j : ℝ) + 1) * x ^ 2 ≤ c := fun x hx hxw => by
            have h4 := h x hx
            rw [Finset.filter_true_of_mem fun t ht => hxw.trans_le (hmin t ht), hn] at h4
            have hx2 : 0 < x ^ 2 := by have := hε.trans_le hx; positivity
            have h5 : ((n + 1 : ℕ) : ℝ) = j + 1 + d := by
              have : n + 1 = j + 1 + d := by omega
              exact_mod_cast this
            rw [← le_div_iff₀ hx2]; linarith
          have hcont : Filter.Tendsto (fun x : ℝ => ((j : ℝ) + 1) * x ^ 2)
              (nhdsWithin (w t₀) (Set.Iio (w t₀))) (nhds (((j : ℝ) + 1) * w t₀ ^ 2)) :=
            Filter.Tendsto.mono_left (Continuous.tendsto (by fun_prop) _) nhdsWithin_le_nhds
          refine le_of_tendsto hcont ?_
          filter_upwards [Ioo_mem_nhdsLT (hwε t₀ ht₀)] with x hx
          exact h3 x hx.1.le hx.2
        rw [← Finset.add_sum_erase S w ht₀, hj1]
        have h6 : min (d : ℝ) (n : ℕ) ≤ min (d : ℝ) ((n + 1 : ℕ) : ℝ) := by gcongr; omega
        suffices h7 : w t₀ + 2 * √(c * (j : ℕ)) ≤ 2 * √(c * ((j + 1 : ℕ) : ℝ)) by linarith
        push_cast
        set p := √(c * (j : ℝ))
        set q := √(c * ((j : ℝ) + 1))
        have hp : p ^ 2 = c * j := Real.sq_sqrt (by positivity)
        have hq : q ^ 2 = c * (j + 1) := Real.sq_sqrt (by positivity)
        have hp0 : 0 ≤ p := Real.sqrt_nonneg _
        have hq0 : 0 ≤ q := Real.sqrt_nonneg _
        have hpq : p ≤ q := Real.sqrt_le_sqrt (by nlinarith)
        have h8 : w t₀ * q ≤ c := by
          refine le_of_sq_le_sq ?_ hc
          rw [mul_pow, hq]; nlinarith
        by_contra hcon
        push Not at hcon
        have h9 : 2 * (q - p) < w t₀ := by linarith
        have h10 : c = (q - p) * (q + p) := by nlinarith
        have hq' : 0 < q := by
          rcases hq0.eq_or_lt with h0 | h0
          · rw [← h0] at h9 hpq; nlinarith
          · exact h0
        nlinarith

/-- **The eluder argument.** At each time compare some hypothesis with the truth `ηs`. If it still fits the
past up to `B`, then the errors in the rewards of the chosen actions sum to at most
`ε * T + min d T + 2 * √(B * d * T)`. -/
public theorem sum_errors_le (hP : P.Unbiased) (hb : P.Bounded) {a : ℕ → A} {η : ℕ → H} {ηs : H}
    {B : ℝ} {T d : ℕ} (hε : 0 < ε) (hB : 0 ≤ B) (hR : ∀ t < T, R (η t) ηs) (hd : P.dimFor R ε ≤ d)
    (hgap : ∀ t < T, ∑ s ∈ Finset.range t, P.gap (η t) ηs (a s) ≤ B) :
    ∑ t ∈ Finset.range T, |P.reward (η t) (a t) - P.reward ηs (a t)|
      ≤ ε * T + min (d : ℝ) T + 2 * √(B * d * T) := by
  set w : ℕ → ℝ := fun t => |P.reward (η t) (a t) - P.reward ηs (a t)|
  have hw1 : ∀ t, w t ≤ 1 := fun t => by
    have h1 := hb.reward_mem (η t) (a t)
    have h2 := hb.reward_mem ηs (a t)
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  set S := (Finset.range T).filter fun t => ε < w t
  have hcard : S.card ≤ T := (Finset.card_filter_le _ _).trans (by simp)
  have h1 : ∑ t ∈ S, w t ≤ min (d : ℝ) S.card + 2 * √(B * d * S.card) := by
    refine sum_le_of_card_le hε (by positivity) S (fun t _ => hw1 t)
      (fun t ht => (Finset.mem_filter.1 ht).2) fun x hx => ?_
    have h2 := card_surprises_le hP (hε.trans_le hx) hB hR ((dimFor_anti hx).trans hd) hgap
    refine le_trans ?_ (h2.trans (by rw [add_mul, one_mul, div_mul_eq_mul_div]))
    gcongr
    exact Finset.filter_subset _ _
  have h2 : ∑ t ∈ (Finset.range T).filter (fun t => ¬ ε < w t), w t ≤ ε * T := by
    calc _ ≤ ((Finset.range T).filter fun t => ¬ ε < w t).card • ε :=
          Finset.sum_le_card_nsmul _ _ _ fun t ht => not_lt.1 (Finset.mem_filter.1 ht).2
      _ ≤ ε * T := by
          rw [nsmul_eq_mul, mul_comm]
          gcongr
          exact (Finset.card_filter_le _ _).trans (by simp)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T) fun t => ε < w t]
  have h3 : min (d : ℝ) S.card ≤ min (d : ℝ) T := by gcongr
  have h4 : √(B * d * S.card) ≤ √(B * d * T) := by gcongr
  linarith

end Problem

end AISafetyAtlas.Learning.LanguageFeedback
