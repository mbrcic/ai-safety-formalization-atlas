module

public import AISafetyAtlas.Goodhart.TestTimeScaling.FiniteLevels

/-!
# How often the accuracy curve can turn

Accuracy under best of `N`, for a score with finitely many levels, turns at most as often as
reliability turns along the levels.

* `SignAlternation c l` -- along the increasing list of indices `l`, the values of `c` are nonzero
  and alternate in sign.
* `signChanges k c` -- the number of sign changes in `c 0, …, c (k - 1)`, zeros ignored: one less
  than the length of the longest alternation.
* `SignAlternation.exists_of_expSum` -- the discrete rule of signs. If `N ↦ ∑ j < k, c j * x j ^ N`
  with `0 < x 0 < ⋯ < x (k - 1)` alternates in sign along a list of at least two draws, then `c`
  alternates along a list of the same length.
* `levelAcc_turns_le` -- the increments of `levelAcc` change sign at most as often as those of the
  reliability `m`.

## Provenance

M. A. Alladin, S. D. Bharata and N. Rajput, *When Does More Sampling Hurt? The Shape of Best-of-N
Accuracy under an Imperfect Verifier*, preprint, 2026, doi:10.5281/zenodo.24727509, Theorem 1.
Print extends the increment to a real variable and uses Laguerre's rule of signs, by Rolle's
theorem. The proof here stays on the integers: in place of the derivative it takes the difference
`g (N + 1) - ρ * g N`, with `ρ` between the two rates where the coefficients first change sign. That
removes one sign change from the coefficients and at most one from the values.
-/

open Set

namespace AISafetyAtlas.Goodhart.TestTimeScaling

/-! ## Alternations -/

/-- The values of `c` alternate in sign along the increasing list of indices `l`. -/
@[expose] public def SignAlternation (c : ℕ → ℝ) (l : List ℕ) : Prop :=
  l.IsChain fun i j => i < j ∧ c i * c j < 0

/-- The number of sign changes in `c 0, …, c (k - 1)`, zeros ignored. -/
@[expose] public noncomputable def signChanges (k : ℕ) (c : ℕ → ℝ) : ℕ :=
  sSup {n | ∃ l, SignAlternation c l ∧ (∀ i ∈ l, i < k) ∧ l.length = n + 1}

variable {c d x : ℕ → ℝ} {k : ℕ} {l : List ℕ}

/-- Alternation depends only on the signs. -/
public theorem SignAlternation.congr (h : SignAlternation c l)
    (hcd : ∀ i ∈ l, ∃ w, 0 < w ∧ d i = c i * w) : SignAlternation d l := by
  refine List.IsChain.imp_of_mem_imp (fun i j hi hj hij => ⟨hij.1, ?_⟩) h
  obtain ⟨v, hv, h1⟩ := hcd i hi
  obtain ⟨w, hw, h2⟩ := hcd j hj
  rw [h1, h2, mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos hij.2 (mul_pos hv hw)

private theorem SignAlternation.pairwise (h : SignAlternation c l) : l.Pairwise (· < ·) :=
  (List.IsChain.imp (fun _ _ h => h.1) h).pairwise

private theorem SignAlternation.length_le (h : SignAlternation c l) (hl : ∀ i ∈ l, i < k) :
    l.length ≤ k := by
  have h1 : l.Nodup := h.pairwise.imp fun h => h.ne
  rw [← List.toFinset_card_of_nodup h1, ← Finset.card_range k]
  exact Finset.card_le_card fun i hi => Finset.mem_range.2 (hl i (List.mem_toFinset.1 hi))

private theorem signChanges_bddAbove :
    BddAbove {n | ∃ l, SignAlternation c l ∧ (∀ i ∈ l, i < k) ∧ l.length = n + 1} :=
  ⟨k, fun n ⟨l, h, hl, hn⟩ => by have := h.length_le hl; omega⟩

/-- An alternation is at most one longer than the number of sign changes. -/
public theorem SignAlternation.length_le_signChanges (h : SignAlternation c l)
    (hl : ∀ i ∈ l, i < k) : l.length ≤ signChanges k c + 1 := by
  rcases hn : l.length with _ | n
  · omega
  · exact Nat.succ_le_succ (le_csSup signChanges_bddAbove ⟨l, h, hl, hn⟩)

/-- The number of sign changes is attained. -/
public theorem exists_signAlternation (hk : 0 < k) (c : ℕ → ℝ) :
    ∃ l, SignAlternation c l ∧ (∀ i ∈ l, i < k) ∧ l.length = signChanges k c + 1 := by
  have h : {n | ∃ l, SignAlternation c l ∧ (∀ i ∈ l, i < k) ∧ l.length = n + 1}.Nonempty :=
    ⟨0, [0], List.isChain_singleton _, by simpa using hk, rfl⟩
  exact Nat.sSup_mem h signChanges_bddAbove

/-! ## The discrete rule of signs -/

/-- Between two draws where `g` has opposite signs, `g (N + 1) - ρ * g N` takes the later sign. -/
private theorem exists_diff {g : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) {a b : ℕ} (hab : a < b)
    (h : g a * g b < 0) : ∃ N, a ≤ N ∧ N < b ∧ 0 < (g (N + 1) - ρ * g N) * g b := by
  by_contra! hall
  have key : ∀ n, a ≤ n → n ≤ b → g n * g b ≤ 0 := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact fun _ => h.le
    | succ n hn ih =>
      intro hnb
      have h1 := hall n hn (by omega)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hρ.le (ih (by omega))
      nlinarith
  have hb : g b ≠ 0 := fun h0 => by simp [h0] at h
  exact absurd (key b hab.le le_rfl) (not_le.2 (mul_self_pos.2 hb))

/-- The discrete theorem of Rolle: the difference alternates along a list one shorter. -/
private theorem SignAlternation.diff {g : ℕ → ℝ} {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (l : List ℕ) (a b : ℕ), SignAlternation g (a :: b :: l) →
      ∃ N l', SignAlternation (fun N => g (N + 1) - ρ * g N) (N :: l') ∧ l'.length = l.length ∧
        a ≤ N ∧ N < b ∧ 0 < (g (N + 1) - ρ * g N) * g b
  | [], a, b, h => by
    obtain ⟨N, h1, h2, h3⟩ := exists_diff hρ (List.isChain_pair.1 h).1 (List.isChain_pair.1 h).2
    exact ⟨N, [], List.isChain_singleton _, rfl, h1, h2, h3⟩
  | e :: l, a, b, h => by
    obtain ⟨⟨hab, hg⟩, h'⟩ := List.isChain_cons_cons.1 h
    obtain ⟨N, h1, h2, h3⟩ := exists_diff hρ hab hg
    obtain ⟨M, l', h4, h5, h6, _, h8⟩ := SignAlternation.diff hρ l b e h'
    have hbe : g b * g e < 0 := (List.isChain_cons_cons.1 h').1.2
    refine ⟨N, M :: l', List.isChain_cons_cons.2 ⟨⟨by omega, ?_⟩, h4⟩, by simp [h5], h1, h2, h3⟩
    have h9 := mul_pos h3 h8
    by_contra! h0
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hbe.le (neg_nonpos.2 h0)]

private theorem exists_coeff_pos {w : ℕ → ℝ} (hw : ∀ j < k, 0 ≤ w j)
    (h : 0 < ∑ j ∈ Finset.range k, c j * w j) : ∃ j < k, 0 < c j := by
  by_contra! hall
  exact absurd h (not_lt.2 (Finset.sum_nonpos fun j hj =>
    mul_nonpos_of_nonpos_of_nonneg (hall j (Finset.mem_range.1 hj)) (hw j (Finset.mem_range.1 hj))))

/-- **The discrete rule of signs.** -/
public theorem SignAlternation.exists_of_expSum (hx0 : ∀ j < k, 0 < x j)
    (hx : StrictMonoOn x (Iio k)) : ∀ {n : ℕ} {c : ℕ → ℝ} {l : List ℕ},
    SignAlternation (fun N => ∑ j ∈ Finset.range k, c j * x j ^ N) l → l.length = n + 2 →
      ∃ l', SignAlternation c l' ∧ (∀ i ∈ l', i < k) ∧ l'.length = n + 2 := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro c l h hl
    obtain ⟨a, b, l, rfl⟩ : ∃ a b l', l = a :: b :: l' := by
      rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at hl ⊢
    set g : ℕ → ℝ := fun N => ∑ j ∈ Finset.range k, c j * x j ^ N with hg
    have hab : g a * g b < 0 := (List.isChain_cons_cons.1 h).1.2
    -- the coefficients take both signs
    have hpow : ∀ N, ∀ j < k, 0 ≤ x j ^ N := fun N j hj => pow_nonneg (hx0 j hj).le N
    have hneg : ∀ N, g N < 0 → ∃ j < k, c j < 0 := fun N hN => by
      obtain ⟨j, hj, h⟩ := exists_coeff_pos (c := fun j => -c j) (hpow N) (by
        simpa only [neg_mul, Finset.sum_neg_distrib, Left.neg_pos_iff] using hN)
      exact ⟨j, hj, neg_pos.1 h⟩
    have hex : ∃ q, q < k ∧ ∃ p < q, c p * c q < 0 := by
      obtain ⟨⟨i, hi, hi'⟩, ⟨j, hj, hj'⟩⟩ : (∃ i < k, 0 < c i) ∧ ∃ j < k, c j < 0 := by
        rcases mul_neg_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨exists_coeff_pos (hpow a) h1, hneg b h2⟩
        · exact ⟨exists_coeff_pos (hpow b) h2, hneg a h1⟩
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact ⟨j, hj, i, hij, mul_neg_of_pos_of_neg hi' hj'⟩
      · exact absurd hi' hj'.not_gt
      · exact ⟨i, hi, j, hij, mul_neg_of_neg_of_pos hj' hi'⟩
    classical
    obtain ⟨hq, p, hpq, hc⟩ := Nat.find_spec hex
    have hmin : ∀ j < Nat.find hex, c j * c (Nat.find hex) ≤ 0 := fun j hj => by
      by_contra! h1
      have h2 : c p * c j < 0 := by
        by_contra! h3
        have hs : 0 < c (Nat.find hex) * c (Nat.find hex) :=
          mul_self_pos.2 fun h0 => by simp [h0] at h1
        nlinarith [mul_neg_of_neg_of_pos hc h1, mul_nonneg h3 hs.le]
      rcases lt_trichotomy p j with h3 | rfl | h3
      · exact Nat.find_min hex hj ⟨by omega, p, h3, h2⟩
      · exact absurd h2 (not_lt.2 (mul_self_nonneg _))
      · exact Nat.find_min hex hpq ⟨by omega, j, h3, by rwa [mul_comm]⟩
    generalize Nat.find hex = q at hq hpq hc hmin
  · exact ⟨[p, q], List.isChain_pair.2 ⟨hpq, hc⟩, by simp; omega, rfl⟩
  · -- a rate between the levels `q - 1` and `q`
    have hq1 : x (q - 1) < x q := hx (mem_Iio.2 (by omega)) (mem_Iio.2 hq) (by omega)
    set ρ := (x (q - 1) + x q) / 2
    have hρ : 0 < ρ := by have := hx0 (q - 1) (by omega); have := hx0 q hq; positivity
    have hlow : ∀ j < q, x j - ρ < 0 := fun j hj => by
      have : x j ≤ x (q - 1) := hx.monotoneOn (mem_Iio.2 (by omega)) (mem_Iio.2 (by omega))
        (by omega)
      simp only [ρ]; linarith
    have hhigh : ∀ j, q ≤ j → j < k → 0 < x j - ρ := fun j hj hjk => by
      have : x q ≤ x j := hx.monotoneOn (mem_Iio.2 hq) (mem_Iio.2 hjk) hj
      simp only [ρ]; linarith
    obtain ⟨N, l₁, h1, h2, -⟩ := SignAlternation.diff hρ l a b h
    have hdiff : (fun N => g (N + 1) - ρ * g N) =
        fun N => ∑ j ∈ Finset.range k, (c j * (x j - ρ)) * x j ^ N := by
      funext N
      rw [hg, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hdiff] at h1
    obtain ⟨l₂, h3, h4, h5⟩ := ih h1 (by simp at hl ⊢; omega)
    obtain ⟨s, t, l₃, rfl⟩ : ∃ s t l', l₂ = s :: t :: l' := by
      rcases l₂ with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp at h5 ⊢
    obtain ⟨⟨hst, h6⟩, h7⟩ := List.isChain_cons_cons.1 h3
    have hsk := h4 s (by simp)
    have htk := h4 t (by simp)
    -- the signs of the new coefficients below and above `q`
    have hbelow : ∀ j < q, 0 ≤ c j * (x j - ρ) * c q := fun j hj => by
      have := mul_nonneg_of_nonpos_of_nonpos (hmin j hj) (hlow j hj).le
      linarith [mul_right_comm (c j) (x j - ρ) (c q)]
    have hcq : 0 < c q * c q := mul_self_pos.2 fun h0 => by simp [h0] at hc
    have hqt : q ≤ t := by
      by_contra! ht
      have := mul_nonneg (hbelow s (hst.trans ht)) (hbelow t ht)
      nlinarith [mul_neg_of_neg_of_pos h6 hcq]
    have hsorted : ∀ i ∈ t :: l₃, t ≤ i := fun i hi => by
      rcases List.mem_cons.1 hi with rfl | hi
      · exact le_rfl
      · exact (List.rel_of_pairwise_cons (SignAlternation.pairwise h7) hi).le
    have h8 : SignAlternation c (t :: l₃) := SignAlternation.congr h7 fun i hi =>
      have hi' := hhigh i (hqt.trans (hsorted i hi)) (h4 i (List.mem_cons_of_mem _ hi))
      ⟨(x i - ρ)⁻¹, inv_pos.2 hi', (mul_inv_cancel_right₀ hi'.ne' _).symm⟩
    have hmem : ∀ i ∈ t :: l₃, i < k := fun i hi => h4 i (List.mem_cons_of_mem _ hi)
    have hlen : (t :: l₃).length = n + 1 := by simpa using h5
    have ht0 : 0 < x t - ρ := hhigh t hqt htk
    rcases lt_or_ge s q with hsq | hsq
    · -- the first alternation lies below `q`: put `p, q` before the rest
      have h9 : c q * c t < 0 := by
        have h10 := hbelow s hsq
        by_contra! h0
        have := mul_nonneg h10 (mul_nonneg h0 ht0.le)
        nlinarith [mul_neg_of_neg_of_pos h6 hcq]
      have hqt' : q < t := lt_of_le_of_ne hqt fun h => by
        subst h; exact absurd h9 (not_lt.2 (mul_self_nonneg _))
      refine ⟨p :: q :: t :: l₃, List.isChain_cons_cons.2 ⟨⟨hpq, hc⟩,
        List.isChain_cons_cons.2 ⟨⟨hqt', h9⟩, h8⟩⟩, ?_, by simp at hlen ⊢; omega⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · omega
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hq
      · exact hmem i hi
    · -- otherwise put `p` or `q` before the whole list
      have hs0 := hhigh s hsq hsk
      have hst' : c s * c t < 0 := by
        by_contra! h0
        have := mul_nonneg h0 (mul_pos hs0 ht0).le
        nlinarith
      have h9 : SignAlternation c (s :: t :: l₃) := List.isChain_cons_cons.2 ⟨⟨hst, hst'⟩, h8⟩
      have hcs : c s ≠ 0 := fun h0 => by simp [h0] at hst'
      have hout : ∀ r, r < s → r < k → c r * c s < 0 → ∃ l', SignAlternation c l' ∧
          (∀ i ∈ l', i < k) ∧ l'.length = n + 1 + 2 := fun r hrs hrk hr => by
        refine ⟨r :: s :: t :: l₃, List.isChain_cons_cons.2 ⟨⟨hrs, hr⟩, h9⟩, ?_,
          by simp at hlen ⊢; omega⟩
        intro i hi
        rcases List.mem_cons.1 hi with rfl | hi
        · exact hrk
        · exact h4 i hi
      by_cases hp : c p * c s < 0
      · exact hout p (by omega) (by omega) hp
      · have h10 : c q * c s < 0 := by
          by_contra! h0
          have h11 := mul_nonneg (not_lt.1 hp) h0
          nlinarith [mul_neg_of_neg_of_pos hc (mul_self_pos.2 hcs)]
        refine hout q (lt_of_le_of_ne hsq fun h => ?_) hq h10
        subst h; exact absurd h10 (not_lt.2 (mul_self_nonneg _))

/-! ## The accuracy curve -/

/-- **Accuracy turns at most as often as reliability.** Along any draws `N ≥ 1` where the increments
of accuracy alternate in sign, the number of alternations is at most the number of sign changes of
the increments of reliability along the levels. Theorem 1. -/
public theorem levelAcc_turns_le {m F : ℕ → ℝ} (hF : IsLevelCDF k F) (hl : ∀ N ∈ l, 1 ≤ N)
    (h : SignAlternation (fun N => levelAcc k m F (N + 1) - levelAcc k m F N) l) :
    l.length ≤ signChanges k (fun j => m (j + 1) - m j) + 1 := by
  rcases hn : l.length with _ | _ | n
  · omega
  · omega
  have h1 : SignAlternation (fun N => ∑ j ∈ Finset.range k,
      ((m (j + 1) - m j) * (1 - F (j + 1))) * F (j + 1) ^ N) l :=
    h.congr fun N hN => ⟨1, one_pos, by
      rw [mul_one, levelAcc_succ_sub hF (hl N hN), levelGain]
      exact Finset.sum_congr rfl fun j _ => by ring⟩
  obtain ⟨l', h2, h3, h4⟩ := SignAlternation.exists_of_expSum (x := fun j => F (j + 1))
    (fun j hj => hF.pos hj.le)
    (fun i hi j hj hij => hF.strictMonoOn (mem_Iic.2 (by have := mem_Iio.1 hi; omega))
      (mem_Iic.2 (by have := mem_Iio.1 hj; omega)) (by omega)) h1 hn
  rw [← h4]
  refine SignAlternation.length_le_signChanges (h2.congr fun j hj => ?_) h3
  have h5 := sub_pos.2 (hF.lt_one (h3 j hj))
  exact ⟨(1 - F (j + 1))⁻¹, inv_pos.2 h5, (mul_inv_cancel_right₀ h5.ne' _).symm⟩

end AISafetyAtlas.Goodhart.TestTimeScaling
