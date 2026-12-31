module

public import AISafetyAtlas.Decision.OccupancyHistory
public import AISafetyAtlas.Goodhart.Hackability
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Finite policy sets: when a reward has an unhackable partner or a simplification

Skalse, Howe, Krasheninnikov and Krueger, *Defining and Characterizing Reward
Hacking*, NeurIPS 2022, sha256
`634ffa7ccb0225296482ef2961a38ba175bd8c1b97b998556a6bcfa7ad560210`, §5.2, read from
rendered pages 7 and 8; proofs in appendix B.2 of the arXiv version 2, sha256
`d9a8567f6d5bc9fa23754b93391b02aac7750c29240b86a89c5248b048cbe8fc`.

A policy is a point `F π` of a real vector space and a reward is a linear
functional on it. On a **finite** set of points a reward can be tilted until the
first of its strict preferences becomes a tie. The tilted reward never reverses a
preference, so the two are unhackable, and it is not equivalent to the first.

> **Theorem 2.** For any `MDP \ ℛ`, any finite set of policies `Π̂` containing at
> least two `π, π′` such that `F(π) ≠ F(π′)`, and any reward function `ℛ₁`, there
> is a non-trivial reward function `ℛ₂` such that `ℛ₁` and `ℛ₂` are unhackable but
> not equivalent.

> **Theorem 3.** … Let `E₁ … E_m` be the partition of `Π̂` where `π, π′` belong to
> the same set iff `J(π) = J(π′)`. For each such set `Eᵢ`, select a policy
> `πᵢ ∈ Eᵢ` and let `Zᵢ` be the set of vectors that is obtained by subtracting
> `F(πᵢ)` from each element of `F(Eᵢ)`. Then there is a non-trivial simplification
> of `ℛ` iff `dim(Z₁ ∪ ⋯ ∪ Z_m) ≤ dim(F(Π̂)) − 2`, where `dim(S)` is the number of
> linearly independent vectors in `S`.

> **Corollary 3.** For any finite set of policies `Π̂`, any environment, and any
> reward function `ℛ`, if `|Π̂| ≥ 2` and `J(π) ≠ J(π′)` for all `π, π′ ∈ Π̂` then
> there is a non-trivial simplification of `ℛ`.

## The printed dimension count is off by one

A reward is trivial on `Π̂` when all the values are **equal**, not when they are
zero. So `d` linearly independent vectors in `F(Π̂)` put `d − 1` conditions on a
trivial reward, and print's proofs count `d`. The visit counts of all policies have
the same sum, so `dim(F(Π̂))` is one more than the dimension of the directions in
which the points differ (`finrank_span_eq_finrank_vectorSpan_add_one`), and the
three statements hold with `3` in place of `2`:

* Theorem 3 is `exists_nontrivial_simplifiesRewards_iff`: a non-trivial
  simplification exists iff `dim(Z₁ ∪ ⋯ ∪ Z_m) ≤ dim(F(Π̂)) − 3`;
* Theorem 2 is `exists_unhackableRewards_not_equivalent_iff`: the reward `ℛ₂`
  exists iff two policies of `Π̂` have different visit counts and either `ℛ₁` is
  trivial on `Π̂` or `dim(F(Π̂)) ≥ 3`;
* Corollary 3 is `exists_nontrivial_simplifiesRewards_iff_of_injOn`: when `ℛ` ties no
  two different points, a non-trivial simplification exists iff `dim(F(Π̂)) ≥ 3`.

All three are equivalences, so the added condition is the weakest one that works.
Three policies are not enough: three points on a line fail in the same way as two.
The printed statements are refuted in
`docs/provenance/refutations/skalse-finite-policy-sets-literal.lean`, on the set of
the two deterministic policies of a one-state environment, and Theorem 3 also on
print's own two-state environment.

## Scope

The first half of the file is about any map `F` from any type of policies to any
real vector space. Then come the three statements for reward functions, once for
stationary policies and once for policies with a memory, which print allows too
(`exists_unhackable_hist_not_equivalent_iff`, `exists_nontrivial_simplifies_hist_iff`,
`exists_nontrivial_simplifies_hist_iff_of_injOn`). Wider than print is that only the
**image** `F(Π̂)` has to be finite, not `Π̂`. The necessity half of Theorem 3
(`Simplifies.finrank_tieSpan_add_two_le`) needs only that the points span a
finite-dimensional space, so it holds for infinite policy sets of every finite
environment.

## Credit

The Lean project `unrulyabstractions/lean-interp` (Apache-2.0, commit `7c9b880`)
found the failure at collinear points and proves Theorem 2 and Corollary 3 for points
that are not collinear. The proof of `exists_tilt` follows its direct tilt
argument, extended to keep a given subspace of ties, which is what Theorem 3 needs.
`audieleon/goodhart` (Apache-2.0) refutes Theorem 2 for two policies. No code is
copied from either.
-/

namespace AISafetyAtlas.Goodhart

open Module

universe u v w

variable {Pol : Type u} {V : Type v} [AddCommGroup V] [Module ℝ V]

/-! ## The directions in which policies differ -/

/-- The difference of two policies of the set is a direction of the set. -/
private theorem sub_mem_directions {Pi : Set Pol} (F : Pol → V) {π π' : Pol}
    (h : π ∈ Pi) (h' : π' ∈ Pi) : F π - F π' ∈ vectorSpan ℝ (F '' Pi) :=
  vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem F h) (Set.mem_image_of_mem F h')

/-- **A linear reward is trivial on a policy set iff it vanishes on every direction
in which the policies differ.** This is the count that print gets wrong by one: the
condition is about differences of points and not about the points. -/
public theorem trivial_iff_vectorSpan_le_ker (Pi : Set Pol) (F : Pol → V)
    (f : V →ₗ[ℝ] ℝ) :
    Trivial Pi (fun π => f (F π)) ↔ vectorSpan ℝ (F '' Pi) ≤ LinearMap.ker f := by
  constructor
  · intro h
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨π, hπ, rfl⟩, _, ⟨π', hπ', rfl⟩, rfl⟩
    simp [h π hπ π' hπ']
  · intro h π hπ π' hπ'
    have := h (sub_mem_directions F hπ hπ')
    rw [LinearMap.mem_ker, map_sub] at this
    exact sub_eq_zero.1 this

/-- A linear reward that is not trivial strictly prefers some policy to another. -/
private theorem exists_lt_of_not_trivial {Pi : Set Pol} {J : Pol → ℝ}
    (h : ¬ Trivial Pi J) : ∃ π ∈ Pi, ∃ π' ∈ Pi, J π < J π' := by
  simp only [Trivial, not_forall] at h
  obtain ⟨π, hπ, π', hπ', hne⟩ := h
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨π, hπ, π', hπ', h⟩
  · exact ⟨π', hπ', π, hπ, h⟩

/-! ## The tilt -/

/--
**Tilting a reward until the first preference becomes a tie.** Let `Z` be a space of
directions on which the reward `f` vanishes, and let the policies differ in at least
two more dimensions than `Z`. Then there is a reward `g` that also vanishes on `Z`,
is not trivial, never reverses a strict preference of `f`, and turns one of them into
a tie.

This is the step print's proofs of Theorems 2 and 3 share. Print follows a path from
`f` to `-f` that avoids the trivial rewards; here the path is a straight line from
`f` towards a reward that is nonzero on a direction outside `Z` which `f` ignores, so
no point on it is trivial.
-/
public theorem exists_tilt {Pi : Set Pol} {F : Pol → V} (hfin : (F '' Pi).Finite)
    {f : V →ₗ[ℝ] ℝ} {Z : Submodule ℝ V} (hZ : Z ≤ vectorSpan ℝ (F '' Pi))
    (hker : Z ≤ LinearMap.ker f)
    (hdim : finrank ℝ Z + 2 ≤ finrank ℝ (vectorSpan ℝ (F '' Pi)))
    (hnt : ¬ Trivial Pi (fun π => f (F π))) :
    ∃ g : V →ₗ[ℝ] ℝ, Z ≤ LinearMap.ker g ∧ ¬ Trivial Pi (fun π => g (F π)) ∧
      (∀ π ∈ Pi, ∀ π' ∈ Pi, f (F π) < f (F π') → g (F π) ≤ g (F π')) ∧
      ∃ π ∈ Pi, ∃ π' ∈ Pi, f (F π) < f (F π') ∧ g (F π) = g (F π') := by
  classical
  obtain ⟨π₀, hπ₀, π₁, hπ₁, hlt⟩ := exists_lt_of_not_trivial hnt
  set W := vectorSpan ℝ (F '' Pi) with hW
  have : Module.Finite ℝ W := Module.finite_of_finrank_pos (by omega)
  have : Module.Finite ℝ Z := Submodule.finiteDimensional_of_le hZ
  set d := F π₁ - F π₀ with hd
  have hdW : d ∈ W := sub_mem_directions F hπ₁ hπ₀
  have hfd : 0 < f d := by simp only [hd, map_sub]; linarith
  -- a direction that `f` ignores and that lies outside `Z`
  obtain ⟨w, hwW, hfw, hwZ⟩ : ∃ w ∈ W, f w = 0 ∧ w ∉ Z := by
    by_contra hcon
    push Not at hcon
    have hle : W ≤ Z ⊔ Submodule.span ℝ {d} := by
      intro v hv
      have hmem : v - (f v / f d) • d ∈ Z := by
        refine hcon _ (W.sub_mem hv (W.smul_mem _ hdW)) ?_
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfd.ne', sub_self]
      have := Submodule.add_mem_sup hmem
        (Submodule.smul_mem _ (f v / f d) (Submodule.mem_span_singleton_self d))
      simpa using this
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank Z (Submodule.span ℝ {d})
    have h3 := finrank_span_singleton (K := ℝ) (v := d) (fun h => by simp [h] at hfd)
    omega
  -- a reward that vanishes on `Z` and not at `w`, bent against `f`
  obtain ⟨φ, hφw, hφZ⟩ := Submodule.exists_le_ker_of_notMem hwZ
  set b : ℝ := -(|φ d| + 1) / f d with hb
  set h : V →ₗ[ℝ] ℝ := φ + b • f with hh
  have happ : ∀ v, h v = φ v + b * f v := fun v => by simp [hh]
  have hhw : h w ≠ 0 := by rw [happ, hfw, mul_zero, add_zero]; exact hφw
  have hhZ : Z ≤ LinearMap.ker h := fun z hz => by
    rw [LinearMap.mem_ker, happ, LinearMap.mem_ker.1 (hφZ hz), LinearMap.mem_ker.1 (hker hz)]
    ring
  have hhd : h d < 0 := by
    have : b * f d = -(|φ d| + 1) := by rw [hb]; field_simp
    rw [happ, this]
    linarith [le_abs_self (φ d)]
  -- the first preference of `f` that becomes a tie on the way
  let P : Finset (V × V) := (hfin.toFinset ×ˢ hfin.toFinset).filter
    fun p => f p.1 < f p.2 ∧ h (p.2 - p.1) < 0
  have hP : ∀ p, p ∈ P ↔ (p.1 ∈ F '' Pi ∧ p.2 ∈ F '' Pi) ∧ f p.1 < f p.2 ∧
      h (p.2 - p.1) < 0 := fun p => by
    simp only [P, Finset.mem_filter, Finset.mem_product, Set.Finite.mem_toFinset]
  let t : V × V → ℝ := fun p => (f p.2 - f p.1) / -h (p.2 - p.1)
  obtain ⟨p, hpP, hmin⟩ := Finset.exists_min_image P t
    ⟨(F π₀, F π₁), (hP _).2 ⟨⟨⟨π₀, hπ₀, rfl⟩, ⟨π₁, hπ₁, rfl⟩⟩, hlt, hhd⟩⟩
  obtain ⟨⟨⟨a, ha, hap⟩, ⟨a', ha', hap'⟩⟩, hpf, hph⟩ := (hP p).1 hpP
  have htpos : 0 < t p := div_pos (by linarith) (by linarith)
  have gapp : ∀ v, (f + t p • h) v = f v + t p * h v := fun v => by simp
  refine ⟨f + t p • h, fun z hz => ?_, fun htriv => ?_, fun π hπ π' hπ' hππ' => ?_,
    a, ha, a', ha', by rw [hap, hap']; exact hpf, ?_⟩
  · rw [LinearMap.mem_ker, gapp, LinearMap.mem_ker.1 (hker hz), LinearMap.mem_ker.1 (hhZ hz)]
    ring
  · have h0 := (trivial_iff_vectorSpan_le_ker Pi F _).1 htriv hwW
    rw [LinearMap.mem_ker, gapp, hfw, zero_add] at h0
    exact (mul_ne_zero htpos.ne' hhw) h0
  · show (f + t p • h) (F π) ≤ (f + t p • h) (F π')
    have hsub : h (F π' - F π) = h (F π') - h (F π) := map_sub h _ _
    rw [gapp, gapp]
    by_cases hneg : h (F π' - F π) < 0
    · have hle := hmin (F π, F π') ((hP _).2 ⟨⟨⟨π, hπ, rfl⟩, ⟨π', hπ', rfl⟩⟩, hππ', hneg⟩)
      have := (le_div_iff₀ (neg_pos.2 hneg)).1 hle
      simp only at this
      rw [hsub] at this
      nlinarith
    · have := mul_nonneg htpos.le (not_lt.1 hneg)
      rw [hsub] at this
      nlinarith
  · show (f + t p • h) (F a) = (f + t p • h) (F a')
    have hsub : h (p.2 - p.1) = h p.2 - h p.1 := map_sub h _ _
    have : t p * -h (p.2 - p.1) = f p.2 - f p.1 := div_mul_cancel₀ _ (by linarith)
    rw [gapp, gapp, hap, hap']
    rw [hsub] at this
    nlinarith

/--
**With only one dimension to spare there is nothing to tilt towards.** If the reward
`f` vanishes on `Z`, is not trivial, and the policies differ in at most one more
dimension than `Z`, then every reward that vanishes on `Z` is a multiple of `f` on
the directions of the policy set.
-/
public theorem exists_eq_mul_of_finrank_le {Pi : Set Pol} {F : Pol → V}
    [Module.Finite ℝ (vectorSpan ℝ (F '' Pi))]
    {f g : V →ₗ[ℝ] ℝ} {Z : Submodule ℝ V} (hZ : Z ≤ vectorSpan ℝ (F '' Pi))
    (hf : Z ≤ LinearMap.ker f) (hg : Z ≤ LinearMap.ker g)
    (hdim : finrank ℝ (vectorSpan ℝ (F '' Pi)) ≤ finrank ℝ Z + 1)
    (hnt : ¬ Trivial Pi (fun π => f (F π))) :
    ∃ c : ℝ, ∀ π ∈ Pi, ∀ π' ∈ Pi, g (F π) - g (F π') = c * (f (F π) - f (F π')) := by
  obtain ⟨π₀, hπ₀, π₁, hπ₁, hlt⟩ := exists_lt_of_not_trivial hnt
  set W := vectorSpan ℝ (F '' Pi) with hW
  have : Module.Finite ℝ Z := Submodule.finiteDimensional_of_le hZ
  set d := F π₁ - F π₀ with hd
  have hdW : d ∈ W := sub_mem_directions F hπ₁ hπ₀
  have hfd : 0 < f d := by simp only [hd, map_sub]; linarith
  have hsup : Z ⊔ Submodule.span ℝ {d} = W := by
    refine Submodule.eq_of_le_of_finrank_le
      (sup_le hZ ((Submodule.span_singleton_le_iff_mem d W).2 hdW)) ?_
    have hlt' : Z < Z ⊔ Submodule.span ℝ {d} := by
      refine lt_of_le_of_ne le_sup_left fun heq => ?_
      have hdZ : d ∈ Z := heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self d)
      exact hfd.ne' (LinearMap.mem_ker.1 (hf hdZ))
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  refine ⟨g d / f d, fun π hπ π' hπ' => ?_⟩
  have hmem : F π - F π' ∈ Z ⊔ Submodule.span ℝ {d} := hsup ▸ sub_mem_directions F hπ hπ'
  obtain ⟨z, hz, y, hy, hzy⟩ := Submodule.mem_sup.1 hmem
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [← map_sub, ← map_sub, ← hzy, map_add, map_add, LinearMap.mem_ker.1 (hf hz),
    LinearMap.mem_ker.1 (hg hz), map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

/-! ## Theorem 3 -/

/-- **The directions along which the reward already ties two policies.** It is the
span of print's `Z₁ ∪ ⋯ ∪ Z_m` (`span_image_sub_eq_tieSpan`), written without a
choice of one policy in each class. -/
@[expose] public def tieSpan (Pi : Set Pol) (F : Pol → V) (J : Pol → ℝ) : Submodule ℝ V :=
  Submodule.span ℝ {v | ∃ π ∈ Pi, ∃ π' ∈ Pi, J π = J π' ∧ v = F π - F π'}

/-- **Print's step 2**: a choice of one policy `πᵢ` in each class `Eᵢ`, as the map
that sends a policy to the chosen policy of its class. -/
public structure IsClassChoice (Pi : Set Pol) (J : Pol → ℝ) (c : Pol → Pol) : Prop where
  /-- The chosen policy is in the policy set. -/
  mem : ∀ π ∈ Pi, c π ∈ Pi
  /-- The chosen policy has the value of its class. -/
  value : ∀ π ∈ Pi, J (c π) = J π
  /-- Policies of the same class get the same chosen policy. -/
  same : ∀ π ∈ Pi, ∀ π' ∈ Pi, J π = J π' → c π = c π'

/-- Such a choice always exists. -/
public theorem exists_isClassChoice (Pi : Set Pol) (J : Pol → ℝ) :
    ∃ c : Pol → Pol, IsClassChoice Pi J c := by
  classical
  let c : Pol → Pol := fun π => if h : ∃ π' ∈ Pi, J π' = J π then h.choose else π
  have hc : ∀ π ∈ Pi, ∃ h : ∃ π' ∈ Pi, J π' = J π, c π = h.choose := fun π hπ =>
    ⟨⟨π, hπ, rfl⟩, dif_pos _⟩
  refine ⟨c, fun π hπ => ?_, fun π hπ => ?_, fun π hπ π' hπ' h => ?_⟩
  · obtain ⟨h, e⟩ := hc π hπ
    exact e ▸ h.choose_spec.1
  · obtain ⟨h, e⟩ := hc π hπ
    exact e ▸ h.choose_spec.2
  · simp only [c, h]
    rw [dif_pos ⟨π', hπ', rfl⟩, dif_pos ⟨π', hπ', rfl⟩]

/-- **Print's `Z₁ ∪ ⋯ ∪ Z_m` spans the directions of the ties**, whichever policy is
chosen in each class. -/
public theorem span_image_sub_eq_tieSpan {Pi : Set Pol} (F : Pol → V) {J : Pol → ℝ}
    {c : Pol → Pol} (hc : IsClassChoice Pi J c) :
    Submodule.span ℝ ((fun π => F π - F (c π)) '' Pi) = tieSpan Pi F J := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨π, hπ, rfl⟩
    exact Submodule.subset_span ⟨π, hπ, c π, hc.mem π hπ, (hc.value π hπ).symm, rfl⟩
  · rw [tieSpan, Submodule.span_le]
    rintro _ ⟨π, hπ, π', hπ', h, rfl⟩
    have := Submodule.sub_mem _
      (Submodule.subset_span (R := ℝ) (Set.mem_image_of_mem (fun π => F π - F (c π)) hπ))
      (Submodule.subset_span (Set.mem_image_of_mem (fun π => F π - F (c π)) hπ'))
    simpa [hc.same π hπ π' hπ' h] using this

/-- The directions of the ties are directions of the policy set. -/
public theorem tieSpan_le_vectorSpan (Pi : Set Pol) (F : Pol → V) (J : Pol → ℝ) :
    tieSpan Pi F J ≤ vectorSpan ℝ (F '' Pi) := by
  rw [tieSpan, Submodule.span_le]
  rintro _ ⟨π, hπ, π', hπ', -, rfl⟩
  exact sub_mem_directions F hπ hπ'

/-- **A linear reward keeps all the ties iff it vanishes on their directions** —
print's *equality-preserving space*. -/
public theorem tieSpan_le_ker_iff (Pi : Set Pol) (F : Pol → V) (J : Pol → ℝ)
    (g : V →ₗ[ℝ] ℝ) :
    tieSpan Pi F J ≤ LinearMap.ker g ↔
      ∀ π ∈ Pi, ∀ π' ∈ Pi, J π = J π' → g (F π) = g (F π') := by
  rw [tieSpan, Submodule.span_le]
  constructor
  · intro h π hπ π' hπ' he
    have : g (F π - F π') = 0 := h ⟨π, hπ, π', hπ', he, rfl⟩
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  · rintro h _ ⟨π, hπ, π', hπ', he, rfl⟩
    simp [h π hπ π' hπ' he]

/--
**The necessity half of Theorem 3, at any policy set.** If the reward `f` has a
non-trivial simplification `g`, the policies differ in at least two more dimensions
than the ties of `f` do. The set may be infinite; the points only have to lie in a
finite-dimensional space.
-/
public theorem Simplifies.finrank_tieSpan_add_two_le {Pi : Set Pol} {F : Pol → V}
    [Module.Finite ℝ (vectorSpan ℝ (F '' Pi))] {f g : V →ₗ[ℝ] ℝ}
    (hs : Simplifies Pi (fun π => g (F π)) (fun π => f (F π)))
    (hg : ¬ Trivial Pi (fun π => g (F π))) :
    finrank ℝ (tieSpan Pi F fun π => f (F π)) + 2 ≤ finrank ℝ (vectorSpan ℝ (F '' Pi)) := by
  by_contra hcon
  obtain ⟨-, hties, π, hπ, π', hπ', hgeq, hfne⟩ := hs
  obtain ⟨c, hc⟩ := exists_eq_mul_of_finrank_le (tieSpan_le_vectorSpan Pi F _)
    ((tieSpan_le_ker_iff Pi F (fun π => f (F π)) f).2 fun _ _ _ _ h => h)
    ((tieSpan_le_ker_iff Pi F (fun π => f (F π)) g).2 hties) (by omega)
    (fun h => hfne (h π hπ π' hπ'))
  have hc0 : c = 0 := by
    have := hc π hπ π' hπ'
    simp only at hgeq hfne
    rw [hgeq, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_right (sub_ne_zero.2 hfne)
  refine hg fun a ha a' ha' => sub_eq_zero.1 ?_
  rw [hc a ha a' ha', hc0, zero_mul]

/--
**Theorem 3 of Skalse et al., with the dimension counted correctly.** On a policy set
with finitely many points, the reward `f` has a non-trivial simplification iff the
policies differ in at least two more dimensions than the ties of `f` do.
-/
public theorem exists_nontrivial_simplifies_iff {Pi : Set Pol} {F : Pol → V}
    (hfin : (F '' Pi).Finite) (f : V →ₗ[ℝ] ℝ) :
    (∃ g : V →ₗ[ℝ] ℝ, ¬ Trivial Pi (fun π => g (F π)) ∧
        Simplifies Pi (fun π => g (F π)) (fun π => f (F π))) ↔
      finrank ℝ (tieSpan Pi F fun π => f (F π)) + 2 ≤ finrank ℝ (vectorSpan ℝ (F '' Pi)) := by
  have : Module.Finite ℝ (vectorSpan ℝ (F '' Pi)) := finiteDimensional_vectorSpan_of_finite ℝ hfin
  refine ⟨fun ⟨g, hg, hs⟩ => hs.finrank_tieSpan_add_two_le hg, fun hdim => ?_⟩
  have hnt : ¬ Trivial Pi (fun π => f (F π)) := fun h => by
    have hle : vectorSpan ℝ (F '' Pi) ≤ tieSpan Pi F fun π => f (F π) := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨_, ⟨π, hπ, rfl⟩, _, ⟨π', hπ', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨π, hπ, π', hπ', h π hπ π' hπ', rfl⟩
    have := Submodule.finiteDimensional_of_le (tieSpan_le_vectorSpan Pi F fun π => f (F π))
    have := Submodule.finrank_mono hle
    omega
  obtain ⟨g, hgZ, hg, hle, π, hπ, π', hπ', hlt, heq⟩ := exists_tilt hfin
    (tieSpan_le_vectorSpan Pi F _)
    ((tieSpan_le_ker_iff Pi F (fun π => f (F π)) f).2 fun _ _ _ _ h => h) hdim hnt
  exact ⟨g, hg, hle, (tieSpan_le_ker_iff Pi F (fun π => f (F π)) g).1 hgZ,
    π, hπ, π', hπ', heq, hlt.ne⟩

/--
**Corollary 3 of Skalse et al., with the condition it needs.** If the reward ties no
two different points, it has a non-trivial simplification iff the policies differ in
at least two dimensions, that is, iff the points are not on one line.
-/
public theorem exists_nontrivial_simplifies_iff_of_injOn {Pi : Set Pol} {F : Pol → V}
    (hfin : (F '' Pi).Finite) {f : V →ₗ[ℝ] ℝ} (hinj : Set.InjOn f (F '' Pi)) :
    (∃ g : V →ₗ[ℝ] ℝ, ¬ Trivial Pi (fun π => g (F π)) ∧
        Simplifies Pi (fun π => g (F π)) (fun π => f (F π))) ↔
      2 ≤ finrank ℝ (vectorSpan ℝ (F '' Pi)) := by
  have hbot : (tieSpan Pi F fun π => f (F π)) = ⊥ := by
    rw [tieSpan, Submodule.span_eq_bot]
    rintro _ ⟨π, hπ, π', hπ', h, rfl⟩
    exact sub_eq_zero.2 (hinj ⟨π, hπ, rfl⟩ ⟨π', hπ', rfl⟩ h)
  rw [exists_nontrivial_simplifies_iff hfin f, hbot, finrank_bot, zero_add]

/-! ## Theorem 2 -/

/--
**Theorem 2 of Skalse et al., with the condition it needs.** On a policy set with
finitely many points, the reward `f` has a non-trivial partner that is unhackable with
it and not equivalent to it iff two policies are at different points and either `f` is
trivial or the policies differ in at least two dimensions.
-/
public theorem exists_unhackable_not_equivalent_iff {Pi : Set Pol} {F : Pol → V}
    (hfin : (F '' Pi).Finite) (f : V →ₗ[ℝ] ℝ) :
    (∃ g : V →ₗ[ℝ] ℝ, ¬ Trivial Pi (fun π => g (F π)) ∧
        Unhackable Pi (fun π => f (F π)) (fun π => g (F π)) ∧
        ¬ Equivalent Pi (fun π => f (F π)) (fun π => g (F π))) ↔
      (∃ π ∈ Pi, ∃ π' ∈ Pi, F π ≠ F π') ∧
        (Trivial Pi (fun π => f (F π)) ∨ 2 ≤ finrank ℝ (vectorSpan ℝ (F '' Pi))) := by
  have : Module.Finite ℝ (vectorSpan ℝ (F '' Pi)) := finiteDimensional_vectorSpan_of_finite ℝ hfin
  constructor
  · rintro ⟨g, hg, hun, hne⟩
    refine ⟨?_, or_iff_not_imp_left.2 fun hf => ?_⟩
    · obtain ⟨π, hπ, π', hπ', hlt⟩ := exists_lt_of_not_trivial hg
      exact ⟨π, hπ, π', hπ', fun h => by simp [h] at hlt⟩
    · by_contra hcon
      obtain ⟨c, hc⟩ := exists_eq_mul_of_finrank_le (Z := ⊥) (g := g) bot_le bot_le bot_le
        (by rw [finrank_bot]; omega) hf
      have hcpos : 0 < c := by
        obtain ⟨π, hπ, π', hπ', hlt⟩ := exists_lt_of_not_trivial hg
        have h1 := hc π' hπ' π hπ
        by_contra hle
        have h2 : f (F π') < f (F π) := by
          by_contra h3
          nlinarith [mul_nonneg (neg_nonneg.2 (not_lt.1 hle)) (sub_nonneg.2 (not_lt.1 h3))]
        exact hun ⟨π', hπ', π, hπ, h2, hlt⟩
      refine hne fun π hπ π' hπ' => ?_
      have h1 := hc π' hπ' π hπ
      constructor
      · intro h
        nlinarith [mul_pos hcpos (sub_pos.2 h)]
      · intro h
        by_contra h3
        nlinarith [mul_nonneg hcpos.le (sub_nonneg.2 (not_lt.1 h3))]
  · rintro ⟨⟨π, hπ, π', hπ', hne⟩, hor⟩
    by_cases hf : Trivial Pi (fun π => f (F π))
    · obtain ⟨g, hg⟩ : ∃ g : Module.Dual ℝ V, g (F π - F π') ≠ 0 := by
        by_contra hcon
        push Not at hcon
        exact sub_ne_zero.2 hne ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 hcon)
      have hgt : ¬ Trivial Pi (fun π => g (F π)) := fun h =>
        hg (by rw [map_sub]; exact sub_eq_zero.2 (h π hπ π' hπ'))
      refine ⟨g, hgt, unhackable_of_trivial_left hf, fun heq => ?_⟩
      obtain ⟨a, ha, a', ha', hlt⟩ := exists_lt_of_not_trivial hgt
      exact ((heq a ha a' ha').2 hlt).ne (hf a ha a' ha')
    · obtain ⟨g, -, hg, hle, a, ha, a', ha', hlt, heq⟩ := exists_tilt (Z := ⊥) hfin bot_le
        bot_le (by rw [finrank_bot, zero_add]; exact hor.resolve_left hf) hf
      refine ⟨g, hg, ?_, fun h => ((h a ha a' ha').1 hlt).ne heq⟩
      rintro ⟨b, hb, b', hb', h1, h2⟩
      exact absurd (hle b hb b' hb' h1) (not_le_of_gt h2)

/-! ## Print's dimension -/

/--
**Print's `dim` is one more than the dimension of the directions.** Print writes
`dim(S)` for the number of linearly independent vectors in `S`. When some linear
functional has the same nonzero value at all the points — for visit counts it is the
sum of the coordinates — the points span one dimension more than their differences.
-/
public theorem finrank_span_eq_finrank_vectorSpan_add_one {Pi : Set Pol} {F : Pol → V}
    [Module.Finite ℝ (vectorSpan ℝ (F '' Pi))] (hne : Pi.Nonempty) {m : V →ₗ[ℝ] ℝ} {c : ℝ}
    (hc : c ≠ 0) (hm : ∀ π ∈ Pi, m (F π) = c) :
    finrank ℝ (Submodule.span ℝ (F '' Pi)) = finrank ℝ (vectorSpan ℝ (F '' Pi)) + 1 := by
  obtain ⟨π₀, hπ₀⟩ := hne
  have h0 : F π₀ ≠ 0 := fun h => hc (by rw [← hm π₀ hπ₀, h, map_zero])
  have hspan : Submodule.span ℝ (F '' Pi)
      = vectorSpan ℝ (F '' Pi) ⊔ Submodule.span ℝ {F π₀} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨π, hπ, rfl⟩
      have := Submodule.add_mem_sup (sub_mem_directions F hπ hπ₀)
        (Submodule.mem_span_singleton_self (R := ℝ) (F π₀))
      simpa using this
    · refine sup_le ?_ (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨π₀, hπ₀, rfl⟩))
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  have hker : vectorSpan ℝ (F '' Pi) ≤ LinearMap.ker m :=
    (trivial_iff_vectorSpan_le_ker Pi F m).1 fun π hπ π' hπ' => by
      simp only [hm π hπ, hm π' hπ']
  have hdisj : vectorSpan ℝ (F '' Pi) ⊓ Submodule.span ℝ {F π₀} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hx'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    have := LinearMap.mem_ker.1 (hker hx)
    rw [map_smul, hm π₀ hπ₀, smul_eq_mul] at this
    rw [(mul_eq_zero.1 this).resolve_right hc, zero_smul]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (F '' Pi))
    (Submodule.span ℝ {F π₀})
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton h0] at h1
  rw [hspan, h1]

/-! ## The three statements for reward functions of an environment -/

variable {State : Type v} {Action : Type w} [Fintype State] [Fintype Action]

/-- A reward function as a linear functional on visit counts. -/
@[expose] public def rewardFunctional (R : State → Action → ℝ) :
    (State → Action → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ s, ∑ a, R s a * x s a
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun a _ => by ring

/-- **Every linear functional on visit counts is a reward function.** -/
public theorem exists_rewardFunctional_eq (f : (State → Action → ℝ) →ₗ[ℝ] ℝ) :
    ∃ R : State → Action → ℝ, rewardFunctional R = f := by
  classical
  refine ⟨fun s a => f (Pi.single s (Pi.single a 1)), ?_⟩
  refine LinearMap.pi_ext fun s y => ?_
  have hy : (Pi.single s y : State → Action → ℝ)
      = ∑ a, y a • (Pi.single s (Pi.single a 1) : State → Action → ℝ) := by
    funext s' a'
    by_cases h : s' = s
    · subst h
      simp [Finset.sum_apply, Pi.single_apply]
    · simp [Finset.sum_apply, h]
  rw [hy, map_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, map_smul]
  congr 1
  simp [rewardFunctional, Pi.single_apply, Finset.sum_ite_eq', ite_apply, apply_ite]

/-! ### For any visit counts with a fixed sum

Print's visit counts have the same sum for every policy, with or without a memory. This is
all that the three proofs need, so they are done once. -/

section fixedSum

variable {Pi : Set Pol} {F : Pol → State → Action → ℝ} {k : ℝ}

private theorem finrank_span_of_sum (hk : k ≠ 0) (hF : ∀ π ∈ Pi, ∑ s, ∑ a, F π s a = k)
    (hne : Pi.Nonempty) :
    finrank ℝ (Submodule.span ℝ (F '' Pi)) = finrank ℝ (vectorSpan ℝ (F '' Pi)) + 1 :=
  finrank_span_eq_finrank_vectorSpan_add_one hne (m := rewardFunctional fun _ _ => 1) hk
    fun π hπ => by simpa [rewardFunctional] using hF π hπ

private theorem simplifies_iff_of_sum (hk : k ≠ 0) (hF : ∀ π ∈ Pi, ∑ s, ∑ a, F π s a = k)
    (hfin : (F '' Pi).Finite) (R : State → Action → ℝ) {c : Pol → Pol}
    (hc : IsClassChoice Pi (fun π => rewardFunctional R (F π)) c) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (fun π => rewardFunctional R₂ (F π)) ∧
        Simplifies Pi (fun π => rewardFunctional R₂ (F π)) (fun π => rewardFunctional R (F π))) ↔
      finrank ℝ (Submodule.span ℝ ((fun π => F π - F (c π)) '' Pi)) + 3
        ≤ finrank ℝ (Submodule.span ℝ (F '' Pi)) := by
  rw [span_image_sub_eq_tieSpan F hc]
  rcases Pi.eq_empty_or_nonempty with rfl | hne
  · rw [Set.image_empty, Submodule.span_empty, finrank_bot]
    simp [Trivial]
  rw [finrank_span_of_sum hk hF hne]
  have key := exists_nontrivial_simplifies_iff hfin (rewardFunctional R)
  constructor
  · rintro ⟨R₂, h₂, hs⟩
    exact Nat.succ_le_succ (key.1 ⟨rewardFunctional R₂, h₂, hs⟩)
  · intro h
    obtain ⟨g, hg, hs⟩ := key.2 (Nat.succ_le_succ_iff.1 h)
    obtain ⟨R₂, rfl⟩ := exists_rewardFunctional_eq g
    exact ⟨R₂, hg, hs⟩

private theorem simplifies_iff_of_sum_of_injOn (hk : k ≠ 0)
    (hF : ∀ π ∈ Pi, ∑ s, ∑ a, F π s a = k) (hfin : (F '' Pi).Finite) {R : State → Action → ℝ}
    (hinj : ∀ π ∈ Pi, ∀ π' ∈ Pi, rewardFunctional R (F π) = rewardFunctional R (F π') →
      F π = F π') :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (fun π => rewardFunctional R₂ (F π)) ∧
        Simplifies Pi (fun π => rewardFunctional R₂ (F π)) (fun π => rewardFunctional R (F π))) ↔
      3 ≤ finrank ℝ (Submodule.span ℝ (F '' Pi)) := by
  obtain ⟨c, hc⟩ := exists_isClassChoice Pi fun π => rewardFunctional R (F π)
  rw [simplifies_iff_of_sum hk hF hfin R hc]
  have hbot : Submodule.span ℝ ((fun π => F π - F (c π)) '' Pi) = ⊥ := by
    rw [Submodule.span_eq_bot]
    rintro _ ⟨π, hπ, rfl⟩
    exact sub_eq_zero.2 (hinj π hπ (c π) (hc.mem π hπ) (hc.value π hπ).symm)
  rw [hbot, finrank_bot, zero_add]

private theorem unhackable_iff_of_sum (hk : k ≠ 0) (hF : ∀ π ∈ Pi, ∑ s, ∑ a, F π s a = k)
    (hfin : (F '' Pi).Finite) (R₁ : State → Action → ℝ) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (fun π => rewardFunctional R₂ (F π)) ∧
        Unhackable Pi (fun π => rewardFunctional R₁ (F π)) (fun π => rewardFunctional R₂ (F π)) ∧
        ¬ Equivalent Pi (fun π => rewardFunctional R₁ (F π))
          (fun π => rewardFunctional R₂ (F π))) ↔
      (∃ π ∈ Pi, ∃ π' ∈ Pi, F π ≠ F π') ∧
        (Trivial Pi (fun π => rewardFunctional R₁ (F π)) ∨
          3 ≤ finrank ℝ (Submodule.span ℝ (F '' Pi))) := by
  have key := exists_unhackable_not_equivalent_iff hfin (rewardFunctional R₁)
  refine Iff.trans ?_ (key.trans ?_)
  · refine ⟨fun ⟨R₂, h⟩ => ⟨rewardFunctional R₂, h⟩, fun ⟨g, hg⟩ => ?_⟩
    obtain ⟨R₂, rfl⟩ := exists_rewardFunctional_eq g
    exact ⟨R₂, hg⟩
  · refine and_congr_right fun ⟨π, hπ, _⟩ => ?_
    rw [finrank_span_of_sum hk hF ⟨π, hπ⟩]
    exact or_congr Iff.rfl (Nat.succ_le_succ_iff (a := 2)).symm

end fixedSum

private theorem horizon_ne_zero {γ : NNReal} (hγ : γ < 1) : (1 - (γ : ℝ))⁻¹ ≠ 0 := by
  have hγ' : (γ : ℝ) < 1 := by exact_mod_cast hγ
  exact inv_ne_zero (by linarith)

/-! ### Stationary policies -/

/-- Print's `F` as a map from policies to vectors. -/
@[expose] public noncomputable def visitVector (M : Decision.MDP State Action) (I : PMF State)
    (γ : NNReal) (π : State → PMF Action) : State → Action → ℝ :=
  Decision.visitCount M π I γ

/-- Print's `J_ℛ(π) = ⟨ℛ, F(π)⟩` through these two maps. -/
public theorem J_eq_rewardFunctional (M : Decision.MDP State Action) (I : PMF State)
    (γ : NNReal) (R : State → Action → ℝ) :
    Decision.J M I γ R = fun π => rewardFunctional R (visitVector M I γ π) := rfl

private theorem sum_visitVector (M : Decision.MDP State Action) (I : PMF State) {γ : NNReal}
    (hγ : γ < 1) (π : State → PMF Action) :
    ∑ s, ∑ a, visitVector M I γ π s a = (1 - (γ : ℝ))⁻¹ := by
  simpa [Decision.J, visitVector] using Decision.J_const_eq M I hγ 1 π

/-- **For visit counts, print's `dim(F(Π̂))` is one more than the dimension of the
directions**, because the visit counts of every policy sum to `(1 - γ)⁻¹`. -/
public theorem finrank_span_visitVector (M : Decision.MDP State Action) (I : PMF State)
    {γ : NNReal} (hγ : γ < 1) {Pi : Set (State → PMF Action)} (hne : Pi.Nonempty) :
    finrank ℝ (Submodule.span ℝ (visitVector M I γ '' Pi))
      = finrank ℝ (vectorSpan ℝ (visitVector M I γ '' Pi)) + 1 :=
  finrank_span_of_sum (horizon_ne_zero hγ) (fun π _ => sum_visitVector M I hγ π) hne

/--
**Theorem 3 of Skalse et al. for reward functions**, with print's own procedure and
print's `dim`, and with `3` where print has `2`. Let `c` choose one policy in each
class of equal value. Then `ℛ` has a non-trivial simplification on the policy set iff
`dim(Z₁ ∪ ⋯ ∪ Z_m) ≤ dim(F(Π̂)) − 3`.

The policy set only needs finitely many different visit counts, so every finite set
of policies is covered (`Set.Finite.image`).
-/
public theorem exists_nontrivial_simplifiesRewards_iff (M : Decision.MDP State Action)
    (I : PMF State) {γ : NNReal} (hγ : γ < 1) {Pi : Set (State → PMF Action)}
    (hfin : (visitVector M I γ '' Pi).Finite) (R : State → Action → ℝ)
    {c : (State → PMF Action) → State → PMF Action}
    (hc : IsClassChoice Pi (Decision.J M I γ R) c) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.J M I γ R₂) ∧
        SimplifiesRewards M I γ Pi R₂ R) ↔
      finrank ℝ (Submodule.span ℝ
          ((fun π => visitVector M I γ π - visitVector M I γ (c π)) '' Pi)) + 3
        ≤ finrank ℝ (Submodule.span ℝ (visitVector M I γ '' Pi)) :=
  simplifies_iff_of_sum (horizon_ne_zero hγ) (fun π _ => sum_visitVector M I hγ π) hfin R hc

/--
**Corollary 3 of Skalse et al. for reward functions**, with the condition it needs. If
policies of the same value have the same visit counts — in particular if all values are
different, as print asks — then `ℛ` has a non-trivial simplification iff the visit
counts contain three linearly independent vectors.
-/
public theorem exists_nontrivial_simplifiesRewards_iff_of_injOn
    (M : Decision.MDP State Action) (I : PMF State) {γ : NNReal} (hγ : γ < 1)
    {Pi : Set (State → PMF Action)} (hfin : (visitVector M I γ '' Pi).Finite)
    {R : State → Action → ℝ}
    (hinj : ∀ π ∈ Pi, ∀ π' ∈ Pi, Decision.J M I γ R π = Decision.J M I γ R π' →
      visitVector M I γ π = visitVector M I γ π') :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.J M I γ R₂) ∧
        SimplifiesRewards M I γ Pi R₂ R) ↔
      3 ≤ finrank ℝ (Submodule.span ℝ (visitVector M I γ '' Pi)) :=
  simplifies_iff_of_sum_of_injOn (horizon_ne_zero hγ) (fun π _ => sum_visitVector M I hγ π)
    hfin hinj

/--
**Theorem 2 of Skalse et al. for reward functions**, with the condition it needs. There
is a non-trivial `ℛ₂` that is unhackable with `ℛ₁` and not equivalent to it iff two
policies have different visit counts, which is print's hypothesis, and either `ℛ₁` is
trivial on the policy set or the visit counts contain three linearly independent
vectors.
-/
public theorem exists_unhackableRewards_not_equivalent_iff (M : Decision.MDP State Action)
    (I : PMF State) {γ : NNReal} (hγ : γ < 1) {Pi : Set (State → PMF Action)}
    (hfin : (visitVector M I γ '' Pi).Finite) (R₁ : State → Action → ℝ) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.J M I γ R₂) ∧
        UnhackableRewards M I γ Pi R₁ R₂ ∧
        ¬ Equivalent Pi (Decision.J M I γ R₁) (Decision.J M I γ R₂)) ↔
      (∃ π ∈ Pi, ∃ π' ∈ Pi, visitVector M I γ π ≠ visitVector M I γ π') ∧
        (Trivial Pi (Decision.J M I γ R₁) ∨
          3 ≤ finrank ℝ (Submodule.span ℝ (visitVector M I γ '' Pi))) :=
  unhackable_iff_of_sum (horizon_ne_zero hγ) (fun π _ => sum_visitVector M I hγ π) hfin R₁

/-! ### Policies with a memory

Print defines non-stationary policies in §4.1, and §5.2 speaks of *"any finite set of
policies"*. So the three statements are also given for `Decision.Policy`, which reads the
history. -/

/-- Visit counts of a policy with a memory, as a map from policies to vectors. -/
@[expose] public noncomputable def histVisitVector (M : Decision.MDP State Action) (I : PMF State)
    (γ : NNReal) (σ : Decision.Policy State Action) : State → Action → ℝ :=
  Decision.histVisitCount M σ I γ

/-- **Theorem 3 of Skalse et al. for policies with a memory**, with `3` where print has `2`. -/
public theorem exists_nontrivial_simplifies_hist_iff (M : Decision.MDP State Action)
    (I : PMF State) {γ : NNReal} (hγ : γ < 1) {Pi : Set (Decision.Policy State Action)}
    (hfin : (histVisitVector M I γ '' Pi).Finite) (R : State → Action → ℝ)
    {c : Decision.Policy State Action → Decision.Policy State Action}
    (hc : IsClassChoice Pi (Decision.histJ M I γ R) c) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.histJ M I γ R₂) ∧
        Simplifies Pi (Decision.histJ M I γ R₂) (Decision.histJ M I γ R)) ↔
      finrank ℝ (Submodule.span ℝ
          ((fun σ => histVisitVector M I γ σ - histVisitVector M I γ (c σ)) '' Pi)) + 3
        ≤ finrank ℝ (Submodule.span ℝ (histVisitVector M I γ '' Pi)) :=
  simplifies_iff_of_sum (horizon_ne_zero hγ)
    (fun σ _ => Decision.sum_histVisitCount_eq M σ I hγ) hfin R hc

/-- **Corollary 3 of Skalse et al. for policies with a memory**, with the condition it
needs. -/
public theorem exists_nontrivial_simplifies_hist_iff_of_injOn (M : Decision.MDP State Action)
    (I : PMF State) {γ : NNReal} (hγ : γ < 1) {Pi : Set (Decision.Policy State Action)}
    (hfin : (histVisitVector M I γ '' Pi).Finite) {R : State → Action → ℝ}
    (hinj : ∀ σ ∈ Pi, ∀ σ' ∈ Pi, Decision.histJ M I γ R σ = Decision.histJ M I γ R σ' →
      histVisitVector M I γ σ = histVisitVector M I γ σ') :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.histJ M I γ R₂) ∧
        Simplifies Pi (Decision.histJ M I γ R₂) (Decision.histJ M I γ R)) ↔
      3 ≤ finrank ℝ (Submodule.span ℝ (histVisitVector M I γ '' Pi)) :=
  simplifies_iff_of_sum_of_injOn (horizon_ne_zero hγ)
    (fun σ _ => Decision.sum_histVisitCount_eq M σ I hγ) hfin hinj

/-- **Theorem 2 of Skalse et al. for policies with a memory**, with the condition it
needs. -/
public theorem exists_unhackable_hist_not_equivalent_iff (M : Decision.MDP State Action)
    (I : PMF State) {γ : NNReal} (hγ : γ < 1) {Pi : Set (Decision.Policy State Action)}
    (hfin : (histVisitVector M I γ '' Pi).Finite) (R₁ : State → Action → ℝ) :
    (∃ R₂ : State → Action → ℝ, ¬ Trivial Pi (Decision.histJ M I γ R₂) ∧
        Unhackable Pi (Decision.histJ M I γ R₁) (Decision.histJ M I γ R₂) ∧
        ¬ Equivalent Pi (Decision.histJ M I γ R₁) (Decision.histJ M I γ R₂)) ↔
      (∃ σ ∈ Pi, ∃ σ' ∈ Pi, histVisitVector M I γ σ ≠ histVisitVector M I γ σ') ∧
        (Trivial Pi (Decision.histJ M I γ R₁) ∨
          3 ≤ finrank ℝ (Submodule.span ℝ (histVisitVector M I γ '' Pi))) :=
  unhackable_iff_of_sum (horizon_ne_zero hγ)
    (fun σ _ => Decision.sum_histVisitCount_eq M σ I hγ) hfin R₁

end AISafetyAtlas.Goodhart
