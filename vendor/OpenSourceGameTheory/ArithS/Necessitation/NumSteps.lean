import ArithS.Necessitation.Chain

/-!
# ArithS.Necessitation.NumSteps — Σ₁ provers of closed binary-numeral facts (derivation codes)

`M4_BOUNDED_HBL/DESIGN_fragments.md` §2.3–2.4 and `BRIEF.md` §11: every closed arithmetic
fact between binary numerals the fragments need (`binNumeral a + binNumeral b = binNumeral (a + b)`, `binNumeral a ≤
binNumeral b`, `binNumeral a + binNumeral b + binNumeral c + 1 ≤ binNumeral n`, …) is cut into the verification proof by ONE
`sLemma A dA` step whose data `dA` is a DERIVATION CODE of the singleton `{A}` — produced,
inside every model of `𝗜𝚺₁`, by the Σ₁ provers of this file, at a length polynomial in the
bit lengths (`termLen (binNumeral ·)`), never in the numbers.

The construction is `NumeralFacts.lean`'s bit recursion lifted to codes: a fact about `(a, b)` is
derived from the fact about `(a / 2, b / 2)` (and, for a carry, about `(a/2 + b/2, 1)`) by ONE
Horn row of the library instantiated at the sub-numerals (`useHornCode`, the row's proof code
read from a TABLE `tbl` — `NumTableOK tbl N B`, `exists_numTable`) and ONE lemma cut per
sub-fact (`cut1`, Chain's `lemmaCut_proof`). The recursion is a `Fixpoint` on `⟪a, b, d⟫`
(`AddGraph`, the `BinNumeral` pattern; `Finite` — the graph is Σ₁, all a Σ₁ function needs), with
existence + correctness + length by ONE Σ₁ order induction on `a + b` (bounded quantifiers) and
uniqueness by Π₁ induction. Everything else is non-recursive on top of `addCode` (`leCode`,
`ltCode`, the node bookkeeping facts) or a `PR` on a unary index (`cTEqCode`).

The rows are written in `NumeralFacts.lean`'s operator syntax (`eqO`/`leF`/`ltF`, `addO`,
`twoMul`, `twoMulOne`, `oneO`), so their codes are `impChain`s of canonical facts `eqFact`/
`leFact`/`ltFact` — `subst ?[t, u] P` with `P` the code of the `=`/`≤`/`<` operator sentence
(`Peq`; `Ple`, `Plt` of `Chain`/`RowInst`) — and `binNumeral`'s bit equations (`binNumeral (2m) = 𝟐 ^* binNumeral m`,
`binNumeral (2m + 1) = (𝟐 ^* binNumeral m) ^+ 𝟏`) match the rows' conclusions SYNTACTICALLY.

Delivered (DESIGN §2.4's table): N1 `addCode` (`addFact a b`), N2 `leCode` (`a ≤ b`), `ltCode`
(`a < b`), N7 (`oneLe` = `leCode 1 a`), the node bookkeeping facts N3 at fixed arities
(`bin3Fact`: `binNumeral a + binNumeral b + binNumeral c + 1 ≤ binNumeral n`, `bin2Fact`, `leafFact`, `sum2Fact`), and
N6 `cTEqCode` (`cT z = binNumeral z`, hence `cT z ≤ binNumeral z`). Each comes with its `DerivationOf`
theorem, a `proofLen` bound, and its `sLemma` packaging (`LemmaOK` + `stepCost`).
-/

namespace ArithS

open LO LO.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

set_option linter.unusedSimpArgs false

/-! ## 1. Syntax: the `=` fact code, term codes of the operator syntax, numeral codes -/

section syntaxCodes

/-- The `=` operator sentence over `LAct` (the twin of `Chain.leS`). -/
noncomputable def eqS : Semisentence LAct 2 :=
  Semiformula.lMap emb (Rewriting.emb (Semiformula.Operator.Eq.eq : Semiformula.Operator ℒₒᵣ 2).sentence : ArithmeticSemisentence 2)
noncomputable def Peq : V := ⌜eqS⌝
lemma isSemiformula_Peq : IsSemiformula LAct ((2 : ℕ) : V) Peq := Sentence.quote_isSemiformula _

/-- `t = u` as a canonical fact code. -/
noncomputable def eqFact (a b : V) : V := subst LAct (listToVec [a, b]) Peq
noncomputable def eqFactDef : 𝚺₁.Semisentence 3 := fact2Def eqS
instance eqFact_defined : 𝚺₁-Function₂ (eqFact : V → V → V) via eqFactDef := fact2_defined eqS

lemma isFormula_eqFact {a b : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) : IsFormula LAct (eqFact a b) :=
  isFormula_fact isSemiformula_Peq _ rfl (List.forall_mem_cons.mpr ⟨ha, List.forall_mem_cons.mpr ⟨hb, List.forall_mem_nil _⟩⟩)

lemma formulaLen_eqFact_le {B : V} (hB : 1 ≤ B) {a b : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b)
    (hla : termLen LAct a ≤ B) (hlb : termLen LAct b ≤ B) :
    formulaLen LAct (eqFact a b) ≤ formulaLen LAct (Peq : V) * B :=
  formulaLen_fact_le hB isSemiformula_Peq _ rfl (List.forall_mem_cons.mpr ⟨⟨ha, hla⟩, List.forall_mem_cons.mpr ⟨⟨hb, hlb⟩, List.forall_mem_nil _⟩⟩)

lemma formulaLen_leFact_le {B : V} (hB : 1 ≤ B) {a b : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b)
    (hla : termLen LAct a ≤ B) (hlb : termLen LAct b ≤ B) :
    formulaLen LAct (leFact a b) ≤ formulaLen LAct (Ple : V) * B :=
  formulaLen_fact_le hB isSemiformula_Ple _ rfl (List.forall_mem_cons.mpr ⟨⟨ha, hla⟩, List.forall_mem_cons.mpr ⟨⟨hb, hlb⟩, List.forall_mem_nil _⟩⟩)

/-- `0` as the raw term (the twin of `oneO`). -/
def zeroO {ξ : Type*} {n : ℕ} : Semiterm ℒₒᵣ ξ n := FirstOrder.Semiterm.func Language.Zero.zero ![]

/-! ### Quotes of the operator syntax -/

lemma quote_leF_closed {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) :
    (⌜Semiformula.lMap emb (leF t u : Semisentence ℒₒᵣ m)⌝ : V) = leFact (⌜t⌝ : V) (⌜u⌝ : V) := by
  rw [leF_eq_operator]
  show (⌜Semiformula.lMap emb ((Rewriting.emb (Semiformula.Operator.LE.le : Semiformula.Operator ℒₒᵣ 2).sentence : ArithmeticSemisentence 2) ⇜ ![t, u])⌝ : V) = _
  rw [quote_lMap_emb_subst', matrixToVec_fin2]
  rfl

lemma quote_ltF_closed {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) :
    (⌜Semiformula.lMap emb (ltF t u : Semisentence ℒₒᵣ m)⌝ : V) = ltFact (⌜t⌝ : V) (⌜u⌝ : V) := by
  rw [ltF_eq_operator]
  show (⌜Semiformula.lMap emb ((Rewriting.emb (Semiformula.Operator.LT.lt : Semiformula.Operator ℒₒᵣ 2).sentence : ArithmeticSemisentence 2) ⇜ ![t, u])⌝ : V) = _
  rw [quote_lMap_emb_subst', matrixToVec_fin2]
  rfl

lemma quote_eqO_closed {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) :
    (⌜Semiformula.lMap emb (eqO t u : Semisentence ℒₒᵣ m)⌝ : V) = eqFact (⌜t⌝ : V) (⌜u⌝ : V) := by
  unfold eqO
  rw [← Semiformula.Operator.eq_def]
  show (⌜Semiformula.lMap emb ((Rewriting.emb (Semiformula.Operator.Eq.eq : Semiformula.Operator ℒₒᵣ 2).sentence : ArithmeticSemisentence 2) ⇜ ![t, u])⌝ : V) = _
  rw [quote_lMap_emb_subst', matrixToVec_fin2]
  rfl

lemma addO_eq_add {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) : addO t u = ‘!!t + !!u’ := by
  show _ = Semiterm.Operator.Add.add.operator ![t, u]
  simp only [Semiterm.Operator.operator, Semiterm.Operator.Add.term_eq, Rew.func]
  unfold addO; congr 1

lemma mulO_eq_mul {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) :
    (FirstOrder.Semiterm.func Language.Mul.mul ![t, u] : ClosedSemiterm ℒₒᵣ m) = ‘!!t * !!u’ := by
  show _ = Semiterm.Operator.Mul.mul.operator ![t, u]
  simp only [Semiterm.Operator.operator, Semiterm.Operator.Mul.term_eq, Rew.func]
  congr 1

lemma oneO_eq_one {m : ℕ} : (oneO : ClosedSemiterm ℒₒᵣ m) = ‘1’ := by
  have e : (‘1’ : ClosedSemiterm ℒₒᵣ m) = ↑(1 : ℕ) := by simp
  rw [e]
  change _ = (Semiterm.Operator.numeral ℒₒᵣ 1).operator ![]
  rw [Semiterm.Operator.numeral_one]
  simp [Semiterm.Operator.operator, Semiterm.Operator.One.term_eq, Rew.func, oneO]

lemma zeroO_eq_zero {m : ℕ} : (zeroO : ClosedSemiterm ℒₒᵣ m) = ‘0’ := by
  have e : (‘0’ : ClosedSemiterm ℒₒᵣ m) = ↑(0 : ℕ) := by simp
  rw [e]
  change _ = (Semiterm.Operator.numeral ℒₒᵣ 0).operator ![]
  rw [Semiterm.Operator.numeral_zero]
  simp [Semiterm.Operator.operator, Semiterm.Operator.Zero.term_eq, Rew.func, zeroO]

lemma quote_closed_mul_m {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) :
    (⌜(‘!!t * !!u’ : ClosedSemiterm ℒₒᵣ m)⌝ : V) = (⌜t⌝ : V) ^* (⌜u⌝ : V) := by
  rw [Semiterm.empty_quote_eq, Semiterm.empty_typed_quote_mul]; rfl

lemma quote_addO_closed {m : ℕ} (t u : ClosedSemiterm ℒₒᵣ m) : (⌜addO t u⌝ : V) = (⌜t⌝ : V) ^+ (⌜u⌝ : V) := by
  rw [addO_eq_add, quote_closed_add_m]
lemma quote_oneO_closed {m : ℕ} : (⌜(oneO : ClosedSemiterm ℒₒᵣ m)⌝ : V) = 𝟏 := by
  rw [oneO_eq_one, quote_closed_one_m]
lemma quote_zeroO_closed {m : ℕ} : (⌜(zeroO : ClosedSemiterm ℒₒᵣ m)⌝ : V) = 𝟎 := by
  rw [zeroO_eq_zero, quote_closed_zero_m]
lemma quote_twoMul_closed {m : ℕ} (t : ClosedSemiterm ℒₒᵣ m) : (⌜twoMul t⌝ : V) = 𝟐 ^* (⌜t⌝ : V) := by
  have e : twoMul t = FirstOrder.Semiterm.func Language.Mul.mul ![addO oneO oneO, t] := rfl
  rw [e, mulO_eq_mul, quote_closed_mul_m, quote_addO_closed, quote_oneO_closed]; rfl
lemma quote_twoMulOne_closed {m : ℕ} (t : ClosedSemiterm ℒₒᵣ m) : (⌜twoMulOne t⌝ : V) = (𝟐 ^* (⌜t⌝ : V)) ^+ 𝟏 := by
  rw [twoMulOne_eq, quote_addO_closed, quote_twoMul_closed, quote_oneO_closed]

/-! ### Term codes of the numeral syntax at `LAct` -/

lemma isFunc_LAct_mulIndex : LAct.IsFunc (2 : V) (mulIndex : V) := isFunc_LAct_of_LOR (by simp)

lemma termSubst_qqMul' {w x y : V} (hx : IsUTerm LAct x) (hy : IsUTerm LAct y) :
    termSubst LAct w (x ^* y) = termSubst LAct w x ^* termSubst LAct w y := by
  unfold qqMul
  rw [termSubst_func isFunc_LAct_mulIndex (by simp [hx, hy]), termSubstVec_cons₂ hx hy]

lemma termSubst_qqTwo' (w : V) : termSubst LAct w (𝟐 : V) = 𝟐 := by
  unfold qqTwo
  rw [termSubst_qqAdd' (isSemiterm_qqOne_LAct 0).isUTerm (isSemiterm_qqOne_LAct 0).isUTerm, termSubst_qqOne']

@[simp] lemma isSemiterm_qqAdd_LAct_iff {n x y : V} :
    IsSemiterm LAct n (x ^+ y) ↔ IsSemiterm LAct n x ∧ IsSemiterm LAct n y := by
  unfold qqAdd
  rw [IsSemiterm.func]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by simpa using h.nth (i := 0) (by simp), by simpa using h.nth (i := 1) (by simp)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨isFunc_LAct_addIndex, by simp [hx, hy]⟩

@[simp] lemma isSemiterm_qqMul_LAct_iff {n x y : V} :
    IsSemiterm LAct n (x ^* y) ↔ IsSemiterm LAct n x ∧ IsSemiterm LAct n y := by
  unfold qqMul
  rw [IsSemiterm.func]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by simpa using h.nth (i := 0) (by simp), by simpa using h.nth (i := 1) (by simp)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨isFunc_LAct_mulIndex, by simp [hx, hy]⟩

@[simp] lemma isSemiterm_qqTwo_LAct (n : V) : IsSemiterm LAct n (𝟐 : V) := by
  unfold qqTwo; simp [isSemiterm_qqOne_LAct]

@[simp] lemma isSemiterm_qqOne_LAct' (n : V) : IsSemiterm LAct n (𝟏 : V) := isSemiterm_qqOne_LAct n
@[simp] lemma isSemiterm_qqZero_LAct' (n : V) : IsSemiterm LAct n (𝟎 : V) := isSemiterm_qqZero_LAct n

lemma isSemiterm_binNumeral_LAct (n a : V) : IsSemiterm LAct n (binNumeral a) := IsSemiterm.LAct_of_LOR (binNumeral_semiterm n a)

/-! ### Lengths of numeral codes (`Assembly/Uniform` has these at `V : Type` only) -/

lemma termLen_qqMulL {x y : V} (hx : IsUTerm LAct x) (hy : IsUTerm LAct y) :
    termLen LAct (x ^* y) = termLen LAct x + termLen LAct y + 1 := by
  unfold qqMul
  rw [termLen_func isFunc_LAct_mulIndex (by simp [hx, hy]), termLenVec_cons₂ hx hy, listSum_adjoin, listSum_adjoin,
    listSum_nil, add_zero]

lemma termLen_qqTwoL : termLen LAct (𝟐 : V) = 3 := by
  unfold qqTwo
  rw [termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_qqOne_LAct 0).isUTerm (isSemiterm_qqOne_LAct 0).isUTerm,
    termLen_qqOne isFunc_LAct_oneIndex]
  norm_num

lemma termLen_binNumeral_two_mul {m : V} (hm : 1 ≤ m) : termLen LAct (binNumeral (2 * m)) = termLen LAct (binNumeral m) + 4 := by
  rw [binNumeral_two_mul hm, termLen_qqMulL (isSemiterm_qqTwo_LAct 0).isUTerm (isSemiterm_binNumeral_LAct 0 m).isUTerm,
    termLen_qqTwoL]
  ring

lemma termLen_binNumeral_two_mul_add_one {m : V} (hm : 1 ≤ m) :
    termLen LAct (binNumeral (2 * m + 1)) = termLen LAct (binNumeral m) + 6 := by
  rw [binNumeral_two_mul_add_one hm,
    termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_qqMul_LAct_iff.mpr ⟨isSemiterm_qqTwo_LAct 0, isSemiterm_binNumeral_LAct 0 m⟩).isUTerm
      (isSemiterm_qqOne_LAct 0).isUTerm,
    termLen_qqMulL (isSemiterm_qqTwo_LAct 0).isUTerm (isSemiterm_binNumeral_LAct 0 m).isUTerm,
    termLen_qqTwoL, termLen_qqOne isFunc_LAct_oneIndex]
  ring

lemma termLen_binNumeral_zero : termLen LAct (binNumeral (0 : V)) = 1 := by
  rw [binNumeral_zero, termLen_qqZero isFunc_LAct_zeroIndex]
lemma termLen_binNumeral_one : termLen LAct (binNumeral (1 : V)) = 1 := by
  rw [binNumeral_one, termLen_qqOne isFunc_LAct_oneIndex]

end syntaxCodes

/-! ## 2. The rows: the closed binary-arithmetic library

Same convention as `Lib/Lengths.lean` (body `nXB : ArithmeticSemisentence m` in index order,
`nX := ∀¹* nXB`, `models_nX`, `pa_proves_nX`, `lib_nX`), in `NumeralFacts.lean`'s operator syntax;
plus, per row, the PIECES (`nX_as : List V`, `nX_c : V` — the antecedents and the conclusion as
canonical fact codes over `bv i`), the row-shape lemma `quote_nXB : ⌜lMap emb nXB⌝ = impChain nX_as
nX_c`, and the instantiation lemma `inst_nX` at closed witnesses (the witness list is the DSL
variable list read RIGHT-TO-LEFT). -/

section rows

set_option linter.unusedVariables false

/-- Canonical instantiation of the fact codes (`instOuter_subst_listToVec` on `Peq`/`Ple`/`Plt`). -/
lemma instOuter_eqFact (es : List V) (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) {t u : V}
    (ht : IsSemiterm LAct (es.length : V) t) (hu : IsSemiterm LAct (es.length : V) u) :
    instOuter LAct es (eqFact t u) =
      eqFact (termSubst LAct (listToVec es.reverse) t) (termSubst LAct (listToVec es.reverse) u) := by
  unfold eqFact
  rw [instOuter_subst_listToVec [t, u] isSemiformula_Peq rfl es hes (by simp [ht, hu])]
  rfl

lemma instOuter_leFact (es : List V) (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) {t u : V}
    (ht : IsSemiterm LAct (es.length : V) t) (hu : IsSemiterm LAct (es.length : V) u) :
    instOuter LAct es (leFact t u) =
      leFact (termSubst LAct (listToVec es.reverse) t) (termSubst LAct (listToVec es.reverse) u) := by
  unfold leFact
  rw [instOuter_subst_listToVec [t, u] isSemiformula_Ple rfl es hes (by simp [ht, hu])]
  rfl

lemma instOuter_ltFact (es : List V) (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) {t u : V}
    (ht : IsSemiterm LAct (es.length : V) t) (hu : IsSemiterm LAct (es.length : V) u) :
    instOuter LAct es (ltFact t u) =
      ltFact (termSubst LAct (listToVec es.reverse) t) (termSubst LAct (listToVec es.reverse) u) := by
  unfold ltFact
  rw [instOuter_subst_listToVec [t, u] isSemiformula_Plt rfl es hes (by simp [ht, hu])]
  rfl

@[simp] lemma isUTerm_qqAdd_LAct_iff {x y : V} : IsUTerm LAct (x ^+ y) ↔ IsUTerm LAct x ∧ IsUTerm LAct y := by
  unfold qqAdd
  rw [IsUTerm.func_iff]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by simpa using h.nth (i := 0) (by simp), by simpa using h.nth (i := 1) (by simp)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨isFunc_LAct_addIndex, by simp [hx, hy]⟩

@[simp] lemma isUTerm_qqMul_LAct_iff {x y : V} : IsUTerm LAct (x ^* y) ↔ IsUTerm LAct x ∧ IsUTerm LAct y := by
  unfold qqMul
  rw [IsUTerm.func_iff]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨by simpa using h.nth (i := 0) (by simp), by simpa using h.nth (i := 1) (by simp)⟩
  · rintro ⟨hx, hy⟩
    exact ⟨isFunc_LAct_mulIndex, by simp [hx, hy]⟩

@[simp] lemma isUTerm_qqTwo_LAct : IsUTerm LAct (𝟐 : V) := (isSemiterm_qqTwo_LAct 0).isUTerm
@[simp] lemma isUTerm_qqOne_LAct' : IsUTerm LAct (𝟏 : V) := (isSemiterm_qqOne_LAct 0).isUTerm
@[simp] lemma isUTerm_qqZero_LAct' : IsUTerm LAct (𝟎 : V) := (isSemiterm_qqZero_LAct 0).isUTerm
@[simp] lemma isUTerm_bv (i : ℕ) : IsUTerm LAct (bv i : V) := by simp [bv]

/-- Row 0: `∀ x : V, 0 + x = x`. -/
noncomputable def nZeroAddB : ArithmeticSemisentence 1 := eqO (addO zeroO #0) #0
noncomputable def nZeroAdd : ArithmeticSentence := ∀¹* nZeroAddB

lemma models_nZeroAdd : V↓[ℒₒᵣ] ⊧ nZeroAdd ↔ (∀ x : V, 0 + x = x) := by
  simp [nZeroAdd, nZeroAddB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nZeroAdd : 𝗣𝗔 ⊢ nZeroAdd :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nZeroAdd.mpr (fun x ↦ zero_add x)

theorem lib_nZeroAdd : Lib nZeroAdd := Lib.of_pa pa_proves_nZeroAdd

noncomputable def nZeroAdd_as : List V := []
noncomputable def nZeroAdd_c : V := eqFact (𝟎 ^+ bv 0) (bv 0)

lemma quote_nZeroAddB : (⌜Semiformula.lMap emb nZeroAddB⌝ : V) = impChain LAct nZeroAdd_as nZeroAdd_c := by
  unfold nZeroAddB nZeroAdd_as nZeroAdd_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nZeroAdd {x : V} (hx : IsSemiterm LAct 0 x) :
    nZeroAdd_as.map (instOuter LAct [x]) = ([] : List V) ∧
    instOuter LAct [x] nZeroAdd_c = eqFact ((𝟎 : V) ^+ x) x := by
  have hes : ∀ e ∈ ([x] : List V), IsSemiterm LAct 0 e := by simp [hx]
  unfold nZeroAdd_as nZeroAdd_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 1: `∀ x : V, x + 0 = x`. -/
noncomputable def nAddZeroB : ArithmeticSemisentence 1 := eqO (addO #0 zeroO) #0
noncomputable def nAddZero : ArithmeticSentence := ∀¹* nAddZeroB

lemma models_nAddZero : V↓[ℒₒᵣ] ⊧ nAddZero ↔ (∀ x : V, x + 0 = x) := by
  simp [nAddZero, nAddZeroB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nAddZero : 𝗣𝗔 ⊢ nAddZero :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nAddZero.mpr (fun x ↦ add_zero x)

theorem lib_nAddZero : Lib nAddZero := Lib.of_pa pa_proves_nAddZero

noncomputable def nAddZero_as : List V := []
noncomputable def nAddZero_c : V := eqFact (bv 0 ^+ 𝟎) (bv 0)

lemma quote_nAddZeroB : (⌜Semiformula.lMap emb nAddZeroB⌝ : V) = impChain LAct nAddZero_as nAddZero_c := by
  unfold nAddZeroB nAddZero_as nAddZero_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nAddZero {x : V} (hx : IsSemiterm LAct 0 x) :
    nAddZero_as.map (instOuter LAct [x]) = ([] : List V) ∧
    instOuter LAct [x] nAddZero_c = eqFact (x ^+ (𝟎 : V)) x := by
  have hes : ∀ e ∈ ([x] : List V), IsSemiterm LAct 0 e := by simp [hx]
  unfold nAddZero_as nAddZero_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 2: `(1 : V) + 1 = 2 * 1`. -/
noncomputable def nOneOneB : ArithmeticSemisentence 0 := eqO (addO oneO oneO) (twoMul oneO)
noncomputable def nOneOne : ArithmeticSentence := ∀¹* nOneOneB

lemma models_nOneOne : V↓[ℒₒᵣ] ⊧ nOneOne ↔ ((1 : V) + 1 = 2 * 1) := by
  simp [nOneOne, nOneOneB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nOneOne : 𝗣𝗔 ⊢ nOneOne :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nOneOne.mpr (by rw [mul_one, one_add_one_eq_two])

theorem lib_nOneOne : Lib nOneOne := Lib.of_pa pa_proves_nOneOne

noncomputable def nOneOne_as : List V := []
noncomputable def nOneOne_c : V := eqFact (𝟏 ^+ 𝟏) (𝟐 ^* 𝟏)

lemma quote_nOneOneB : (⌜Semiformula.lMap emb nOneOneB⌝ : V) = impChain LAct nOneOne_as nOneOne_c := by
  unfold nOneOneB nOneOne_as nOneOne_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nOneOne :
    nOneOne_as.map (instOuter LAct []) = ([] : List V) ∧ instOuter LAct [] nOneOne_c = eqFact ((𝟏 : V) ^+ (𝟏 : V)) ((𝟐 : V) ^* (𝟏 : V)) := ⟨rfl, rfl⟩

/-- Row 3: `(0 : V) + 1 = 1`. -/
noncomputable def nZeroOneB : ArithmeticSemisentence 0 := eqO (addO zeroO oneO) oneO
noncomputable def nZeroOne : ArithmeticSentence := ∀¹* nZeroOneB

lemma models_nZeroOne : V↓[ℒₒᵣ] ⊧ nZeroOne ↔ ((0 : V) + 1 = 1) := by
  simp [nZeroOne, nZeroOneB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nZeroOne : 𝗣𝗔 ⊢ nZeroOne :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nZeroOne.mpr (zero_add 1)

theorem lib_nZeroOne : Lib nZeroOne := Lib.of_pa pa_proves_nZeroOne

noncomputable def nZeroOne_as : List V := []
noncomputable def nZeroOne_c : V := eqFact (𝟎 ^+ 𝟏) 𝟏

lemma quote_nZeroOneB : (⌜Semiformula.lMap emb nZeroOneB⌝ : V) = impChain LAct nZeroOne_as nZeroOne_c := by
  unfold nZeroOneB nZeroOne_as nZeroOne_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nZeroOne :
    nZeroOne_as.map (instOuter LAct []) = ([] : List V) ∧ instOuter LAct [] nZeroOne_c = eqFact ((𝟎 : V) ^+ (𝟏 : V)) (𝟏 : V) := ⟨rfl, rfl⟩

/-- Row 4: `∀ x w : V, x + 1 = w → 1 + x = w`. -/
noncomputable def nOneAddB : ArithmeticSemisentence 2 := eqO (addO #0 oneO) #1 🡒 eqO (addO oneO #0) #1
noncomputable def nOneAdd : ArithmeticSentence := ∀¹* nOneAddB

lemma models_nOneAdd : V↓[ℒₒᵣ] ⊧ nOneAdd ↔ (∀ x w : V, x + 1 = w → 1 + x = w) := by
  simp [nOneAdd, nOneAddB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nOneAdd : 𝗣𝗔 ⊢ nOneAdd :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nOneAdd.mpr (fun x w h ↦ by subst h; exact add_comm 1 x)

theorem lib_nOneAdd : Lib nOneAdd := Lib.of_pa pa_proves_nOneAdd

noncomputable def nOneAdd_as : List V := [eqFact (bv 0 ^+ 𝟏) (bv 1)]
noncomputable def nOneAdd_c : V := eqFact (𝟏 ^+ bv 0) (bv 1)

lemma quote_nOneAddB : (⌜Semiformula.lMap emb nOneAddB⌝ : V) = impChain LAct nOneAdd_as nOneAdd_c := by
  unfold nOneAddB nOneAdd_as nOneAdd_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nOneAdd {x w : V} (hx : IsSemiterm LAct 0 x) (hw : IsSemiterm LAct 0 w) :
    nOneAdd_as.map (instOuter LAct [w, x]) = ([eqFact (x ^+ (𝟏 : V)) w] : List V) ∧
    instOuter LAct [w, x] nOneAdd_c = eqFact ((𝟏 : V) ^+ x) w := by
  have hes : ∀ e ∈ ([w, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hw]
  unfold nOneAdd_as nOneAdd_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 5: `∀ x : V, x = x`. -/
noncomputable def nEqReflB : ArithmeticSemisentence 1 := eqO #0 #0
noncomputable def nEqRefl : ArithmeticSentence := ∀¹* nEqReflB

lemma models_nEqRefl : V↓[ℒₒᵣ] ⊧ nEqRefl ↔ (∀ x : V, x = x) := by
  simp [nEqRefl, nEqReflB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nEqRefl : 𝗣𝗔 ⊢ nEqRefl :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nEqRefl.mpr (fun _ ↦ rfl)

theorem lib_nEqRefl : Lib nEqRefl := Lib.of_pa pa_proves_nEqRefl

noncomputable def nEqRefl_as : List V := []
noncomputable def nEqRefl_c : V := eqFact (bv 0) (bv 0)

lemma quote_nEqReflB : (⌜Semiformula.lMap emb nEqReflB⌝ : V) = impChain LAct nEqRefl_as nEqRefl_c := by
  unfold nEqReflB nEqRefl_as nEqRefl_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nEqRefl {x : V} (hx : IsSemiterm LAct 0 x) :
    nEqRefl_as.map (instOuter LAct [x]) = ([] : List V) ∧
    instOuter LAct [x] nEqRefl_c = eqFact x x := by
  have hes : ∀ e ∈ ([x] : List V), IsSemiterm LAct 0 e := by simp [hx]
  unfold nEqRefl_as nEqRefl_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 6: `∀ x w : V, x + 1 = w → 2 * x + 1 + 1 = 2 * w`. -/
noncomputable def nCarryB : ArithmeticSemisentence 2 := eqO (addO #0 oneO) #1 🡒 eqO (addO (twoMulOne #0) oneO) (twoMul #1)
noncomputable def nCarry : ArithmeticSentence := ∀¹* nCarryB

lemma models_nCarry : V↓[ℒₒᵣ] ⊧ nCarry ↔ (∀ x w : V, x + 1 = w → 2 * x + 1 + 1 = 2 * w) := by
  simp [nCarry, nCarryB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nCarry : 𝗣𝗔 ⊢ nCarry :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nCarry.mpr (fun x w h ↦ by subst h; ring)

theorem lib_nCarry : Lib nCarry := Lib.of_pa pa_proves_nCarry

noncomputable def nCarry_as : List V := [eqFact (bv 0 ^+ 𝟏) (bv 1)]
noncomputable def nCarry_c : V := eqFact (((𝟐 ^* bv 0) ^+ 𝟏) ^+ 𝟏) (𝟐 ^* bv 1)

lemma quote_nCarryB : (⌜Semiformula.lMap emb nCarryB⌝ : V) = impChain LAct nCarry_as nCarry_c := by
  unfold nCarryB nCarry_as nCarry_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nCarry {x w : V} (hx : IsSemiterm LAct 0 x) (hw : IsSemiterm LAct 0 w) :
    nCarry_as.map (instOuter LAct [w, x]) = ([eqFact (x ^+ (𝟏 : V)) w] : List V) ∧
    instOuter LAct [w, x] nCarry_c = eqFact ((((𝟐 : V) ^* x) ^+ (𝟏 : V)) ^+ (𝟏 : V)) ((𝟐 : V) ^* w) := by
  have hes : ∀ e ∈ ([w, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hw]
  unfold nCarry_as nCarry_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 7: `∀ x y z : V, x + y = z → 2 * x + 2 * y = 2 * z`. -/
noncomputable def nBit00B : ArithmeticSemisentence 3 := eqO (addO #0 #1) #2 🡒 eqO (addO (twoMul #0) (twoMul #1)) (twoMul #2)
noncomputable def nBit00 : ArithmeticSentence := ∀¹* nBit00B

lemma models_nBit00 : V↓[ℒₒᵣ] ⊧ nBit00 ↔ (∀ x y z : V, x + y = z → 2 * x + 2 * y = 2 * z) := by
  simp [nBit00, nBit00B, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nBit00 : 𝗣𝗔 ⊢ nBit00 :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nBit00.mpr (fun x y z h ↦ by subst h; ring)

theorem lib_nBit00 : Lib nBit00 := Lib.of_pa pa_proves_nBit00

noncomputable def nBit00_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2)]
noncomputable def nBit00_c : V := eqFact ((𝟐 ^* bv 0) ^+ (𝟐 ^* bv 1)) (𝟐 ^* bv 2)

lemma quote_nBit00B : (⌜Semiformula.lMap emb nBit00B⌝ : V) = impChain LAct nBit00_as nBit00_c := by
  unfold nBit00B nBit00_as nBit00_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nBit00 {x y z : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hz : IsSemiterm LAct 0 z) :
    nBit00_as.map (instOuter LAct [z, y, x]) = ([eqFact (x ^+ y) z] : List V) ∧
    instOuter LAct [z, y, x] nBit00_c = eqFact (((𝟐 : V) ^* x) ^+ ((𝟐 : V) ^* y)) ((𝟐 : V) ^* z) := by
  have hes : ∀ e ∈ ([z, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hz]
  unfold nBit00_as nBit00_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 8: `∀ x y z : V, x + y = z → 2 * x + (2 * y + 1) = 2 * z + 1`. -/
noncomputable def nBit01B : ArithmeticSemisentence 3 := eqO (addO #0 #1) #2 🡒 eqO (addO (twoMul #0) (twoMulOne #1)) (twoMulOne #2)
noncomputable def nBit01 : ArithmeticSentence := ∀¹* nBit01B

lemma models_nBit01 : V↓[ℒₒᵣ] ⊧ nBit01 ↔ (∀ x y z : V, x + y = z → 2 * x + (2 * y + 1) = 2 * z + 1) := by
  simp [nBit01, nBit01B, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nBit01 : 𝗣𝗔 ⊢ nBit01 :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nBit01.mpr (fun x y z h ↦ by subst h; ring)

theorem lib_nBit01 : Lib nBit01 := Lib.of_pa pa_proves_nBit01

noncomputable def nBit01_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2)]
noncomputable def nBit01_c : V := eqFact ((𝟐 ^* bv 0) ^+ ((𝟐 ^* bv 1) ^+ 𝟏)) ((𝟐 ^* bv 2) ^+ 𝟏)

lemma quote_nBit01B : (⌜Semiformula.lMap emb nBit01B⌝ : V) = impChain LAct nBit01_as nBit01_c := by
  unfold nBit01B nBit01_as nBit01_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nBit01 {x y z : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hz : IsSemiterm LAct 0 z) :
    nBit01_as.map (instOuter LAct [z, y, x]) = ([eqFact (x ^+ y) z] : List V) ∧
    instOuter LAct [z, y, x] nBit01_c = eqFact (((𝟐 : V) ^* x) ^+ (((𝟐 : V) ^* y) ^+ (𝟏 : V))) (((𝟐 : V) ^* z) ^+ (𝟏 : V)) := by
  have hes : ∀ e ∈ ([z, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hz]
  unfold nBit01_as nBit01_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 9: `∀ x y z : V, x + y = z → 2 * x + 1 + 2 * y = 2 * z + 1`. -/
noncomputable def nBit10B : ArithmeticSemisentence 3 := eqO (addO #0 #1) #2 🡒 eqO (addO (twoMulOne #0) (twoMul #1)) (twoMulOne #2)
noncomputable def nBit10 : ArithmeticSentence := ∀¹* nBit10B

lemma models_nBit10 : V↓[ℒₒᵣ] ⊧ nBit10 ↔ (∀ x y z : V, x + y = z → 2 * x + 1 + 2 * y = 2 * z + 1) := by
  simp [nBit10, nBit10B, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nBit10 : 𝗣𝗔 ⊢ nBit10 :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nBit10.mpr (fun x y z h ↦ by subst h; ring)

theorem lib_nBit10 : Lib nBit10 := Lib.of_pa pa_proves_nBit10

noncomputable def nBit10_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2)]
noncomputable def nBit10_c : V := eqFact (((𝟐 ^* bv 0) ^+ 𝟏) ^+ (𝟐 ^* bv 1)) ((𝟐 ^* bv 2) ^+ 𝟏)

lemma quote_nBit10B : (⌜Semiformula.lMap emb nBit10B⌝ : V) = impChain LAct nBit10_as nBit10_c := by
  unfold nBit10B nBit10_as nBit10_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nBit10 {x y z : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hz : IsSemiterm LAct 0 z) :
    nBit10_as.map (instOuter LAct [z, y, x]) = ([eqFact (x ^+ y) z] : List V) ∧
    instOuter LAct [z, y, x] nBit10_c = eqFact ((((𝟐 : V) ^* x) ^+ (𝟏 : V)) ^+ ((𝟐 : V) ^* y)) (((𝟐 : V) ^* z) ^+ (𝟏 : V)) := by
  have hes : ∀ e ∈ ([z, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hz]
  unfold nBit10_as nBit10_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 10: `∀ x y z w : V, x + y = z → z + 1 = w → 2 * x + 1 + (2 * y + 1) = 2 * w`. -/
noncomputable def nBit11B : ArithmeticSemisentence 4 := eqO (addO #0 #1) #2 🡒 eqO (addO #2 oneO) #3 🡒 eqO (addO (twoMulOne #0) (twoMulOne #1)) (twoMul #3)
noncomputable def nBit11 : ArithmeticSentence := ∀¹* nBit11B

lemma models_nBit11 : V↓[ℒₒᵣ] ⊧ nBit11 ↔ (∀ x y z w : V, x + y = z → z + 1 = w → 2 * x + 1 + (2 * y + 1) = 2 * w) := by
  simp [nBit11, nBit11B, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nBit11 : 𝗣𝗔 ⊢ nBit11 :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nBit11.mpr (fun x y z w h h' ↦ by subst h; subst h'; ring)

theorem lib_nBit11 : Lib nBit11 := Lib.of_pa pa_proves_nBit11

noncomputable def nBit11_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2), eqFact (bv 2 ^+ 𝟏) (bv 3)]
noncomputable def nBit11_c : V := eqFact (((𝟐 ^* bv 0) ^+ 𝟏) ^+ ((𝟐 ^* bv 1) ^+ 𝟏)) (𝟐 ^* bv 3)

lemma quote_nBit11B : (⌜Semiformula.lMap emb nBit11B⌝ : V) = impChain LAct nBit11_as nBit11_c := by
  unfold nBit11B nBit11_as nBit11_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nBit11 {x y z w : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hz : IsSemiterm LAct 0 z) (hw : IsSemiterm LAct 0 w) :
    nBit11_as.map (instOuter LAct [w, z, y, x]) = ([eqFact (x ^+ y) z, eqFact (z ^+ (𝟏 : V)) w] : List V) ∧
    instOuter LAct [w, z, y, x] nBit11_c = eqFact ((((𝟐 : V) ^* x) ^+ (𝟏 : V)) ^+ (((𝟐 : V) ^* y) ^+ (𝟏 : V))) ((𝟐 : V) ^* w) := by
  have hes : ∀ e ∈ ([w, z, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hz, hw]
  unfold nBit11_as nBit11_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 11: `∀ x y z : V, x + y = z → x ≤ z`. -/
noncomputable def nLeOfAddB : ArithmeticSemisentence 3 := eqO (addO #0 #1) #2 🡒 leF #0 #2
noncomputable def nLeOfAdd : ArithmeticSentence := ∀¹* nLeOfAddB

lemma models_nLeOfAdd : V↓[ℒₒᵣ] ⊧ nLeOfAdd ↔ (∀ x y z : V, x + y = z → x ≤ z) := by
  simp [nLeOfAdd, nLeOfAddB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nLeOfAdd : 𝗣𝗔 ⊢ nLeOfAdd :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nLeOfAdd.mpr (fun x y z h ↦ by subst h; exact le_self_add)

theorem lib_nLeOfAdd : Lib nLeOfAdd := Lib.of_pa pa_proves_nLeOfAdd

noncomputable def nLeOfAdd_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2)]
noncomputable def nLeOfAdd_c : V := leFact (bv 0) (bv 2)

lemma quote_nLeOfAddB : (⌜Semiformula.lMap emb nLeOfAddB⌝ : V) = impChain LAct nLeOfAdd_as nLeOfAdd_c := by
  unfold nLeOfAddB nLeOfAdd_as nLeOfAdd_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nLeOfAdd {x y z : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hz : IsSemiterm LAct 0 z) :
    nLeOfAdd_as.map (instOuter LAct [z, y, x]) = ([eqFact (x ^+ y) z] : List V) ∧
    instOuter LAct [z, y, x] nLeOfAdd_c = leFact x z := by
  have hes : ∀ e ∈ ([z, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hz]
  unfold nLeOfAdd_as nLeOfAdd_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 12: `∀ x w z : V, x + 1 = w → w ≤ z → x < z`. -/
noncomputable def nLtOfSuccLeB : ArithmeticSemisentence 3 := eqO (addO #0 oneO) #1 🡒 leF #1 #2 🡒 ltF #0 #2
noncomputable def nLtOfSuccLe : ArithmeticSentence := ∀¹* nLtOfSuccLeB

lemma models_nLtOfSuccLe : V↓[ℒₒᵣ] ⊧ nLtOfSuccLe ↔ (∀ x w z : V, x + 1 = w → w ≤ z → x < z) := by
  simp [nLtOfSuccLe, nLtOfSuccLeB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nLtOfSuccLe : 𝗣𝗔 ⊢ nLtOfSuccLe :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nLtOfSuccLe.mpr (fun x w z h h' ↦ by subst h; exact lt_of_lt_of_le (lt_add_one x) h')

theorem lib_nLtOfSuccLe : Lib nLtOfSuccLe := Lib.of_pa pa_proves_nLtOfSuccLe

noncomputable def nLtOfSuccLe_as : List V := [eqFact (bv 0 ^+ 𝟏) (bv 1), leFact (bv 1) (bv 2)]
noncomputable def nLtOfSuccLe_c : V := ltFact (bv 0) (bv 2)

lemma quote_nLtOfSuccLeB : (⌜Semiformula.lMap emb nLtOfSuccLeB⌝ : V) = impChain LAct nLtOfSuccLe_as nLtOfSuccLe_c := by
  unfold nLtOfSuccLeB nLtOfSuccLe_as nLtOfSuccLe_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nLtOfSuccLe {x w z : V} (hx : IsSemiterm LAct 0 x) (hw : IsSemiterm LAct 0 w) (hz : IsSemiterm LAct 0 z) :
    nLtOfSuccLe_as.map (instOuter LAct [z, w, x]) = ([eqFact (x ^+ (𝟏 : V)) w, leFact w z] : List V) ∧
    instOuter LAct [z, w, x] nLtOfSuccLe_c = ltFact x z := by
  have hes : ∀ e ∈ ([z, w, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hw, hz]
  unfold nLtOfSuccLe_as nLtOfSuccLe_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 13: `∀ a b c s t u n : V, a + b = s → s + c = t → t + 1 = u → u ≤ n → a + b + c + 1 ≤ n`. -/
noncomputable def nSum3SuccLeB : ArithmeticSemisentence 7 := eqO (addO #0 #1) #3 🡒 eqO (addO #3 #2) #4 🡒 eqO (addO #4 oneO) #5 🡒 leF #5 #6 🡒 leF (addO (addO (addO #0 #1) #2) oneO) #6
noncomputable def nSum3SuccLe : ArithmeticSentence := ∀¹* nSum3SuccLeB

lemma models_nSum3SuccLe : V↓[ℒₒᵣ] ⊧ nSum3SuccLe ↔ (∀ a b c s t u n : V, a + b = s → s + c = t → t + 1 = u → u ≤ n → a + b + c + 1 ≤ n) := by
  simp [nSum3SuccLe, nSum3SuccLeB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nSum3SuccLe : 𝗣𝗔 ⊢ nSum3SuccLe :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nSum3SuccLe.mpr (fun a b c s t u n h1 h2 h3 h4 ↦ by subst h1; subst h2; subst h3; exact h4)

theorem lib_nSum3SuccLe : Lib nSum3SuccLe := Lib.of_pa pa_proves_nSum3SuccLe

noncomputable def nSum3SuccLe_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 3), eqFact (bv 3 ^+ bv 2) (bv 4), eqFact (bv 4 ^+ 𝟏) (bv 5), leFact (bv 5) (bv 6)]
noncomputable def nSum3SuccLe_c : V := leFact (((bv 0 ^+ bv 1) ^+ bv 2) ^+ 𝟏) (bv 6)

lemma quote_nSum3SuccLeB : (⌜Semiformula.lMap emb nSum3SuccLeB⌝ : V) = impChain LAct nSum3SuccLe_as nSum3SuccLe_c := by
  unfold nSum3SuccLeB nSum3SuccLe_as nSum3SuccLe_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nSum3SuccLe {a b c s t u n : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) (hc : IsSemiterm LAct 0 c) (hs : IsSemiterm LAct 0 s) (ht : IsSemiterm LAct 0 t) (hu : IsSemiterm LAct 0 u) (hn : IsSemiterm LAct 0 n) :
    nSum3SuccLe_as.map (instOuter LAct [n, u, t, s, c, b, a]) = ([eqFact (a ^+ b) s, eqFact (s ^+ c) t, eqFact (t ^+ (𝟏 : V)) u, leFact u n] : List V) ∧
    instOuter LAct [n, u, t, s, c, b, a] nSum3SuccLe_c = leFact (((a ^+ b) ^+ c) ^+ (𝟏 : V)) n := by
  have hes : ∀ e ∈ ([n, u, t, s, c, b, a] : List V), IsSemiterm LAct 0 e := by simp [ha, hb, hc, hs, ht, hu, hn]
  unfold nSum3SuccLe_as nSum3SuccLe_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 14: `∀ a b s u n : V, a + b = s → s + 1 = u → u ≤ n → a + b + 1 ≤ n`. -/
noncomputable def nSum2SuccLeB : ArithmeticSemisentence 5 := eqO (addO #0 #1) #2 🡒 eqO (addO #2 oneO) #3 🡒 leF #3 #4 🡒 leF (addO (addO #0 #1) oneO) #4
noncomputable def nSum2SuccLe : ArithmeticSentence := ∀¹* nSum2SuccLeB

lemma models_nSum2SuccLe : V↓[ℒₒᵣ] ⊧ nSum2SuccLe ↔ (∀ a b s u n : V, a + b = s → s + 1 = u → u ≤ n → a + b + 1 ≤ n) := by
  simp [nSum2SuccLe, nSum2SuccLeB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nSum2SuccLe : 𝗣𝗔 ⊢ nSum2SuccLe :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nSum2SuccLe.mpr (fun a b s u n h1 h2 h3 ↦ by subst h1; subst h2; exact h3)

theorem lib_nSum2SuccLe : Lib nSum2SuccLe := Lib.of_pa pa_proves_nSum2SuccLe

noncomputable def nSum2SuccLe_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2), eqFact (bv 2 ^+ 𝟏) (bv 3), leFact (bv 3) (bv 4)]
noncomputable def nSum2SuccLe_c : V := leFact ((bv 0 ^+ bv 1) ^+ 𝟏) (bv 4)

lemma quote_nSum2SuccLeB : (⌜Semiformula.lMap emb nSum2SuccLeB⌝ : V) = impChain LAct nSum2SuccLe_as nSum2SuccLe_c := by
  unfold nSum2SuccLeB nSum2SuccLe_as nSum2SuccLe_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nSum2SuccLe {a b s u n : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) (hs : IsSemiterm LAct 0 s) (hu : IsSemiterm LAct 0 u) (hn : IsSemiterm LAct 0 n) :
    nSum2SuccLe_as.map (instOuter LAct [n, u, s, b, a]) = ([eqFact (a ^+ b) s, eqFact (s ^+ (𝟏 : V)) u, leFact u n] : List V) ∧
    instOuter LAct [n, u, s, b, a] nSum2SuccLe_c = leFact ((a ^+ b) ^+ (𝟏 : V)) n := by
  have hes : ∀ e ∈ ([n, u, s, b, a] : List V), IsSemiterm LAct 0 e := by simp [ha, hb, hs, hu, hn]
  unfold nSum2SuccLe_as nSum2SuccLe_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 15: `∀ a u n : V, a + 1 = u → u ≤ n → a + 1 ≤ n`. -/
noncomputable def nSuccLeB : ArithmeticSemisentence 3 := eqO (addO #0 oneO) #1 🡒 leF #1 #2 🡒 leF (addO #0 oneO) #2
noncomputable def nSuccLe : ArithmeticSentence := ∀¹* nSuccLeB

lemma models_nSuccLe : V↓[ℒₒᵣ] ⊧ nSuccLe ↔ (∀ a u n : V, a + 1 = u → u ≤ n → a + 1 ≤ n) := by
  simp [nSuccLe, nSuccLeB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nSuccLe : 𝗣𝗔 ⊢ nSuccLe :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nSuccLe.mpr (fun a u n h1 h2 ↦ by subst h1; exact h2)

theorem lib_nSuccLe : Lib nSuccLe := Lib.of_pa pa_proves_nSuccLe

noncomputable def nSuccLe_as : List V := [eqFact (bv 0 ^+ 𝟏) (bv 1), leFact (bv 1) (bv 2)]
noncomputable def nSuccLe_c : V := leFact (bv 0 ^+ 𝟏) (bv 2)

lemma quote_nSuccLeB : (⌜Semiformula.lMap emb nSuccLeB⌝ : V) = impChain LAct nSuccLe_as nSuccLe_c := by
  unfold nSuccLeB nSuccLe_as nSuccLe_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nSuccLe {a u n : V} (ha : IsSemiterm LAct 0 a) (hu : IsSemiterm LAct 0 u) (hn : IsSemiterm LAct 0 n) :
    nSuccLe_as.map (instOuter LAct [n, u, a]) = ([eqFact (a ^+ (𝟏 : V)) u, leFact u n] : List V) ∧
    instOuter LAct [n, u, a] nSuccLe_c = leFact (a ^+ (𝟏 : V)) n := by
  have hes : ∀ e ∈ ([n, u, a] : List V), IsSemiterm LAct 0 e := by simp [ha, hu, hn]
  unfold nSuccLe_as nSuccLe_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 16: `∀ a b s n : V, a + b = s → s ≤ n → a + b ≤ n`. -/
noncomputable def nSum2LeB : ArithmeticSemisentence 4 := eqO (addO #0 #1) #2 🡒 leF #2 #3 🡒 leF (addO #0 #1) #3
noncomputable def nSum2Le : ArithmeticSentence := ∀¹* nSum2LeB

lemma models_nSum2Le : V↓[ℒₒᵣ] ⊧ nSum2Le ↔ (∀ a b s n : V, a + b = s → s ≤ n → a + b ≤ n) := by
  simp [nSum2Le, nSum2LeB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nSum2Le : 𝗣𝗔 ⊢ nSum2Le :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nSum2Le.mpr (fun a b s n h1 h2 ↦ by subst h1; exact h2)

theorem lib_nSum2Le : Lib nSum2Le := Lib.of_pa pa_proves_nSum2Le

noncomputable def nSum2Le_as : List V := [eqFact (bv 0 ^+ bv 1) (bv 2), leFact (bv 2) (bv 3)]
noncomputable def nSum2Le_c : V := leFact (bv 0 ^+ bv 1) (bv 3)

lemma quote_nSum2LeB : (⌜Semiformula.lMap emb nSum2LeB⌝ : V) = impChain LAct nSum2Le_as nSum2Le_c := by
  unfold nSum2LeB nSum2Le_as nSum2Le_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nSum2Le {a b s n : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) (hs : IsSemiterm LAct 0 s) (hn : IsSemiterm LAct 0 n) :
    nSum2Le_as.map (instOuter LAct [n, s, b, a]) = ([eqFact (a ^+ b) s, leFact s n] : List V) ∧
    instOuter LAct [n, s, b, a] nSum2Le_c = leFact (a ^+ b) n := by
  have hes : ∀ e ∈ ([n, s, b, a] : List V), IsSemiterm LAct 0 e := by simp [ha, hb, hs, hn]
  unfold nSum2Le_as nSum2Le_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 17: `∀ x y w : V, x = y → y + 1 = w → x + 1 = w`. -/
noncomputable def nSuccCongB : ArithmeticSemisentence 3 := eqO #0 #1 🡒 eqO (addO #1 oneO) #2 🡒 eqO (addO #0 oneO) #2
noncomputable def nSuccCong : ArithmeticSentence := ∀¹* nSuccCongB

lemma models_nSuccCong : V↓[ℒₒᵣ] ⊧ nSuccCong ↔ (∀ x y w : V, x = y → y + 1 = w → x + 1 = w) := by
  simp [nSuccCong, nSuccCongB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nSuccCong : 𝗣𝗔 ⊢ nSuccCong :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nSuccCong.mpr (fun x y w h1 h2 ↦ by subst h1; exact h2)

theorem lib_nSuccCong : Lib nSuccCong := Lib.of_pa pa_proves_nSuccCong

noncomputable def nSuccCong_as : List V := [eqFact (bv 0) (bv 1), eqFact (bv 1 ^+ 𝟏) (bv 2)]
noncomputable def nSuccCong_c : V := eqFact (bv 0 ^+ 𝟏) (bv 2)

lemma quote_nSuccCongB : (⌜Semiformula.lMap emb nSuccCongB⌝ : V) = impChain LAct nSuccCong_as nSuccCong_c := by
  unfold nSuccCongB nSuccCong_as nSuccCong_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nSuccCong {x y w : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) (hw : IsSemiterm LAct 0 w) :
    nSuccCong_as.map (instOuter LAct [w, y, x]) = ([eqFact x y, eqFact (y ^+ (𝟏 : V)) w] : List V) ∧
    instOuter LAct [w, y, x] nSuccCong_c = eqFact (x ^+ (𝟏 : V)) w := by
  have hes : ∀ e ∈ ([w, y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy, hw]
  unfold nSuccCong_as nSuccCong_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

/-- Row 18: `∀ x y : V, x = y → x ≤ y`. -/
noncomputable def nLeOfEqB : ArithmeticSemisentence 2 := eqO #0 #1 🡒 leF #0 #1
noncomputable def nLeOfEq : ArithmeticSentence := ∀¹* nLeOfEqB

lemma models_nLeOfEq : V↓[ℒₒᵣ] ⊧ nLeOfEq ↔ (∀ x y : V, x = y → x ≤ y) := by
  simp [nLeOfEq, nLeOfEqB, eqO, addO, leF, ltF, twoMul, twoMulOne, oneO, zeroO, models_iff,
    Matrix.vecForall_iff, one_add_one_eq_two, le_def]

theorem pa_proves_nLeOfEq : 𝗣𝗔 ⊢ nLeOfEq :=
  Lib.pa_proves_of_models fun _ _ _ ↦ models_nLeOfEq.mpr (fun x y h ↦ by subst h; exact le_refl x)

theorem lib_nLeOfEq : Lib nLeOfEq := Lib.of_pa pa_proves_nLeOfEq

noncomputable def nLeOfEq_as : List V := [eqFact (bv 0) (bv 1)]
noncomputable def nLeOfEq_c : V := leFact (bv 0) (bv 1)

lemma quote_nLeOfEqB : (⌜Semiformula.lMap emb nLeOfEqB⌝ : V) = impChain LAct nLeOfEq_as nLeOfEq_c := by
  unfold nLeOfEqB nLeOfEq_as nLeOfEq_c
  simp only [quote_lMap_emb_imp, quote_eqO_closed, quote_leF_closed, quote_ltF_closed, quote_addO_closed,
    quote_twoMul_closed, quote_twoMulOne_closed, quote_oneO_closed, quote_zeroO_closed, quote_closed_bvar_m,
    impChain_cons, impChain_nil]
  try rfl

lemma inst_nLeOfEq {x y : V} (hx : IsSemiterm LAct 0 x) (hy : IsSemiterm LAct 0 y) :
    nLeOfEq_as.map (instOuter LAct [y, x]) = ([eqFact x y] : List V) ∧
    instOuter LAct [y, x] nLeOfEq_c = leFact x y := by
  have hes : ∀ e ∈ ([y, x] : List V), IsSemiterm LAct 0 e := by simp [hx, hy]
  unfold nLeOfEq_as nLeOfEq_c
  simp only [List.map, List.length_cons, List.length_nil]
  simp (disch := (simp [bv]; try norm_num)) only [instOuter_eqFact _ hes, instOuter_leFact _ hes, instOuter_ltFact _ hes]
  simp (disch := (simp [bv]; try norm_num)) only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    termSubst_qqAdd', termSubst_qqMul', termSubst_bv, termSubst_qqTwo', termSubst_qqOne', termSubst_qqZero',
    List.getD_cons_zero, List.getD_cons_succ]
  all_goals (constructor <;> first | rfl | trivial)

end rows

/-! ## 3. The table: the rows' proof codes and pieces, in every model

`NumTableOK tbl N B`: row `i` of `tbl` is `⟪dΛ, vecOf as, c⟫` — the row's `TAct`-proof code
(`Proof TAct dΛ (∀^m (impChain as c))`, `proofLen dΛ ≤ N`) with its pieces; `B` bounds every row body
and the three predicate codes `Peq/Ple/Plt`. `exists_numTable`: ONE standard `(N, B)` serves every
model (`Lib.univ_code` row by row). -/

section table

/-- The pieces of a row are semiformulas when its `impChain` is. -/
lemma pieces_of_impChain {n : V} : ∀ {as : List V} {c : V}, IsSemiformula LAct n (impChain LAct as c) →
    (∀ a ∈ as, IsSemiformula LAct n a) ∧ IsSemiformula LAct n c
  | [], _, h => ⟨fun _ h' ↦ absurd h' List.not_mem_nil, h⟩
  | a :: as, c, h => by
    rw [impChain_cons, IsSemiformula.imp] at h
    obtain ⟨has, hc⟩ := pieces_of_impChain h.2
    refine ⟨fun a' ha' ↦ ?_, hc⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact h.1
    · exact has a' ha'

/-- The code length of a quoted semisentence is its meta length, in every model (any arity). -/
lemma formulaLen_quote_semisentence_V' {m : ℕ} (χ : Semisentence LAct m) :
    formulaLen LAct (⌜χ⌝ : V) = ((formulaLenMeta (Rewriting.emb χ : Semiproposition LAct m) : ℕ) : V) := by
  rw [Sentence.quote_def, formulaLen_quote]

/-- The standard length of a row body (its embedded meta length). -/
def rowLen {m : ℕ} (Bd : ArithmeticSemisentence m) : ℕ :=
  formulaLenMeta (Rewriting.emb (Semiformula.lMap emb Bd) : Semiproposition LAct m)

/-- The `<` operator sentence over `LAct` (`RowInst.Plt = ⌜ltS⌝`). -/
noncomputable def ltS : Semisentence LAct 2 :=
  Semiformula.lMap emb (Rewriting.emb (Semiformula.Operator.LT.lt : Semiformula.Operator ℒₒᵣ 2).sentence : ArithmeticSemisentence 2)
lemma Plt_eq_quote : (Plt : V) = ⌜ltS⌝ := rfl

/-- Row `i` of `tbl` is `⟪dΛ, vecOf as, c⟫`, sound for `∀^m (impChain as c)` at length `≤ N`, body `≤ B`. -/
def NumRowOK (tbl : V) (i : ℕ) (N B : V) (m : ℕ) (as : List V) (c : V) : Prop :=
  π₁ (π₂ tbl.[(i : V)]) = vecOf as ∧ π₂ (π₂ tbl.[(i : V)]) = c ∧
  (∀ a ∈ as, IsSemiformula LAct (m : V) a) ∧ IsSemiformula LAct (m : V) c ∧
  Proof TAct (π₁ tbl.[(i : V)]) (allsIter m (impChain LAct as c)) ∧
  proofLen TAct (π₁ tbl.[(i : V)]) ≤ N ∧ formulaLen LAct (impChain LAct as c) ≤ B

lemma numRowOK_of {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c d : V}
    (Bd : ArithmeticSemisentence m)
    (hrow : tbl.[(i : V)] = ⟪d, vecOf as, c⟫)
    (hq : (⌜Semiformula.lMap emb Bd⌝ : V) = impChain LAct as c)
    (hd : Proof TAct d (qqAlls (⌜Semiformula.lMap emb Bd⌝ : V) (m : V))) (hN : proofLen TAct d ≤ N)
    (hB : ((rowLen Bd : ℕ) : V) ≤ B) : NumRowOK tbl i N B m as c := by
  have hsf : IsSemiformula LAct (m : V) (impChain LAct as c) := hq ▸ Sentence.quote_isSemiformula _
  obtain ⟨has, hc⟩ := pieces_of_impChain hsf
  refine ⟨by rw [hrow]; simp, by rw [hrow]; simp, has, hc, ?_, by rw [hrow]; simpa using hN, ?_⟩
  · rw [hrow, pi₁_pair, ← hq, ← qqAlls_natCast]; exact hd
  · rw [← hq, formulaLen_quote_semisentence_V']; exact hB

def rZeroAdd : ℕ := 0
def rAddZero : ℕ := 1
def rOneOne : ℕ := 2
def rZeroOne : ℕ := 3
def rOneAdd : ℕ := 4
def rEqRefl : ℕ := 5
def rCarry : ℕ := 6
def rBit00 : ℕ := 7
def rBit01 : ℕ := 8
def rBit10 : ℕ := 9
def rBit11 : ℕ := 10
def rLeOfAdd : ℕ := 11
def rLtOfSuccLe : ℕ := 12
def rSum3SuccLe : ℕ := 13
def rSum2SuccLe : ℕ := 14
def rSuccLe : ℕ := 15
def rSum2Le : ℕ := 16
def rSuccCong : ℕ := 17
def rLeOfEq : ℕ := 18

/-- **The table is sound**: every row, plus the bounds on the predicate codes. -/
def NumTableOK (tbl N B : V) : Prop :=
  NumRowOK tbl rZeroAdd N B 1 nZeroAdd_as nZeroAdd_c ∧
  NumRowOK tbl rAddZero N B 1 nAddZero_as nAddZero_c ∧
  NumRowOK tbl rOneOne N B 0 nOneOne_as nOneOne_c ∧
  NumRowOK tbl rZeroOne N B 0 nZeroOne_as nZeroOne_c ∧
  NumRowOK tbl rOneAdd N B 2 nOneAdd_as nOneAdd_c ∧
  NumRowOK tbl rEqRefl N B 1 nEqRefl_as nEqRefl_c ∧
  NumRowOK tbl rCarry N B 2 nCarry_as nCarry_c ∧
  NumRowOK tbl rBit00 N B 3 nBit00_as nBit00_c ∧
  NumRowOK tbl rBit01 N B 3 nBit01_as nBit01_c ∧
  NumRowOK tbl rBit10 N B 3 nBit10_as nBit10_c ∧
  NumRowOK tbl rBit11 N B 4 nBit11_as nBit11_c ∧
  NumRowOK tbl rLeOfAdd N B 3 nLeOfAdd_as nLeOfAdd_c ∧
  NumRowOK tbl rLtOfSuccLe N B 3 nLtOfSuccLe_as nLtOfSuccLe_c ∧
  NumRowOK tbl rSum3SuccLe N B 7 nSum3SuccLe_as nSum3SuccLe_c ∧
  NumRowOK tbl rSum2SuccLe N B 5 nSum2SuccLe_as nSum2SuccLe_c ∧
  NumRowOK tbl rSuccLe N B 3 nSuccLe_as nSuccLe_c ∧
  NumRowOK tbl rSum2Le N B 4 nSum2Le_as nSum2Le_c ∧
  NumRowOK tbl rSuccCong N B 3 nSuccCong_as nSuccCong_c ∧
  NumRowOK tbl rLeOfEq N B 2 nLeOfEq_as nLeOfEq_c ∧
  formulaLen LAct (Peq : V) ≤ B ∧
  formulaLen LAct (Ple : V) ≤ B ∧
  formulaLen LAct (Plt : V) ≤ B ∧
  1 ≤ B

/-- **A proof table for the closed binary-arithmetic library exists in every model**, with ONE
standard pair of bounds `(N, B)` (`Lib.univ_code` per row). -/
theorem exists_numTable : ∃ N B : ℕ, ∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁],
    ∃ tbl : V, NumTableOK tbl (N : V) (B : V) := by
  obtain ⟨N0, h0⟩ := (lib_nZeroAdd).univ_code
  obtain ⟨N1, h1⟩ := (lib_nAddZero).univ_code
  obtain ⟨N2, h2⟩ := (lib_nOneOne).univ_code
  obtain ⟨N3, h3⟩ := (lib_nZeroOne).univ_code
  obtain ⟨N4, h4⟩ := (lib_nOneAdd).univ_code
  obtain ⟨N5, h5⟩ := (lib_nEqRefl).univ_code
  obtain ⟨N6, h6⟩ := (lib_nCarry).univ_code
  obtain ⟨N7, h7⟩ := (lib_nBit00).univ_code
  obtain ⟨N8, h8⟩ := (lib_nBit01).univ_code
  obtain ⟨N9, h9⟩ := (lib_nBit10).univ_code
  obtain ⟨N10, h10⟩ := (lib_nBit11).univ_code
  obtain ⟨N11, h11⟩ := (lib_nLeOfAdd).univ_code
  obtain ⟨N12, h12⟩ := (lib_nLtOfSuccLe).univ_code
  obtain ⟨N13, h13⟩ := (lib_nSum3SuccLe).univ_code
  obtain ⟨N14, h14⟩ := (lib_nSum2SuccLe).univ_code
  obtain ⟨N15, h15⟩ := (lib_nSuccLe).univ_code
  obtain ⟨N16, h16⟩ := (lib_nSum2Le).univ_code
  obtain ⟨N17, h17⟩ := (lib_nSuccCong).univ_code
  obtain ⟨N18, h18⟩ := (lib_nLeOfEq).univ_code
  refine ⟨N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18, rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1, fun V _ _ ↦ ?_⟩
  obtain ⟨d0, hd0, hl0⟩ := h0 V
  obtain ⟨d1, hd1, hl1⟩ := h1 V
  obtain ⟨d2, hd2, hl2⟩ := h2 V
  obtain ⟨d3, hd3, hl3⟩ := h3 V
  obtain ⟨d4, hd4, hl4⟩ := h4 V
  obtain ⟨d5, hd5, hl5⟩ := h5 V
  obtain ⟨d6, hd6, hl6⟩ := h6 V
  obtain ⟨d7, hd7, hl7⟩ := h7 V
  obtain ⟨d8, hd8, hl8⟩ := h8 V
  obtain ⟨d9, hd9, hl9⟩ := h9 V
  obtain ⟨d10, hd10, hl10⟩ := h10 V
  obtain ⟨d11, hd11, hl11⟩ := h11 V
  obtain ⟨d12, hd12, hl12⟩ := h12 V
  obtain ⟨d13, hd13, hl13⟩ := h13 V
  obtain ⟨d14, hd14, hl14⟩ := h14 V
  obtain ⟨d15, hd15, hl15⟩ := h15 V
  obtain ⟨d16, hd16, hl16⟩ := h16 V
  obtain ⟨d17, hd17, hl17⟩ := h17 V
  obtain ⟨d18, hd18, hl18⟩ := h18 V
  refine ⟨vecOf [⟪d0, vecOf nZeroAdd_as, nZeroAdd_c⟫, ⟪d1, vecOf nAddZero_as, nAddZero_c⟫, ⟪d2, vecOf nOneOne_as, nOneOne_c⟫, ⟪d3, vecOf nZeroOne_as, nZeroOne_c⟫, ⟪d4, vecOf nOneAdd_as, nOneAdd_c⟫, ⟪d5, vecOf nEqRefl_as, nEqRefl_c⟫, ⟪d6, vecOf nCarry_as, nCarry_c⟫, ⟪d7, vecOf nBit00_as, nBit00_c⟫, ⟪d8, vecOf nBit01_as, nBit01_c⟫, ⟪d9, vecOf nBit10_as, nBit10_c⟫, ⟪d10, vecOf nBit11_as, nBit11_c⟫, ⟪d11, vecOf nLeOfAdd_as, nLeOfAdd_c⟫, ⟪d12, vecOf nLtOfSuccLe_as, nLtOfSuccLe_c⟫, ⟪d13, vecOf nSum3SuccLe_as, nSum3SuccLe_c⟫, ⟪d14, vecOf nSum2SuccLe_as, nSum2SuccLe_c⟫, ⟪d15, vecOf nSuccLe_as, nSuccLe_c⟫, ⟪d16, vecOf nSum2Le_as, nSum2Le_c⟫, ⟪d17, vecOf nSuccCong_as, nSuccCong_c⟫, ⟪d18, vecOf nLeOfEq_as, nLeOfEq_c⟫], ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact numRowOK_of nZeroAddB (by unfold rZeroAdd; rw [nth_vecOf _ 0 (by simp)]; rfl) quote_nZeroAddB hd0
      (le_trans hl0 (by exact_mod_cast (by omega : N0 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nZeroAddB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nAddZeroB (by unfold rAddZero; rw [nth_vecOf _ 1 (by simp)]; rfl) quote_nAddZeroB hd1
      (le_trans hl1 (by exact_mod_cast (by omega : N1 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nAddZeroB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nOneOneB (by unfold rOneOne; rw [nth_vecOf _ 2 (by simp)]; rfl) quote_nOneOneB hd2
      (le_trans hl2 (by exact_mod_cast (by omega : N2 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nOneOneB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nZeroOneB (by unfold rZeroOne; rw [nth_vecOf _ 3 (by simp)]; rfl) quote_nZeroOneB hd3
      (le_trans hl3 (by exact_mod_cast (by omega : N3 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nZeroOneB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nOneAddB (by unfold rOneAdd; rw [nth_vecOf _ 4 (by simp)]; rfl) quote_nOneAddB hd4
      (le_trans hl4 (by exact_mod_cast (by omega : N4 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nOneAddB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nEqReflB (by unfold rEqRefl; rw [nth_vecOf _ 5 (by simp)]; rfl) quote_nEqReflB hd5
      (le_trans hl5 (by exact_mod_cast (by omega : N5 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nEqReflB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nCarryB (by unfold rCarry; rw [nth_vecOf _ 6 (by simp)]; rfl) quote_nCarryB hd6
      (le_trans hl6 (by exact_mod_cast (by omega : N6 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nCarryB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nBit00B (by unfold rBit00; rw [nth_vecOf _ 7 (by simp)]; rfl) quote_nBit00B hd7
      (le_trans hl7 (by exact_mod_cast (by omega : N7 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nBit00B ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nBit01B (by unfold rBit01; rw [nth_vecOf _ 8 (by simp)]; rfl) quote_nBit01B hd8
      (le_trans hl8 (by exact_mod_cast (by omega : N8 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nBit01B ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nBit10B (by unfold rBit10; rw [nth_vecOf _ 9 (by simp)]; rfl) quote_nBit10B hd9
      (le_trans hl9 (by exact_mod_cast (by omega : N9 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nBit10B ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nBit11B (by unfold rBit11; rw [nth_vecOf _ 10 (by simp)]; rfl) quote_nBit11B hd10
      (le_trans hl10 (by exact_mod_cast (by omega : N10 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nBit11B ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nLeOfAddB (by unfold rLeOfAdd; rw [nth_vecOf _ 11 (by simp)]; rfl) quote_nLeOfAddB hd11
      (le_trans hl11 (by exact_mod_cast (by omega : N11 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nLeOfAddB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nLtOfSuccLeB (by unfold rLtOfSuccLe; rw [nth_vecOf _ 12 (by simp)]; rfl) quote_nLtOfSuccLeB hd12
      (le_trans hl12 (by exact_mod_cast (by omega : N12 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nLtOfSuccLeB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nSum3SuccLeB (by unfold rSum3SuccLe; rw [nth_vecOf _ 13 (by simp)]; rfl) quote_nSum3SuccLeB hd13
      (le_trans hl13 (by exact_mod_cast (by omega : N13 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nSum3SuccLeB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nSum2SuccLeB (by unfold rSum2SuccLe; rw [nth_vecOf _ 14 (by simp)]; rfl) quote_nSum2SuccLeB hd14
      (le_trans hl14 (by exact_mod_cast (by omega : N14 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nSum2SuccLeB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nSuccLeB (by unfold rSuccLe; rw [nth_vecOf _ 15 (by simp)]; rfl) quote_nSuccLeB hd15
      (le_trans hl15 (by exact_mod_cast (by omega : N15 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nSuccLeB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nSum2LeB (by unfold rSum2Le; rw [nth_vecOf _ 16 (by simp)]; rfl) quote_nSum2LeB hd16
      (le_trans hl16 (by exact_mod_cast (by omega : N16 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nSum2LeB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nSuccCongB (by unfold rSuccCong; rw [nth_vecOf _ 17 (by simp)]; rfl) quote_nSuccCongB hd17
      (le_trans hl17 (by exact_mod_cast (by omega : N17 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nSuccCongB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · exact numRowOK_of nLeOfEqB (by unfold rLeOfEq; rw [nth_vecOf _ 18 (by simp)]; rfl) quote_nLeOfEqB hd18
      (le_trans hl18 (by exact_mod_cast (by omega : N18 ≤ N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 + N8 + N9 + N10 + N11 + N12 + N13 + N14 + N15 + N16 + N17 + N18)))
      (by exact_mod_cast (by omega : rowLen nLeOfEqB ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1))
  · rw [Peq, formulaLen_quote_semisentence_V']; exact_mod_cast (by omega : formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1)
  · rw [Ple, formulaLen_quote_semisentence_V']; exact_mod_cast (by omega : formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1)
  · rw [Plt_eq_quote, formulaLen_quote_semisentence_V']; exact_mod_cast (by omega : formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1)
  · exact_mod_cast (by omega : 1 ≤ rowLen nZeroAddB + rowLen nAddZeroB + rowLen nOneOneB + rowLen nZeroOneB + rowLen nOneAddB + rowLen nEqReflB + rowLen nCarryB + rowLen nBit00B + rowLen nBit01B + rowLen nBit10B + rowLen nBit11B + rowLen nLeOfAddB + rowLen nLtOfSuccLeB + rowLen nSum3SuccLeB + rowLen nSum2SuccLeB + rowLen nSuccLeB + rowLen nSum2LeB + rowLen nSuccCongB + rowLen nLeOfEqB + formulaLenMeta (Rewriting.emb eqS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb leS : Semiproposition LAct 2) + formulaLenMeta (Rewriting.emb ltS : Semiproposition LAct 2) + 1)

end table

/-! ## 4. The combinators: the goal leaf, the lemma cut, a table-driven Horn use, the step shapes

A closed fact `A` is derived in the singleton context `sing A = {A}` (the goal, positive; a known
sub-fact `F` enters NEGATED by a lemma cut on its own derivation `dF`), by ONE row of the table
instantiated at witnesses `ev` whose antecedent instances are the cut-in facts and whose conclusion
instance IS `A`, closed by the leaf `goalLeaf` (`axL` on `A`/`neg A`). Three shapes: `step0` (no
sub-fact), `step1` (one), `step2` (two). Each is a Σ₁ function of its data (the row's proof code is
READ FROM the table), with a `DerivationOf` theorem and the uniform bound `nodeCost N B E`. -/

section combinators

/-- `axL (insert (neg A) Γ) A`: closes `insert (neg A) Γ` when `A ∈ Γ`. -/
noncomputable def goalLeaf (Γ A : V) : V := axL (insert (neg LAct A) Γ) A
noncomputable def goalLeafDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y Γ A. ∃ n, !(negGraph LAct) n A ∧ ∃ S, !insertDef S n Γ ∧ !axLGraph y S A”
instance goalLeaf_defined : 𝚺₁-Function₂ (goalLeaf : V → V → V) via goalLeafDef := .mk
  fun v ↦ by simp [goalLeafDef, neg.defined.iff, goalLeaf]

theorem goalLeaf_proof {Γ A : V} (hΓ : IsFormulaSet LAct Γ) (hA : IsFormula LAct A) (h : A ∈ Γ) :
    DerivationOf TAct (goalLeaf Γ A) (insert (neg LAct A) Γ) :=
  ⟨by simp [goalLeaf], Derivation.axL (by simp [hΓ, hA]) (by simp [h]) (by simp)⟩

theorem proofLen_goalLeaf_le {Γ A : V} (hΓ : IsFormulaSet LAct Γ) (hA : IsFormula LAct A) (h : A ∈ Γ) :
    proofLen TAct (goalLeaf Γ A) ≤ sequentLen LAct Γ + formulaLen LAct A + 1 := by
  have hpf := goalLeaf_proof hΓ hA h
  rw [proofLen_eq_of_graph hpf.2 (ProofLenGraph.axL_iff.mpr rfl)]
  have := sequentLen_insert_le (L := LAct) (neg LAct A) Γ
  rw [formulaLen_neg hA.isUFormula] at this
  gcongr

/-- The lemma cut (Chain's `lemmaCut`): `cutRule Γ F (wkRule (insert F Γ) dF) e`. -/
noncomputable def cut1 (Γ F dF e : V) : V := cutRule Γ F (wkToCode (insert F Γ) dF) e
noncomputable def cut1Def : 𝚺₁.Semisentence 5 := .mkSigma
  “y Γ F dF e. ∃ S, !insertDef S F Γ ∧ ∃ w, !wkRuleGraph w S dF ∧ !cutRuleGraph y Γ F w e”
instance cut1_defined : 𝚺₁-Function₄ (cut1 : V → V → V → V → V) via cut1Def := .mk
  fun v ↦ by simp [cut1Def, cut1, wkToCode]

theorem cut1_proof {Γ F dF e : V} (hΓ : IsFormulaSet LAct Γ) (hF : IsFormula LAct F)
    (hdF : DerivationOf TAct dF (insert F 0)) (he : DerivationOf TAct e (insert (neg LAct F) Γ)) :
    DerivationOf TAct (cut1 Γ F dF e) Γ := lemmaCut_proof hΓ hF hdF he

theorem proofLen_cut1_le {Γ F dF e : V} (hΓ : IsFormulaSet LAct Γ) (hF : IsFormula LAct F)
    (hdF : DerivationOf TAct dF (insert F 0)) (he : DerivationOf TAct e (insert (neg LAct F) Γ)) :
    proofLen TAct (cut1 Γ F dF e) ≤ proofLen TAct e + (proofLen TAct dF + 2 * sequentLen LAct Γ + 2 * formulaLen LAct F + 2) :=
  proofLen_lemmaCut_le hΓ hF hdF he

/-- Use row `i` of the table at witnesses `ev` to close the goal `A ∈ Γ`. -/
noncomputable def hornGoal (tbl i Γ ev A : V) : V :=
  useHornV LAct Γ ev (π₁ (π₂ tbl.[i])) (π₂ (π₂ tbl.[i])) (π₁ tbl.[i]) (goalLeaf Γ A)
noncomputable def hornGoalDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y tbl i Γ ev A. ∃ r, !nthDef r tbl i ∧ ∃ dΛ, !pi₁Def dΛ r ∧ ∃ p, !pi₂Def p r ∧ ∃ as, !pi₁Def as p ∧
    ∃ c, !pi₂Def c p ∧ ∃ g, !goalLeafDef g Γ A ∧ !(useHornVDef LAct) y Γ ev as c dΛ g”
instance hornGoal_defined : 𝚺₁-Function₅ (hornGoal : V → V → V → V → V → V) via hornGoalDef := .mk
  fun v ↦ by simp [hornGoalDef, goalLeaf_defined.iff, useHornV_defined.iff, hornGoal]

/-- Antecedent instances read off an `inst_` lemma. -/
lemma neg_mem_of_map {es as fs : List V} {Γ : V} (hmap : as.map (instOuter LAct es) = fs)
    (h : ∀ f ∈ fs, neg LAct f ∈ Γ) : ∀ a ∈ as, neg LAct (instOuter LAct es a) ∈ Γ :=
  fun _ ha ↦ h _ (hmap ▸ List.mem_map_of_mem ha)

theorem hornGoal_proof {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {Γ A : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) (hΓ : IsFormulaSet LAct Γ)
    (hneg : ∀ a ∈ as, neg LAct (instOuter LAct es a) ∈ Γ) (hc : instOuter LAct es c = A) (hA : A ∈ Γ) :
    DerivationOf TAct (hornGoal tbl (i : V) Γ (vecOf es) A) Γ := by
  obtain ⟨h1, h2, has, hcf, hΛ, -, -⟩ := hrow
  unfold hornGoal
  rw [h1, h2]
  have has' : ∀ a ∈ as, IsSemiformula LAct (es.length : V) a := by rw [hm]; exact has
  have hcf' : IsSemiformula LAct (es.length : V) c := by rw [hm]; exact hcf
  rw [useHornV_vecOf Γ es as has' hcf' hes]
  have hA' : IsFormula LAct A := hc ▸ isFormula_instOuter es hcf' hes
  refine useHornCode_proof has' hcf' hes hΓ (subset_refl Γ) hneg (by rw [hm]; exact hΛ) ?_
  rw [hc]; exact goalLeaf_proof hΓ hA' hA

/-- **The bound for a table-driven Horn use** (rows of arity `≤ 7` with `≤ 4` antecedents, witnesses
of length `≤ E`): `≤ N + 20|Γ| + 120·B·E + |A| + 480`. -/
theorem proofLen_hornGoal_le {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {Γ A E : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ E) (hE : 1 ≤ E) (hB : 1 ≤ B)
    (hΓ : IsFormulaSet LAct Γ)
    (hneg : ∀ a ∈ as, neg LAct (instOuter LAct es a) ∈ Γ) (hc : instOuter LAct es c = A) (hA : A ∈ Γ)
    (hm7 : m ≤ 7) (hj4 : as.length ≤ 4) :
    proofLen TAct (hornGoal tbl (i : V) Γ (vecOf es) A) ≤
      N + 20 * sequentLen LAct Γ + 120 * (B * E) + formulaLen LAct A + 480 := by
  obtain ⟨h1, h2, has, hcf, hΛ, hN, hlen⟩ := hrow
  unfold hornGoal
  rw [h1, h2]
  have hes₁ : ∀ e ∈ es, IsSemiterm LAct 0 e := fun e he ↦ (hes e he).1
  have has' : ∀ a ∈ as, IsSemiformula LAct (es.length : V) a := by rw [hm]; exact has
  have hcf' : IsSemiformula LAct (es.length : V) c := by rw [hm]; exact hcf
  rw [useHornV_vecOf Γ es as has' hcf' hes₁]
  have hA' : IsFormula LAct A := hc ▸ isFormula_instOuter es hcf' hes₁
  have hleaf : DerivationOf TAct (goalLeaf Γ A) (insert (neg LAct (instOuter LAct es c)) Γ) := by
    rw [hc]; exact goalLeaf_proof hΓ hA' hA
  have hleafLen := proofLen_goalLeaf_le hΓ hA' hA
  have hF : formulaLen LAct (impChain LAct as c) * E ≤ B * E :=
    mul_le_mul_of_nonneg_right hlen zero_le
  have hbound := proofLen_useHornCode_le (T := TAct) (E := E) (F := B * E) hE has' hcf' hes hΓ (subset_refl Γ)
    hneg (by rw [hm]; exact hΛ) hleaf hF
  refine le_trans hbound ?_
  have hm' : (es.length : V) ≤ 7 := by rw [hm]; exact_mod_cast hm7
  have hj' : (as.length : V) ≤ 4 := by exact_mod_cast hj4
  have hchain : formulaLen LAct (impChain LAct as c) ≤ B * E := le_trans hlen (le_mul_of_one_le_right zero_le hE)
  have hEF : E ≤ B * E := le_mul_of_one_le_left zero_le hB
  have hN' : proofLen TAct (π₁ tbl.[(i : V)]) ≤ N := hN
  calc proofLen TAct (π₁ tbl.[(i : V)]) + proofLen TAct (goalLeaf Γ A) + ((es.length : V) + 3) * sequentLen LAct Γ
        + ((es.length : V) + 1) * ((es.length : V) + 1) * (B * E + (es.length : V))
        + formulaLen LAct (impChain LAct as c) + (es.length : V) * E + 2 * (es.length : V) + 3
        + (2 * (as.length : V) + 1) * (sequentLen LAct Γ + ((as.length : V) + 1) * (B * E) + 1)
      ≤ N + (sequentLen LAct Γ + formulaLen LAct A + 1) + (7 + 3) * sequentLen LAct Γ
        + (7 + 1) * (7 + 1) * (B * E + 7) + B * E + 7 * (B * E) + 2 * 7 + 3
        + (2 * 4 + 1) * (sequentLen LAct Γ + (4 + 1) * (B * E) + 1) := by
        gcongr
    _ = N + 20 * sequentLen LAct Γ + 117 * (B * E) + formulaLen LAct A + 475 := by ring
    _ ≤ N + 20 * sequentLen LAct Γ + 120 * (B * E) + formulaLen LAct A + 480 := by
        have h1 : (117 : V) * (B * E) ≤ 120 * (B * E) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
        have h2 : (475 : V) ≤ 480 := by norm_num
        calc N + 20 * sequentLen LAct Γ + 117 * (B * E) + formulaLen LAct A + 475
            ≤ N + 20 * sequentLen LAct Γ + 120 * (B * E) + formulaLen LAct A + 480 := by gcongr

/-! ### The step shapes -/

/-- The singleton context `{A}`. -/
noncomputable def sing (A : V) : V := insert A 0

lemma isFormulaSet_sing {A : V} (hA : IsFormula LAct A) : IsFormulaSet LAct (sing A) := by
  simp only [sing, IsFormulaSet.insert_iff, hA, true_and]
  exact IsFormulaSet.empty

lemma sequentLen_sing_le (A : V) : sequentLen LAct (sing A) ≤ formulaLen LAct A := by
  unfold sing
  refine le_trans (sequentLen_insert_le _ _) ?_
  rw [show (0 : V) = ∅ from rfl, sequentLen_empty, zero_add]

lemma mem_sing (A : V) : A ∈ sing A := by simp [sing]

/-- No sub-fact: `hornGoal tbl i {A} ev A`. -/
noncomputable def step0 (tbl i ev A : V) : V := hornGoal tbl i (sing A) ev A
/-- One sub-fact `F` (derivation `dF`), cut in first. -/
noncomputable def step1 (tbl i F dF ev A : V) : V :=
  cut1 (sing A) F dF (hornGoal tbl i (insert (neg LAct F) (sing A)) ev A)
/-- Two sub-facts `F₁, F₂`. -/
noncomputable def step2 (tbl i F₁ d₁ F₂ d₂ ev A : V) : V :=
  cut1 (sing A) F₁ d₁ (cut1 (insert (neg LAct F₁) (sing A)) F₂ d₂
    (hornGoal tbl i (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) ev A))

noncomputable def step0Def : 𝚺₁.Semisentence 5 := .mkSigma
  “y tbl i ev A. ∃ S, !insertDef S A 0 ∧ !hornGoalDef y tbl i S ev A”
instance step0_defined : 𝚺₁-Function₄ (step0 : V → V → V → V → V) via step0Def := .mk
  fun v ↦ by simp [step0Def, hornGoal_defined.iff, step0, sing]

noncomputable def step1Def : 𝚺₁.Semisentence 7 := .mkSigma
  “y tbl i F dF ev A. ∃ S, !insertDef S A 0 ∧ ∃ nF, !(negGraph LAct) nF F ∧ ∃ S', !insertDef S' nF S ∧
    ∃ h, !hornGoalDef h tbl i S' ev A ∧ !cut1Def y S F dF h”
instance step1_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ step1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) step1Def := .mk
  fun v ↦ by simp [step1Def, neg.defined.iff, hornGoal_defined.iff, cut1_defined.iff, step1, sing]

noncomputable def step2Def : 𝚺₁.Semisentence 9 := .mkSigma
  “y tbl i F₁ d₁ F₂ d₂ ev A. ∃ S, !insertDef S A 0 ∧ ∃ n₁, !(negGraph LAct) n₁ F₁ ∧ ∃ S₁, !insertDef S₁ n₁ S ∧
    ∃ n₂, !(negGraph LAct) n₂ F₂ ∧ ∃ S₂, !insertDef S₂ n₂ S₁ ∧ ∃ h, !hornGoalDef h tbl i S₂ ev A ∧
    ∃ c₂, !cut1Def c₂ S₁ F₂ d₂ h ∧ !cut1Def y S F₁ d₁ c₂”
instance step2_defined :
    𝚺₁.DefinedFunction (fun v : Fin 8 → V ↦ step2 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) step2Def := .mk
  fun v ↦ by simp [step2Def, neg.defined.iff, hornGoal_defined.iff, cut1_defined.iff, step2, sing]

/-- The uniform per-node cost: `N + 700·B·E` (`E` bounds every term length of the node, `B` every
row body and the predicate codes; `800` fits the four-cut shape `stepL` too). -/
noncomputable def nodeCost (N B E : V) : V := N + 800 * (B * E)

theorem step0_proof {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) (hA : IsFormula LAct A)
    (hmap : as.map (instOuter LAct es) = []) (hc : instOuter LAct es c = A) :
    DerivationOf TAct (step0 tbl (i : V) (vecOf es) A) (sing A) :=
  hornGoal_proof hrow es hm hes (isFormulaSet_sing hA)
    (neg_mem_of_map hmap (fun _ h ↦ absurd h List.not_mem_nil)) hc (mem_sing A)

theorem step1_proof {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A F dF : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) (hA : IsFormula LAct A) (hF : IsFormula LAct F)
    (hdF : DerivationOf TAct dF (sing F))
    (hmap : as.map (instOuter LAct es) = [F]) (hc : instOuter LAct es c = A) :
    DerivationOf TAct (step1 tbl (i : V) F dF (vecOf es) A) (sing A) :=
  cut1_proof (isFormulaSet_sing hA) hF hdF
    (hornGoal_proof hrow es hm hes (by simp [isFormulaSet_sing hA, hF])
      (neg_mem_of_map hmap (fun f hf ↦ by simp at hf; subst hf; simp)) hc (by simp [mem_sing]))

theorem step2_proof {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A F₁ d₁ F₂ d₂ : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) (hA : IsFormula LAct A) (hF₁ : IsFormula LAct F₁)
    (hF₂ : IsFormula LAct F₂) (hd₁ : DerivationOf TAct d₁ (sing F₁)) (hd₂ : DerivationOf TAct d₂ (sing F₂))
    (hmap : as.map (instOuter LAct es) = [F₁, F₂]) (hc : instOuter LAct es c = A) :
    DerivationOf TAct (step2 tbl (i : V) F₁ d₁ F₂ d₂ (vecOf es) A) (sing A) :=
  cut1_proof (isFormulaSet_sing hA) hF₁ hd₁
    (cut1_proof (by simp [isFormulaSet_sing hA, hF₁]) hF₂ hd₂
      (hornGoal_proof hrow es hm hes (by simp [isFormulaSet_sing hA, hF₁, hF₂])
        (neg_mem_of_map hmap (fun f hf ↦ by simp at hf; rcases hf with rfl | rfl <;> simp)) hc
        (by simp [mem_sing])))

/-! ### The step bounds: each shape costs the sub-derivations plus ONE `nodeCost` -/

lemma one_le_BE {B E : V} (hB : 1 ≤ B) (hE : 1 ≤ E) : 1 ≤ B * E :=
  le_trans hB (le_mul_of_one_le_right zero_le hE)

theorem proofLen_step0_le {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A E : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ E) (hE : 1 ≤ E) (hB : 1 ≤ B)
    (hA : IsFormula LAct A) (hmap : as.map (instOuter LAct es) = []) (hc : instOuter LAct es c = A)
    (hm7 : m ≤ 7) (hj4 : as.length ≤ 4) (hAP : formulaLen LAct A ≤ B * E) :
    proofLen TAct (step0 tbl (i : V) (vecOf es) A) ≤ nodeCost N B E := by
  have h1 : 1 ≤ B * E := one_le_BE hB hE
  have hsA : sequentLen LAct (sing A) ≤ B * E := le_trans (sequentLen_sing_le A) hAP
  have hh := proofLen_hornGoal_le hrow es hm hes hE hB (isFormulaSet_sing hA)
    (neg_mem_of_map hmap (fun _ h ↦ absurd h List.not_mem_nil)) hc (mem_sing A) hm7 hj4
  have e480 : (480 : V) ≤ 480 * (B * E) := le_mul_of_one_le_right zero_le h1
  unfold step0 nodeCost
  refine le_trans hh ?_
  calc N + 20 * sequentLen LAct (sing A) + 120 * (B * E) + formulaLen LAct A + 480
      ≤ N + 20 * (B * E) + 120 * (B * E) + B * E + 480 * (B * E) := by gcongr
    _ = N + 621 * (B * E) := by ring
    _ ≤ N + 800 * (B * E) := by gcongr; norm_num

theorem proofLen_step1_le {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A F dF E : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ E) (hE : 1 ≤ E) (hB : 1 ≤ B)
    (hA : IsFormula LAct A) (hF : IsFormula LAct F) (hdF : DerivationOf TAct dF (sing F))
    (hmap : as.map (instOuter LAct es) = [F]) (hc : instOuter LAct es c = A)
    (hm7 : m ≤ 7) (hj4 : as.length ≤ 4) (hAP : formulaLen LAct A ≤ B * E) (hFP : formulaLen LAct F ≤ B * E) :
    proofLen TAct (step1 tbl (i : V) F dF (vecOf es) A) ≤ proofLen TAct dF + nodeCost N B E := by
  have h1 : 1 ≤ B * E := one_le_BE hB hE
  have hes₁ : ∀ e ∈ es, IsSemiterm LAct 0 e := fun e he ↦ (hes e he).1
  have hΓ' : IsFormulaSet LAct (insert (neg LAct F) (sing A)) := by simp [isFormulaSet_sing hA, hF]
  have hΓ'len : sequentLen LAct (insert (neg LAct F) (sing A)) ≤ B * E + B * E := by
    refine le_trans (sequentLen_insert_le _ _) ?_
    rw [formulaLen_neg hF.isUFormula]
    exact add_le_add (le_trans (sequentLen_sing_le A) hAP) hFP
  have hsA : sequentLen LAct (sing A) ≤ B * E := le_trans (sequentLen_sing_le A) hAP
  have hneg := neg_mem_of_map (Γ := insert (neg LAct F) (sing A)) hmap (fun f hf ↦ by simp at hf; subst hf; simp)
  have hh := proofLen_hornGoal_le hrow es hm hes hE hB hΓ' hneg hc (by simp [mem_sing]) hm7 hj4
  have hhorn := hornGoal_proof hrow es hm hes₁ hΓ' hneg hc (by simp [mem_sing])
  have hcut := proofLen_cut1_le (isFormulaSet_sing hA) hF hdF hhorn
  have e480 : (480 : V) ≤ 480 * (B * E) := le_mul_of_one_le_right zero_le h1
  have e2 : (2 : V) ≤ 2 * (B * E) := le_mul_of_one_le_right zero_le h1
  unfold step1 nodeCost
  refine le_trans hcut ?_
  calc proofLen TAct (hornGoal tbl (i : V) (insert (neg LAct F) (sing A)) (vecOf es) A)
        + (proofLen TAct dF + 2 * sequentLen LAct (sing A) + 2 * formulaLen LAct F + 2)
      ≤ (N + 20 * (B * E + B * E) + 120 * (B * E) + B * E + 480 * (B * E))
        + (proofLen TAct dF + 2 * (B * E) + 2 * (B * E) + 2 * (B * E)) := by
        gcongr
        exact le_trans hh (by gcongr)
    _ = proofLen TAct dF + (N + 647 * (B * E)) := by ring
    _ ≤ proofLen TAct dF + (N + 800 * (B * E)) := by gcongr; norm_num

theorem proofLen_step2_le {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A F₁ d₁ F₂ d₂ E : V} (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ E) (hE : 1 ≤ E) (hB : 1 ≤ B)
    (hA : IsFormula LAct A) (hF₁ : IsFormula LAct F₁) (hF₂ : IsFormula LAct F₂)
    (hd₁ : DerivationOf TAct d₁ (sing F₁)) (hd₂ : DerivationOf TAct d₂ (sing F₂))
    (hmap : as.map (instOuter LAct es) = [F₁, F₂]) (hc : instOuter LAct es c = A)
    (hm7 : m ≤ 7) (hj4 : as.length ≤ 4) (hAP : formulaLen LAct A ≤ B * E)
    (hF₁P : formulaLen LAct F₁ ≤ B * E) (hF₂P : formulaLen LAct F₂ ≤ B * E) :
    proofLen TAct (step2 tbl (i : V) F₁ d₁ F₂ d₂ (vecOf es) A) ≤ proofLen TAct d₁ + proofLen TAct d₂ + nodeCost N B E := by
  have h1 : 1 ≤ B * E := one_le_BE hB hE
  have hes₁ : ∀ e ∈ es, IsSemiterm LAct 0 e := fun e he ↦ (hes e he).1
  have hΓ₁ : IsFormulaSet LAct (insert (neg LAct F₁) (sing A)) := by simp [isFormulaSet_sing hA, hF₁]
  have hΓ₂ : IsFormulaSet LAct (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) := by
    simp [isFormulaSet_sing hA, hF₁, hF₂]
  have hsA : sequentLen LAct (sing A) ≤ B * E := le_trans (sequentLen_sing_le A) hAP
  have hΓ₁len : sequentLen LAct (insert (neg LAct F₁) (sing A)) ≤ B * E + B * E := by
    refine le_trans (sequentLen_insert_le _ _) ?_
    rw [formulaLen_neg hF₁.isUFormula]
    exact add_le_add hsA hF₁P
  have hΓ₂len : sequentLen LAct (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) ≤ B * E + B * E + B * E := by
    refine le_trans (sequentLen_insert_le _ _) ?_
    rw [formulaLen_neg hF₂.isUFormula]
    exact add_le_add hΓ₁len hF₂P
  have hneg := neg_mem_of_map (Γ := insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) hmap
    (fun f hf ↦ by simp at hf; rcases hf with rfl | rfl <;> simp)
  have hh := proofLen_hornGoal_le hrow es hm hes hE hB hΓ₂ hneg hc (by simp [mem_sing]) hm7 hj4
  have hhorn := hornGoal_proof hrow es hm hes₁ hΓ₂ hneg hc (by simp [mem_sing])
  have hcut₂ := proofLen_cut1_le hΓ₁ hF₂ hd₂ hhorn
  have hinner := cut1_proof hΓ₁ hF₂ hd₂ hhorn
  have hcut₁ := proofLen_cut1_le (isFormulaSet_sing hA) hF₁ hd₁ hinner
  have e480 : (480 : V) ≤ 480 * (B * E) := le_mul_of_one_le_right zero_le h1
  have e2 : (2 : V) ≤ 2 * (B * E) := le_mul_of_one_le_right zero_le h1
  unfold step2 nodeCost
  refine le_trans hcut₁ ?_
  calc proofLen TAct (cut1 (insert (neg LAct F₁) (sing A)) F₂ d₂
          (hornGoal tbl (i : V) (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) (vecOf es) A))
        + (proofLen TAct d₁ + 2 * sequentLen LAct (sing A) + 2 * formulaLen LAct F₁ + 2)
      ≤ ((N + 20 * (B * E + B * E + B * E) + 120 * (B * E) + B * E + 480 * (B * E))
          + (proofLen TAct d₂ + 2 * (B * E + B * E) + 2 * (B * E) + 2 * (B * E)))
        + (proofLen TAct d₁ + 2 * (B * E) + 2 * (B * E) + 2 * (B * E)) := by
        gcongr
        refine le_trans hcut₂ ?_
        gcongr
        exact le_trans hh (by gcongr)
    _ = proofLen TAct d₁ + proofLen TAct d₂ + (N + 675 * (B * E)) := by ring
    _ ≤ proofLen TAct d₁ + proofLen TAct d₂ + (N + 800 * (B * E)) := by gcongr; norm_num

end combinators

/-! ## 5. The successor chain: `succFact z := binNumeral z + 1 = binNumeral (z + 1)`

`succCode tbl z` — a `Fixpoint` on `⟪z, d⟫` (parameter `tbl`): `z = 0` by row `zeroOne`, `z = 1` by
`oneOne`, `z = 2m` by `eqRefl` at `binNumeral (2m + 1)` (the fact is syntactically reflexive), `z = 2m + 1`
by `carry` at `(binNumeral m, binNumeral (m + 1))` from the fact for `m` — a CHAIN of `‖z‖ + 1` nodes. -/

section succ

/-- `|binNumeral n| ≤ 6‖n‖ + 1` in every model (`Assembly/Uniform.termLen_binNumeral_le_V` at `Type*`). -/
theorem termLen_binNumeral_le (n : V) : termLen LAct (binNumeral n) ≤ 6 * ‖n‖ + 1 := by
  induction n using ISigma1.pi1_order_induction with
  | hP => definability
  | ind n ih =>
    rcases zero_one_or_two_le n with rfl | rfl | h2
    · rw [termLen_binNumeral_zero, length_zero]; simp
    · rw [termLen_binNumeral_one, length_one, mul_one]; exact le_add_self
    obtain ⟨hm, hlt, he | ho⟩ := two_le_cases h2
    · have ih' := ih (n / 2) hlt
      rw [he, termLen_binNumeral_two_mul hm, length_two_mul_of_pos (lt_of_lt_of_le zero_lt_one hm)]
      calc termLen LAct (binNumeral (n / 2)) + 4 ≤ (6 * ‖n / 2‖ + 1) + 4 := by gcongr
        _ ≤ (6 * ‖n / 2‖ + 1) + 4 + 2 := le_self_add
        _ = 6 * (‖n / 2‖ + 1) + 1 := by ring
    · have ih' := ih (n / 2) hlt
      rw [ho, termLen_binNumeral_two_mul_add_one hm, length_two_mul_add_one]
      calc termLen LAct (binNumeral (n / 2)) + 6 ≤ (6 * ‖n / 2‖ + 1) + 6 := by gcongr
        _ = 6 * (‖n / 2‖ + 1) + 1 := by ring

/-- `succFact z := binNumeral z + 1 = binNumeral (z + 1)`. -/
noncomputable def succFact (z : V) : V := eqFact (binNumeral z ^+ 𝟏) (binNumeral (z + 1))
noncomputable def succFactDef : 𝚺₁.Semisentence 2 := .mkSigma
  “y z. ∃ t, !binNumeralGraph t z ∧ ∃ s, !qqAddGraph s t ↑Arithmetic.one ∧ ∃ t', !binNumeralGraph t' (z + 1) ∧ !eqFactDef y s t'”
instance succFact_defined : 𝚺₁-Function₁ (succFact : V → V) via succFactDef := .mk fun v ↦ by
  simp [succFactDef, binNumeral.defined.iff, qqAdd_defined.iff, eqFact_defined.iff, succFact, numeral_eq_natCast]
instance succFact_definable : 𝚺₁-Function₁ (succFact : V → V) := succFact_defined.to_definable

noncomputable def singDef : 𝚺₁.Semisentence 2 := .mkSigma “y A. !insertDef y A 0”
instance sing_defined : 𝚺₁-Function₁ (sing : V → V) via singDef := .mk fun v ↦ by simp [singDef, sing]
instance sing_definable : 𝚺₁-Function₁ (sing : V → V) := sing_defined.to_definable

def nodeCostDef : 𝚺₀.Semisentence 4 := .mkSigma “y N B E. y = N + 800 * (B * E)”
instance nodeCost_defined : 𝚺₀-Function₃ (nodeCost : V → V → V → V) via nodeCostDef := .mk fun v ↦ by
  simp [nodeCostDef, nodeCost, numeral_eq_natCast]
instance nodeCost_definable : 𝚺₀-Function₃ (nodeCost : V → V → V → V) := nodeCost_defined.to_definable

lemma nodeCost_mono {N B E E' : V} (h : E ≤ E') : nodeCost N B E ≤ nodeCost N B E' := by
  unfold nodeCost; gcongr

lemma isFormula_succFact (z : V) : IsFormula LAct (succFact z) :=
  isFormula_eqFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 _)

lemma termLen_binNumeral_add_one (z : V) : termLen LAct (binNumeral z ^+ 𝟏) = termLen LAct (binNumeral z) + 2 := by
  rw [termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_binNumeral_LAct 0 z).isUTerm (isSemiterm_qqOne_LAct 0).isUTerm,
    termLen_qqOne isFunc_LAct_oneIndex]
  ring

/-- `|succFact z| ≤ B·E` once `B ≥ |Peq|` and `E ≥ 6‖z + 1‖ + 3`. -/
lemma formulaLen_succFact_le {B E z : V} (hPeq : formulaLen LAct (Peq : V) ≤ B) (hE : 6 * ‖z + 1‖ + 3 ≤ E) :
    formulaLen LAct (succFact z) ≤ B * E := by
  have hE1 : 1 ≤ E := le_trans (by norm_num) (le_trans le_add_self hE)
  have h1 : termLen LAct (binNumeral z ^+ 𝟏) ≤ E := by
    rw [termLen_binNumeral_add_one]
    calc termLen LAct (binNumeral z) + 2 ≤ (6 * ‖z‖ + 1) + 2 := by gcongr; exact termLen_binNumeral_le z
      _ ≤ 6 * ‖z + 1‖ + 3 := by
          have := length_monotone (le_self_add : z ≤ z + 1)
          calc 6 * ‖z‖ + 1 + 2 = 6 * ‖z‖ + 3 := by ring
            _ ≤ 6 * ‖z + 1‖ + 3 := by gcongr
      _ ≤ E := hE
  have h2 : termLen LAct (binNumeral (z + 1)) ≤ E :=
    le_trans (termLen_binNumeral_le _) (le_trans (by gcongr; norm_num : 6 * ‖z + 1‖ + 1 ≤ 6 * ‖z + 1‖ + 3) hE)
  exact le_trans (formulaLen_eqFact_le hE1 (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 _) h1 h2)
    (mul_le_mul_of_nonneg_right hPeq zero_le)

lemma termLen_binNumeral_le_E {x z E : V} (hx : x ≤ z + 1) (hE : 6 * ‖z + 1‖ + 3 ≤ E) : termLen LAct (binNumeral x) ≤ E :=
  le_trans (termLen_binNumeral_le x) (le_trans (by have := length_monotone hx; gcongr; norm_num) hE)

namespace SuccG

/-- The graph: `⟪z, d⟫` where `d` is the successor-fact derivation of `z`. -/
def Phi (tbl : V) (C : Set V) (pr : V) : Prop :=
  ∃ z d, pr = ⟪z, d⟫ ∧
  ( (z = 0 ∧ d = step0 tbl 3 (vecOf []) (succFact 0)) ∨
    (z = 1 ∧ d = step0 tbl 2 (vecOf []) (succFact 1)) ∨
    (∃ m, 1 ≤ m ∧ z = 2 * m ∧ d = step0 tbl 5 (vecOf [binNumeral (2 * m + 1)]) (succFact z)) ∨
    (∃ m d', 1 ≤ m ∧ z = 2 * m + 1 ∧ ⟪m, d'⟫ ∈ C ∧
      d = step1 tbl 6 (succFact m) d' (vecOf [binNumeral (m + 1), binNumeral m]) (succFact z)) )

noncomputable def blueprint : Fixpoint.Blueprint 1 := ⟨.mkDelta
  (.mkSigma “pr C tbl.
    ∃ z <⁺ pr, ∃ d <⁺ pr, !pairDef pr z d ∧
    ( (z = 0 ∧ ∃ A, !succFactDef A 0 ∧ ∃ x, !step0Def x tbl 3 0 A ∧ d = x) ∨
      (z = 1 ∧ ∃ A, !succFactDef A 1 ∧ ∃ x, !step0Def x tbl 2 0 A ∧ d = x) ∨
      (∃ m < z, 1 ≤ m ∧ z = 2 * m ∧ ∃ t, !binNumeralGraph t (2 * m + 1) ∧ ∃ ev, !adjoinDef ev t 0 ∧
        ∃ A, !succFactDef A z ∧ ∃ x, !step0Def x tbl 5 ev A ∧ d = x) ∨
      (∃ m < z, ∃ d' < d, 1 ≤ m ∧ z = 2 * m + 1 ∧ :⟪m, d'⟫:∈ C ∧ ∃ F, !succFactDef F m ∧
        ∃ t1, !binNumeralGraph t1 (m + 1) ∧ ∃ t0, !binNumeralGraph t0 m ∧ ∃ v0, !adjoinDef v0 t0 0 ∧
        ∃ ev, !adjoinDef ev t1 v0 ∧ ∃ A, !succFactDef A z ∧ ∃ x, !step1Def x tbl 6 F d' ev A ∧ d = x) )”)
  (.mkPi “pr C tbl.
    ∃ z <⁺ pr, ∃ d <⁺ pr, !pairDef pr z d ∧
    ( (z = 0 ∧ ∀ A, !succFactDef A 0 → ∀ x, !step0Def x tbl 3 0 A → d = x) ∨
      (z = 1 ∧ ∀ A, !succFactDef A 1 → ∀ x, !step0Def x tbl 2 0 A → d = x) ∨
      (∃ m < z, 1 ≤ m ∧ z = 2 * m ∧ ∀ t, !binNumeralGraph t (2 * m + 1) → ∀ ev, !adjoinDef ev t 0 →
        ∀ A, !succFactDef A z → ∀ x, !step0Def x tbl 5 ev A → d = x) ∨
      (∃ m < z, ∃ d' < d, 1 ≤ m ∧ z = 2 * m + 1 ∧ :⟪m, d'⟫:∈ C ∧ ∀ F, !succFactDef F m →
        ∀ t1, !binNumeralGraph t1 (m + 1) → ∀ t0, !binNumeralGraph t0 m → ∀ v0, !adjoinDef v0 t0 0 →
        ∀ ev, !adjoinDef ev t1 v0 → ∀ A, !succFactDef A z → ∀ x, !step1Def x tbl 6 F d' ev A → d = x) )”)⟩

lemma d_lt_step1 (tbl i F d' ev A : V) : d' < step1 tbl i F d' ev A :=
  lt_trans (d_lt_wkRule _ _) (d₁_lt_cutRule _ _ _ _)

/-- `Phi` with the bounds the blueprint carries. -/
private lemma phi_iff (tbl C pr : V) :
    Phi tbl {x | x ∈ C} pr ↔
    ∃ z ≤ pr, ∃ d ≤ pr, pr = ⟪z, d⟫ ∧
    ( (z = 0 ∧ d = step0 tbl 3 (vecOf []) (succFact 0)) ∨
      (z = 1 ∧ d = step0 tbl 2 (vecOf []) (succFact 1)) ∨
      (∃ m < z, 1 ≤ m ∧ z = 2 * m ∧ d = step0 tbl 5 (vecOf [binNumeral (2 * m + 1)]) (succFact z)) ∨
      (∃ m < z, ∃ d' < d, 1 ≤ m ∧ z = 2 * m + 1 ∧ ⟪m, d'⟫ ∈ C ∧
        d = step1 tbl 6 (succFact m) d' (vecOf [binNumeral (m + 1), binNumeral m]) (succFact z)) ) := by
  constructor
  · rintro ⟨z, d, rfl, h⟩
    refine ⟨z, le_pair_left _ _, d, le_pair_right _ _, rfl, ?_⟩
    rcases h with h | h | ⟨m, hm, rfl, rfl⟩ | ⟨m, d', hm, rfl, hC, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨m, BinNumeral.lt_two_mul hm, hm, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, BinNumeral.lt_two_mul_add_one hm, d', d_lt_step1 _ _ _ _ _ _, hm, rfl, hC, rfl⟩))
  · rintro ⟨z, _, d, _, rfl, h⟩
    refine ⟨z, d, rfl, ?_⟩
    rcases h with h | h | ⟨m, _, hm, rfl, rfl⟩ | ⟨m, _, d', _, hm, rfl, hC, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨m, hm, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨m, d', hm, rfl, hC, rfl⟩))

noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, succFact_defined.iff, binNumeral.defined.iff, step0_defined.iff, step1_defined.iff,
        numeral_eq_natCast]
    · intro v
      symm
      simpa [blueprint, succFact_defined.iff, binNumeral.defined.iff, step0_defined.iff, step1_defined.iff,
        numeral_eq_natCast] using phi_iff (v 2) (v 1) (v 0)
  monotone := by
    rintro C C' hC _ pr ⟨z, d, rfl, h⟩
    refine ⟨z, d, rfl, ?_⟩
    rcases h with h | h | h | ⟨m, d', hm, rfl, hC', rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨m, d', hm, rfl, hC hC', rfl⟩))

instance : construction.Finite V where
  finite := by
    rintro C _ pr ⟨z, d, rfl, h⟩
    rcases h with h | h | h | ⟨m, d', hm, rfl, hC', rfl⟩
    · exact ⟨0, z, _, rfl, Or.inl h⟩
    · exact ⟨0, z, _, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨0, z, _, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨⟪m, d'⟫ + 1, _, _, rfl, Or.inr (Or.inr (Or.inr ⟨m, d', hm, rfl, ⟨hC', lt_add_one _⟩, rfl⟩))⟩

end SuccG

/-- `SuccGraph tbl z d`: `d` is the successor-fact derivation of `z` over the table `tbl`. -/
def SuccGraph (tbl z d : V) : Prop := SuccG.construction.Fixpoint ![tbl] ⟪z, d⟫

noncomputable def succGraphDef : 𝚺₁.Semisentence 3 := .mkSigma
  “tbl z d. ∃ p, !pairDef p z d ∧ !SuccG.blueprint.fixpointDef p tbl”

instance succGraph_defined : 𝚺₁-Relation₃ (SuccGraph : V → V → V → Prop) via succGraphDef := .mk fun v ↦ by
  simp [succGraphDef, SuccG.construction.eval_fixpointDef, SuccGraph]
  have e : (fun _ : Fin 1 ↦ v 0) = ![v 0] := by funext i; fin_cases i; rfl
  rw [e]
instance succGraph_definable : 𝚺₁-Relation₃ (SuccGraph : V → V → V → Prop) := succGraph_defined.to_definable

lemma SuccGraph.case_iff {tbl z d : V} :
    SuccGraph tbl z d ↔
    (z = 0 ∧ d = step0 tbl 3 (vecOf []) (succFact 0)) ∨
    (z = 1 ∧ d = step0 tbl 2 (vecOf []) (succFact 1)) ∨
    (∃ m, 1 ≤ m ∧ z = 2 * m ∧ d = step0 tbl 5 (vecOf [binNumeral (2 * m + 1)]) (succFact z)) ∨
    (∃ m d', 1 ≤ m ∧ z = 2 * m + 1 ∧ SuccGraph tbl m d' ∧
      d = step1 tbl 6 (succFact m) d' (vecOf [binNumeral (m + 1), binNumeral m]) (succFact z)) :=
  Iff.trans SuccG.construction.case (by simp [SuccG.construction, SuccG.Phi, SuccGraph])

lemma SuccGraph.zero_iff {tbl d : V} : SuccGraph tbl 0 d ↔ d = step0 tbl 3 (vecOf []) (succFact 0) := by
  rw [SuccGraph.case_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨m, hm, h, _⟩ | ⟨m, _, hm, h, _⟩)
    · rfl
    · exact absurd h.symm Arithmetic.one_ne_zero
    · exact absurd h.symm (two_mul_ne_zero hm)
    · exact absurd h.symm (two_mul_add_one_ne_zero m)
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

lemma SuccGraph.one_iff {tbl d : V} : SuccGraph tbl 1 d ↔ d = step0 tbl 2 (vecOf []) (succFact 1) := by
  rw [SuccGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, rfl⟩ | ⟨m, hm, h, _⟩ | ⟨m, _, hm, h, _⟩)
    · exact absurd h Arithmetic.one_ne_zero
    · rfl
    · exact absurd h.symm (two_mul_ne_one m)
    · exact absurd h.symm (two_mul_add_one_ne_one hm)
  · rintro rfl; exact Or.inr (Or.inl ⟨rfl, rfl⟩)

lemma SuccGraph.two_mul_iff {tbl m d : V} (hm : 1 ≤ m) :
    SuccGraph tbl (2 * m) d ↔ d = step0 tbl 5 (vecOf [binNumeral (2 * m + 1)]) (succFact (2 * m)) := by
  rw [SuccGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨m', _, h, rfl⟩ | ⟨m', _, _, h, _⟩)
    · exact absurd h (two_mul_ne_zero hm)
    · exact absurd h (two_mul_ne_one m)
    · obtain rfl := two_mul_inj h; rfl
    · exact absurd h (two_mul_ne_two_mul_add_one m m')
  · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨m, hm, rfl, rfl⟩))

lemma SuccGraph.two_mul_add_one_iff {tbl m d : V} (hm : 1 ≤ m) :
    SuccGraph tbl (2 * m + 1) d ↔ ∃ d', SuccGraph tbl m d' ∧
      d = step1 tbl 6 (succFact m) d' (vecOf [binNumeral (m + 1), binNumeral m]) (succFact (2 * m + 1)) := by
  rw [SuccGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨m', _, h, _⟩ | ⟨m', d', _, h, hd', rfl⟩)
    · exact absurd h (two_mul_add_one_ne_zero m)
    · exact absurd h (two_mul_add_one_ne_one hm)
    · exact absurd h.symm (two_mul_ne_two_mul_add_one m' m)
    · obtain rfl := two_mul_add_one_inj h; exact ⟨d', hd', rfl⟩
  · rintro ⟨d', hd', rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨m, d', hm, rfl, hd', rfl⟩))

lemma succGraph_exists (tbl z : V) : ∃ d, SuccGraph tbl z d := by
  induction z using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind z ih =>
    rcases zero_one_or_two_le z with rfl | rfl | h2
    · exact ⟨_, SuccGraph.zero_iff.mpr rfl⟩
    · exact ⟨_, SuccGraph.one_iff.mpr rfl⟩
    obtain ⟨hm, hlt, he | ho⟩ := two_le_cases h2
    · rw [he]; exact ⟨_, (SuccGraph.two_mul_iff hm).mpr rfl⟩
    · obtain ⟨d', hd'⟩ := ih (z / 2) hlt
      rw [ho]; exact ⟨_, (SuccGraph.two_mul_add_one_iff hm).mpr ⟨d', hd', rfl⟩⟩

lemma succGraph_unique (tbl z : V) : ∀ d₁ d₂, SuccGraph tbl z d₁ → SuccGraph tbl z d₂ → d₁ = d₂ := by
  induction z using ISigma1.pi1_order_induction with
  | hP => definability
  | ind z ih =>
    intro d₁ d₂ h₁ h₂
    rcases zero_one_or_two_le z with rfl | rfl | h2
    · rw [SuccGraph.zero_iff] at h₁ h₂; rw [h₁, h₂]
    · rw [SuccGraph.one_iff] at h₁ h₂; rw [h₁, h₂]
    obtain ⟨hm, hlt, he | ho⟩ := two_le_cases h2
    · rw [he] at h₁ h₂
      rw [(SuccGraph.two_mul_iff hm).mp h₁, (SuccGraph.two_mul_iff hm).mp h₂]
    · rw [ho] at h₁ h₂
      obtain ⟨e₁, he₁, rfl⟩ := (SuccGraph.two_mul_add_one_iff hm).mp h₁
      obtain ⟨e₂, he₂, rfl⟩ := (SuccGraph.two_mul_add_one_iff hm).mp h₂
      rw [ih (z / 2) hlt e₁ e₂ he₁ he₂]

lemma succGraph_existsUnique (tbl z : V) : ∃! d, SuccGraph tbl z d := by
  obtain ⟨d, hd⟩ := succGraph_exists tbl z
  exact ExistsUnique.intro d hd (fun d' h' ↦ succGraph_unique tbl z d' d h' hd)

/-- **The successor-fact prover**: the derivation code of `{binNumeral z + 1 = binNumeral (z + 1)}`. -/
noncomputable def succCode (tbl z : V) : V := Classical.choose! (succGraph_existsUnique tbl z)

lemma succCode_graph (tbl z : V) : SuccGraph tbl z (succCode tbl z) :=
  Classical.choose!_spec (succGraph_existsUnique tbl z)

lemma succCode_eq_of_graph {tbl z d : V} (h : SuccGraph tbl z d) : succCode tbl z = d :=
  succGraph_unique tbl z _ _ (succCode_graph tbl z) h

noncomputable def succCodeDef : 𝚺₁.Semisentence 3 := .mkSigma “y tbl z. !succGraphDef tbl z y”

/-- TRAP: a full `simp` on this goal explodes (unification through `succGraphDef`'s fixpoint formula);
rewrite step by step with the substitution instantiated explicitly. -/
instance succCode_defined : 𝚺₁-Function₂ (succCode : V → V → V) via succCodeDef := .mk fun v ↦ by
  simp only [succCodeDef]
  rw [HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs ![#1, #2, #0] succGraphDef.val,
    succGraph_defined.iff]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Semiterm.val_bvar, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · intro h; exact (succCode_eq_of_graph h).symm
  · intro h; rw [h]; exact succCode_graph _ _

end succ

/-! ## 6. Soundness and length of `succCode`; its `sLemma` packaging -/

section succSound

/-- The length bound of the successor chain: `(‖z‖ + 1)` nodes, each `≤ nodeCost N B (6‖z + 1‖ + 3)`. -/
noncomputable def succBound (N B z : V) : V := (‖z‖ + 1) * nodeCost N B (6 * ‖z + 1‖ + 3)

lemma cast_rZeroOne : ((rZeroOne : ℕ) : V) = 3 := by simp [rZeroOne]
lemma cast_rOneOne : ((rOneOne : ℕ) : V) = 2 := by simp [rOneOne]
lemma cast_rEqRefl : ((rEqRefl : ℕ) : V) = 5 := by simp [rEqRefl]
lemma cast_rCarry : ((rCarry : ℕ) : V) = 6 := by simp [rCarry]

lemma one_le_E {z : V} : 1 ≤ 6 * ‖z + 1‖ + 3 := le_trans (by norm_num) le_add_self

lemma succFact_two_mul {m : V} (hm : 1 ≤ m) : succFact (2 * m) = eqFact (binNumeral (2 * m + 1)) (binNumeral (2 * m + 1)) := by
  unfold succFact
  rw [binNumeral_two_mul hm, binNumeral_two_mul_add_one hm]

lemma succFact_two_mul_add_one {m : V} (hm : 1 ≤ m) :
    succFact (2 * m + 1) = eqFact ((((𝟐 : V) ^* binNumeral m) ^+ 𝟏) ^+ 𝟏) (𝟐 ^* binNumeral (m + 1)) := by
  unfold succFact
  rw [binNumeral_two_mul_add_one hm, show 2 * m + 1 + 1 = 2 * (m + 1) by ring,
    binNumeral_two_mul (le_trans hm le_self_add)]

/-- **Soundness and length of the successor chain**, by Π₁ order induction on `z`. -/
theorem succGraph_sound {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    ∀ d, SuccGraph tbl z d → DerivationOf TAct d (sing (succFact z)) ∧ proofLen TAct d ≤ succBound N B z := by
  induction z using ISigma1.pi1_order_induction with
  | hP => simp only [succBound]; definability
  | ind z ih =>
    intro d hd
    obtain ⟨-, -, hr2, hr3, -, hr5, hr6, -, -, -, -, -, -, -, -, -, -, -, -, hPeq, -, -, hB⟩ := htbl
    rcases zero_one_or_two_le z with rfl | rfl | h2
    · rw [SuccGraph.zero_iff] at hd
      subst hd
      have hc : instOuter LAct [] nZeroOne_c = succFact (0 : V) := by
        rw [inst_nZeroOne.2]; simp [succFact]
      have hpf := step0_proof hr3 [] rfl (by simp) (isFormula_succFact 0) inst_nZeroOne.1 hc
      have hlen := proofLen_step0_le hr3 (E := 6 * ‖(1 : V)‖ + 3) [] rfl (by simp) (le_trans (by norm_num) le_add_self) hB
        (isFormula_succFact 0) inst_nZeroOne.1 hc (by norm_num) (by simp [nZeroOne_as])
        (formulaLen_succFact_le hPeq (by rw [zero_add]))
      rw [cast_rZeroOne] at hpf hlen
      refine ⟨hpf, ?_⟩
      rw [succBound, length_zero, zero_add, one_mul]
      exact hlen
    · rw [SuccGraph.one_iff] at hd
      subst hd
      have hc : instOuter LAct [] nOneOne_c = succFact (1 : V) := by
        rw [inst_nOneOne.2]
        unfold succFact
        rw [binNumeral_one, show (1 : V) + 1 = 2 * 1 by ring, binNumeral_two_mul le_rfl, binNumeral_one]
      have hpf := step0_proof hr2 [] rfl (by simp) (isFormula_succFact 1) inst_nOneOne.1 hc
      have hlen := proofLen_step0_le hr2 (E := 6 * ‖(1 : V) + 1‖ + 3) [] rfl (by simp) one_le_E hB
        (isFormula_succFact 1) inst_nOneOne.1 hc (by norm_num) (by simp [nOneOne_as])
        (formulaLen_succFact_le hPeq le_rfl)
      rw [cast_rOneOne] at hpf hlen
      refine ⟨hpf, ?_⟩
      rw [succBound, length_one]
      exact le_trans hlen (le_mul_of_one_le_left zero_le (by norm_num))
    obtain ⟨hm, hlt, he | ho⟩ := two_le_cases h2
    · rw [he] at hd ⊢
      rw [SuccGraph.two_mul_iff hm] at hd
      subst hd
      have hx : IsSemiterm LAct 0 (binNumeral (2 * (z / 2) + 1)) := isSemiterm_binNumeral_LAct 0 _
      have hc : instOuter LAct [binNumeral (2 * (z / 2) + 1)] nEqRefl_c = succFact (2 * (z / 2)) := by
        rw [(inst_nEqRefl hx).2, succFact_two_mul hm]
      have hes : ∀ e ∈ [binNumeral (2 * (z / 2) + 1)], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 6 * ‖2 * (z / 2) + 1‖ + 3 := by
        simp only [List.mem_singleton, forall_eq]
        exact ⟨hx, termLen_binNumeral_le_E le_rfl le_rfl⟩
      have hpf := step0_proof hr5 [binNumeral (2 * (z / 2) + 1)] rfl (fun e he ↦ (hes e he).1) (isFormula_succFact _)
        (inst_nEqRefl hx).1 hc
      have hlen := proofLen_step0_le hr5 [binNumeral (2 * (z / 2) + 1)] rfl hes one_le_E hB (isFormula_succFact _)
        (inst_nEqRefl hx).1 hc (by norm_num) (by simp [nEqRefl_as]) (formulaLen_succFact_le hPeq le_rfl)
      rw [cast_rEqRefl] at hpf hlen
      refine ⟨hpf, le_trans hlen (le_mul_of_one_le_left zero_le ?_)⟩
      exact le_trans (by norm_num) le_add_self
    · rw [ho] at hd ⊢
      rw [SuccGraph.two_mul_add_one_iff hm] at hd
      obtain ⟨d', hd', rfl⟩ := hd
      obtain ⟨hpf', hlen'⟩ := ih (z / 2) hlt d' hd'
      set m := z / 2 with hm_def
      have hx : IsSemiterm LAct 0 (binNumeral m) := isSemiterm_binNumeral_LAct 0 _
      have hw : IsSemiterm LAct 0 (binNumeral (m + 1)) := isSemiterm_binNumeral_LAct 0 _
      have hmap : nCarry_as.map (instOuter LAct [binNumeral (m + 1), binNumeral m]) = [succFact m] := (inst_nCarry hx hw).1
      have hc : instOuter LAct [binNumeral (m + 1), binNumeral m] nCarry_c = succFact (2 * m + 1) := by
        rw [(inst_nCarry hx hw).2, succFact_two_mul_add_one hm]
      have hle1 : m + 1 ≤ 2 * m + 1 + 1 := by
        rw [two_mul]
        exact le_trans (by gcongr; exact le_self_add : m + 1 ≤ m + m + 1) le_self_add
      have hle0 : m ≤ 2 * m + 1 + 1 := le_trans le_self_add hle1
      have hE : 6 * ‖m + 1‖ + 3 ≤ 6 * ‖2 * m + 1 + 1‖ + 3 := by
        have := length_monotone hle1
        gcongr
      have hes : ∀ e ∈ [binNumeral (m + 1), binNumeral m], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 6 * ‖2 * m + 1 + 1‖ + 3 := by
        intro e he
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hw, termLen_binNumeral_le_E (z := 2 * m + 1) hle1 le_rfl⟩
        · exact ⟨hx, termLen_binNumeral_le_E (z := 2 * m + 1) hle0 le_rfl⟩
      have hpf := step1_proof hr6 [binNumeral (m + 1), binNumeral m] rfl (fun e he ↦ (hes e he).1) (isFormula_succFact _)
        (isFormula_succFact m) hpf' hmap hc
      have hlen := proofLen_step1_le hr6 [binNumeral (m + 1), binNumeral m] rfl hes one_le_E hB (isFormula_succFact _)
        (isFormula_succFact m) hpf' hmap hc (by norm_num) (by simp [nCarry_as])
        (formulaLen_succFact_le hPeq le_rfl)
        (formulaLen_succFact_le hPeq (le_trans le_rfl hE))
      rw [cast_rCarry] at hpf hlen
      refine ⟨hpf, ?_⟩
      unfold succBound at hlen' ⊢
      rw [length_two_mul_add_one]
      calc proofLen TAct (step1 tbl 6 (succFact m) d' (vecOf [binNumeral (m + 1), binNumeral m]) (succFact (2 * m + 1)))
          ≤ proofLen TAct d' + nodeCost N B (6 * ‖2 * m + 1 + 1‖ + 3) := hlen
        _ ≤ (‖m‖ + 1) * nodeCost N B (6 * ‖2 * m + 1 + 1‖ + 3) + nodeCost N B (6 * ‖2 * m + 1 + 1‖ + 3) := by
            gcongr
            exact le_trans hlen' (mul_le_mul_of_nonneg_left (nodeCost_mono hE) zero_le)
        _ = (‖m‖ + 1 + 1) * nodeCost N B (6 * ‖2 * m + 1 + 1‖ + 3) := by ring

/-- **`succCode` is a derivation of `{binNumeral z + 1 = binNumeral (z + 1)}`**, in every model, over any sound table. -/
theorem succCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    DerivationOf TAct (succCode tbl z) (sing (succFact z)) :=
  (succGraph_sound htbl z _ (succCode_graph tbl z)).1

/-- **`proofLen (succCode tbl z) ≤ (‖z‖ + 1) · (N + 800·B·(6‖z + 1‖ + 3))`** — quadratic in the bit length. -/
theorem proofLen_succCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    proofLen TAct (succCode tbl z) ≤ (‖z‖ + 1) * nodeCost N B (6 * ‖z + 1‖ + 3) :=
  (succGraph_sound htbl z _ (succCode_graph tbl z)).2

/-- The `sLemma` step of the successor fact is applicable (`LemmaOK`), … -/
theorem lemmaOK_succ {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    LemmaOK (sLemma (succFact z) (succCode tbl z)) := by
  refine ⟨?_, ?_⟩
  · show IsFormula LAct (π₁ (π₂ (sLemma (succFact z) (succCode tbl z))))
    simp only [sLemma, pi₂_pair, pi₁_pair]
    exact isFormula_succFact z
  · show DerivationOf TAct (π₂ (π₂ (sLemma (succFact z) (succCode tbl z)))) (insert (π₁ (π₂ (sLemma (succFact z) (succCode tbl z)))) 0)
    simp only [sLemma, pi₂_pair, pi₁_pair]
    exact succCode_proof htbl z

end succSound

/-! ## 7. Addition: `addFact a b := binNumeral a + binNumeral b = binNumeral (a + b)`

`addCode tbl a b` — a `Fixpoint` on `⟪a, b, d⟫`: `a = 0`/`b = 0` by `zeroAdd`/`addZero`; `a = 1` by
`oneAdd` from `succCode b`; `b = 1` IS `succCode a` (`binNumeral 1 = 𝟏`); `a, b ≥ 2` by the four bit rows
from the fact for `(a / 2, b / 2)` — and, for `11`, the carry `succCode (a/2 + b/2)`. A chain of
`‖a‖ + 1` add-nodes, each with at most one successor chain: `(‖a‖ + 1)(‖a + b‖ + 2)` nodes. -/

section add

/-- `addFact a b := binNumeral a + binNumeral b = binNumeral (a + b)`. -/
noncomputable def addFact (a b : V) : V := eqFact (binNumeral a ^+ binNumeral b) (binNumeral (a + b))
noncomputable def addFactDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y a b. ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧ ∃ s, !qqAddGraph s ta tb ∧ ∃ t, !binNumeralGraph t (a + b) ∧
    !eqFactDef y s t”
instance addFact_defined : 𝚺₁-Function₂ (addFact : V → V → V) via addFactDef := .mk fun v ↦ by
  simp [addFactDef, binNumeral.defined.iff, qqAdd_defined.iff, eqFact_defined.iff, addFact]
instance addFact_definable : 𝚺₁-Function₂ (addFact : V → V → V) := addFact_defined.to_definable

lemma isFormula_addFact (a b : V) : IsFormula LAct (addFact a b) :=
  isFormula_eqFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 _)

lemma addFact_zero_left (b : V) : addFact 0 b = eqFact ((𝟎 : V) ^+ binNumeral b) (binNumeral b) := by
  unfold addFact; rw [binNumeral_zero, zero_add]
lemma addFact_zero_right (a : V) : addFact a 0 = eqFact (binNumeral a ^+ (𝟎 : V)) (binNumeral a) := by
  unfold addFact; rw [binNumeral_zero, add_zero]
lemma addFact_one_left (b : V) : addFact 1 b = eqFact ((𝟏 : V) ^+ binNumeral b) (binNumeral (b + 1)) := by
  unfold addFact; rw [binNumeral_one, add_comm]
lemma addFact_one_right (a : V) : addFact a 1 = succFact a := by
  unfold addFact succFact; rw [binNumeral_one]
lemma addFact_bit00 {a' b' : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    addFact (2 * a') (2 * b') = eqFact (((𝟐 : V) ^* binNumeral a') ^+ (𝟐 ^* binNumeral b')) (𝟐 ^* binNumeral (a' + b')) := by
  unfold addFact
  rw [binNumeral_two_mul ha, binNumeral_two_mul hb, show 2 * a' + 2 * b' = 2 * (a' + b') by ring, binNumeral_two_mul (le_trans ha le_self_add)]
lemma addFact_bit01 {a' b' : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    addFact (2 * a') (2 * b' + 1) = eqFact (((𝟐 : V) ^* binNumeral a') ^+ ((𝟐 ^* binNumeral b') ^+ 𝟏)) ((𝟐 ^* binNumeral (a' + b')) ^+ 𝟏) := by
  unfold addFact
  rw [binNumeral_two_mul ha, binNumeral_two_mul_add_one hb, show 2 * a' + (2 * b' + 1) = 2 * (a' + b') + 1 by ring,
    binNumeral_two_mul_add_one (le_trans ha le_self_add)]
lemma addFact_bit10 {a' b' : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    addFact (2 * a' + 1) (2 * b') = eqFact ((((𝟐 : V) ^* binNumeral a') ^+ 𝟏) ^+ (𝟐 ^* binNumeral b')) ((𝟐 ^* binNumeral (a' + b')) ^+ 𝟏) := by
  unfold addFact
  rw [binNumeral_two_mul_add_one ha, binNumeral_two_mul hb, show 2 * a' + 1 + 2 * b' = 2 * (a' + b') + 1 by ring,
    binNumeral_two_mul_add_one (le_trans ha le_self_add)]
lemma addFact_bit11 {a' b' : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    addFact (2 * a' + 1) (2 * b' + 1) =
      eqFact ((((𝟐 : V) ^* binNumeral a') ^+ 𝟏) ^+ ((𝟐 ^* binNumeral b') ^+ 𝟏)) (𝟐 ^* binNumeral (a' + b' + 1)) := by
  unfold addFact
  rw [binNumeral_two_mul_add_one ha, binNumeral_two_mul_add_one hb, show 2 * a' + 1 + (2 * b' + 1) = 2 * (a' + b' + 1) by ring,
    binNumeral_two_mul (le_trans ha (le_trans le_self_add le_self_add))]

/-- `|addFact a b| ≤ B·E` once `B ≥ |Peq|` and `E ≥ 12‖a + b‖ + 3`. -/
lemma formulaLen_addFact_le {B E a b : V} (hPeq : formulaLen LAct (Peq : V) ≤ B) (hE : 12 * ‖a + b‖ + 3 ≤ E) :
    formulaLen LAct (addFact a b) ≤ B * E := by
  have hE1 : 1 ≤ E := le_trans (by norm_num) (le_trans le_add_self hE)
  have ha := length_monotone (le_self_add : a ≤ a + b)
  have hb := length_monotone (le_add_self : b ≤ a + b)
  have h1 : termLen LAct (binNumeral a ^+ binNumeral b) ≤ E := by
    rw [termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_binNumeral_LAct 0 a).isUTerm (isSemiterm_binNumeral_LAct 0 b).isUTerm]
    calc termLen LAct (binNumeral a) + termLen LAct (binNumeral b) + 1 ≤ (6 * ‖a‖ + 1) + (6 * ‖b‖ + 1) + 1 := by
          gcongr <;> exact termLen_binNumeral_le _
      _ ≤ (6 * ‖a + b‖ + 1) + (6 * ‖a + b‖ + 1) + 1 := by gcongr
      _ = 12 * ‖a + b‖ + 3 := by ring
      _ ≤ E := hE
  have h2 : termLen LAct (binNumeral (a + b)) ≤ E :=
    le_trans (termLen_binNumeral_le _) (le_trans (by
      calc 6 * ‖a + b‖ + 1 ≤ 12 * ‖a + b‖ + 1 := by gcongr; norm_num
        _ ≤ 12 * ‖a + b‖ + 3 := by gcongr; norm_num) hE)
  exact le_trans (formulaLen_eqFact_le hE1 (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 _) h1 h2)
    (mul_le_mul_of_nonneg_right hPeq zero_le)

lemma termLen_binNumeral_le_E' {x s E : V} (hx : x ≤ s) (hE : 12 * ‖s‖ + 3 ≤ E) : termLen LAct (binNumeral x) ≤ E :=
  le_trans (termLen_binNumeral_le x) (le_trans (by
    have := length_monotone hx
    calc 6 * ‖x‖ + 1 ≤ 6 * ‖s‖ + 1 := by gcongr
      _ ≤ 12 * ‖s‖ + 3 := by gcongr <;> norm_num) hE)

lemma succE_le_addE {x s : V} (hx : x + 1 ≤ s) : 6 * ‖x + 1‖ + 3 ≤ 12 * ‖s‖ + 3 := by
  have := length_monotone hx
  calc 6 * ‖x + 1‖ + 3 ≤ 6 * ‖s‖ + 3 := by gcongr
    _ ≤ 12 * ‖s‖ + 3 := by gcongr; norm_num

lemma one_le_addE {s : V} : 1 ≤ 12 * ‖s‖ + 3 := le_trans (by norm_num) le_add_self

lemma d_lt_step2 (tbl i F₁ d₁ F₂ d₂ ev A : V) : d₁ < step2 tbl i F₁ d₁ F₂ d₂ ev A :=
  lt_trans (d_lt_wkRule _ _) (d₁_lt_cutRule _ _ _ _)

namespace AddG

/-- The graph: `⟪a, b, d⟫` where `d` is the addition-fact derivation of `(a, b)`. -/
def Phi (tbl : V) (C : Set V) (pr : V) : Prop :=
  ∃ a b d, pr = ⟪a, b, d⟫ ∧
  ( (a = 0 ∧ d = step0 tbl 0 (vecOf [binNumeral b]) (addFact 0 b)) ∨
    (1 ≤ a ∧ b = 0 ∧ d = step0 tbl 1 (vecOf [binNumeral a]) (addFact a 0)) ∨
    (a = 1 ∧ 1 ≤ b ∧ d = step1 tbl 4 (succFact b) (succCode tbl b) (vecOf [binNumeral (b + 1), binNumeral b]) (addFact 1 b)) ∨
    (2 ≤ a ∧ b = 1 ∧ d = succCode tbl a) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' ∧ ⟪a', b', d'⟫ ∈ C ∧
      d = step1 tbl 7 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' + 1 ∧ ⟪a', b', d'⟫ ∈ C ∧
      d = step1 tbl 8 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' ∧ ⟪a', b', d'⟫ ∈ C ∧
      d = step1 tbl 9 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' + 1 ∧ ⟪a', b', d'⟫ ∈ C ∧
      d = step2 tbl 10 (addFact a' b') d' (succFact (a' + b')) (succCode tbl (a' + b'))
        (vecOf [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) )

noncomputable def blueprint : Fixpoint.Blueprint 1 := ⟨.mkDelta
  (.mkSigma “pr C tbl.
    ∃ a <⁺ pr, ∃ q <⁺ pr, !pairDef pr a q ∧ ∃ b <⁺ q, ∃ d <⁺ q, !pairDef q b d ∧
    ( (a = 0 ∧ ∃ t, !binNumeralGraph t b ∧ ∃ ev, !adjoinDef ev t 0 ∧ ∃ A, !addFactDef A 0 b ∧
        ∃ x, !step0Def x tbl 0 ev A ∧ d = x) ∨
      (1 ≤ a ∧ b = 0 ∧ ∃ t, !binNumeralGraph t a ∧ ∃ ev, !adjoinDef ev t 0 ∧ ∃ A, !addFactDef A a 0 ∧
        ∃ x, !step0Def x tbl 1 ev A ∧ d = x) ∨
      (a = 1 ∧ 1 ≤ b ∧ ∃ F, !succFactDef F b ∧ ∃ dF, !succCodeDef dF tbl b ∧ ∃ t1, !binNumeralGraph t1 (b + 1) ∧
        ∃ t0, !binNumeralGraph t0 b ∧ ∃ v0, !adjoinDef v0 t0 0 ∧ ∃ ev, !adjoinDef ev t1 v0 ∧ ∃ A, !addFactDef A 1 b ∧
        ∃ x, !step1Def x tbl 4 F dF ev A ∧ d = x) ∨
      (2 ≤ a ∧ b = 1 ∧ ∃ x, !succCodeDef x tbl a ∧ d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' ∧
        (∃ q', !pairDef q' b' d' ∧ :⟪a', q'⟫:∈ C) ∧ ∃ F, !addFactDef F a' b' ∧
        ∃ t2, !binNumeralGraph t2 (a' + b') ∧ ∃ t1, !binNumeralGraph t1 b' ∧ ∃ t0, !binNumeralGraph t0 a' ∧
        ∃ v0, !adjoinDef v0 t0 0 ∧ ∃ v1, !adjoinDef v1 t1 v0 ∧ ∃ ev, !adjoinDef ev t2 v1 ∧
        ∃ A, !addFactDef A a b ∧ ∃ x, !step1Def x tbl 7 F d' ev A ∧ d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' + 1 ∧
        (∃ q', !pairDef q' b' d' ∧ :⟪a', q'⟫:∈ C) ∧ ∃ F, !addFactDef F a' b' ∧
        ∃ t2, !binNumeralGraph t2 (a' + b') ∧ ∃ t1, !binNumeralGraph t1 b' ∧ ∃ t0, !binNumeralGraph t0 a' ∧
        ∃ v0, !adjoinDef v0 t0 0 ∧ ∃ v1, !adjoinDef v1 t1 v0 ∧ ∃ ev, !adjoinDef ev t2 v1 ∧
        ∃ A, !addFactDef A a b ∧ ∃ x, !step1Def x tbl 8 F d' ev A ∧ d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' ∧
        (∃ q', !pairDef q' b' d' ∧ :⟪a', q'⟫:∈ C) ∧ ∃ F, !addFactDef F a' b' ∧
        ∃ t2, !binNumeralGraph t2 (a' + b') ∧ ∃ t1, !binNumeralGraph t1 b' ∧ ∃ t0, !binNumeralGraph t0 a' ∧
        ∃ v0, !adjoinDef v0 t0 0 ∧ ∃ v1, !adjoinDef v1 t1 v0 ∧ ∃ ev, !adjoinDef ev t2 v1 ∧
        ∃ A, !addFactDef A a b ∧ ∃ x, !step1Def x tbl 9 F d' ev A ∧ d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' + 1 ∧
        (∃ q', !pairDef q' b' d' ∧ :⟪a', q'⟫:∈ C) ∧ ∃ F, !addFactDef F a' b' ∧
        ∃ G, !succFactDef G (a' + b') ∧ ∃ dG, !succCodeDef dG tbl (a' + b') ∧
        ∃ t3, !binNumeralGraph t3 (a' + b' + 1) ∧ ∃ t2, !binNumeralGraph t2 (a' + b') ∧ ∃ t1, !binNumeralGraph t1 b' ∧
        ∃ t0, !binNumeralGraph t0 a' ∧ ∃ v0, !adjoinDef v0 t0 0 ∧ ∃ v1, !adjoinDef v1 t1 v0 ∧
        ∃ v2, !adjoinDef v2 t2 v1 ∧ ∃ ev, !adjoinDef ev t3 v2 ∧
        ∃ A, !addFactDef A a b ∧ ∃ x, !step2Def x tbl 10 F d' G dG ev A ∧ d = x) )”)
  (.mkPi “pr C tbl.
    ∃ a <⁺ pr, ∃ q <⁺ pr, !pairDef pr a q ∧ ∃ b <⁺ q, ∃ d <⁺ q, !pairDef q b d ∧
    ( (a = 0 ∧ ∀ t, !binNumeralGraph t b → ∀ ev, !adjoinDef ev t 0 → ∀ A, !addFactDef A 0 b →
        ∀ x, !step0Def x tbl 0 ev A → d = x) ∨
      (1 ≤ a ∧ b = 0 ∧ ∀ t, !binNumeralGraph t a → ∀ ev, !adjoinDef ev t 0 → ∀ A, !addFactDef A a 0 →
        ∀ x, !step0Def x tbl 1 ev A → d = x) ∨
      (a = 1 ∧ 1 ≤ b ∧ ∀ F, !succFactDef F b → ∀ dF, !succCodeDef dF tbl b → ∀ t1, !binNumeralGraph t1 (b + 1) →
        ∀ t0, !binNumeralGraph t0 b → ∀ v0, !adjoinDef v0 t0 0 → ∀ ev, !adjoinDef ev t1 v0 → ∀ A, !addFactDef A 1 b →
        ∀ x, !step1Def x tbl 4 F dF ev A → d = x) ∨
      (2 ≤ a ∧ b = 1 ∧ ∀ x, !succCodeDef x tbl a → d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' ∧
        (∀ q', !pairDef q' b' d' → :⟪a', q'⟫:∈ C) ∧ ∀ F, !addFactDef F a' b' →
        ∀ t2, !binNumeralGraph t2 (a' + b') → ∀ t1, !binNumeralGraph t1 b' → ∀ t0, !binNumeralGraph t0 a' →
        ∀ v0, !adjoinDef v0 t0 0 → ∀ v1, !adjoinDef v1 t1 v0 → ∀ ev, !adjoinDef ev t2 v1 →
        ∀ A, !addFactDef A a b → ∀ x, !step1Def x tbl 7 F d' ev A → d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' + 1 ∧
        (∀ q', !pairDef q' b' d' → :⟪a', q'⟫:∈ C) ∧ ∀ F, !addFactDef F a' b' →
        ∀ t2, !binNumeralGraph t2 (a' + b') → ∀ t1, !binNumeralGraph t1 b' → ∀ t0, !binNumeralGraph t0 a' →
        ∀ v0, !adjoinDef v0 t0 0 → ∀ v1, !adjoinDef v1 t1 v0 → ∀ ev, !adjoinDef ev t2 v1 →
        ∀ A, !addFactDef A a b → ∀ x, !step1Def x tbl 8 F d' ev A → d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' ∧
        (∀ q', !pairDef q' b' d' → :⟪a', q'⟫:∈ C) ∧ ∀ F, !addFactDef F a' b' →
        ∀ t2, !binNumeralGraph t2 (a' + b') → ∀ t1, !binNumeralGraph t1 b' → ∀ t0, !binNumeralGraph t0 a' →
        ∀ v0, !adjoinDef v0 t0 0 → ∀ v1, !adjoinDef v1 t1 v0 → ∀ ev, !adjoinDef ev t2 v1 →
        ∀ A, !addFactDef A a b → ∀ x, !step1Def x tbl 9 F d' ev A → d = x) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' + 1 ∧
        (∀ q', !pairDef q' b' d' → :⟪a', q'⟫:∈ C) ∧ ∀ F, !addFactDef F a' b' →
        ∀ G, !succFactDef G (a' + b') → ∀ dG, !succCodeDef dG tbl (a' + b') →
        ∀ t3, !binNumeralGraph t3 (a' + b' + 1) → ∀ t2, !binNumeralGraph t2 (a' + b') → ∀ t1, !binNumeralGraph t1 b' →
        ∀ t0, !binNumeralGraph t0 a' → ∀ v0, !adjoinDef v0 t0 0 → ∀ v1, !adjoinDef v1 t1 v0 →
        ∀ v2, !adjoinDef v2 t2 v1 → ∀ ev, !adjoinDef ev t3 v2 →
        ∀ A, !addFactDef A a b → ∀ x, !step2Def x tbl 10 F d' G dG ev A → d = x) )”)⟩

/-- `Phi` with the bounds the blueprint carries. -/
private lemma phi_iff (tbl C pr : V) :
    Phi tbl {x | x ∈ C} pr ↔
    ∃ a ≤ pr, ∃ q ≤ pr, pr = ⟪a, q⟫ ∧ ∃ b ≤ q, ∃ d ≤ q, q = ⟪b, d⟫ ∧
    ( (a = 0 ∧ d = step0 tbl 0 (vecOf [binNumeral b]) (addFact 0 b)) ∨
      (1 ≤ a ∧ b = 0 ∧ d = step0 tbl 1 (vecOf [binNumeral a]) (addFact a 0)) ∨
      (a = 1 ∧ 1 ≤ b ∧ d = step1 tbl 4 (succFact b) (succCode tbl b) (vecOf [binNumeral (b + 1), binNumeral b]) (addFact 1 b)) ∨
      (2 ≤ a ∧ b = 1 ∧ d = succCode tbl a) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' ∧ ⟪a', b', d'⟫ ∈ C ∧
        d = step1 tbl 7 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' + 1 ∧ ⟪a', b', d'⟫ ∈ C ∧
        d = step1 tbl 8 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' ∧ ⟪a', b', d'⟫ ∈ C ∧
        d = step1 tbl 9 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
      (∃ a' < a, ∃ b' < b, ∃ d' < d, 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' + 1 ∧ ⟪a', b', d'⟫ ∈ C ∧
        d = step2 tbl 10 (addFact a' b') d' (succFact (a' + b')) (succCode tbl (a' + b'))
          (vecOf [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ) := by
  constructor
  · rintro ⟨a, b, d, rfl, h⟩
    refine ⟨a, le_pair_left _ _, ⟪b, d⟫, le_pair_right _ _, rfl, b, le_pair_left _ _, d, le_pair_right _ _, rfl, ?_⟩
    rcases h with h | h | h | h | ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩ |
      ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', BinNumeral.lt_two_mul ha, b', BinNumeral.lt_two_mul hb, d', SuccG.d_lt_step1 _ _ _ _ _ _, ha, hb, rfl, rfl, hC, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', BinNumeral.lt_two_mul ha, b', BinNumeral.lt_two_mul_add_one hb, d', SuccG.d_lt_step1 _ _ _ _ _ _, ha, hb, rfl, rfl, hC, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', BinNumeral.lt_two_mul_add_one ha, b', BinNumeral.lt_two_mul hb, d', SuccG.d_lt_step1 _ _ _ _ _ _, ha, hb, rfl, rfl, hC, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a', BinNumeral.lt_two_mul_add_one ha, b', BinNumeral.lt_two_mul_add_one hb, d', d_lt_step2 _ _ _ _ _ _ _ _, ha, hb, rfl, rfl, hC, rfl⟩))))))
  · rintro ⟨a, _, q, _, rfl, b, _, d, _, rfl, h⟩
    refine ⟨a, b, d, rfl, ?_⟩
    rcases h with h | h | h | h | ⟨a', _, b', _, d', _, ha, hb, rfl, rfl, hC, rfl⟩ | ⟨a', _, b', _, d', _, ha, hb, rfl, rfl, hC, rfl⟩ |
      ⟨a', _, b', _, d', _, ha, hb, rfl, rfl, hC, rfl⟩ | ⟨a', _, b', _, d', _, ha, hb, rfl, rfl, hC, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', d', ha, hb, rfl, rfl, hC, rfl⟩))))))

set_option maxHeartbeats 3000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, addFact_defined.iff, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff,
        step0_defined.iff, step1_defined.iff, step2_defined.iff, numeral_eq_natCast]
    · intro v
      symm
      simpa [blueprint, addFact_defined.iff, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff,
        step0_defined.iff, step1_defined.iff, step2_defined.iff, numeral_eq_natCast] using phi_iff (v 2) (v 1) (v 0)
  monotone := by
    rintro C C' hC _ pr ⟨a, b, d, rfl, h⟩
    refine ⟨a, b, d, rfl, ?_⟩
    rcases h with h | h | h | h | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ |
      ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC hC', rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC hC', rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hC hC', rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', d', ha, hb, rfl, rfl, hC hC', rfl⟩))))))

instance : construction.Finite V where
  finite := by
    rintro C _ pr ⟨a, b, d, rfl, h⟩
    rcases h with h | h | h | h | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ |
      ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩ | ⟨a', b', d', ha, hb, rfl, rfl, hC', rfl⟩
    · exact ⟨0, a, b, d, rfl, Or.inl h⟩
    · exact ⟨0, a, b, d, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨0, a, b, d, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨0, a, b, d, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨⟪a', b', d'⟫ + 1, _, _, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', b', d', ha, hb, rfl, rfl, ⟨hC', lt_add_one _⟩, rfl⟩))))⟩
    · exact ⟨⟪a', b', d'⟫ + 1, _, _, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', b', d', ha, hb, rfl, rfl, ⟨hC', lt_add_one _⟩, rfl⟩)))))⟩
    · exact ⟨⟪a', b', d'⟫ + 1, _, _, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨a', b', d', ha, hb, rfl, rfl, ⟨hC', lt_add_one _⟩, rfl⟩))))))⟩
    · exact ⟨⟪a', b', d'⟫ + 1, _, _, _, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨a', b', d', ha, hb, rfl, rfl, ⟨hC', lt_add_one _⟩, rfl⟩))))))⟩

end AddG

/-- `AddGraph tbl a b d`: `d` is the addition-fact derivation of `(a, b)` over the table `tbl`. -/
def AddGraph (tbl a b d : V) : Prop := AddG.construction.Fixpoint ![tbl] ⟪a, b, d⟫

noncomputable def addGraphDef : 𝚺₁.Semisentence 4 := .mkSigma
  “tbl a b d. ∃ q, !pairDef q b d ∧ ∃ p, !pairDef p a q ∧ !AddG.blueprint.fixpointDef p tbl”

instance addGraph_defined : 𝚺₁-Relation₄ (AddGraph : V → V → V → V → Prop) via addGraphDef := .mk fun v ↦ by
  simp [addGraphDef, AddG.construction.eval_fixpointDef, AddGraph]
  have e : (fun _ : Fin 1 ↦ v 0) = ![v 0] := by funext i; fin_cases i; rfl
  rw [e]
instance addGraph_definable : 𝚺₁-Relation₄ (AddGraph : V → V → V → V → Prop) := addGraph_defined.to_definable

lemma AddGraph.case_iff {tbl a b d : V} :
    AddGraph tbl a b d ↔
    (a = 0 ∧ d = step0 tbl 0 (vecOf [binNumeral b]) (addFact 0 b)) ∨
    (1 ≤ a ∧ b = 0 ∧ d = step0 tbl 1 (vecOf [binNumeral a]) (addFact a 0)) ∨
    (a = 1 ∧ 1 ≤ b ∧ d = step1 tbl 4 (succFact b) (succCode tbl b) (vecOf [binNumeral (b + 1), binNumeral b]) (addFact 1 b)) ∨
    (2 ≤ a ∧ b = 1 ∧ d = succCode tbl a) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' ∧ AddGraph tbl a' b' d' ∧
      d = step1 tbl 7 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' ∧ b = 2 * b' + 1 ∧ AddGraph tbl a' b' d' ∧
      d = step1 tbl 8 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' ∧ AddGraph tbl a' b' d' ∧
      d = step1 tbl 9 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) ∨
    (∃ a' b' d', 1 ≤ a' ∧ 1 ≤ b' ∧ a = 2 * a' + 1 ∧ b = 2 * b' + 1 ∧ AddGraph tbl a' b' d' ∧
      d = step2 tbl 10 (addFact a' b') d' (succFact (a' + b')) (succCode tbl (a' + b'))
        (vecOf [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact a b)) :=
  Iff.trans AddG.construction.case (by simp [AddG.construction, AddG.Phi, AddGraph])

end add

section addInv

/-! ### Inversion, existence, uniqueness, `addCode` -/

lemma not_one_le_zero : ¬ (1 : V) ≤ 0 := not_le.mpr Arithmetic.zero_lt_one
lemma not_two_le_one : ¬ (2 : V) ≤ 1 := not_le.mpr one_lt_two
lemma not_two_le_zero : ¬ (2 : V) ≤ 0 := not_le.mpr (lt_of_lt_of_le Arithmetic.zero_lt_one one_le_two)
lemma one_ne_two_mul {m : V} (hm : 1 ≤ m) : (1 : V) ≠ 2 * m := fun h ↦ two_mul_ne_one m h.symm
lemma one_ne_two_mul_add_one {m : V} (hm : 1 ≤ m) : (1 : V) ≠ 2 * m + 1 := fun h ↦ two_mul_add_one_ne_one hm h.symm
lemma zero_ne_two_mul {m : V} (hm : 1 ≤ m) : (0 : V) ≠ 2 * m := fun h ↦ two_mul_ne_zero hm h.symm
lemma zero_ne_two_mul_add_one (m : V) : (0 : V) ≠ 2 * m + 1 := fun h ↦ two_mul_add_one_ne_zero m h.symm

/-- The pieces of the eight-way case analysis that a situation `(a, b)` excludes, in one place. -/
lemma AddGraph.zero_left_iff {tbl b d : V} :
    AddGraph tbl 0 b d ↔ d = step0 tbl 0 (vecOf [binNumeral b]) (addFact 0 b) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨a', b', d', ha, hb, h, _⟩ | ⟨a', b', d', ha, hb, h, _⟩ |
      ⟨a', b', d', ha, hb, h, _⟩ | ⟨a', b', d', ha, hb, h, _⟩)
    · rfl
    · exact absurd h not_one_le_zero
    · exact absurd h.symm Arithmetic.one_ne_zero
    · exact absurd h not_two_le_zero
    · exact absurd h (zero_ne_two_mul ha)
    · exact absurd h (zero_ne_two_mul ha)
    · exact absurd h (zero_ne_two_mul_add_one a')
    · exact absurd h (zero_ne_two_mul_add_one a')
  · rintro rfl; exact Or.inl ⟨rfl, rfl⟩

lemma AddGraph.zero_right_iff {tbl a d : V} (ha : 1 ≤ a) :
    AddGraph tbl a 0 d ↔ d = step0 tbl 1 (vecOf [binNumeral a]) (addFact a 0) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨a', b', d', _, hb, _, h, _⟩ | ⟨a', b', d', _, hb, _, h, _⟩ |
      ⟨a', b', d', _, hb, _, h, _⟩ | ⟨a', b', d', _, hb, _, h, _⟩)
    · exact absurd (h ▸ ha) not_one_le_zero
    · rfl
    · exact absurd h not_one_le_zero
    · exact absurd h.symm Arithmetic.one_ne_zero
    · exact absurd h (zero_ne_two_mul hb)
    · exact absurd h (zero_ne_two_mul_add_one b')
    · exact absurd h (zero_ne_two_mul hb)
    · exact absurd h (zero_ne_two_mul_add_one b')
  · rintro rfl; exact Or.inr (Or.inl ⟨ha, rfl, rfl⟩)

lemma AddGraph.one_left_iff {tbl b d : V} (hb : 1 ≤ b) :
    AddGraph tbl 1 b d ↔
      d = step1 tbl 4 (succFact b) (succCode tbl b) (vecOf [binNumeral (b + 1), binNumeral b]) (addFact 1 b) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, _, rfl⟩ | ⟨h, _⟩ | ⟨a', b', d', ha, _, h, _⟩ | ⟨a', b', d', ha, _, h, _⟩ |
      ⟨a', b', d', ha, _, h, _⟩ | ⟨a', b', d', ha, _, h, _⟩)
    · exact absurd h Arithmetic.one_ne_zero
    · exact absurd (h ▸ hb) not_one_le_zero
    · rfl
    · exact absurd h not_two_le_one
    · exact absurd h (one_ne_two_mul ha)
    · exact absurd h (one_ne_two_mul ha)
    · exact absurd h (one_ne_two_mul_add_one ha)
    · exact absurd h (one_ne_two_mul_add_one ha)
  · rintro rfl; exact Or.inr (Or.inr (Or.inl ⟨rfl, hb, rfl⟩))

lemma AddGraph.one_right_iff {tbl a d : V} (ha : 2 ≤ a) : AddGraph tbl a 1 d ↔ d = succCode tbl a := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, _, rfl⟩ | ⟨a', b', d', _, hb, _, h, _⟩ | ⟨a', b', d', _, hb, _, h, _⟩ |
      ⟨a', b', d', _, hb, _, h, _⟩ | ⟨a', b', d', _, hb, _, h, _⟩)
    · exact absurd (h ▸ ha) not_two_le_zero
    · exact absurd h Arithmetic.one_ne_zero
    · exact absurd (h ▸ ha) not_two_le_one
    · rfl
    · exact absurd h (one_ne_two_mul hb)
    · exact absurd h (one_ne_two_mul_add_one hb)
    · exact absurd h (one_ne_two_mul hb)
    · exact absurd h (one_ne_two_mul_add_one hb)
  · rintro rfl; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, rfl, rfl⟩)))

lemma AddGraph.bit00_iff {tbl a' b' d : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    AddGraph tbl (2 * a') (2 * b') d ↔ ∃ d', AddGraph tbl a' b' d' ∧
      d = step1 tbl 7 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact (2 * a') (2 * b')) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨a'', b'', d', _, _, h1, h2, hd', rfl⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ |
      ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩)
    · exact absurd h (two_mul_ne_zero ha)
    · exact absurd h (two_mul_ne_zero hb)
    · exact absurd h (two_mul_ne_one a')
    · exact absurd h (two_mul_ne_one b')
    · obtain rfl := two_mul_inj h1; obtain rfl := two_mul_inj h2; exact ⟨d', hd', rfl⟩
    · exact absurd h2 (two_mul_ne_two_mul_add_one b' b'')
    · exact absurd h1 (two_mul_ne_two_mul_add_one a' a'')
    · exact absurd h1 (two_mul_ne_two_mul_add_one a' a'')
  · rintro ⟨d', hd', rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hd', rfl⟩))))

lemma AddGraph.bit01_iff {tbl a' b' d : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    AddGraph tbl (2 * a') (2 * b' + 1) d ↔ ∃ d', AddGraph tbl a' b' d' ∧
      d = step1 tbl 8 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact (2 * a') (2 * b' + 1)) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, hd', rfl⟩ |
      ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩)
    · exact absurd h (two_mul_ne_zero ha)
    · exact absurd h (two_mul_add_one_ne_zero b')
    · exact absurd h (two_mul_ne_one a')
    · exact absurd h (two_mul_add_one_ne_one hb)
    · exact absurd h2.symm (two_mul_ne_two_mul_add_one b'' b')
    · obtain rfl := two_mul_inj h1; obtain rfl := two_mul_add_one_inj h2; exact ⟨d', hd', rfl⟩
    · exact absurd h1 (two_mul_ne_two_mul_add_one a' a'')
    · exact absurd h1 (two_mul_ne_two_mul_add_one a' a'')
  · rintro ⟨d', hd', rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hd', rfl⟩)))))

lemma AddGraph.bit10_iff {tbl a' b' d : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    AddGraph tbl (2 * a' + 1) (2 * b') d ↔ ∃ d', AddGraph tbl a' b' d' ∧
      d = step1 tbl 9 (addFact a' b') d' (vecOf [binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact (2 * a' + 1) (2 * b')) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ |
      ⟨a'', b'', d', _, _, h1, h2, hd', rfl⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩)
    · exact absurd h (two_mul_add_one_ne_zero a')
    · exact absurd h (two_mul_ne_zero hb)
    · exact absurd h (two_mul_add_one_ne_one ha)
    · exact absurd h (two_mul_ne_one b')
    · exact absurd h1.symm (two_mul_ne_two_mul_add_one a'' a')
    · exact absurd h1.symm (two_mul_ne_two_mul_add_one a'' a')
    · obtain rfl := two_mul_add_one_inj h1; obtain rfl := two_mul_inj h2; exact ⟨d', hd', rfl⟩
    · exact absurd h2 (two_mul_ne_two_mul_add_one b' b'')
  · rintro ⟨d', hd', rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a', b', d', ha, hb, rfl, rfl, hd', rfl⟩))))))

lemma AddGraph.bit11_iff {tbl a' b' d : V} (ha : 1 ≤ a') (hb : 1 ≤ b') :
    AddGraph tbl (2 * a' + 1) (2 * b' + 1) d ↔ ∃ d', AddGraph tbl a' b' d' ∧
      d = step2 tbl 10 (addFact a' b') d' (succFact (a' + b')) (succCode tbl (a' + b'))
        (vecOf [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a']) (addFact (2 * a' + 1) (2 * b' + 1)) := by
  rw [AddGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, _⟩ |
      ⟨a'', b'', d', _, _, h1, h2, _⟩ | ⟨a'', b'', d', _, _, h1, h2, hd', rfl⟩)
    · exact absurd h (two_mul_add_one_ne_zero a')
    · exact absurd h (two_mul_add_one_ne_zero b')
    · exact absurd h (two_mul_add_one_ne_one ha)
    · exact absurd h (two_mul_add_one_ne_one hb)
    · exact absurd h1.symm (two_mul_ne_two_mul_add_one a'' a')
    · exact absurd h1.symm (two_mul_ne_two_mul_add_one a'' a')
    · exact absurd h2.symm (two_mul_ne_two_mul_add_one b'' b')
    · obtain rfl := two_mul_add_one_inj h1; obtain rfl := two_mul_add_one_inj h2; exact ⟨d', hd', rfl⟩
  · rintro ⟨d', hd', rfl⟩
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a', b', d', ha, hb, rfl, rfl, hd', rfl⟩))))))

/-- The four situations of `a, b ≥ 2` with `a' := a / 2`, `b' := b / 2`. -/
lemma two_le_cases₂ {a b : V} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    1 ≤ a / 2 ∧ 1 ≤ b / 2 ∧ a / 2 + b / 2 < a + b ∧
    ((a = 2 * (a / 2) ∧ b = 2 * (b / 2)) ∨ (a = 2 * (a / 2) ∧ b = 2 * (b / 2) + 1) ∨
     (a = 2 * (a / 2) + 1 ∧ b = 2 * (b / 2)) ∨ (a = 2 * (a / 2) + 1 ∧ b = 2 * (b / 2) + 1)) := by
  obtain ⟨ha1, halt, hae⟩ := two_le_cases ha
  obtain ⟨hb1, hblt, hbe⟩ := two_le_cases hb
  refine ⟨ha1, hb1, add_lt_add halt hblt, ?_⟩
  rcases hae with h1 | h1 <;> rcases hbe with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))

lemma addGraph_exists (tbl : V) : ∀ s : V, ∀ a ≤ s, ∀ b ≤ s, a + b = s → ∃ d, AddGraph tbl a b d := by
  intro s
  induction s using ISigma1.sigma1_order_induction with
  | hP => definability
  | ind s ih =>
    intro a _ b _ hs
    rcases zero_one_or_two_le a with rfl | rfl | ha2
    · exact ⟨_, AddGraph.zero_left_iff.mpr rfl⟩
    · rcases zero_one_or_two_le b with rfl | rfl | hb2
      · exact ⟨_, (AddGraph.zero_right_iff le_rfl).mpr rfl⟩
      · exact ⟨_, (AddGraph.one_left_iff le_rfl).mpr rfl⟩
      · exact ⟨_, (AddGraph.one_left_iff (le_trans one_le_two hb2)).mpr rfl⟩
    · rcases zero_one_or_two_le b with rfl | rfl | hb2
      · exact ⟨_, (AddGraph.zero_right_iff (le_trans one_le_two ha2)).mpr rfl⟩
      · exact ⟨_, (AddGraph.one_right_iff ha2).mpr rfl⟩
      · obtain ⟨ha1, hb1, hlt, h⟩ := two_le_cases₂ ha2 hb2
        obtain ⟨d', hd'⟩ := ih (a / 2 + b / 2) (hs ▸ hlt) (a / 2) le_self_add (b / 2) le_add_self rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]; exact ⟨_, (AddGraph.bit00_iff ha1 hb1).mpr ⟨d', hd', rfl⟩⟩
        · rw [h1, h2]; exact ⟨_, (AddGraph.bit01_iff ha1 hb1).mpr ⟨d', hd', rfl⟩⟩
        · rw [h1, h2]; exact ⟨_, (AddGraph.bit10_iff ha1 hb1).mpr ⟨d', hd', rfl⟩⟩
        · rw [h1, h2]; exact ⟨_, (AddGraph.bit11_iff ha1 hb1).mpr ⟨d', hd', rfl⟩⟩

lemma addGraph_unique (tbl : V) : ∀ s : V, ∀ a ≤ s, ∀ b ≤ s, a + b = s →
    ∀ d₁ d₂, AddGraph tbl a b d₁ → AddGraph tbl a b d₂ → d₁ = d₂ := by
  intro s
  induction s using ISigma1.pi1_order_induction with
  | hP => definability
  | ind s ih =>
    intro a _ b _ hs d₁ d₂ h₁ h₂
    rcases zero_one_or_two_le a with rfl | rfl | ha2
    · rw [AddGraph.zero_left_iff] at h₁ h₂; rw [h₁, h₂]
    · rcases zero_one_or_two_le b with rfl | rfl | hb2
      · rw [AddGraph.zero_right_iff le_rfl] at h₁ h₂; rw [h₁, h₂]
      · rw [AddGraph.one_left_iff le_rfl] at h₁ h₂; rw [h₁, h₂]
      · rw [AddGraph.one_left_iff (le_trans one_le_two hb2)] at h₁ h₂; rw [h₁, h₂]
    · rcases zero_one_or_two_le b with rfl | rfl | hb2
      · rw [AddGraph.zero_right_iff (le_trans one_le_two ha2)] at h₁ h₂; rw [h₁, h₂]
      · rw [AddGraph.one_right_iff ha2] at h₁ h₂; rw [h₁, h₂]
      · obtain ⟨ha1, hb1, hlt, h⟩ := two_le_cases₂ ha2 hb2
        have ih' := ih (a / 2 + b / 2) (hs ▸ hlt) (a / 2) le_self_add (b / 2) le_add_self rfl
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at h₁ h₂
          obtain ⟨e₁, he₁, rfl⟩ := (AddGraph.bit00_iff ha1 hb1).mp h₁
          obtain ⟨e₂, he₂, rfl⟩ := (AddGraph.bit00_iff ha1 hb1).mp h₂
          rw [ih' e₁ e₂ he₁ he₂]
        · rw [h1, h2] at h₁ h₂
          obtain ⟨e₁, he₁, rfl⟩ := (AddGraph.bit01_iff ha1 hb1).mp h₁
          obtain ⟨e₂, he₂, rfl⟩ := (AddGraph.bit01_iff ha1 hb1).mp h₂
          rw [ih' e₁ e₂ he₁ he₂]
        · rw [h1, h2] at h₁ h₂
          obtain ⟨e₁, he₁, rfl⟩ := (AddGraph.bit10_iff ha1 hb1).mp h₁
          obtain ⟨e₂, he₂, rfl⟩ := (AddGraph.bit10_iff ha1 hb1).mp h₂
          rw [ih' e₁ e₂ he₁ he₂]
        · rw [h1, h2] at h₁ h₂
          obtain ⟨e₁, he₁, rfl⟩ := (AddGraph.bit11_iff ha1 hb1).mp h₁
          obtain ⟨e₂, he₂, rfl⟩ := (AddGraph.bit11_iff ha1 hb1).mp h₂
          rw [ih' e₁ e₂ he₁ he₂]

lemma addGraph_existsUnique (tbl a b : V) : ∃! d, AddGraph tbl a b d := by
  obtain ⟨d, hd⟩ := addGraph_exists tbl (a + b) a le_self_add b le_add_self rfl
  exact ExistsUnique.intro d hd (fun d' h' ↦ addGraph_unique tbl (a + b) a le_self_add b le_add_self rfl d' d h' hd)

/-- **The addition-fact prover**: the derivation code of `{binNumeral a + binNumeral b = binNumeral (a + b)}`. -/
noncomputable def addCode (tbl a b : V) : V := Classical.choose! (addGraph_existsUnique tbl a b)

lemma addCode_graph (tbl a b : V) : AddGraph tbl a b (addCode tbl a b) :=
  Classical.choose!_spec (addGraph_existsUnique tbl a b)

lemma addCode_eq_of_graph {tbl a b d : V} (h : AddGraph tbl a b d) : addCode tbl a b = d :=
  addGraph_unique tbl (a + b) a le_self_add b le_add_self rfl _ _ (addCode_graph tbl a b) h

noncomputable def addCodeDef : 𝚺₁.Semisentence 4 := .mkSigma “y tbl a b. !addGraphDef tbl a b y”

/-- TRAP (as `succCode_defined`): never a full `simp` here; rewrite with the substitution explicit. -/
instance addCode_defined : 𝚺₁-Function₃ (addCode : V → V → V → V) via addCodeDef := .mk fun v ↦ by
  simp only [addCodeDef]
  rw [HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs ![#1, #2, #3, #0] addGraphDef.val,
    addGraph_defined.iff]
  simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.cons_val_three, Semiterm.val_bvar, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  constructor
  · intro h; exact (addCode_eq_of_graph h).symm
  · intro h; rw [h]; exact addCode_graph _ _ _

end addInv

/-! ## 8. Soundness and length of `addCode`; its `sLemma` packaging -/

section addSound

/-- The length bound of addition: `(‖a‖ + 1)(‖a + b‖ + 2)` nodes, each `≤ nodeCost N B (12‖a + b‖ + 3)`. -/
noncomputable def addBound (N B a b : V) : V := (‖a‖ + 1) * (‖a + b‖ + 2) * nodeCost N B (12 * ‖a + b‖ + 3)

lemma cast_rZeroAdd : ((rZeroAdd : ℕ) : V) = 0 := by simp [rZeroAdd]
lemma cast_rAddZero : ((rAddZero : ℕ) : V) = 1 := by simp [rAddZero]
lemma cast_rOneAdd : ((rOneAdd : ℕ) : V) = 4 := by simp [rOneAdd]
lemma cast_rBit00 : ((rBit00 : ℕ) : V) = 7 := by simp [rBit00]
lemma cast_rBit01 : ((rBit01 : ℕ) : V) = 8 := by simp [rBit01]
lemma cast_rBit10 : ((rBit10 : ℕ) : V) = 9 := by simp [rBit10]
lemma cast_rBit11 : ((rBit11 : ℕ) : V) = 10 := by simp [rBit11]

/-- `succBound N B x ≤ (‖x‖ + 1) · nodeCost N B (12‖s‖ + 3)` once `x + 1 ≤ s`. -/
lemma succBound_le {N B x s : V} (hx : x + 1 ≤ s) :
    succBound N B x ≤ (‖x‖ + 1) * nodeCost N B (12 * ‖s‖ + 3) := by
  unfold succBound
  exact mul_le_mul_of_nonneg_left (nodeCost_mono (succE_le_addE hx)) zero_le

lemma length_le_of_le {x s : V} (h : x ≤ s) : ‖x‖ ≤ ‖s‖ := length_monotone h

lemma one_le_count (x y : V) : 1 ≤ (x + 1) * (y + 2) := by
  calc (1 : V) ≤ 1 * 2 := by norm_num
    _ ≤ (x + 1) * (y + 2) := mul_le_mul le_add_self le_add_self (by norm_num) zero_le

lemma le_two_mul' {m : V} (hm : 1 ≤ m) : m ≤ 2 * m := le_of_lt (BinNumeral.lt_two_mul hm)
lemma le_two_mul_add_one' {m : V} (hm : 1 ≤ m) : m ≤ 2 * m + 1 := le_of_lt (BinNumeral.lt_two_mul_add_one hm)

/-- The `a = 1` node: `oneAdd` from the successor chain of `b`. -/
lemma addGraph_sound_one {tbl N B : V} (htbl : NumTableOK tbl N B) (b : V) (hb1 : 1 ≤ b) (d : V)
    (hd : AddGraph tbl 1 b d) : DerivationOf TAct d (sing (addFact 1 b)) ∧ proofLen TAct d ≤ addBound N B 1 b := by
  obtain ⟨-, -, -, -, hr4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPeq, -, -, hB⟩ := id htbl
  have hE1 : 1 ≤ 12 * ‖1 + b‖ + 3 := one_le_addE
  have hAP : formulaLen LAct (addFact 1 b) ≤ B * (12 * ‖1 + b‖ + 3) := formulaLen_addFact_le hPeq le_rfl
  set nc := nodeCost N B (12 * ‖1 + b‖ + 3) with hnc
  rw [AddGraph.one_left_iff hb1] at hd
  subst hd
  have hx : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hw : IsSemiterm LAct 0 (binNumeral (b + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hmap : nOneAdd_as.map (instOuter LAct [binNumeral (b + 1), binNumeral b]) = [succFact b] := (inst_nOneAdd hx hw).1
  have hc : instOuter LAct [binNumeral (b + 1), binNumeral b] nOneAdd_c = addFact 1 b := by
    rw [(inst_nOneAdd hx hw).2, addFact_one_left]
  have hb1s : b + 1 ≤ 1 + b := by rw [add_comm]
  have hes : ∀ e ∈ [binNumeral (b + 1), binNumeral b], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 12 * ‖1 + b‖ + 3 := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨hw, termLen_binNumeral_le_E' hb1s le_rfl⟩
    · exact ⟨hx, termLen_binNumeral_le_E' le_add_self le_rfl⟩
  have hsucc := succCode_proof htbl b
  have hFP : formulaLen LAct (succFact b) ≤ B * (12 * ‖1 + b‖ + 3) :=
    formulaLen_succFact_le hPeq (succE_le_addE hb1s)
  have hpf := step1_proof hr4 [binNumeral (b + 1), binNumeral b] rfl (fun e he ↦ (hes e he).1) (isFormula_addFact _ _)
    (isFormula_succFact b) hsucc hmap hc
  have hlen := proofLen_step1_le hr4 [binNumeral (b + 1), binNumeral b] rfl hes hE1 hB (isFormula_addFact _ _)
    (isFormula_succFact b) hsucc hmap hc (by norm_num) (by simp [nOneAdd_as]) hAP hFP
  rw [cast_rOneAdd] at hpf hlen
  refine ⟨hpf, ?_⟩
  have hs := succBound_le (N := N) (B := B) hb1s
  unfold addBound
  rw [length_one]
  calc proofLen TAct (step1 tbl 4 (succFact b) (succCode tbl b) (vecOf [binNumeral (b + 1), binNumeral b]) (addFact 1 b))
      ≤ proofLen TAct (succCode tbl b) + nc := hlen
    _ ≤ (‖b‖ + 1) * nc + nc := by gcongr; exact le_trans (proofLen_succCode_le htbl b) hs
    _ = (‖b‖ + 2) * nc := by ring
    _ ≤ (1 + 1) * (‖1 + b‖ + 2) * nc := by
        gcongr
        calc ‖b‖ + 2 ≤ ‖1 + b‖ + 2 := by gcongr; exact length_le_of_le le_add_self
          _ ≤ (1 + 1) * (‖1 + b‖ + 2) := le_mul_of_one_le_left zero_le (by norm_num)

/-- The `b = 0` node (`a ≥ 1`): `addZero`. -/
lemma addGraph_sound_zero_right {tbl N B : V} (htbl : NumTableOK tbl N B) (a : V) (ha1 : 1 ≤ a) (d : V)
    (hd : AddGraph tbl a 0 d) : DerivationOf TAct d (sing (addFact a 0)) ∧ proofLen TAct d ≤ addBound N B a 0 := by
  obtain ⟨-, hr1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPeq, -, -, hB⟩ := id htbl
  have hE1 : 1 ≤ 12 * ‖a + 0‖ + 3 := one_le_addE
  have hAP : formulaLen LAct (addFact a 0) ≤ B * (12 * ‖a + 0‖ + 3) := formulaLen_addFact_le hPeq le_rfl
  rw [AddGraph.zero_right_iff ha1] at hd
  subst hd
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hc : instOuter LAct [binNumeral a] nAddZero_c = addFact a 0 := by
    rw [(inst_nAddZero hx).2, addFact_zero_right]
  have hes : ∀ e ∈ [binNumeral a], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 12 * ‖a + 0‖ + 3 := by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨hx, termLen_binNumeral_le_E' le_self_add le_rfl⟩
  have hpf := step0_proof hr1 [binNumeral a] rfl (fun e he ↦ (hes e he).1) (isFormula_addFact _ _) (inst_nAddZero hx).1 hc
  have hlen := proofLen_step0_le hr1 [binNumeral a] rfl hes hE1 hB (isFormula_addFact _ _) (inst_nAddZero hx).1 hc
    (by norm_num) (by simp [nAddZero_as]) hAP
  rw [cast_rAddZero] at hpf hlen
  refine ⟨hpf, ?_⟩
  unfold addBound
  exact le_trans hlen (le_mul_of_one_le_left zero_le (one_le_count _ _))

/-- **Soundness and length of addition**, by Π₁ order induction on `a + b`. -/
theorem addGraph_sound {tbl N B : V} (htbl : NumTableOK tbl N B) :
    ∀ s : V, ∀ a ≤ s, ∀ b ≤ s, a + b = s →
      ∀ d, AddGraph tbl a b d → DerivationOf TAct d (sing (addFact a b)) ∧ proofLen TAct d ≤ addBound N B a b := by
  intro s
  induction s using ISigma1.pi1_order_induction with
  | hP => simp only [addBound]; definability
  | ind s ih =>
    intro a _ b _ hs d hd
    obtain ⟨hr0, -, -, -, -, -, -, hr7, hr8, hr9, hr10, -, -, -, -, -, -, -, -, hPeq, -, -, hB⟩ := id htbl
    have hE1 : 1 ≤ 12 * ‖a + b‖ + 3 := one_le_addE
    have hAP : formulaLen LAct (addFact a b) ≤ B * (12 * ‖a + b‖ + 3) := formulaLen_addFact_le hPeq le_rfl
    set nc := nodeCost N B (12 * ‖a + b‖ + 3) with hnc
    rcases zero_one_or_two_le a with rfl | rfl | ha2
    · -- a = 0
      rw [AddGraph.zero_left_iff] at hd
      subst hd
      have hx : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
      have hc : instOuter LAct [binNumeral b] nZeroAdd_c = addFact 0 b := by
        rw [(inst_nZeroAdd hx).2, addFact_zero_left]
      have hes : ∀ e ∈ [binNumeral b], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 12 * ‖0 + b‖ + 3 := by
        simp only [List.mem_singleton, forall_eq]
        exact ⟨hx, termLen_binNumeral_le_E' le_add_self le_rfl⟩
      have hpf := step0_proof hr0 [binNumeral b] rfl (fun e he ↦ (hes e he).1) (isFormula_addFact _ _) (inst_nZeroAdd hx).1 hc
      have hlen := proofLen_step0_le hr0 [binNumeral b] rfl hes hE1 hB (isFormula_addFact _ _) (inst_nZeroAdd hx).1 hc
        (by norm_num) (by simp [nZeroAdd_as]) hAP
      rw [cast_rZeroAdd] at hpf hlen
      refine ⟨hpf, ?_⟩
      unfold addBound
      exact le_trans hlen (le_mul_of_one_le_left zero_le (one_le_count _ _))
    · -- a = 1
      rcases zero_one_or_two_le b with rfl | rfl | hb2
      · exact addGraph_sound_zero_right htbl 1 le_rfl d hd
      · exact addGraph_sound_one htbl 1 le_rfl d hd
      · exact addGraph_sound_one htbl b (le_trans one_le_two hb2) d hd
    · -- a ≥ 2
      rcases zero_one_or_two_le b with rfl | rfl | hb2
      · exact addGraph_sound_zero_right htbl a (le_trans one_le_two ha2) d hd
      · -- b = 1: the successor chain itself
        rw [AddGraph.one_right_iff ha2] at hd
        subst hd
        have hpf := succCode_proof htbl a
        rw [← addFact_one_right] at hpf
        refine ⟨hpf, ?_⟩
        unfold addBound
        calc proofLen TAct (succCode tbl a) ≤ succBound N B a := proofLen_succCode_le htbl a
          _ ≤ (‖a‖ + 1) * nc := succBound_le le_rfl
          _ ≤ (‖a‖ + 1) * (‖a + 1‖ + 2) * nc := by
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left zero_le (le_trans (by norm_num) le_add_self)) zero_le
      · -- a, b ≥ 2: the bit rows
        obtain ⟨ha1, hb1, hlt, h⟩ := two_le_cases₂ ha2 hb2
        set a' := a / 2 with ha'
        set b' := b / 2 with hb'
        obtain ⟨d', hd', hpf', hlen'⟩ :
            ∃ d', AddGraph tbl a' b' d' ∧ DerivationOf TAct d' (sing (addFact a' b')) ∧ proofLen TAct d' ≤ addBound N B a' b' := by
          obtain ⟨d', hd'⟩ := addGraph_exists tbl (a' + b') a' le_self_add b' le_add_self rfl
          exact ⟨d', hd', ih (a' + b') (hs ▸ hlt) a' le_self_add b' le_add_self rfl d' hd'⟩
        have hx : IsSemiterm LAct 0 (binNumeral a') := isSemiterm_binNumeral_LAct 0 _
        have hy : IsSemiterm LAct 0 (binNumeral b') := isSemiterm_binNumeral_LAct 0 _
        have hz : IsSemiterm LAct 0 (binNumeral (a' + b')) := isSemiterm_binNumeral_LAct 0 _
        have hw : IsSemiterm LAct 0 (binNumeral (a' + b' + 1)) := isSemiterm_binNumeral_LAct 0 _
        have ha'le : a' ≤ a := by
          rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
          · exact le_two_mul' ha1
          · exact le_two_mul' ha1
          · exact le_two_mul_add_one' ha1
          · exact le_two_mul_add_one' ha1
        have hb'le : b' ≤ b := by
          rcases h with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
          · exact le_two_mul' hb1
          · exact le_two_mul_add_one' hb1
          · exact le_two_mul' hb1
          · exact le_two_mul_add_one' hb1
        have hsub : a' + b' ≤ a + b := add_le_add ha'le hb'le
        have hlA' : ‖a' + b'‖ ≤ ‖a + b‖ := length_le_of_le hsub
        have hAP' : formulaLen LAct (addFact a' b') ≤ B * (12 * ‖a + b‖ + 3) :=
          formulaLen_addFact_le hPeq (by gcongr)
        have hes3 : ∀ e ∈ [binNumeral (a' + b'), binNumeral b', binNumeral a'], IsSemiterm LAct 0 e ∧
            termLen LAct e ≤ 12 * ‖a + b‖ + 3 := by
          intro e he
          simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · exact ⟨hz, termLen_binNumeral_le_E' hsub le_rfl⟩
          · exact ⟨hy, termLen_binNumeral_le_E' (le_trans le_add_self hsub) le_rfl⟩
          · exact ⟨hx, termLen_binNumeral_le_E' (le_trans le_self_add hsub) le_rfl⟩
        have hcount : ∀ k : V, ‖a‖ = k + 1 → (1 + (k + 1) * (‖a' + b'‖ + 2) + (‖a' + b'‖ + 1)) * nc ≤ addBound N B a b := by
          intro k hk
          unfold addBound
          rw [hk]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          calc 1 + (k + 1) * (‖a' + b'‖ + 2) + (‖a' + b'‖ + 1) ≤ 1 + (k + 1) * (‖a + b‖ + 2) + (‖a + b‖ + 1) := by gcongr
            _ = (k + 1 + 1) * (‖a + b‖ + 2) := by ring
        have hcount1 : ∀ k : V, ‖a‖ = k + 1 → (1 + (k + 1) * (‖a' + b'‖ + 2)) * nc ≤ addBound N B a b :=
          fun k hk ↦ le_trans (mul_le_mul_of_nonneg_right le_self_add zero_le) (hcount k hk)
        have hlen'' : proofLen TAct d' ≤ (‖a'‖ + 1) * (‖a' + b'‖ + 2) * nc := by
          refine le_trans hlen' ?_
          unfold addBound
          exact mul_le_mul_of_nonneg_left (nodeCost_mono (by gcongr)) zero_le
        have hstep1 : ∀ e, proofLen TAct e ≤ proofLen TAct d' + nc → ‖a‖ = ‖a'‖ + 1 → proofLen TAct e ≤ addBound N B a b := by
          intro e he hka
          refine le_trans he (le_trans ?_ (hcount1 ‖a'‖ hka))
          calc proofLen TAct d' + nc ≤ (‖a'‖ + 1) * (‖a' + b'‖ + 2) * nc + nc := by gcongr
            _ = (1 + (‖a'‖ + 1) * (‖a' + b'‖ + 2)) * nc := by ring
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · -- 00
          have hinv := AddGraph.bit00_iff (tbl := tbl) (d := d) ha1 hb1
          rw [← h1, ← h2] at hinv
          obtain ⟨e, he, rfl⟩ := hinv.mp hd
          obtain rfl := addGraph_unique tbl (a' + b') a' le_self_add b' le_add_self rfl _ _ hd' he
          have hmap := (inst_nBit00 hx hy hz).1
          have hc : instOuter LAct [binNumeral (a' + b'), binNumeral b', binNumeral a'] nBit00_c = addFact a b := by
            rw [(inst_nBit00 hx hy hz).2, h1, h2, addFact_bit00 ha1 hb1]
          have hpf := step1_proof hr7 _ rfl (fun e he ↦ (hes3 e he).1) (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
          have hlen := proofLen_step1_le hr7 _ rfl hes3 hE1 hB (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
            (by norm_num) (by simp [nBit00_as]) hAP hAP'
          rw [cast_rBit00] at hpf hlen
          refine ⟨hpf, hstep1 _ hlen ?_⟩
          rw [h1]; exact length_two_mul_of_pos (lt_of_lt_of_le Arithmetic.zero_lt_one ha1)
        · -- 01
          have hinv := AddGraph.bit01_iff (tbl := tbl) (d := d) ha1 hb1
          rw [← h1, ← h2] at hinv
          obtain ⟨e, he, rfl⟩ := hinv.mp hd
          obtain rfl := addGraph_unique tbl (a' + b') a' le_self_add b' le_add_self rfl _ _ hd' he
          have hmap := (inst_nBit01 hx hy hz).1
          have hc : instOuter LAct [binNumeral (a' + b'), binNumeral b', binNumeral a'] nBit01_c = addFact a b := by
            rw [(inst_nBit01 hx hy hz).2, h1, h2, addFact_bit01 ha1 hb1]
          have hpf := step1_proof hr8 _ rfl (fun e he ↦ (hes3 e he).1) (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
          have hlen := proofLen_step1_le hr8 _ rfl hes3 hE1 hB (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
            (by norm_num) (by simp [nBit01_as]) hAP hAP'
          rw [cast_rBit01] at hpf hlen
          refine ⟨hpf, hstep1 _ hlen ?_⟩
          rw [h1]; exact length_two_mul_of_pos (lt_of_lt_of_le Arithmetic.zero_lt_one ha1)
        · -- 10
          have hinv := AddGraph.bit10_iff (tbl := tbl) (d := d) ha1 hb1
          rw [← h1, ← h2] at hinv
          obtain ⟨e, he, rfl⟩ := hinv.mp hd
          obtain rfl := addGraph_unique tbl (a' + b') a' le_self_add b' le_add_self rfl _ _ hd' he
          have hmap := (inst_nBit10 hx hy hz).1
          have hc : instOuter LAct [binNumeral (a' + b'), binNumeral b', binNumeral a'] nBit10_c = addFact a b := by
            rw [(inst_nBit10 hx hy hz).2, h1, h2, addFact_bit10 ha1 hb1]
          have hpf := step1_proof hr9 _ rfl (fun e he ↦ (hes3 e he).1) (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
          have hlen := proofLen_step1_le hr9 _ rfl hes3 hE1 hB (isFormula_addFact _ _) (isFormula_addFact _ _) hpf' hmap hc
            (by norm_num) (by simp [nBit10_as]) hAP hAP'
          rw [cast_rBit10] at hpf hlen
          refine ⟨hpf, hstep1 _ hlen ?_⟩
          rw [h1]; exact length_two_mul_add_one a'
        · -- 11: with the carry
          have hsub1 : a' + b' + 1 ≤ a + b := by
            rw [h1, h2]
            exact le_trans (le_self_add : a' + b' + 1 ≤ a' + b' + 1 + (a' + b' + 1)) (le_of_eq (by ring))
          have hinv := AddGraph.bit11_iff (tbl := tbl) (d := d) ha1 hb1
          rw [← h1, ← h2] at hinv
          obtain ⟨e, he, rfl⟩ := hinv.mp hd
          obtain rfl := addGraph_unique tbl (a' + b') a' le_self_add b' le_add_self rfl _ _ hd' he
          have hmap := (inst_nBit11 hx hy hz hw).1
          have hc : instOuter LAct [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a'] nBit11_c = addFact a b := by
            rw [(inst_nBit11 hx hy hz hw).2, h1, h2, addFact_bit11 ha1 hb1]
          have hes4 : ∀ e ∈ [binNumeral (a' + b' + 1), binNumeral (a' + b'), binNumeral b', binNumeral a'], IsSemiterm LAct 0 e ∧
              termLen LAct e ≤ 12 * ‖a + b‖ + 3 := by
            intro e he
            simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
            rcases he with rfl | rfl | rfl | rfl
            · exact ⟨hw, termLen_binNumeral_le_E' hsub1 le_rfl⟩
            · exact ⟨hz, termLen_binNumeral_le_E' hsub le_rfl⟩
            · exact ⟨hy, termLen_binNumeral_le_E' (le_trans le_add_self hsub) le_rfl⟩
            · exact ⟨hx, termLen_binNumeral_le_E' (le_trans le_self_add hsub) le_rfl⟩
          have hsucc := succCode_proof htbl (a' + b')
          have hGP : formulaLen LAct (succFact (a' + b')) ≤ B * (12 * ‖a + b‖ + 3) :=
            formulaLen_succFact_le hPeq (succE_le_addE hsub1)
          have hpf := step2_proof hr10 _ rfl (fun e he ↦ (hes4 e he).1) (isFormula_addFact _ _) (isFormula_addFact _ _)
            (isFormula_succFact _) hpf' hsucc hmap hc
          have hlen := proofLen_step2_le hr10 _ rfl hes4 hE1 hB (isFormula_addFact _ _) (isFormula_addFact _ _)
            (isFormula_succFact _) hpf' hsucc hmap hc (by norm_num) (by simp [nBit11_as]) hAP hAP' hGP
          rw [cast_rBit11] at hpf hlen
          refine ⟨hpf, ?_⟩
          have hka : ‖a‖ = ‖a'‖ + 1 := by rw [h1]; exact length_two_mul_add_one a'
          have hsB : proofLen TAct (succCode tbl (a' + b')) ≤ (‖a' + b'‖ + 1) * nc :=
            le_trans (proofLen_succCode_le htbl _) (succBound_le hsub1)
          refine le_trans hlen (le_trans ?_ (hcount ‖a'‖ hka))
          calc proofLen TAct d' + proofLen TAct (succCode tbl (a' + b')) + nc
              ≤ (‖a'‖ + 1) * (‖a' + b'‖ + 2) * nc + (‖a' + b'‖ + 1) * nc + nc := by gcongr
            _ = (1 + (‖a'‖ + 1) * (‖a' + b'‖ + 2) + (‖a' + b'‖ + 1)) * nc := by ring

/-- **`addCode` is a derivation of `{binNumeral a + binNumeral b = binNumeral (a + b)}`**, in every model, over any sound table. -/
theorem addCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) (a b : V) :
    DerivationOf TAct (addCode tbl a b) (sing (addFact a b)) :=
  (addGraph_sound htbl (a + b) a le_self_add b le_add_self rfl _ (addCode_graph tbl a b)).1

/-- **`proofLen (addCode tbl a b) ≤ (‖a‖ + 1)(‖a + b‖ + 2)·(N + 800·B·(12‖a + b‖ + 3))`** — cubic in the bit length. -/
theorem proofLen_addCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) (a b : V) :
    proofLen TAct (addCode tbl a b) ≤ (‖a‖ + 1) * (‖a + b‖ + 2) * nodeCost N B (12 * ‖a + b‖ + 3) :=
  (addGraph_sound htbl (a + b) a le_self_add b le_add_self rfl _ (addCode_graph tbl a b)).2

theorem lemmaOK_add {tbl N B : V} (htbl : NumTableOK tbl N B) (a b : V) :
    LemmaOK (sLemma (addFact a b) (addCode tbl a b)) := by
  refine ⟨?_, ?_⟩
  · show IsFormula LAct (π₁ (π₂ (sLemma (addFact a b) (addCode tbl a b))))
    simp only [sLemma, pi₂_pair, pi₁_pair]
    exact isFormula_addFact a b
  · show DerivationOf TAct (π₂ (π₂ (sLemma (addFact a b) (addCode tbl a b)))) (insert (π₁ (π₂ (sLemma (addFact a b) (addCode tbl a b)))) 0)
    simp only [sLemma, pi₂_pair, pi₁_pair]
    exact addCode_proof htbl a b

end addSound

/-! ## 9. The composite facts: `≤`, `<`, and the node bookkeeping — one shape `stepL` with `j ≤ 4` cuts -/

section stepL

/-- `cutsIn Γ [(F₁, d₁), …] e`: cut the facts in, innermost last; `ctxIn` is the context they leave. -/
noncomputable def cutsIn : V → List (V × V) → V → V
  | _, [], e => e
  | Γ, (F, dF) :: ps, e => cut1 Γ F dF (cutsIn (insert (neg LAct F) Γ) ps e)
noncomputable def ctxIn : V → List (V × V) → V
  | Γ, [] => Γ
  | Γ, (F, _) :: ps => ctxIn (insert (neg LAct F) Γ) ps

@[simp] lemma cutsIn_nil (Γ e : V) : cutsIn Γ [] e = e := rfl
@[simp] lemma cutsIn_cons (Γ F dF : V) (ps : List (V × V)) (e : V) :
    cutsIn Γ ((F, dF) :: ps) e = cut1 Γ F dF (cutsIn (insert (neg LAct F) Γ) ps e) := rfl
@[simp] lemma ctxIn_nil (Γ : V) : ctxIn Γ [] = Γ := rfl
@[simp] lemma ctxIn_cons (Γ F dF : V) (ps : List (V × V)) : ctxIn Γ ((F, dF) :: ps) = ctxIn (insert (neg LAct F) Γ) ps := rfl

/-- The `j`-cut shape: the facts `ps` cut into `{A}`, then row `i` at `ev` closes `A`. -/
noncomputable def stepL (tbl i : V) (ps : List (V × V)) (ev A : V) : V :=
  cutsIn (sing A) ps (hornGoal tbl i (ctxIn (sing A) ps) ev A)

lemma isFormulaSet_ctxIn : ∀ (ps : List (V × V)) {Γ : V}, IsFormulaSet LAct Γ → (∀ p ∈ ps, IsFormula LAct p.1) →
    IsFormulaSet LAct (ctxIn Γ ps)
  | [], _, hΓ, _ => hΓ
  | (F, dF) :: ps, Γ, hΓ, hps => by
    rw [ctxIn_cons]
    exact isFormulaSet_ctxIn ps (by simp [hΓ, (hps (F, dF) (by simp)).neg]) (fun p hp ↦ hps p (by simp [hp]))

lemma mem_ctxIn_of_mem : ∀ (ps : List (V × V)) {Γ x : V}, x ∈ Γ → x ∈ ctxIn Γ ps
  | [], _, _, h => h
  | (F, dF) :: ps, Γ, x, h => by
    rw [ctxIn_cons]
    exact mem_ctxIn_of_mem ps (by simp [h])

lemma neg_mem_ctxIn : ∀ (ps : List (V × V)) (Γ : V) {F dF : V}, (F, dF) ∈ ps → neg LAct F ∈ ctxIn Γ ps
  | [], _, _, _, h => absurd h List.not_mem_nil
  | (G, dG) :: ps, Γ, F, dF, h => by
    rw [ctxIn_cons]
    rcases List.mem_cons.mp h with h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact mem_ctxIn_of_mem ps (by simp)
    · exact neg_mem_ctxIn ps _ h

/-- The facts' total length. -/
noncomputable def factsLen (ps : List (V × V)) : V := (ps.map (fun p ↦ formulaLen LAct p.1)).sum
noncomputable def factsDlen (ps : List (V × V)) : V := (ps.map (fun p ↦ proofLen TAct p.2)).sum

@[simp] lemma factsLen_nil : factsLen ([] : List (V × V)) = 0 := rfl
@[simp] lemma factsLen_cons (F dF : V) (ps : List (V × V)) : factsLen ((F, dF) :: ps) = formulaLen LAct F + factsLen ps := by
  simp [factsLen]
@[simp] lemma factsDlen_nil : factsDlen ([] : List (V × V)) = 0 := rfl
@[simp] lemma factsDlen_cons (F dF : V) (ps : List (V × V)) : factsDlen ((F, dF) :: ps) = proofLen TAct dF + factsDlen ps := by
  simp [factsDlen]

lemma sequentLen_ctxIn_le : ∀ (ps : List (V × V)) (Γ : V), (∀ p ∈ ps, IsFormula LAct p.1) →
    sequentLen LAct (ctxIn Γ ps) ≤ sequentLen LAct Γ + factsLen ps
  | [], Γ, _ => by simp
  | (F, dF) :: ps, Γ, hps => by
    rw [ctxIn_cons, factsLen_cons]
    refine le_trans (sequentLen_ctxIn_le ps _ (fun p hp ↦ hps p (by simp [hp]))) ?_
    have := sequentLen_insert_le (L := LAct) (neg LAct F) Γ
    rw [formulaLen_neg (hps (F, dF) (by simp)).isUFormula] at this
    calc sequentLen LAct (insert (neg LAct F) Γ) + factsLen ps ≤ sequentLen LAct Γ + formulaLen LAct F + factsLen ps := by gcongr
      _ = sequentLen LAct Γ + (formulaLen LAct F + factsLen ps) := by ring

lemma factsLen_le : ∀ {ps : List (V × V)} {P : V}, (∀ p ∈ ps, formulaLen LAct p.1 ≤ P) →
    factsLen ps ≤ (ps.length : V) * P
  | [], _, _ => by simp
  | (F, dF) :: ps, P, h => by
    rw [factsLen_cons]
    calc formulaLen LAct F + factsLen ps ≤ P + (ps.length : V) * P := by
          gcongr
          · exact h (F, dF) (by simp)
          · exact factsLen_le (fun q hq ↦ h q (by simp [hq]))
      _ = (((F, dF) :: ps).length : V) * P := by simp only [List.length_cons, Nat.cast_succ]; ring

theorem cutsIn_proof : ∀ (ps : List (V × V)) {Γ e : V}, IsFormulaSet LAct Γ →
    (∀ p ∈ ps, IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1)) →
    DerivationOf TAct e (ctxIn Γ ps) → DerivationOf TAct (cutsIn Γ ps e) Γ
  | [], _, _, _, _, he => he
  | (F, dF) :: ps, Γ, e, hΓ, hps, he => by
    rw [cutsIn_cons]
    have hF := hps (F, dF) (by simp)
    exact cut1_proof hΓ hF.1 hF.2 (cutsIn_proof ps (by simp [hΓ, hF.1]) (fun p hp ↦ hps p (by simp [hp])) he)

/-- Every cut at a context of size `≤ G` on a fact of size `≤ G`: `≤ proofLen e + Σ proofLen dᵢ + j·(4G + 2)`. -/
theorem proofLen_cutsIn_le : ∀ (ps : List (V × V)) {Γ e G : V}, IsFormulaSet LAct Γ →
    (∀ p ∈ ps, IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1)) →
    DerivationOf TAct e (ctxIn Γ ps) → sequentLen LAct Γ + factsLen ps ≤ G →
    proofLen TAct (cutsIn Γ ps e) ≤ proofLen TAct e + factsDlen ps + (ps.length : V) * (4 * G + 2)
  | [], _, e, G, _, _, _, _ => by simp
  | (F, dF) :: ps, Γ, e, G, hΓ, hps, he, hG => by
    rw [cutsIn_cons, factsDlen_cons]
    have hF := hps (F, dF) (by simp)
    have hps' : ∀ p ∈ ps, IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1) := fun p hp ↦ hps p (by simp [hp])
    have hΓ' : IsFormulaSet LAct (insert (neg LAct F) Γ) := by simp [hΓ, hF.1]
    have hin := cutsIn_proof ps hΓ' hps' he
    have hcut := proofLen_cut1_le hΓ hF.1 hF.2 hin
    have hins : sequentLen LAct (insert (neg LAct F) Γ) ≤ sequentLen LAct Γ + formulaLen LAct F := by
      have := sequentLen_insert_le (L := LAct) (neg LAct F) Γ
      rwa [formulaLen_neg hF.1.isUFormula] at this
    rw [factsLen_cons] at hG
    have hG' : sequentLen LAct (insert (neg LAct F) Γ) + factsLen ps ≤ G := by
      calc sequentLen LAct (insert (neg LAct F) Γ) + factsLen ps ≤ sequentLen LAct Γ + formulaLen LAct F + factsLen ps := by gcongr
        _ = sequentLen LAct Γ + (formulaLen LAct F + factsLen ps) := by ring
        _ ≤ G := hG
    have ih := proofLen_cutsIn_le ps hΓ' hps' he hG'
    have hΓG : sequentLen LAct Γ ≤ G := le_trans le_self_add hG
    have hFG : formulaLen LAct F ≤ G := le_trans (le_trans le_self_add le_add_self) hG
    refine le_trans hcut ?_
    calc proofLen TAct (cutsIn (insert (neg LAct F) Γ) ps e) + (proofLen TAct dF + 2 * sequentLen LAct Γ + 2 * formulaLen LAct F + 2)
        ≤ (proofLen TAct e + factsDlen ps + (ps.length : V) * (4 * G + 2)) + (proofLen TAct dF + 2 * G + 2 * G + 2) := by gcongr
      _ = proofLen TAct e + (proofLen TAct dF + factsDlen ps) + (((F, dF) :: ps).length : V) * (4 * G + 2) := by
          simp only [List.length_cons, Nat.cast_succ]; ring

theorem stepL_proof {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A : V} (ps : List (V × V)) (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e) (hA : IsFormula LAct A)
    (hps : ∀ p ∈ ps, IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1))
    (hmap : as.map (instOuter LAct es) = ps.map Prod.fst) (hc : instOuter LAct es c = A) :
    DerivationOf TAct (stepL tbl (i : V) ps (vecOf es) A) (sing A) := by
  unfold stepL
  refine cutsIn_proof ps (isFormulaSet_sing hA) hps ?_
  refine hornGoal_proof hrow es hm hes (isFormulaSet_ctxIn ps (isFormulaSet_sing hA) (fun p hp ↦ (hps p hp).1))
    (neg_mem_of_map hmap ?_) hc (mem_ctxIn_of_mem ps (mem_sing A))
  intro f hf
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
  exact neg_mem_ctxIn ps _ hp

/-- **The bound of the `j`-cut shape** (`j ≤ 4`, all facts and `A` of size `≤ B·E`): `≤ Σ proofLen dᵢ + nodeCost N B E`. -/
theorem proofLen_stepL_le {tbl : V} {i : ℕ} {N B : V} {m : ℕ} {as : List V} {c : V}
    (hrow : NumRowOK tbl i N B m as c) {A E : V} (ps : List (V × V)) (es : List V) (hm : es.length = m)
    (hes : ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ E) (hE : 1 ≤ E) (hB : 1 ≤ B) (hA : IsFormula LAct A)
    (hps : ∀ p ∈ ps, IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1))
    (hmap : as.map (instOuter LAct es) = ps.map Prod.fst) (hc : instOuter LAct es c = A)
    (hm7 : m ≤ 7) (hj4 : as.length ≤ 4) (hAP : formulaLen LAct A ≤ B * E)
    (hpsP : ∀ p ∈ ps, formulaLen LAct p.1 ≤ B * E) :
    proofLen TAct (stepL tbl (i : V) ps (vecOf es) A) ≤ factsDlen ps + nodeCost N B E := by
  have h1 : 1 ≤ B * E := one_le_BE hB hE
  have hj : ps.length ≤ 4 := by
    have := congrArg List.length hmap; simp only [List.length_map] at this; omega
  have hjV : (ps.length : V) ≤ 4 := by exact_mod_cast hj
  have hpsF : ∀ p ∈ ps, IsFormula LAct p.1 := fun p hp ↦ (hps p hp).1
  have hΓ := isFormulaSet_ctxIn ps (isFormulaSet_sing hA) hpsF
  have hneg : ∀ a ∈ as, neg LAct (instOuter LAct es a) ∈ ctxIn (sing A) ps := by
    refine neg_mem_of_map hmap ?_
    intro f hf
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf
    exact neg_mem_ctxIn ps _ hp
  have hAm : A ∈ ctxIn (sing A) ps := mem_ctxIn_of_mem ps (mem_sing A)
  have hes₁ : ∀ e ∈ es, IsSemiterm LAct 0 e := fun e he ↦ (hes e he).1
  have hhorn := hornGoal_proof hrow es hm hes₁ hΓ hneg hc hAm
  have hh := proofLen_hornGoal_le hrow es hm hes hE hB hΓ hneg hc hAm hm7 hj4
  have hfl : factsLen ps ≤ (ps.length : V) * (B * E) := factsLen_le hpsP
  have hG : sequentLen LAct (sing A) + factsLen ps ≤ 5 * (B * E) := by
    calc sequentLen LAct (sing A) + factsLen ps ≤ B * E + 4 * (B * E) := by
          gcongr
          · exact le_trans (sequentLen_sing_le A) hAP
          · exact le_trans hfl (mul_le_mul_of_nonneg_right hjV zero_le)
      _ = 5 * (B * E) := by ring
  have hctx : sequentLen LAct (ctxIn (sing A) ps) ≤ 5 * (B * E) := le_trans (sequentLen_ctxIn_le ps _ hpsF) hG
  have hcuts := proofLen_cutsIn_le ps (G := 5 * (B * E)) (isFormulaSet_sing hA) hps hhorn hG
  have e480 : (480 : V) ≤ 480 * (B * E) := le_mul_of_one_le_right zero_le h1
  have e2 : (2 : V) ≤ 2 * (B * E) := le_mul_of_one_le_right zero_le h1
  unfold stepL nodeCost
  refine le_trans hcuts ?_
  calc proofLen TAct (hornGoal tbl (i : V) (ctxIn (sing A) ps) (vecOf es) A) + factsDlen ps + (ps.length : V) * (4 * (5 * (B * E)) + 2)
      ≤ (N + 20 * (5 * (B * E)) + 120 * (B * E) + B * E + 480 * (B * E)) + factsDlen ps + 4 * (4 * (5 * (B * E)) + 2 * (B * E)) := by
        gcongr
        exact le_trans hh (by gcongr)
    _ = factsDlen ps + (N + 789 * (B * E)) := by ring
    _ ≤ factsDlen ps + (N + 800 * (B * E)) := by gcongr; norm_num

end stepL

/-! ### N2/N7: `binNumeral a ≤ binNumeral b` for `a ≤ b`; `binNumeral a < binNumeral b` for `a < b` -/

section leLt

/-- `leCode tbl a b`: `leOfAdd` at `(binNumeral a, binNumeral (b − a), binNumeral b)` from `addCode tbl a (b − a)`. -/
noncomputable def leCode (tbl a b : V) : V :=
  stepL tbl 11 [(addFact a (b - a), addCode tbl a (b - a))] (vecOf [binNumeral b, binNumeral (b - a), binNumeral a]) (leFact (binNumeral a) (binNumeral b))

/-- `ltCode tbl a b`: `ltOfSuccLe` at `(binNumeral a, binNumeral (a + 1), binNumeral b)` from `succCode tbl a` and `leCode tbl (a + 1) b`. -/
noncomputable def ltCode (tbl a b : V) : V :=
  stepL tbl 12 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral b), leCode tbl (a + 1) b)]
    (vecOf [binNumeral b, binNumeral (a + 1), binNumeral a]) (ltFact (binNumeral a) (binNumeral b))

lemma cast_rLeOfAdd : ((rLeOfAdd : ℕ) : V) = 11 := by simp [rLeOfAdd]
lemma cast_rLtOfSuccLe : ((rLtOfSuccLe : ℕ) : V) = 12 := by simp [rLtOfSuccLe]

lemma isFormula_leFact_binNumeral (a b : V) : IsFormula LAct (leFact (binNumeral a) (binNumeral b)) :=
  isFormula_leFact (isSemiterm_binNumeral_LAct 0 a) (isSemiterm_binNumeral_LAct 0 b)
lemma isFormula_ltFact_binNumeral (a b : V) : IsFormula LAct (ltFact (binNumeral a) (binNumeral b)) :=
  isFormula_ltFact (isSemiterm_binNumeral_LAct 0 a) (isSemiterm_binNumeral_LAct 0 b)

lemma formulaLen_leFact_binNumeral_le {B E a b n : V} (hPle : formulaLen LAct (Ple : V) ≤ B) (ha : a ≤ n) (hb : b ≤ n)
    (hE : 12 * ‖n‖ + 3 ≤ E) : formulaLen LAct (leFact (binNumeral a) (binNumeral b)) ≤ B * E :=
  le_trans (formulaLen_leFact_le (le_trans one_le_addE hE) (isSemiterm_binNumeral_LAct 0 a) (isSemiterm_binNumeral_LAct 0 b)
    (termLen_binNumeral_le_E' ha hE) (termLen_binNumeral_le_E' hb hE)) (mul_le_mul_of_nonneg_right hPle zero_le)

lemma formulaLen_ltFact_binNumeral_le {B E a b n : V} (hPlt : formulaLen LAct (Plt : V) ≤ B) (ha : a ≤ n) (hb : b ≤ n)
    (hE : 12 * ‖n‖ + 3 ≤ E) : formulaLen LAct (ltFact (binNumeral a) (binNumeral b)) ≤ B * E :=
  le_trans (formulaLen_ltFact_le (le_trans one_le_addE hE) (isSemiterm_binNumeral_LAct 0 a) (isSemiterm_binNumeral_LAct 0 b)
    (termLen_binNumeral_le_E' ha hE) (termLen_binNumeral_le_E' hb hE)) (mul_le_mul_of_nonneg_right hPlt zero_le)

/-- **`leCode` is a derivation of `{binNumeral a ≤ binNumeral b}`** for `a ≤ b`. -/
theorem leCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a b : V} (hab : a ≤ b) :
    DerivationOf TAct (leCode tbl a b) (sing (leFact (binNumeral a) (binNumeral b))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hr11, -, -, -, -, -, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral (b - a)) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hmap : nLeOfAdd_as.map (instOuter LAct [binNumeral b, binNumeral (b - a), binNumeral a]) =
      [(addFact a (b - a), addCode tbl a (b - a))].map Prod.fst := by
    rw [(inst_nLeOfAdd hx hy hz).1]
    simp only [List.map, addFact, add_tsub_cancel_of_le hab]
  have hpf := stepL_proof hr11 [(addFact a (b - a), addCode tbl a (b - a))] [binNumeral b, binNumeral (b - a), binNumeral a] rfl
    (by simp [hx, hy, hz]) (isFormula_leFact_binNumeral a b)
    (by simp only [List.mem_singleton, forall_eq]; exact ⟨isFormula_addFact _ _, addCode_proof htbl _ _⟩)
    hmap (inst_nLeOfAdd hx hy hz).2
  rwa [cast_rLeOfAdd] at hpf

theorem proofLen_leCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a b : V} (hab : a ≤ b) :
    proofLen TAct (leCode tbl a b) ≤ proofLen TAct (addCode tbl a (b - a)) + nodeCost N B (12 * ‖b‖ + 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hr11, -, -, -, -, -, -, -, hPeq, hPle, -, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral (b - a)) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hmap : nLeOfAdd_as.map (instOuter LAct [binNumeral b, binNumeral (b - a), binNumeral a]) =
      [(addFact a (b - a), addCode tbl a (b - a))].map Prod.fst := by
    rw [(inst_nLeOfAdd hx hy hz).1]
    simp only [List.map, addFact, add_tsub_cancel_of_le hab]
  have hes : ∀ e ∈ [binNumeral b, binNumeral (b - a), binNumeral a], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 12 * ‖b‖ + 3 := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hz, termLen_binNumeral_le_E' le_rfl le_rfl⟩
    · exact ⟨hy, termLen_binNumeral_le_E' tsub_le_self le_rfl⟩
    · exact ⟨hx, termLen_binNumeral_le_E' hab le_rfl⟩
  have h := proofLen_stepL_le hr11 [(addFact a (b - a), addCode tbl a (b - a))] [binNumeral b, binNumeral (b - a), binNumeral a] rfl hes
    one_le_addE hB (isFormula_leFact_binNumeral a b)
    (by simp only [List.mem_singleton, forall_eq]; exact ⟨isFormula_addFact _ _, addCode_proof htbl _ _⟩)
    hmap (inst_nLeOfAdd hx hy hz).2 (by norm_num) (by simp [nLeOfAdd_as])
    (formulaLen_leFact_binNumeral_le hPle hab le_rfl le_rfl)
    (by
      simp only [List.mem_singleton, forall_eq]
      have := formulaLen_addFact_le (a := a) (b := b - a) hPeq (E := 12 * ‖b‖ + 3) (by rw [add_tsub_cancel_of_le hab])
      exact this)
  rw [cast_rLeOfAdd] at h
  unfold leCode
  simpa using h

/-- **`ltCode` is a derivation of `{binNumeral a < binNumeral b}`** for `a < b`. -/
theorem ltCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a b : V} (hab : a < b) :
    DerivationOf TAct (ltCode tbl a b) (sing (ltFact (binNumeral a) (binNumeral b))) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hr12, -, -, -, -, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hw : IsSemiterm LAct 0 (binNumeral (a + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hab' : a + 1 ≤ b := lt_iff_succ_le.mp hab
  have hpf := stepL_proof hr12 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral b), leCode tbl (a + 1) b)]
    [binNumeral b, binNumeral (a + 1), binNumeral a] rfl (by simp [hx, hw, hz]) (isFormula_ltFact_binNumeral a b)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_succFact a, succCode_proof htbl a⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl hab'⟩)
    (by rw [(inst_nLtOfSuccLe hx hw hz).1]; rfl) (inst_nLtOfSuccLe hx hw hz).2
  rwa [cast_rLtOfSuccLe] at hpf

theorem proofLen_ltCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a b : V} (hab : a < b) :
    proofLen TAct (ltCode tbl a b) ≤
      proofLen TAct (succCode tbl a) + proofLen TAct (leCode tbl (a + 1) b) + nodeCost N B (12 * ‖b‖ + 3) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hr12, -, -, -, -, -, -, hPeq, hPle, hPlt, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hw : IsSemiterm LAct 0 (binNumeral (a + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hab' : a + 1 ≤ b := lt_iff_succ_le.mp hab
  have hes : ∀ e ∈ [binNumeral b, binNumeral (a + 1), binNumeral a], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 12 * ‖b‖ + 3 := by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hz, termLen_binNumeral_le_E' le_rfl le_rfl⟩
    · exact ⟨hw, termLen_binNumeral_le_E' hab' le_rfl⟩
    · exact ⟨hx, termLen_binNumeral_le_E' (le_of_lt hab) le_rfl⟩
  have h := proofLen_stepL_le hr12 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral b), leCode tbl (a + 1) b)]
    [binNumeral b, binNumeral (a + 1), binNumeral a] rfl hes one_le_addE hB (isFormula_ltFact_binNumeral a b)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_succFact a, succCode_proof htbl a⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl hab'⟩)
    (by rw [(inst_nLtOfSuccLe hx hw hz).1]; rfl) (inst_nLtOfSuccLe hx hw hz).2 (by norm_num) (by simp [nLtOfSuccLe_as])
    (formulaLen_ltFact_binNumeral_le hPlt (le_of_lt hab) le_rfl le_rfl)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact formulaLen_succFact_le hPeq (succE_le_addE hab')
      · exact formulaLen_leFact_binNumeral_le hPle hab' le_rfl le_rfl)
  rw [cast_rLtOfSuccLe] at h
  unfold ltCode
  simpa [add_assoc] using h

end leLt

/-! ## 10. N3 (fixed arities): the node bookkeeping facts; N7; N6 the chain numeral; the `sLemma` packaging -/

section bookkeeping

lemma cast_rSum3SuccLe : ((rSum3SuccLe : ℕ) : V) = 13 := by simp [rSum3SuccLe]
lemma cast_rSum2SuccLe : ((rSum2SuccLe : ℕ) : V) = 14 := by simp [rSum2SuccLe]
lemma cast_rSuccLe : ((rSuccLe : ℕ) : V) = 15 := by simp [rSuccLe]
lemma cast_rSum2Le : ((rSum2Le : ℕ) : V) = 16 := by simp [rSum2Le]
lemma cast_rSuccCong : ((rSuccCong : ℕ) : V) = 17 := by simp [rSuccCong]
lemma cast_rLeOfEq : ((rLeOfEq : ℕ) : V) = 18 := by simp [rLeOfEq]

/-- `leafFact a n := binNumeral a + 1 ≤ binNumeral n` (the leaf node's `proofLenLeafLe` companion). -/
noncomputable def leafFact (a n : V) : V := leFact (binNumeral a ^+ 𝟏) (binNumeral n)
/-- `sum2Fact a b n := binNumeral a + binNumeral b ≤ binNumeral n` (the `sequentLen` chains). -/
noncomputable def sum2Fact (a b n : V) : V := leFact (binNumeral a ^+ binNumeral b) (binNumeral n)
/-- `bin2Fact a b n := binNumeral a + binNumeral b + 1 ≤ binNumeral n` (the unary node's `proofLenUnaryLe` companion). -/
noncomputable def bin2Fact (a b n : V) : V := leFact ((binNumeral a ^+ binNumeral b) ^+ 𝟏) (binNumeral n)
/-- `bin3Fact a b c n := binNumeral a + binNumeral b + binNumeral c + 1 ≤ binNumeral n` (the binary node's `proofLenBinaryLe` companion). -/
noncomputable def bin3Fact (a b c n : V) : V := leFact (((binNumeral a ^+ binNumeral b) ^+ binNumeral c) ^+ 𝟏) (binNumeral n)

/-- `leafCode`: `succLe` at `(binNumeral a, binNumeral (a + 1), binNumeral n)` from `succCode a`, `leCode (a + 1) n`. -/
noncomputable def leafCode (tbl a n : V) : V :=
  stepL tbl 15 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral n), leCode tbl (a + 1) n)]
    (vecOf [binNumeral n, binNumeral (a + 1), binNumeral a]) (leafFact a n)
/-- `sum2Code`: `sum2Le` from `addCode a b`, `leCode (a + b) n`. -/
noncomputable def sum2Code (tbl a b n : V) : V :=
  stepL tbl 16 [(addFact a b, addCode tbl a b), (leFact (binNumeral (a + b)) (binNumeral n), leCode tbl (a + b) n)]
    (vecOf [binNumeral n, binNumeral (a + b), binNumeral b, binNumeral a]) (sum2Fact a b n)
/-- `bin2Code`: `sum2SuccLe` from `addCode a b`, `succCode (a + b)`, `leCode (a + b + 1) n`. -/
noncomputable def bin2Code (tbl a b n : V) : V :=
  stepL tbl 14 [(addFact a b, addCode tbl a b), (succFact (a + b), succCode tbl (a + b)),
    (leFact (binNumeral (a + b + 1)) (binNumeral n), leCode tbl (a + b + 1) n)]
    (vecOf [binNumeral n, binNumeral (a + b + 1), binNumeral (a + b), binNumeral b, binNumeral a]) (bin2Fact a b n)
/-- `bin3Code`: `sum3SuccLe` from `addCode a b`, `addCode (a + b) c`, `succCode (a + b + c)`, `leCode (a + b + c + 1) n`. -/
noncomputable def bin3Code (tbl a b c n : V) : V :=
  stepL tbl 13 [(addFact a b, addCode tbl a b), (addFact (a + b) c, addCode tbl (a + b) c),
    (succFact (a + b + c), succCode tbl (a + b + c)), (leFact (binNumeral (a + b + c + 1)) (binNumeral n), leCode tbl (a + b + c + 1) n)]
    (vecOf [binNumeral n, binNumeral (a + b + c + 1), binNumeral (a + b + c), binNumeral (a + b), binNumeral c, binNumeral b, binNumeral a]) (bin3Fact a b c n)

lemma isFormula_leafFact (a n : V) : IsFormula LAct (leafFact a n) :=
  isFormula_leFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 n)
lemma isFormula_sum2Fact (a b n : V) : IsFormula LAct (sum2Fact a b n) :=
  isFormula_leFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 n)
lemma isFormula_bin2Fact (a b n : V) : IsFormula LAct (bin2Fact a b n) :=
  isFormula_leFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 n)
lemma isFormula_bin3Fact (a b c n : V) : IsFormula LAct (bin3Fact a b c n) :=
  isFormula_leFact (by simp [isSemiterm_binNumeral_LAct]) (isSemiterm_binNumeral_LAct 0 n)

@[simp] lemma isUTerm_binNumeral_LAct (a : V) : IsUTerm LAct (binNumeral a) := (isSemiterm_binNumeral_LAct 0 a).isUTerm
@[simp] lemma isSemiterm_binNumeral_LAct' (n a : V) : IsSemiterm LAct n (binNumeral a) := isSemiterm_binNumeral_LAct n a

lemma termLen_qqAdd_le {x y X Y : V} (hx : IsUTerm LAct x) (hy : IsUTerm LAct y)
    (hX : termLen LAct x ≤ X) (hY : termLen LAct y ≤ Y) : termLen LAct (x ^+ y) ≤ X + Y + 1 := by
  rw [termLen_qqAdd isFunc_LAct_addIndex hx hy]; gcongr

lemma termLen_qqOne_le : termLen LAct (𝟏 : V) ≤ 1 := by rw [termLen_qqOne isFunc_LAct_oneIndex]

/-- The node facts use `E := 18‖n‖ + 7` (every summand `≤ n`), which dominates `12‖n‖ + 3`. -/
lemma addE_le_bkE (n : V) : 12 * ‖n‖ + 3 ≤ 18 * ‖n‖ + 7 := by gcongr <;> norm_num
lemma one_le_bkE (n : V) : 1 ≤ 18 * ‖n‖ + 7 := le_trans (by norm_num) le_add_self

lemma termLen_binNumeral_le_bk {x n : V} (hx : x ≤ n) : termLen LAct (binNumeral x) ≤ 6 * ‖n‖ + 1 :=
  le_trans (termLen_binNumeral_le x) (by gcongr; exact length_le_of_le hx)

lemma termLen_leafT_le {a n : V} (ha : a ≤ n) : termLen LAct (binNumeral a ^+ 𝟏) ≤ 18 * ‖n‖ + 7 :=
  le_trans (termLen_qqAdd_le (by simp) (by simp) (termLen_binNumeral_le_bk ha) termLen_qqOne_le)
    (by calc 6 * ‖n‖ + 1 + 1 + 1 ≤ 18 * ‖n‖ + 1 + 1 + 1 := by gcongr; norm_num
          _ ≤ 18 * ‖n‖ + 7 := by rw [add_assoc, add_assoc]; gcongr; norm_num)

lemma termLen_sum2T_le {a b n : V} (ha : a ≤ n) (hb : b ≤ n) : termLen LAct (binNumeral a ^+ binNumeral b) ≤ 18 * ‖n‖ + 7 :=
  le_trans (termLen_qqAdd_le (by simp) (by simp) (termLen_binNumeral_le_bk ha) (termLen_binNumeral_le_bk hb))
    (by calc 6 * ‖n‖ + 1 + (6 * ‖n‖ + 1) + 1 = 12 * ‖n‖ + 3 := by ring
          _ ≤ 18 * ‖n‖ + 7 := addE_le_bkE n)

lemma termLen_bin2T_le {a b n : V} (ha : a ≤ n) (hb : b ≤ n) : termLen LAct ((binNumeral a ^+ binNumeral b) ^+ 𝟏) ≤ 18 * ‖n‖ + 7 :=
  le_trans (termLen_qqAdd_le (by simp) (by simp)
      (termLen_qqAdd_le (by simp) (by simp) (termLen_binNumeral_le_bk ha) (termLen_binNumeral_le_bk hb)) termLen_qqOne_le)
    (by calc 6 * ‖n‖ + 1 + (6 * ‖n‖ + 1) + 1 + 1 + 1 = 12 * ‖n‖ + 5 := by ring
          _ ≤ 18 * ‖n‖ + 7 := by gcongr <;> norm_num)

lemma termLen_bin3T_le {a b c n : V} (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    termLen LAct (((binNumeral a ^+ binNumeral b) ^+ binNumeral c) ^+ 𝟏) ≤ 18 * ‖n‖ + 7 :=
  le_trans (termLen_qqAdd_le (by simp) (by simp)
      (termLen_qqAdd_le (by simp) (by simp)
        (termLen_qqAdd_le (by simp) (by simp) (termLen_binNumeral_le_bk ha) (termLen_binNumeral_le_bk hb)) (termLen_binNumeral_le_bk hc))
      termLen_qqOne_le)
    (by calc 6 * ‖n‖ + 1 + (6 * ‖n‖ + 1) + 1 + (6 * ‖n‖ + 1) + 1 + 1 + 1 = 18 * ‖n‖ + 7 := by ring
          _ ≤ 18 * ‖n‖ + 7 := le_rfl)

/-! ### The four node facts: proofs and bounds (all instances of `stepL`) -/

lemma formulaLen_leFact_bk {B a t n : V} (hPle : formulaLen LAct (Ple : V) ≤ B) (ht : IsSemiterm LAct 0 t)
    (hlt : termLen LAct t ≤ 18 * ‖n‖ + 7) (ha : a ≤ n) :
    formulaLen LAct (leFact t (binNumeral a)) ≤ B * (18 * ‖n‖ + 7) :=
  le_trans (formulaLen_leFact_le (one_le_bkE n) ht (isSemiterm_binNumeral_LAct 0 a) hlt
    (termLen_binNumeral_le_E' ha (addE_le_bkE n))) (mul_le_mul_of_nonneg_right hPle zero_le)

lemma hes_of_le {es : List V} {n : V} (h : ∀ e ∈ es, ∃ x, e = binNumeral x ∧ x ≤ n) :
    ∀ e ∈ es, IsSemiterm LAct 0 e ∧ termLen LAct e ≤ 18 * ‖n‖ + 7 := by
  intro e he
  obtain ⟨x, rfl, hx⟩ := h e he
  exact ⟨isSemiterm_binNumeral_LAct 0 x, termLen_binNumeral_le_E' hx (addE_le_bkE n)⟩

/-- **`leafCode`**: `{binNumeral a + 1 ≤ binNumeral n}` for `a + 1 ≤ n`. -/
theorem leafCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a n : V} (h : a + 1 ≤ n) :
    DerivationOf TAct (leafCode tbl a n) (sing (leafFact a n)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr15, -, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have hpf := stepL_proof hr15 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral n), leCode tbl (a + 1) n)]
    [binNumeral n, binNumeral (a + 1), binNumeral a] rfl (by simp [hx, hu, hn]) (isFormula_leafFact a n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_succFact a, succCode_proof htbl a⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSuccLe hx hu hn).1]; rfl) (inst_nSuccLe hx hu hn).2
  rwa [cast_rSuccLe] at hpf

theorem proofLen_leafCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a n : V} (h : a + 1 ≤ n) :
    proofLen TAct (leafCode tbl a n) ≤
      proofLen TAct (succCode tbl a) + proofLen TAct (leCode tbl (a + 1) n) + nodeCost N B (18 * ‖n‖ + 7) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr15, -, -, -, hPeq, hPle, -, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have ha : a ≤ n := le_trans le_self_add h
  have hes := hes_of_le (es := [binNumeral n, binNumeral (a + 1), binNumeral a]) (n := n) (by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨n, rfl, le_rfl⟩
    · exact ⟨a + 1, rfl, h⟩
    · exact ⟨a, rfl, ha⟩)
  have hh := proofLen_stepL_le hr15 [(succFact a, succCode tbl a), (leFact (binNumeral (a + 1)) (binNumeral n), leCode tbl (a + 1) n)]
    [binNumeral n, binNumeral (a + 1), binNumeral a] rfl hes (one_le_bkE n) hB (isFormula_leafFact a n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_succFact a, succCode_proof htbl a⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSuccLe hx hu hn).1]; rfl) (inst_nSuccLe hx hu hn).2 (by norm_num) (by simp [nSuccLe_as])
    (formulaLen_leFact_bk hPle (by simp) (termLen_leafT_le ha) le_rfl)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact formulaLen_succFact_le hPeq (le_trans (succE_le_addE h) (addE_le_bkE n))
      · exact formulaLen_leFact_bk hPle hu (termLen_binNumeral_le_E' h (addE_le_bkE n)) le_rfl)
  rw [cast_rSuccLe] at hh
  unfold leafCode
  simpa [add_assoc] using hh

/-- **`sum2Code`**: `{binNumeral a + binNumeral b ≤ binNumeral n}` for `a + b ≤ n`. -/
theorem sum2Code_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b ≤ n) :
    DerivationOf TAct (sum2Code tbl a b n) (sing (sum2Fact a b n)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr16, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have hpf := stepL_proof hr16 [(addFact a b, addCode tbl a b), (leFact (binNumeral (a + b)) (binNumeral n), leCode tbl (a + b) n)]
    [binNumeral n, binNumeral (a + b), binNumeral b, binNumeral a] rfl (by simp [hx, hy, hs, hn]) (isFormula_sum2Fact a b n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum2Le hx hy hs hn).1]; rfl) (inst_nSum2Le hx hy hs hn).2
  rwa [cast_rSum2Le] at hpf

theorem proofLen_sum2Code_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b ≤ n) :
    proofLen TAct (sum2Code tbl a b n) ≤
      proofLen TAct (addCode tbl a b) + proofLen TAct (leCode tbl (a + b) n) + nodeCost N B (18 * ‖n‖ + 7) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr16, -, -, hPeq, hPle, -, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have ha : a ≤ n := le_trans le_self_add h
  have hb : b ≤ n := le_trans le_add_self h
  have hes := hes_of_le (es := [binNumeral n, binNumeral (a + b), binNumeral b, binNumeral a]) (n := n) (by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨n, rfl, le_rfl⟩
    · exact ⟨a + b, rfl, h⟩
    · exact ⟨b, rfl, hb⟩
    · exact ⟨a, rfl, ha⟩)
  have hh := proofLen_stepL_le hr16 [(addFact a b, addCode tbl a b), (leFact (binNumeral (a + b)) (binNumeral n), leCode tbl (a + b) n)]
    [binNumeral n, binNumeral (a + b), binNumeral b, binNumeral a] rfl hes (one_le_bkE n) hB (isFormula_sum2Fact a b n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum2Le hx hy hs hn).1]; rfl) (inst_nSum2Le hx hy hs hn).2 (by norm_num) (by simp [nSum2Le_as])
    (formulaLen_leFact_bk hPle (by simp) (termLen_sum2T_le ha hb) le_rfl)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact formulaLen_addFact_le hPeq (le_trans (by gcongr; exact length_le_of_le h) (addE_le_bkE n))
      · exact formulaLen_leFact_bk hPle hs (termLen_binNumeral_le_E' h (addE_le_bkE n)) le_rfl)
  rw [cast_rSum2Le] at hh
  unfold sum2Code
  simpa [add_assoc] using hh

/-- **`bin2Code`**: `{binNumeral a + binNumeral b + 1 ≤ binNumeral n}` for `a + b + 1 ≤ n`. -/
theorem bin2Code_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b + 1 ≤ n) :
    DerivationOf TAct (bin2Code tbl a b n) (sing (bin2Fact a b n)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hr14, -, -, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + b + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have hpf := stepL_proof hr14 [(addFact a b, addCode tbl a b), (succFact (a + b), succCode tbl (a + b)),
      (leFact (binNumeral (a + b + 1)) (binNumeral n), leCode tbl (a + b + 1) n)]
    [binNumeral n, binNumeral (a + b + 1), binNumeral (a + b), binNumeral b, binNumeral a] rfl (by simp [hx, hy, hs, hu, hn]) (isFormula_bin2Fact a b n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_succFact _, succCode_proof htbl _⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum2SuccLe hx hy hs hu hn).1]; rfl) (inst_nSum2SuccLe hx hy hs hu hn).2
  rwa [cast_rSum2SuccLe] at hpf

theorem proofLen_bin2Code_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b + 1 ≤ n) :
    proofLen TAct (bin2Code tbl a b n) ≤
      proofLen TAct (addCode tbl a b) + proofLen TAct (succCode tbl (a + b)) + proofLen TAct (leCode tbl (a + b + 1) n)
        + nodeCost N B (18 * ‖n‖ + 7) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hr14, -, -, -, -, hPeq, hPle, -, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + b + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have hab : a + b ≤ n := le_trans le_self_add h
  have ha : a ≤ n := le_trans le_self_add hab
  have hb : b ≤ n := le_trans le_add_self hab
  have hes := hes_of_le (es := [binNumeral n, binNumeral (a + b + 1), binNumeral (a + b), binNumeral b, binNumeral a]) (n := n) (by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨n, rfl, le_rfl⟩
    · exact ⟨a + b + 1, rfl, h⟩
    · exact ⟨a + b, rfl, hab⟩
    · exact ⟨b, rfl, hb⟩
    · exact ⟨a, rfl, ha⟩)
  have hh := proofLen_stepL_le hr14 [(addFact a b, addCode tbl a b), (succFact (a + b), succCode tbl (a + b)),
      (leFact (binNumeral (a + b + 1)) (binNumeral n), leCode tbl (a + b + 1) n)]
    [binNumeral n, binNumeral (a + b + 1), binNumeral (a + b), binNumeral b, binNumeral a] rfl hes (one_le_bkE n) hB (isFormula_bin2Fact a b n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_succFact _, succCode_proof htbl _⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum2SuccLe hx hy hs hu hn).1]; rfl) (inst_nSum2SuccLe hx hy hs hu hn).2 (by norm_num)
    (by simp [nSum2SuccLe_as]) (formulaLen_leFact_bk hPle (by simp) (termLen_bin2T_le ha hb) le_rfl)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact formulaLen_addFact_le hPeq (le_trans (by gcongr; exact length_le_of_le hab) (addE_le_bkE n))
      · exact formulaLen_succFact_le hPeq (le_trans (succE_le_addE h) (addE_le_bkE n))
      · exact formulaLen_leFact_bk hPle hu (termLen_binNumeral_le_E' h (addE_le_bkE n)) le_rfl)
  rw [cast_rSum2SuccLe] at hh
  unfold bin2Code
  simpa [add_assoc] using hh

/-- **`bin3Code`**: `{binNumeral a + binNumeral b + binNumeral c + 1 ≤ binNumeral n}` for `a + b + c + 1 ≤ n` — the binary node's
`proofLenBinaryLe` companion (DESIGN_fragments §0 (2)). -/
theorem bin3Code_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a b c n : V} (h : a + b + c + 1 ≤ n) :
    DerivationOf TAct (bin3Code tbl a b c n) (sing (bin3Fact a b c n)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hr13, -, -, -, -, -, -, -, -, -⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral c) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have ht : IsSemiterm LAct 0 (binNumeral (a + b + c)) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + b + c + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have hpf := stepL_proof hr13 [(addFact a b, addCode tbl a b), (addFact (a + b) c, addCode tbl (a + b) c),
      (succFact (a + b + c), succCode tbl (a + b + c)), (leFact (binNumeral (a + b + c + 1)) (binNumeral n), leCode tbl (a + b + c + 1) n)]
    [binNumeral n, binNumeral (a + b + c + 1), binNumeral (a + b + c), binNumeral (a + b), binNumeral c, binNumeral b, binNumeral a] rfl
    (by simp [hx, hy, hz, hs, ht, hu, hn]) (isFormula_bin3Fact a b c n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_addFact _ _, addCode_proof htbl _ _⟩
      · exact ⟨isFormula_succFact _, succCode_proof htbl _⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum3SuccLe hx hy hz hs ht hu hn).1]; rfl) (inst_nSum3SuccLe hx hy hz hs ht hu hn).2
  rwa [cast_rSum3SuccLe] at hpf

theorem proofLen_bin3Code_le {tbl N B : V} (htbl : NumTableOK tbl N B) {a b c n : V} (h : a + b + c + 1 ≤ n) :
    proofLen TAct (bin3Code tbl a b c n) ≤
      proofLen TAct (addCode tbl a b) + proofLen TAct (addCode tbl (a + b) c) + proofLen TAct (succCode tbl (a + b + c))
        + proofLen TAct (leCode tbl (a + b + c + 1) n) + nodeCost N B (18 * ‖n‖ + 7) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hr13, -, -, -, -, -, hPeq, hPle, -, hB⟩ := id htbl
  have hx : IsSemiterm LAct 0 (binNumeral a) := isSemiterm_binNumeral_LAct 0 _
  have hy : IsSemiterm LAct 0 (binNumeral b) := isSemiterm_binNumeral_LAct 0 _
  have hz : IsSemiterm LAct 0 (binNumeral c) := isSemiterm_binNumeral_LAct 0 _
  have hs : IsSemiterm LAct 0 (binNumeral (a + b)) := isSemiterm_binNumeral_LAct 0 _
  have ht : IsSemiterm LAct 0 (binNumeral (a + b + c)) := isSemiterm_binNumeral_LAct 0 _
  have hu : IsSemiterm LAct 0 (binNumeral (a + b + c + 1)) := isSemiterm_binNumeral_LAct 0 _
  have hn : IsSemiterm LAct 0 (binNumeral n) := isSemiterm_binNumeral_LAct 0 _
  have habc : a + b + c ≤ n := le_trans le_self_add h
  have hab : a + b ≤ n := le_trans le_self_add habc
  have ha : a ≤ n := le_trans le_self_add hab
  have hb : b ≤ n := le_trans le_add_self hab
  have hc : c ≤ n := le_trans le_add_self habc
  have hes := hes_of_le (es := [binNumeral n, binNumeral (a + b + c + 1), binNumeral (a + b + c), binNumeral (a + b), binNumeral c, binNumeral b, binNumeral a])
    (n := n) (by
    intro e he
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨n, rfl, le_rfl⟩
    · exact ⟨a + b + c + 1, rfl, h⟩
    · exact ⟨a + b + c, rfl, habc⟩
    · exact ⟨a + b, rfl, hab⟩
    · exact ⟨c, rfl, hc⟩
    · exact ⟨b, rfl, hb⟩
    · exact ⟨a, rfl, ha⟩)
  have hh := proofLen_stepL_le hr13 [(addFact a b, addCode tbl a b), (addFact (a + b) c, addCode tbl (a + b) c),
      (succFact (a + b + c), succCode tbl (a + b + c)), (leFact (binNumeral (a + b + c + 1)) (binNumeral n), leCode tbl (a + b + c + 1) n)]
    [binNumeral n, binNumeral (a + b + c + 1), binNumeral (a + b + c), binNumeral (a + b), binNumeral c, binNumeral b, binNumeral a] rfl hes (one_le_bkE n) hB
    (isFormula_bin3Fact a b c n)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨isFormula_addFact a b, addCode_proof htbl a b⟩
      · exact ⟨isFormula_addFact _ _, addCode_proof htbl _ _⟩
      · exact ⟨isFormula_succFact _, succCode_proof htbl _⟩
      · exact ⟨isFormula_leFact_binNumeral _ _, leCode_proof htbl h⟩)
    (by rw [(inst_nSum3SuccLe hx hy hz hs ht hu hn).1]; rfl) (inst_nSum3SuccLe hx hy hz hs ht hu hn).2 (by norm_num)
    (by simp [nSum3SuccLe_as]) (formulaLen_leFact_bk hPle (by simp) (termLen_bin3T_le ha hb hc) le_rfl)
    (by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact formulaLen_addFact_le hPeq (le_trans (by gcongr; exact length_le_of_le hab) (addE_le_bkE n))
      · exact formulaLen_addFact_le hPeq (le_trans (by gcongr; exact length_le_of_le habc) (addE_le_bkE n))
      · exact formulaLen_succFact_le hPeq (le_trans (succE_le_addE h) (addE_le_bkE n))
      · exact formulaLen_leFact_bk hPle hu (termLen_binNumeral_le_E' h (addE_le_bkE n)) le_rfl)
  rw [cast_rSum3SuccLe] at hh
  unfold bin3Code
  simpa [add_assoc] using hh

/-- N7: `1 ≤ binNumeral a` for `1 ≤ a` is `leCode tbl 1 a` (`binNumeral 1 = 𝟏`). -/
theorem oneLe_proof {tbl N B : V} (htbl : NumTableOK tbl N B) {a : V} (ha : 1 ≤ a) :
    DerivationOf TAct (leCode tbl 1 a) (sing (leFact 𝟏 (binNumeral a))) := by
  have := leCode_proof htbl ha
  rwa [binNumeral_one] at this

end bookkeeping

/-! ## 11. N6: the chain numeral `cT z` — `cTEqCode z : cT z = binNumeral z` (a `PR` on `z`) and `cTLeCode` -/

section chainNumeral

/-- `cTEqFact z := cTV z = binNumeral z`. -/
noncomputable def cTEqFact (z : V) : V := eqFact (cTV z) (binNumeral z)
noncomputable def cTEqFactDef : 𝚺₁.Semisentence 2 := .mkSigma
  “y z. ∃ c, !cTVGraph c z ∧ ∃ t, !binNumeralGraph t z ∧ !eqFactDef y c t”
instance cTEqFact_defined : 𝚺₁-Function₁ (cTEqFact : V → V) via cTEqFactDef := .mk fun v ↦ by
  simp [cTEqFactDef, cTV.defined.iff, binNumeral.defined.iff, eqFact_defined.iff, cTEqFact]
instance cTEqFact_definable : 𝚺₁-Function₁ (cTEqFact : V → V) := cTEqFact_defined.to_definable

lemma isFormula_cTEqFact (z : V) : IsFormula LAct (cTEqFact z) :=
  isFormula_eqFact (cTV_semiterm_LAct 0 z) (isSemiterm_binNumeral_LAct 0 z)

namespace CTEq

/-- Base: `eqRefl` at `𝟎` (`cTV 0 = 𝟎 = binNumeral 0`); step: `succCong` at `(cTV z, binNumeral z, binNumeral (z + 1))` from the
previous fact and `succCode z`. -/
noncomputable def blueprint : PR.Blueprint 1 where
  zero := .mkSigma “y tbl. ∃ t, !binNumeralGraph t 0 ∧ ∃ ev, !adjoinDef ev t 0 ∧ ∃ A, !cTEqFactDef A 0 ∧ !step0Def y tbl 5 ev A”
  succ := .mkSigma “y ih z tbl. ∃ F, !cTEqFactDef F z ∧ ∃ G, !succFactDef G z ∧ ∃ dG, !succCodeDef dG tbl z ∧
    ∃ c, !cTVGraph c z ∧ ∃ t0, !binNumeralGraph t0 z ∧ ∃ t1, !binNumeralGraph t1 (z + 1) ∧
    ∃ v0, !adjoinDef v0 c 0 ∧ ∃ v1, !adjoinDef v1 t0 v0 ∧ ∃ ev, !adjoinDef ev t1 v1 ∧
    ∃ A, !cTEqFactDef A (z + 1) ∧ !step2Def y tbl 17 F ih G dG ev A”

noncomputable def construction : PR.Construction V blueprint where
  zero := fun v ↦ step0 (v 0) 5 (vecOf [binNumeral 0]) (cTEqFact 0)
  succ := fun v z ih ↦ step2 (v 0) 17 (cTEqFact z) ih (succFact z) (succCode (v 0) z)
    (vecOf [binNumeral (z + 1), binNumeral z, cTV z]) (cTEqFact (z + 1))
  zero_defined := .mk fun v ↦ by
    simp [blueprint, binNumeral.defined.iff, cTEqFact_defined.iff, step0_defined.iff, numeral_eq_natCast]
  succ_defined := .mk fun v ↦ by
    simp [blueprint, cTEqFact_defined.iff, succFact_defined.iff, succCode_defined.iff, cTV.defined.iff,
      binNumeral.defined.iff, step2_defined.iff, numeral_eq_natCast]

end CTEq

/-- **The chain-numeral prover**: the derivation code of `{cT z = binNumeral z}`. -/
noncomputable def cTEqCode (tbl z : V) : V := CTEq.construction.result ![tbl] z

@[simp] lemma cTEqCode_zero (tbl : V) : cTEqCode tbl 0 = step0 tbl 5 (vecOf [binNumeral 0]) (cTEqFact 0) := by
  simp [cTEqCode, CTEq.construction]
@[simp] lemma cTEqCode_succ (tbl z : V) :
    cTEqCode tbl (z + 1) = step2 tbl 17 (cTEqFact z) (cTEqCode tbl z) (succFact z) (succCode tbl z)
      (vecOf [binNumeral (z + 1), binNumeral z, cTV z]) (cTEqFact (z + 1)) := by
  simp [cTEqCode, CTEq.construction]

noncomputable def cTEqCodeDef : 𝚺₁.Semisentence 3 := CTEq.blueprint.resultDef |>.rew (Rew.subst ![#0, #2, #1])

instance cTEqCode_defined : 𝚺₁-Function₂ (cTEqCode : V → V → V) via cTEqCodeDef := .mk
  fun v ↦ by simp [CTEq.construction.result_defined_iff, cTEqCodeDef]; rfl
instance cTEqCode_definable : 𝚺₁-Function₂ (cTEqCode : V → V → V) := cTEqCode_defined.to_definable

/-- The node size of the chain: `E := 2z + 12‖z + 1‖ + 5` dominates `|cT z|`, `|binNumeral z|`, `|binNumeral (z + 1)|`. -/
noncomputable def cTE (z : V) : V := 2 * z + 12 * ‖z + 1‖ + 5

lemma one_le_cTE (z : V) : 1 ≤ cTE z := le_trans (by norm_num) le_add_self
lemma cTE_mono {z z' : V} (h : z ≤ z') : cTE z ≤ cTE z' := by
  unfold cTE; have := length_le_of_le (by gcongr : z + 1 ≤ z' + 1); gcongr
lemma addE_le_cTE (z : V) : 12 * ‖z + 1‖ + 3 ≤ cTE z := by
  unfold cTE
  calc 12 * ‖z + 1‖ + 3 ≤ 2 * z + 12 * ‖z + 1‖ + 3 := by rw [add_assoc]; exact le_add_self
    _ ≤ 2 * z + 12 * ‖z + 1‖ + 5 := by gcongr; norm_num
lemma termLen_cTV_le_cTE (z : V) : termLen LAct (cTV z) ≤ cTE z := by
  rw [termLen_cTV]; unfold cTE
  calc 2 * z + 1 ≤ 2 * z + 1 + (12 * ‖z + 1‖ + 4) := le_self_add
    _ = 2 * z + 12 * ‖z + 1‖ + 5 := by ring

lemma formulaLen_cTEqFact_le {B z : V} (hPeq : formulaLen LAct (Peq : V) ≤ B) :
    formulaLen LAct (cTEqFact z) ≤ B * cTE z :=
  le_trans (formulaLen_eqFact_le (one_le_cTE z) (cTV_semiterm_LAct 0 z) (isSemiterm_binNumeral_LAct 0 z)
    (termLen_cTV_le_cTE z) (termLen_binNumeral_le_E' le_self_add (addE_le_cTE z)))
    (mul_le_mul_of_nonneg_right hPeq zero_le)

/-- The bound of the chain: `(z + 1)(‖z‖ + 2)` nodes, each `≤ nodeCost N B (cTE z)`. -/
noncomputable def cTBound (N B z : V) : V := (z + 1) * (‖z‖ + 2) * nodeCost N B (cTE z)

/-- **Soundness and length of the chain-numeral prover**, by Π₁ successor induction on `z`. -/
theorem cTEqCode_sound {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    DerivationOf TAct (cTEqCode tbl z) (sing (cTEqFact z)) ∧ proofLen TAct (cTEqCode tbl z) ≤ cTBound N B z := by
  induction z using ISigma1.pi1_succ_induction with
  | hP => simp only [cTBound, cTE]; definability
  | zero =>
    obtain ⟨-, -, -, -, -, hr5, -, -, -, -, -, -, -, -, -, -, -, -, -, hPeq, -, -, hB⟩ := id htbl
    rw [cTEqCode_zero]
    have hx : IsSemiterm LAct 0 (binNumeral (0 : V)) := isSemiterm_binNumeral_LAct 0 _
    have hc : instOuter LAct [binNumeral (0 : V)] nEqRefl_c = cTEqFact 0 := by
      rw [(inst_nEqRefl hx).2]; unfold cTEqFact; rw [cTV_zero, binNumeral_zero]
    have hes : ∀ e ∈ [binNumeral (0 : V)], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ cTE 0 := by
      simp only [List.mem_singleton, forall_eq]
      exact ⟨hx, termLen_binNumeral_le_E' le_self_add (addE_le_cTE 0)⟩
    have hpf := step0_proof hr5 [binNumeral (0 : V)] rfl (fun e he ↦ (hes e he).1) (isFormula_cTEqFact 0) (inst_nEqRefl hx).1 hc
    have hlen := proofLen_step0_le hr5 [binNumeral (0 : V)] rfl hes (one_le_cTE 0) hB (isFormula_cTEqFact 0) (inst_nEqRefl hx).1 hc
      (by norm_num) (by simp [nEqRefl_as]) (formulaLen_cTEqFact_le hPeq)
    rw [cast_rEqRefl] at hpf hlen
    refine ⟨hpf, ?_⟩
    unfold cTBound
    exact le_trans hlen (le_mul_of_one_le_left zero_le (one_le_count _ _))
  | succ z ih =>
    obtain ⟨hpf', hlen'⟩ := ih
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr17, -, hPeq, -, -, hB⟩ := id htbl
    rw [cTEqCode_succ]
    have hc0 : IsSemiterm LAct 0 (cTV z) := cTV_semiterm_LAct 0 z
    have ht0 : IsSemiterm LAct 0 (binNumeral z) := isSemiterm_binNumeral_LAct 0 _
    have ht1 : IsSemiterm LAct 0 (binNumeral (z + 1)) := isSemiterm_binNumeral_LAct 0 _
    have hmap : nSuccCong_as.map (instOuter LAct [binNumeral (z + 1), binNumeral z, cTV z]) =
        [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)].map Prod.fst := by
      rw [(inst_nSuccCong hc0 ht0 ht1).1]; rfl
    have hc : instOuter LAct [binNumeral (z + 1), binNumeral z, cTV z] nSuccCong_c = cTEqFact (z + 1) := by
      rw [(inst_nSuccCong hc0 ht0 ht1).2]; unfold cTEqFact; rw [cTV_succ]
    have hE' : cTE z ≤ cTE (z + 1) := cTE_mono le_self_add
    have hes : ∀ e ∈ [binNumeral (z + 1), binNumeral z, cTV z], IsSemiterm LAct 0 e ∧ termLen LAct e ≤ cTE (z + 1) := by
      intro e he
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · exact ⟨ht1, termLen_binNumeral_le_E' le_self_add (addE_le_cTE (z + 1))⟩
      · exact ⟨ht0, termLen_binNumeral_le_E' (le_trans le_self_add le_self_add) (addE_le_cTE (z + 1))⟩
      · exact ⟨hc0, le_trans (termLen_cTV_le_cTE z) hE'⟩
    have hps : ∀ p ∈ [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)],
        IsFormula LAct p.1 ∧ DerivationOf TAct p.2 (sing p.1) := by
      intro p hp
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨isFormula_cTEqFact z, hpf'⟩
      · exact ⟨isFormula_succFact z, succCode_proof htbl z⟩
    have hpf := stepL_proof hr17 [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)] [binNumeral (z + 1), binNumeral z, cTV z]
      rfl (fun e he ↦ (hes e he).1) (isFormula_cTEqFact _) hps hmap hc
    have hlen := proofLen_stepL_le hr17 [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)] [binNumeral (z + 1), binNumeral z, cTV z]
      rfl hes (one_le_cTE _) hB (isFormula_cTEqFact _) hps hmap hc (by norm_num) (by simp [nSuccCong_as])
      (formulaLen_cTEqFact_le hPeq)
      (by
        intro p hp
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact le_trans (formulaLen_cTEqFact_le hPeq) (mul_le_mul_of_nonneg_left hE' zero_le)
        · exact formulaLen_succFact_le hPeq (le_trans (by gcongr <;> norm_num : 6 * ‖z + 1‖ + 3 ≤ 12 * ‖z + 1‖ + 3)
            (le_trans (addE_le_cTE z) hE')))
    rw [cast_rSuccCong] at hpf hlen
    have hstep : stepL tbl 17 [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)]
        (vecOf [binNumeral (z + 1), binNumeral z, cTV z]) (cTEqFact (z + 1)) =
      step2 tbl 17 (cTEqFact z) (cTEqCode tbl z) (succFact z) (succCode tbl z)
        (vecOf [binNumeral (z + 1), binNumeral z, cTV z]) (cTEqFact (z + 1)) := rfl
    rw [hstep] at hpf hlen
    refine ⟨hpf, ?_⟩
    set nc := nodeCost N B (cTE (z + 1)) with hnc
    have hsB : proofLen TAct (succCode tbl z) ≤ (‖z‖ + 1) * nc := by
      refine le_trans (proofLen_succCode_le htbl z) ?_
      exact mul_le_mul_of_nonneg_left (nodeCost_mono (le_trans (by gcongr <;> norm_num : 6 * ‖z + 1‖ + 3 ≤ 12 * ‖z + 1‖ + 3)
        (le_trans (addE_le_cTE z) hE'))) zero_le
    have hlz : ‖z‖ ≤ ‖z + 1‖ := length_le_of_le le_self_add
    unfold cTBound at hlen' ⊢
    calc proofLen TAct (step2 tbl 17 (cTEqFact z) (cTEqCode tbl z) (succFact z) (succCode tbl z)
            (vecOf [binNumeral (z + 1), binNumeral z, cTV z]) (cTEqFact (z + 1)))
        ≤ factsDlen [(cTEqFact z, cTEqCode tbl z), (succFact z, succCode tbl z)] + nc := hlen
      _ = proofLen TAct (cTEqCode tbl z) + proofLen TAct (succCode tbl z) + nc := by simp [factsDlen, add_assoc]
      _ ≤ (z + 1) * (‖z‖ + 2) * nc + (‖z‖ + 1) * nc + nc := by
          gcongr
          exact le_trans hlen' (mul_le_mul_of_nonneg_left (nodeCost_mono hE') zero_le)
      _ = (z + 1 + 1) * (‖z‖ + 2) * nc := by ring
      _ ≤ (z + 1 + 1) * (‖z + 1‖ + 2) * nc := by gcongr

theorem cTEqCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    DerivationOf TAct (cTEqCode tbl z) (sing (cTEqFact z)) := (cTEqCode_sound htbl z).1

theorem proofLen_cTEqCode_le {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    proofLen TAct (cTEqCode tbl z) ≤ (z + 1) * (‖z‖ + 2) * nodeCost N B (cTE z) := (cTEqCode_sound htbl z).2

/-- `cTLeFact z := cT z ≤ binNumeral z`; `cTLeCode`: `leOfEq` from `cTEqCode`. -/
noncomputable def cTLeFact (z : V) : V := leFact (cTV z) (binNumeral z)
noncomputable def cTLeCode (tbl z : V) : V :=
  stepL tbl 18 [(cTEqFact z, cTEqCode tbl z)] (vecOf [binNumeral z, cTV z]) (cTLeFact z)

lemma isFormula_cTLeFact (z : V) : IsFormula LAct (cTLeFact z) :=
  isFormula_leFact (cTV_semiterm_LAct 0 z) (isSemiterm_binNumeral_LAct 0 z)

theorem cTLeCode_proof {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    DerivationOf TAct (cTLeCode tbl z) (sing (cTLeFact z)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr18, -, -, -, -⟩ := id htbl
  have hc0 : IsSemiterm LAct 0 (cTV z) := cTV_semiterm_LAct 0 z
  have ht0 : IsSemiterm LAct 0 (binNumeral z) := isSemiterm_binNumeral_LAct 0 _
  have hpf := stepL_proof hr18 [(cTEqFact z, cTEqCode tbl z)] [binNumeral z, cTV z] rfl (by simp [hc0, ht0])
    (isFormula_cTLeFact z) (by simp only [List.mem_singleton, forall_eq]; exact ⟨isFormula_cTEqFact z, cTEqCode_proof htbl z⟩)
    (by rw [(inst_nLeOfEq hc0 ht0).1]; rfl) (inst_nLeOfEq hc0 ht0).2
  rwa [cast_rLeOfEq] at hpf

end chainNumeral

/-! ## 12. The `sLemma` packaging of every fact, and the Σ₁ instances of the composites -/

section packaging

/-- A fact with its derivation is an applicable `sLemma` step. -/
lemma lemmaOK_of {A dA : V} (hA : IsFormula LAct A) (hd : DerivationOf TAct dA (sing A)) : LemmaOK (sLemma A dA) := by
  refine ⟨?_, ?_⟩
  · show IsFormula LAct (π₁ (π₂ (sLemma A dA)))
    simp only [sLemma, pi₂_pair, pi₁_pair]; exact hA
  · show DerivationOf TAct (π₂ (π₂ (sLemma A dA))) (insert (π₁ (π₂ (sLemma A dA))) 0)
    simp only [sLemma, pi₂_pair, pi₁_pair]; exact hd

/-- The cost of an `sLemma` step is its derivation's length plus `2|Γ| + 2|A| + 2`. -/
lemma stepCost_sLemma (N' E Γ A dA : V) :
    stepCost N' E Γ (sLemma A dA) = proofLen TAct dA + 2 * sequentLen LAct Γ + 2 * formulaLen LAct A + 2 := by
  rw [stepCost_tag7 (by simp [sTag, sLemma])]
  simp only [sLemA, sLemD, sLemma, pi₂_pair, pi₁_pair]

theorem lemmaOK_leaf {tbl N B : V} (htbl : NumTableOK tbl N B) {a n : V} (h : a + 1 ≤ n) :
    LemmaOK (sLemma (leafFact a n) (leafCode tbl a n)) :=
  lemmaOK_of (isFormula_leafFact a n) (leafCode_proof htbl h)
theorem lemmaOK_sum2 {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b ≤ n) :
    LemmaOK (sLemma (sum2Fact a b n) (sum2Code tbl a b n)) :=
  lemmaOK_of (isFormula_sum2Fact a b n) (sum2Code_proof htbl h)
theorem lemmaOK_bin2 {tbl N B : V} (htbl : NumTableOK tbl N B) {a b n : V} (h : a + b + 1 ≤ n) :
    LemmaOK (sLemma (bin2Fact a b n) (bin2Code tbl a b n)) :=
  lemmaOK_of (isFormula_bin2Fact a b n) (bin2Code_proof htbl h)
theorem lemmaOK_bin3 {tbl N B : V} (htbl : NumTableOK tbl N B) {a b c n : V} (h : a + b + c + 1 ≤ n) :
    LemmaOK (sLemma (bin3Fact a b c n) (bin3Code tbl a b c n)) :=
  lemmaOK_of (isFormula_bin3Fact a b c n) (bin3Code_proof htbl h)
theorem lemmaOK_cTEq {tbl N B : V} (htbl : NumTableOK tbl N B) (z : V) :
    LemmaOK (sLemma (cTEqFact z) (cTEqCode tbl z)) :=
  lemmaOK_of (isFormula_cTEqFact z) (cTEqCode_proof htbl z)

/-- **The closed-form cost of the binary node's bookkeeping lemma** (the headline the fragments consume):
`stepCost N' E Γ (sLemma (bin3Fact a b c n) (bin3Code tbl a b c n)) ≤ 2|Γ| + 2|bin3Fact| + 2 + …`, the `…`
being the derivation length — every summand cubic in `‖n‖`. -/
theorem stepCost_lemma_bin3 {tbl N B N' E Γ : V} (htbl : NumTableOK tbl N B) {a b c n : V} (h : a + b + c + 1 ≤ n) :
    stepCost N' E Γ (sLemma (bin3Fact a b c n) (bin3Code tbl a b c n)) ≤
      (proofLen TAct (addCode tbl a b) + proofLen TAct (addCode tbl (a + b) c) + proofLen TAct (succCode tbl (a + b + c))
        + proofLen TAct (leCode tbl (a + b + c + 1) n) + nodeCost N B (18 * ‖n‖ + 7))
        + 2 * sequentLen LAct Γ + 2 * formulaLen LAct (bin3Fact a b c n) + 2 := by
  rw [stepCost_sLemma]
  gcongr
  exact proofLen_bin3Code_le htbl h

/-- **Every derivation length in the closed-fact provers is polynomial in the bit lengths**: the fully
expanded bound of `bin3Code`, with `M := ‖n‖` (all arguments `≤ n`):
`≤ (7M + 21)·(M + 2)·nodeCost N B (18M + 7) + 2·(M + 2)·nodeCost N B (12M + 3)`-like terms — stated here in
the compact form `≤ 3·(M + 1)·(M + 2)·C + (M + 1)·C + 3·C` with `C := nodeCost N B (18 * M + 7)`. -/
theorem proofLen_bin3Code_poly {tbl N B : V} (htbl : NumTableOK tbl N B) {a b c n : V} (h : a + b + c + 1 ≤ n) :
    proofLen TAct (bin3Code tbl a b c n) ≤
      3 * ((‖n‖ + 1) * (‖n‖ + 2)) * nodeCost N B (18 * ‖n‖ + 7)
        + (‖n‖ + 1) * nodeCost N B (18 * ‖n‖ + 7) + 3 * nodeCost N B (18 * ‖n‖ + 7) := by
  have habc : a + b + c ≤ n := le_trans le_self_add h
  have hab : a + b ≤ n := le_trans le_self_add habc
  have ha : a ≤ n := le_trans le_self_add hab
  have hE1 : 12 * ‖a + b‖ + 3 ≤ 18 * ‖n‖ + 7 := le_trans (by gcongr; exact length_le_of_le hab) (addE_le_bkE n)
  have hE2 : 12 * ‖a + b + c‖ + 3 ≤ 18 * ‖n‖ + 7 := le_trans (by gcongr; exact length_le_of_le habc) (addE_le_bkE n)
  have hE3 : 6 * ‖a + b + c + 1‖ + 3 ≤ 18 * ‖n‖ + 7 := le_trans (succE_le_addE h) (addE_le_bkE n)
  have hE4 : 12 * ‖n‖ + 3 ≤ 18 * ‖n‖ + 7 := addE_le_bkE n
  set C := nodeCost N B (18 * ‖n‖ + 7) with hC
  have hl1 : ‖a‖ ≤ ‖n‖ := length_le_of_le ha
  have hl2 : ‖a + b‖ ≤ ‖n‖ := length_le_of_le hab
  have hl3 : ‖a + b + c‖ ≤ ‖n‖ := length_le_of_le habc
  have hl4 : ‖a + b + c + 1‖ ≤ ‖n‖ := length_le_of_le h
  have b1 : proofLen TAct (addCode tbl a b) ≤ (‖n‖ + 1) * (‖n‖ + 2) * C :=
    le_trans (proofLen_addCode_le htbl a b) (by gcongr; exact nodeCost_mono hE1)
  have b2 : proofLen TAct (addCode tbl (a + b) c) ≤ (‖n‖ + 1) * (‖n‖ + 2) * C :=
    le_trans (proofLen_addCode_le htbl (a + b) c) (by gcongr; exact nodeCost_mono hE2)
  have b3 : proofLen TAct (succCode tbl (a + b + c)) ≤ (‖n‖ + 1) * C :=
    le_trans (proofLen_succCode_le htbl _) (by gcongr; exact nodeCost_mono hE3)
  have b4 : proofLen TAct (leCode tbl (a + b + c + 1) n) ≤ (‖n‖ + 1) * (‖n‖ + 2) * C + C := by
    refine le_trans (proofLen_leCode_le htbl h) ?_
    gcongr
    · refine le_trans (proofLen_addCode_le htbl _ _) ?_
      rw [add_tsub_cancel_of_le h]
      gcongr
      exact nodeCost_mono hE4
    · exact nodeCost_mono hE4
  calc proofLen TAct (bin3Code tbl a b c n)
      ≤ proofLen TAct (addCode tbl a b) + proofLen TAct (addCode tbl (a + b) c) + proofLen TAct (succCode tbl (a + b + c))
        + proofLen TAct (leCode tbl (a + b + c + 1) n) + C := proofLen_bin3Code_le htbl h
    _ ≤ (‖n‖ + 1) * (‖n‖ + 2) * C + (‖n‖ + 1) * (‖n‖ + 2) * C + (‖n‖ + 1) * C
        + ((‖n‖ + 1) * (‖n‖ + 2) * C + C) + C := by gcongr
    _ = 3 * ((‖n‖ + 1) * (‖n‖ + 2)) * C + (‖n‖ + 1) * C + 2 * C := by ring
    _ ≤ 3 * ((‖n‖ + 1) * (‖n‖ + 2)) * C + (‖n‖ + 1) * C + 3 * C := by gcongr; norm_num

end packaging

/-! ### Σ₁-definability of the composites — explicit blueprints (the graph wrappers are never unfolded) -/

section composites

/-- The `<` fact code has the same shape as `leFact`. -/
noncomputable def ltFactDef : 𝚺₁.Semisentence 3 := fact2Def ltS
instance ltFact_defined' : 𝚺₁-Function₂ (ltFact : V → V → V) via ltFactDef := fact2_defined ltS

/-- The three- and four-cut shapes (`stepL` on lists of length 3 and 4), with Σ₁ graphs. -/
noncomputable def step3 (tbl i F₁ d₁ F₂ d₂ F₃ d₃ ev A : V) : V :=
  cut1 (sing A) F₁ d₁ (cut1 (insert (neg LAct F₁) (sing A)) F₂ d₂
    (cut1 (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) F₃ d₃
      (hornGoal tbl i (insert (neg LAct F₃) (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A)))) ev A)))
noncomputable def step4 (tbl i F₁ d₁ F₂ d₂ F₃ d₃ F₄ d₄ ev A : V) : V :=
  cut1 (sing A) F₁ d₁ (cut1 (insert (neg LAct F₁) (sing A)) F₂ d₂
    (cut1 (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A))) F₃ d₃
      (cut1 (insert (neg LAct F₃) (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A)))) F₄ d₄
        (hornGoal tbl i (insert (neg LAct F₄) (insert (neg LAct F₃) (insert (neg LAct F₂) (insert (neg LAct F₁) (sing A)))))
          ev A))))

lemma stepL_one (tbl i F₁ d₁ ev A : V) : stepL tbl i [(F₁, d₁)] ev A = step1 tbl i F₁ d₁ ev A := rfl
lemma stepL_two (tbl i F₁ d₁ F₂ d₂ ev A : V) : stepL tbl i [(F₁, d₁), (F₂, d₂)] ev A = step2 tbl i F₁ d₁ F₂ d₂ ev A := rfl
lemma stepL_three (tbl i F₁ d₁ F₂ d₂ F₃ d₃ ev A : V) :
    stepL tbl i [(F₁, d₁), (F₂, d₂), (F₃, d₃)] ev A = step3 tbl i F₁ d₁ F₂ d₂ F₃ d₃ ev A := rfl
lemma stepL_four (tbl i F₁ d₁ F₂ d₂ F₃ d₃ F₄ d₄ ev A : V) :
    stepL tbl i [(F₁, d₁), (F₂, d₂), (F₃, d₃), (F₄, d₄)] ev A = step4 tbl i F₁ d₁ F₂ d₂ F₃ d₃ F₄ d₄ ev A := rfl

noncomputable def step3Def : 𝚺₁.Semisentence 11 := .mkSigma
  “y tbl i F₁ d₁ F₂ d₂ F₃ d₃ ev A. ∃ S, !insertDef S A 0 ∧ ∃ n₁, !(negGraph LAct) n₁ F₁ ∧ ∃ S₁, !insertDef S₁ n₁ S ∧
    ∃ n₂, !(negGraph LAct) n₂ F₂ ∧ ∃ S₂, !insertDef S₂ n₂ S₁ ∧ ∃ n₃, !(negGraph LAct) n₃ F₃ ∧ ∃ S₃, !insertDef S₃ n₃ S₂ ∧
    ∃ h, !hornGoalDef h tbl i S₃ ev A ∧ ∃ c₃, !cut1Def c₃ S₂ F₃ d₃ h ∧ ∃ c₂, !cut1Def c₂ S₁ F₂ d₂ c₃ ∧ !cut1Def y S F₁ d₁ c₂”
instance step3_defined :
    𝚺₁.DefinedFunction (fun v : Fin 10 → V ↦ step3 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) step3Def := .mk
  fun v ↦ by simp [step3Def, neg.defined.iff, hornGoal_defined.iff, cut1_defined.iff, step3, sing]

noncomputable def step4Def : 𝚺₁.Semisentence 13 := .mkSigma
  “y tbl i F₁ d₁ F₂ d₂ F₃ d₃ F₄ d₄ ev A. ∃ S, !insertDef S A 0 ∧ ∃ n₁, !(negGraph LAct) n₁ F₁ ∧ ∃ S₁, !insertDef S₁ n₁ S ∧
    ∃ n₂, !(negGraph LAct) n₂ F₂ ∧ ∃ S₂, !insertDef S₂ n₂ S₁ ∧ ∃ n₃, !(negGraph LAct) n₃ F₃ ∧ ∃ S₃, !insertDef S₃ n₃ S₂ ∧
    ∃ n₄, !(negGraph LAct) n₄ F₄ ∧ ∃ S₄, !insertDef S₄ n₄ S₃ ∧
    ∃ h, !hornGoalDef h tbl i S₄ ev A ∧ ∃ c₄, !cut1Def c₄ S₃ F₄ d₄ h ∧ ∃ c₃, !cut1Def c₃ S₂ F₃ d₃ c₄ ∧
    ∃ c₂, !cut1Def c₂ S₁ F₂ d₂ c₃ ∧ !cut1Def y S F₁ d₁ c₂”
instance step4_defined :
    𝚺₁.DefinedFunction (fun v : Fin 12 → V ↦ step4 (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      step4Def := .mk
  fun v ↦ by simp [step4Def, neg.defined.iff, hornGoal_defined.iff, cut1_defined.iff, step4, sing]

/-- `leCode tbl a b` (`s := b − a` through `subDef`). -/
noncomputable def leCodeDef : 𝚺₁.Semisentence 4 := .mkSigma
  “y tbl a b. ∃ s, !subDef s b a ∧ ∃ F, !addFactDef F a s ∧ ∃ dF, !addCodeDef dF tbl a s ∧
    ∃ tb, !binNumeralGraph tb b ∧ ∃ ts, !binNumeralGraph ts s ∧ ∃ ta, !binNumeralGraph ta a ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 ts v0 ∧ ∃ ev, !adjoinDef ev tb v1 ∧
    ∃ A, !leFactDef A ta tb ∧ !step1Def y tbl 11 F dF ev A”
instance leCode_defined : 𝚺₁-Function₃ (leCode : V → V → V → V) via leCodeDef := .mk fun v ↦ by
  simp [leCodeDef, sub_defined.iff, addFact_defined.iff, addCode_defined.iff, binNumeral.defined.iff, leFact_defined.iff,
    step1_defined.iff, leCode, stepL_one, numeral_eq_natCast]

noncomputable def ltCodeDef : 𝚺₁.Semisentence 4 := .mkSigma
  “y tbl a b. ∃ F, !succFactDef F a ∧ ∃ dF, !succCodeDef dF tbl a ∧ ∃ ta1, !binNumeralGraph ta1 (a + 1) ∧ ∃ tb, !binNumeralGraph tb b ∧
    ∃ G, !leFactDef G ta1 tb ∧ ∃ dG, !leCodeDef dG tbl (a + 1) b ∧ ∃ ta, !binNumeralGraph ta a ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 ta1 v0 ∧ ∃ ev, !adjoinDef ev tb v1 ∧
    ∃ A, !ltFactDef A ta tb ∧ !step2Def y tbl 12 F dF G dG ev A”
instance ltCode_defined : 𝚺₁-Function₃ (ltCode : V → V → V → V) via ltCodeDef := .mk fun v ↦ by
  simp [ltCodeDef, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff, leFact_defined.iff, leCode_defined.iff,
    ltFact_defined'.iff, step2_defined.iff, ltCode, stepL_two, numeral_eq_natCast]

noncomputable def leafCodeDef : 𝚺₁.Semisentence 4 := .mkSigma
  “y tbl a n. ∃ F, !succFactDef F a ∧ ∃ dF, !succCodeDef dF tbl a ∧ ∃ ta1, !binNumeralGraph ta1 (a + 1) ∧ ∃ tn, !binNumeralGraph tn n ∧
    ∃ G, !leFactDef G ta1 tn ∧ ∃ dG, !leCodeDef dG tbl (a + 1) n ∧ ∃ ta, !binNumeralGraph ta a ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 ta1 v0 ∧ ∃ ev, !adjoinDef ev tn v1 ∧
    ∃ s, !qqAddGraph s ta ↑Arithmetic.one ∧ ∃ A, !leFactDef A s tn ∧ !step2Def y tbl 15 F dF G dG ev A”
instance leafCode_defined : 𝚺₁-Function₃ (leafCode : V → V → V → V) via leafCodeDef := .mk fun v ↦ by
  simp [leafCodeDef, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff, leFact_defined.iff, leCode_defined.iff,
    qqAdd_defined.iff, step2_defined.iff, leafCode, leafFact, stepL_two, numeral_eq_natCast]

noncomputable def sum2CodeDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y tbl a b n. ∃ F, !addFactDef F a b ∧ ∃ dF, !addCodeDef dF tbl a b ∧ ∃ ts, !binNumeralGraph ts (a + b) ∧ ∃ tn, !binNumeralGraph tn n ∧
    ∃ G, !leFactDef G ts tn ∧ ∃ dG, !leCodeDef dG tbl (a + b) n ∧ ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 tb v0 ∧ ∃ v2, !adjoinDef v2 ts v1 ∧ ∃ ev, !adjoinDef ev tn v2 ∧
    ∃ u, !qqAddGraph u ta tb ∧ ∃ A, !leFactDef A u tn ∧ !step2Def y tbl 16 F dF G dG ev A”
instance sum2Code_defined : 𝚺₁-Function₄ (sum2Code : V → V → V → V → V) via sum2CodeDef := .mk fun v ↦ by
  simp [sum2CodeDef, addFact_defined.iff, addCode_defined.iff, binNumeral.defined.iff, leFact_defined.iff, leCode_defined.iff,
    qqAdd_defined.iff, step2_defined.iff, sum2Code, sum2Fact, stepL_two, numeral_eq_natCast]

noncomputable def bin2CodeDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y tbl a b n. ∃ F, !addFactDef F a b ∧ ∃ dF, !addCodeDef dF tbl a b ∧ ∃ G, !succFactDef G (a + b) ∧
    ∃ dG, !succCodeDef dG tbl (a + b) ∧ ∃ tu, !binNumeralGraph tu (a + b + 1) ∧ ∃ tn, !binNumeralGraph tn n ∧
    ∃ H, !leFactDef H tu tn ∧ ∃ dH, !leCodeDef dH tbl (a + b + 1) n ∧
    ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧ ∃ ts, !binNumeralGraph ts (a + b) ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 tb v0 ∧ ∃ v2, !adjoinDef v2 ts v1 ∧ ∃ v3, !adjoinDef v3 tu v2 ∧
    ∃ ev, !adjoinDef ev tn v3 ∧ ∃ u, !qqAddGraph u ta tb ∧ ∃ u1, !qqAddGraph u1 u ↑Arithmetic.one ∧
    ∃ A, !leFactDef A u1 tn ∧ !step3Def y tbl 14 F dF G dG H dH ev A”
instance bin2Code_defined : 𝚺₁-Function₄ (bin2Code : V → V → V → V → V) via bin2CodeDef := .mk fun v ↦ by
  simp [bin2CodeDef, addFact_defined.iff, addCode_defined.iff, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff,
    leFact_defined.iff, leCode_defined.iff, qqAdd_defined.iff, step3_defined.iff, bin2Code, bin2Fact, stepL_three,
    numeral_eq_natCast]

noncomputable def bin3CodeDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y tbl a b c n. ∃ F, !addFactDef F a b ∧ ∃ dF, !addCodeDef dF tbl a b ∧ ∃ G, !addFactDef G (a + b) c ∧
    ∃ dG, !addCodeDef dG tbl (a + b) c ∧ ∃ H, !succFactDef H (a + b + c) ∧ ∃ dH, !succCodeDef dH tbl (a + b + c) ∧
    ∃ tu, !binNumeralGraph tu (a + b + c + 1) ∧ ∃ tn, !binNumeralGraph tn n ∧ ∃ K, !leFactDef K tu tn ∧
    ∃ dK, !leCodeDef dK tbl (a + b + c + 1) n ∧
    ∃ ta, !binNumeralGraph ta a ∧ ∃ tb, !binNumeralGraph tb b ∧ ∃ tc, !binNumeralGraph tc c ∧ ∃ ts, !binNumeralGraph ts (a + b) ∧
    ∃ tt, !binNumeralGraph tt (a + b + c) ∧
    ∃ v0, !adjoinDef v0 ta 0 ∧ ∃ v1, !adjoinDef v1 tb v0 ∧ ∃ v2, !adjoinDef v2 tc v1 ∧ ∃ v3, !adjoinDef v3 ts v2 ∧
    ∃ v4, !adjoinDef v4 tt v3 ∧ ∃ v5, !adjoinDef v5 tu v4 ∧ ∃ ev, !adjoinDef ev tn v5 ∧
    ∃ u, !qqAddGraph u ta tb ∧ ∃ u2, !qqAddGraph u2 u tc ∧ ∃ u3, !qqAddGraph u3 u2 ↑Arithmetic.one ∧
    ∃ A, !leFactDef A u3 tn ∧ !step4Def y tbl 13 F dF G dG H dH K dK ev A”
instance bin3Code_defined : 𝚺₁-Function₅ (bin3Code : V → V → V → V → V → V) via bin3CodeDef := .mk fun v ↦ by
  simp [bin3CodeDef, addFact_defined.iff, addCode_defined.iff, succFact_defined.iff, succCode_defined.iff, binNumeral.defined.iff,
    leFact_defined.iff, leCode_defined.iff, qqAdd_defined.iff, step4_defined.iff, bin3Code, bin3Fact, stepL_four,
    numeral_eq_natCast]

end composites

end ArithS
