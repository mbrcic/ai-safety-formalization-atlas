import ArithS.Necessitation.Describe
import ArithS.Necessitation.NumSteps
import ArithS.Necessitation.RowInstB
import ArithS.Necessitation.CertRows
import ArithS.Necessitation.Layout
import ArithS.Necessitation.Frag1
import ArithS.Necessitation.Frag1

/-!
# ArithS.Necessitation.Cert — certified re-description (`neg`/`shift`/`eq`) and length steps

`M4_BOUNDED_HBL/DESIGN_fragments.md` §3.6. Part 0 — the DOSSIER of a code in a context: the
facts the walk (`Describe.lean`) leaves for a code, read off the walk's own final context from the
EMPTY context, transported to any offset `i` by `shiftIterV` (`DossF W Γ n r i` := every fact of
`finalCtx 0 (describeF W n r)` sits in `Γ` shifted by `i`, so the top of `r` is `&i` and every
descendant at its walk offset above `i`); the same for terms (`DossT`) and for the last `j` entries
of a vector (`DossV`). A freshly walked code has its dossier at offset `0`
(`dossF_of_walk`), a dossier survives a `NoDrop` list shifted by its eigenvariable count
(`dossF_transport`), and the per-constructor DECOMPOSITION lemmas read the shape facts and the
children's dossiers off a parent's (`dossF_and`, `dossF_all`, `dossF_rel`, `dossT_bvar`, …).
-/

namespace ArithS

open LO LO.FirstOrder Arithmetic Bootstrapping
open PeanoMinus ISigma0 ISigma1
open LO.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open LAct

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-! ## Part 0 — dossiers -/

section dossier

/-- A non-dropping step is monotone in its context. -/
lemma ctxAfter_mono {Γ Γ' s : V} (h : sTag s = 0 ∨ sTag s = 1 ∨ sTag s = 2 ∨ sTag s = 3 ∨ sTag s = 4)
    (hsub : Γ ⊆ Γ') : ctxAfter Γ s ⊆ ctxAfter Γ' s := by
  intro x hx
  rcases h with h | h | h | h | h
  · rw [ctxAfter_tag0 h] at hx ⊢
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · exact mem_bitInsert_iff.mpr (Or.inr (hsub hx))
  · rw [ctxAfter_tag1 h] at hx ⊢
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · rcases mem_bitInsert_iff.mp hx with rfl | hx
      · simp
      · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr (hsub hx))))
  · rw [ctxAfter_tag2 h] at hx ⊢
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · obtain ⟨y, hy, rfl⟩ := mem_setShift_iff.mp hx
      exact mem_bitInsert_iff.mpr (Or.inr (mem_setShift_iff.mpr ⟨y, hsub hy, rfl⟩))
  · rw [ctxAfter_tag3 h] at hx ⊢
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · obtain ⟨y, hy, rfl⟩ := mem_setShift_iff.mp hx
      exact mem_bitInsert_iff.mpr (Or.inr (mem_setShift_iff.mpr ⟨y, hsub hy, rfl⟩))
  · rw [ctxAfter_tag4 h] at hx ⊢
    rcases mem_bitInsert_iff.mp hx with rfl | hx
    · simp
    · rcases mem_bitInsert_iff.mp hx with rfl | hx
      · simp
      · exact mem_bitInsert_iff.mpr (Or.inr (mem_bitInsert_iff.mpr (Or.inr (hsub hx))))

/-- The context vector of a non-dropping list is monotone in the initial context. -/
lemma ctxVec_mono {Γ Γ' S : V} (hS : NoDrop S) (hsub : Γ ⊆ Γ') :
    ∀ j ≤ len S, (ctxVec Γ S).[j] ⊆ (ctxVec Γ' S).[j] := by
  intro j
  induction j using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero => intro _; simpa using hsub
  | succ j ih =>
    intro hj
    have hj' : j < len S := lt_of_lt_of_le (lt_add_one j) hj
    rw [nth_ctxVec_succ Γ S hj', nth_ctxVec_succ Γ' S hj']
    exact ctxAfter_mono (hS j hj') (ih (le_of_lt hj'))

lemma finalCtx_mono {Γ Γ' S : V} (hS : NoDrop S) (hsub : Γ ⊆ Γ') : finalCtx Γ S ⊆ finalCtx Γ' S :=
  ctxVec_mono hS hsub (len S) le_rfl

/-- **The dossier of a formula code at offset `i`**: every fact the walk leaves from the empty
context sits in `Γ`, shifted `i` times (top at `&i`, descendants at their walk offsets above `i`). -/
def DossF (W Γ n r i : V) : Prop := ∀ f ∈ finalCtx 0 (describeF W n r), shiftIterV f i ∈ Γ
/-- The dossier of a term code at offset `i`. -/
def DossT (W Γ n t i : V) : Prop := ∀ f ∈ finalCtx 0 (describeT W n t), shiftIterV f i ∈ Γ
/-- The dossier of the walk of the last `j` entries of the vector `v` (of length `k`) at offset `i`. -/
def DossV (W Γ n k v j i : V) : Prop :=
  ∀ f ∈ finalCtx 0 (π₂ (descriptionsAux W n (descTVec W n k v) j)), shiftIterV f i ∈ Γ

instance dossF_definable : 𝚫₁-Relation₅ (DossF : V → V → V → V → V → Prop) := by
  unfold DossF; definability
instance dossT_definable : 𝚫₁-Relation₅ (DossT : V → V → V → V → V → Prop) := by
  unfold DossT; definability

/-- A dossier survives a non-dropping list, moved up by its eigenvariable count. -/
lemma dossF_transport {W Γ n r i S : V} (hS : NoDrop S) (h : DossF W Γ n r i) :
    DossF W (finalCtx Γ S) n r (i + shiftsV S) := by
  intro f hf
  rw [shiftIterV_add]
  exact mem_finalCtx_of_mem hS (h f hf)
lemma dossV_transport {W Γ n k v j i S : V} (hS : NoDrop S) (h : DossV W Γ n k v j i) :
    DossV W (finalCtx Γ S) n k v j (i + shiftsV S) := by
  intro f hf
  rw [shiftIterV_add]
  exact mem_finalCtx_of_mem hS (h f hf)

/-- A dossier is stable under growing the context. -/
lemma DossF.mono {W Γ Γ' n r i : V} (h : DossF W Γ n r i) (hsub : Γ ⊆ Γ') : DossF W Γ' n r i :=
  fun f hf ↦ hsub (h f hf)
lemma DossT.mono {W Γ Γ' n t i : V} (h : DossT W Γ n t i) (hsub : Γ ⊆ Γ') : DossT W Γ' n t i :=
  fun f hf ↦ hsub (h f hf)
lemma DossV.mono {W Γ Γ' n k v j i : V} (h : DossV W Γ n k v j i) (hsub : Γ ⊆ Γ') : DossV W Γ' n k v j i :=
  fun f hf ↦ hsub (h f hf)

/-- A freshly walked formula has its dossier at offset `0` (for a non-dropping walk). -/
lemma dossF_of_walk {W Γ n r : V} (hnd : NoDrop (describeF W n r)) :
    DossF W (finalCtx Γ (describeF W n r)) n r 0 := by
  intro f hf
  rw [shiftIterV_zero]
  exact finalCtx_mono hnd (fun x hx ↦ by simp at hx) hf
lemma dossT_of_walk {W Γ n t : V} (hnd : NoDrop (describeT W n t)) :
    DossT W (finalCtx Γ (describeT W n t)) n t 0 := by
  intro f hf
  rw [shiftIterV_zero]
  exact finalCtx_mono hnd (fun x hx ↦ by simp at hx) hf

end dossier

/-! ### 0.2 Iterated shifts of the facts (`shiftIterV_<fact>`, the `shiftIterV_piFact` pattern) -/

section factIter

lemma shiftIterV_andFact {z a b : V} (hz : IsSemiterm LAct 0 z) (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) :
    ∀ m, shiftIterV (andFact z a b) m = andFact (termShiftIterV z m) (termShiftIterV a m) (termShiftIterV b m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_andFact (isSemiterm_termShiftIterV hz m) (isSemiterm_termShiftIterV ha m) (isSemiterm_termShiftIterV hb m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_orFact {z a b : V} (hz : IsSemiterm LAct 0 z) (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) :
    ∀ m, shiftIterV (orFact z a b) m = orFact (termShiftIterV z m) (termShiftIterV a m) (termShiftIterV b m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_orFact (isSemiterm_termShiftIterV hz m) (isSemiterm_termShiftIterV ha m) (isSemiterm_termShiftIterV hb m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

instance allFact_definable : 𝚺₁-Function₂ (allFact : V → V → V) := by
  have : (allFact : V → V → V) = fun q p ↦ subst LAct (q ∷ p ∷ 0) Pall := rfl
  rw [this]; definability
lemma shiftIterV_allFact {q p : V} (hq : IsSemiterm LAct 0 q) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (allFact q p) m = allFact (termShiftIterV q m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_allFact (isSemiterm_termShiftIterV hq m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ]

instance exsFact_definable : 𝚺₁-Function₂ (exsFact : V → V → V) := by
  have : (exsFact : V → V → V) = fun q p ↦ subst LAct (q ∷ p ∷ 0) Pexs := rfl
  rw [this]; definability
lemma shiftIterV_exsFact {q p : V} (hq : IsSemiterm LAct 0 q) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (exsFact q p) m = exsFact (termShiftIterV q m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_exsFact (isSemiterm_termShiftIterV hq m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_relFact {p k R v : V} (hp : IsSemiterm LAct 0 p) (hk : IsSemiterm LAct 0 k) (hR : IsSemiterm LAct 0 R) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (relFact p k R v) m = relFact (termShiftIterV p m) (termShiftIterV k m) (termShiftIterV R m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_relFact (isSemiterm_termShiftIterV hp m) (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hR m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_nrelFact {p k R v : V} (hp : IsSemiterm LAct 0 p) (hk : IsSemiterm LAct 0 k) (hR : IsSemiterm LAct 0 R) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (nrelFact p k R v) m = nrelFact (termShiftIterV p m) (termShiftIterV k m) (termShiftIterV R m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_nrelFact (isSemiterm_termShiftIterV hp m) (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hR m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

instance verumFact_definable : 𝚺₁-Function₁ (verumFact : V → V) := by
  have : (verumFact : V → V) = fun p ↦ subst LAct (p ∷ 0) Pverum := rfl
  rw [this]; definability
lemma shiftIterV_verumFact {p : V} (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (verumFact p) m = verumFact (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_verumFact (isSemiterm_termShiftIterV hp m), termShiftIterV_succ]

instance falsumFact_definable : 𝚺₁-Function₁ (falsumFact : V → V) := by
  have : (falsumFact : V → V) = fun p ↦ subst LAct (p ∷ 0) Pfalsum := rfl
  rw [this]; definability
lemma shiftIterV_falsumFact {p : V} (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (falsumFact p) m = falsumFact (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_falsumFact (isSemiterm_termShiftIterV hp m), termShiftIterV_succ]

lemma shiftIterV_funcFact {t k f v : V} (ht : IsSemiterm LAct 0 t) (hk : IsSemiterm LAct 0 k) (hf : IsSemiterm LAct 0 f) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (funcFact t k f v) m = funcFact (termShiftIterV t m) (termShiftIterV k m) (termShiftIterV f m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_funcFact (isSemiterm_termShiftIterV ht m) (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hf m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_bvarFact {t z : V} (ht : IsSemiterm LAct 0 t) (hz : IsSemiterm LAct 0 z) :
    ∀ m, shiftIterV (bvarFact t z) m = bvarFact (termShiftIterV t m) (termShiftIterV z m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_bvarFact (isSemiterm_termShiftIterV ht m) (isSemiterm_termShiftIterV hz m), termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_fvarFact {t x : V} (ht : IsSemiterm LAct 0 t) (hx : IsSemiterm LAct 0 x) :
    ∀ m, shiftIterV (fvarFact t x) m = fvarFact (termShiftIterV t m) (termShiftIterV x m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_fvarFact (isSemiterm_termShiftIterV ht m) (isSemiterm_termShiftIterV hx m), termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_adjFact {w t v : V} (hw : IsSemiterm LAct 0 w) (ht : IsSemiterm LAct 0 t) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (adjFact w t v) m = adjFact (termShiftIterV w m) (termShiftIterV t m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_adjFact (isSemiterm_termShiftIterV hw m) (isSemiterm_termShiftIterV ht m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

instance utvPiFact_definable : 𝚺₁-Function₂ (utvPiFact : V → V → V) := by
  have : (utvPiFact : V → V → V) = fun k v ↦ subst LAct (k ∷ v ∷ 0) PutvPi := rfl
  rw [this]; definability
lemma shiftIterV_utvPiFact {k v : V} (hk : IsSemiterm LAct 0 k) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (utvPiFact k v) m = utvPiFact (termShiftIterV k m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_utvPiFact (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ]

instance isRelFact_definable : 𝚺₁-Function₂ (isRelFact : V → V → V) := by
  have : (isRelFact : V → V → V) = fun k R ↦ subst LAct (k ∷ R ∷ 0) PisRel := rfl
  rw [this]; definability
lemma shiftIterV_isRelFact {k R : V} (hk : IsSemiterm LAct 0 k) (hR : IsSemiterm LAct 0 R) :
    ∀ m, shiftIterV (isRelFact k R) m = isRelFact (termShiftIterV k m) (termShiftIterV R m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_isRelFact (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hR m), termShiftIterV_succ, termShiftIterV_succ]

instance isFuncFact_definable : 𝚺₁-Function₂ (isFuncFact : V → V → V) := by
  have : (isFuncFact : V → V → V) = fun k f ↦ subst LAct (k ∷ f ∷ 0) PisFunc := rfl
  rw [this]; definability
lemma shiftIterV_isFuncFact {k f : V} (hk : IsSemiterm LAct 0 k) (hf : IsSemiterm LAct 0 f) :
    ∀ m, shiftIterV (isFuncFact k f) m = isFuncFact (termShiftIterV k m) (termShiftIterV f m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_isFuncFact (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hf m), termShiftIterV_succ, termShiftIterV_succ]

instance negFact_definable : 𝚺₁-Function₂ (negFact : V → V → V) := by
  have : (negFact : V → V → V) = fun y p ↦ subst LAct (y ∷ p ∷ 0) PnegG := rfl
  rw [this]; definability
lemma shiftIterV_negFact {y p : V} (hy : IsSemiterm LAct 0 y) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (negFact y p) m = negFact (termShiftIterV y m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_negFact (isSemiterm_termShiftIterV hy m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ]

instance shiftFact_definable : 𝚺₁-Function₂ (shiftFact : V → V → V) := by
  have : (shiftFact : V → V → V) = fun y p ↦ subst LAct (y ∷ p ∷ 0) PshiftG := rfl
  rw [this]; definability

lemma shiftIterV_substFact {y w p : V} (hy : IsSemiterm LAct 0 y) (hw : IsSemiterm LAct 0 w) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (substFact y w p) m = substFact (termShiftIterV y m) (termShiftIterV w m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_substFact (isSemiterm_termShiftIterV hy m) (isSemiterm_termShiftIterV hw m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_substs1Fact {y t p : V} (hy : IsSemiterm LAct 0 y) (ht : IsSemiterm LAct 0 t) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (substs1Fact y t p) m = substs1Fact (termShiftIterV y m) (termShiftIterV t m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_substs1Fact (isSemiterm_termShiftIterV hy m) (isSemiterm_termShiftIterV ht m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

instance freeFact_definable : 𝚺₁-Function₂ (freeFact : V → V → V) := by
  have : (freeFact : V → V → V) = fun y p ↦ subst LAct (y ∷ p ∷ 0) PfreeG := rfl
  rw [this]; definability
lemma shiftIterV_freeFact {y p : V} (hy : IsSemiterm LAct 0 y) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (freeFact y p) m = freeFact (termShiftIterV y m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_freeFact (isSemiterm_termShiftIterV hy m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ]

instance qVecFact_definable : 𝚺₁-Function₂ (qVecFact : V → V → V) := by
  have : (qVecFact : V → V → V) = fun u w ↦ subst LAct (u ∷ w ∷ 0) PqVecG := rfl
  rw [this]; definability
lemma shiftIterV_qVecFact {u w : V} (hu : IsSemiterm LAct 0 u) (hw : IsSemiterm LAct 0 w) :
    ∀ m, shiftIterV (qVecFact u w) m = qVecFact (termShiftIterV u m) (termShiftIterV w m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_qVecFact (isSemiterm_termShiftIterV hu m) (isSemiterm_termShiftIterV hw m), termShiftIterV_succ, termShiftIterV_succ]

instance eqFactB_definable : 𝚺₁-Function₂ (eqFactB : V → V → V) := by
  have : (eqFactB : V → V → V) = fun a b ↦ subst LAct (a ∷ b ∷ 0) PeqB := rfl
  rw [this]; definability
lemma shiftIterV_eqFactB {a b : V} (ha : IsSemiterm LAct 0 a) (hb : IsSemiterm LAct 0 b) :
    ∀ m, shiftIterV (eqFactB a b) m = eqFactB (termShiftIterV a m) (termShiftIterV b m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_eqFactB (isSemiterm_termShiftIterV ha m) (isSemiterm_termShiftIterV hb m), termShiftIterV_succ, termShiftIterV_succ]

instance lenFact_definable : 𝚺₁-Function₂ (lenFact : V → V → V) := by
  have : (lenFact : V → V → V) = fun l p ↦ subst LAct (l ∷ p ∷ 0) PflenG := rfl
  rw [this]; definability
lemma shiftIterV_lenFact {l p : V} (hl : IsSemiterm LAct 0 l) (hp : IsSemiterm LAct 0 p) :
    ∀ m, shiftIterV (lenFact l p) m = lenFact (termShiftIterV l m) (termShiftIterV p m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_lenFact (isSemiterm_termShiftIterV hl m) (isSemiterm_termShiftIterV hp m), termShiftIterV_succ, termShiftIterV_succ]

instance termLenMetaFact_definable : 𝚺₁-Function₂ (termLenMetaFact : V → V → V) := by
  have : (termLenMetaFact : V → V → V) = fun l t ↦ subst LAct (l ∷ t ∷ 0) PtlenG := rfl
  rw [this]; definability
lemma shiftIterV_termLenMetaFact {l t : V} (hl : IsSemiterm LAct 0 l) (ht : IsSemiterm LAct 0 t) :
    ∀ m, shiftIterV (termLenMetaFact l t) m = termLenMetaFact (termShiftIterV l m) (termShiftIterV t m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_termLenMetaFact (isSemiterm_termShiftIterV hl m) (isSemiterm_termShiftIterV ht m), termShiftIterV_succ, termShiftIterV_succ]

lemma shiftIterV_tlvFact {M k v : V} (hM : IsSemiterm LAct 0 M) (hk : IsSemiterm LAct 0 k) (hv : IsSemiterm LAct 0 v) :
    ∀ m, shiftIterV (tlvFact M k v) m = tlvFact (termShiftIterV M m) (termShiftIterV k m) (termShiftIterV v m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_tlvFact (isSemiterm_termShiftIterV hM m) (isSemiterm_termShiftIterV hk m) (isSemiterm_termShiftIterV hv m), termShiftIterV_succ, termShiftIterV_succ, termShiftIterV_succ]

instance listSumFact_definable : 𝚺₁-Function₂ (listSumFact : V → V → V) := by
  have : (listSumFact : V → V → V) = fun s M ↦ subst LAct (s ∷ M ∷ 0) PlistSum := rfl
  rw [this]; definability
lemma shiftIterV_listSumFact {s M : V} (hs : IsSemiterm LAct 0 s) (hM : IsSemiterm LAct 0 M) :
    ∀ m, shiftIterV (listSumFact s M) m = listSumFact (termShiftIterV s m) (termShiftIterV M m) := by
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ m ih =>
    rw [shiftIterV_succ, ih, shift_listSumFact (isSemiterm_termShiftIterV hs m) (isSemiterm_termShiftIterV hM m), termShiftIterV_succ, termShiftIterV_succ]

instance tshFact_definable : 𝚺₁-Function₂ (tshFact : V → V → V) := by
  have : (tshFact : V → V → V) = fun t2 t ↦ subst LAct (t2 ∷ t ∷ 0) PtshG := rfl
  rw [this]; definability

instance tbshFact_definable : 𝚺₁-Function₂ (tbshFact : V → V → V) := by
  have : (tbshFact : V → V → V) = fun e2 e ↦ subst LAct (e2 ∷ e ∷ 0) PtbshG := rfl
  rw [this]; definability

end factIter

/-! ### 0.3 The context after one walk step, as a pure computation (no applicability needed) -/

section ctxSteps

variable {W : V} (hWp : W = walkPieces)
include hWp

lemma ctx_qqBvarTotal {Γ wz : V} (hwz : IsSemiterm LAct 0 wz) :
    ctxAfter Γ (mkStep W 2 ?[wz]) = insert (neg LAct (bvarFact (^&0) (termShift LAct wz))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqBvarTotal : ℕ) : V) = (2 : V) := by simp [rIdx_qqBvarTotal]
  have hstep := mkStep_qqBvarTotal (V := V) ?[wz]
  rw [hk] at hstep
  rw [hstep, show (?[wz] : V) = vecOf [wz] from rfl,
    ctxAfter_introFact [wz] row_qqBvarTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqBvarTotal_R)
      (List.forall_mem_cons.mpr ⟨hwz, List.forall_mem_nil _⟩),
    show row_qqBvarTotal_R = row_qqBvarTotal_body from rfl, ← freeIter_one, (inst_qqBvarTotal hwz).2]
  simp

lemma ctx_qqFvarTotal {Γ wx : V} (hwx : IsSemiterm LAct 0 wx) :
    ctxAfter Γ (mkStep W 5 ?[wx]) = insert (neg LAct (fvarFact (^&0) (termShift LAct wx))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqFvarTotal : ℕ) : V) = (5 : V) := by simp [rIdx_qqFvarTotal]
  have hstep := mkStep_qqFvarTotal (V := V) ?[wx]
  rw [hk] at hstep
  rw [hstep, show (?[wx] : V) = vecOf [wx] from rfl,
    ctxAfter_introFact [wx] row_qqFvarTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqFvarTotal_R)
      (List.forall_mem_cons.mpr ⟨hwx, List.forall_mem_nil _⟩),
    show row_qqFvarTotal_R = row_qqFvarTotal_body from rfl, ← freeIter_one, (inst_qqFvarTotal hwx).2]
  simp

lemma ctx_qqFuncTotal {Γ wk wf wv : V} (hwk : IsSemiterm LAct 0 wk) (hwf : IsSemiterm LAct 0 wf) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 7 ?[wk, wf, wv]) =
      insert (neg LAct (funcFact (^&0) (termShift LAct wk) (termShift LAct wf) (termShift LAct wv))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqFuncTotal : ℕ) : V) = (7 : V) := by simp [rIdx_qqFuncTotal]
  have hstep := mkStep_qqFuncTotal (V := V) ?[wk, wf, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wk, wf, wv] : V) = vecOf [wk, wf, wv] from rfl,
    ctxAfter_introFact [wk, wf, wv] row_qqFuncTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqFuncTotal_R)
      (List.forall_mem_cons.mpr ⟨hwk, List.forall_mem_cons.mpr ⟨hwf, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩⟩),
    show row_qqFuncTotal_R = row_qqFuncTotal_body from rfl, ← freeIter_one, (inst_qqFuncTotal hwk hwf hwv).2]
  simp

lemma ctx_adjoinTotal {Γ wt wv : V} (hwt : IsSemiterm LAct 0 wt) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 17 ?[wt, wv]) =
      insert (neg LAct (adjFact (^&0) (termShift LAct wt) (termShift LAct wv))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_adjoinTotal : ℕ) : V) = (17 : V) := by simp [rIdx_adjoinTotal]
  have hstep := mkStep_adjoinTotal (V := V) ?[wt, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wt, wv] : V) = vecOf [wt, wv] from rfl,
    ctxAfter_introFact [wt, wv] row_adjoinTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_adjoinTotal_R)
      (List.forall_mem_cons.mpr ⟨hwt, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩),
    show row_adjoinTotal_R = row_adjoinTotal_body from rfl, ← freeIter_one, (inst_adjoinTotal hwt hwv).2]
  simp

lemma ctx_qqVerumTotal {Γ : V} :
    ctxAfter Γ (mkStep W 19 0) = insert (neg LAct (verumFact (^&0))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqVerumTotal : ℕ) : V) = (19 : V) := by simp [rIdx_qqVerumTotal]
  have hstep := mkStep_qqVerumTotal (V := V) 0
  rw [hk] at hstep
  rw [hstep, show (0 : V) = vecOf [] from rfl,
    ctxAfter_introFact [] row_qqVerumTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqVerumTotal_R)
      (List.forall_mem_nil _),
    show row_qqVerumTotal_R = row_qqVerumTotal_body from rfl, ← freeIter_one, (inst_qqVerumTotal (V := V)).2]
  simp

lemma ctx_qqFalsumTotal {Γ : V} :
    ctxAfter Γ (mkStep W 22 0) = insert (neg LAct (falsumFact (^&0))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqFalsumTotal : ℕ) : V) = (22 : V) := by simp [rIdx_qqFalsumTotal]
  have hstep := mkStep_qqFalsumTotal (V := V) 0
  rw [hk] at hstep
  rw [hstep, show (0 : V) = vecOf [] from rfl,
    ctxAfter_introFact [] row_qqFalsumTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqFalsumTotal_R)
      (List.forall_mem_nil _),
    show row_qqFalsumTotal_R = row_qqFalsumTotal_body from rfl, ← freeIter_one, (inst_qqFalsumTotal (V := V)).2]
  simp

lemma ctx_qqAndTotal {Γ wp wq : V} (hwp : IsSemiterm LAct 0 wp) (hwq : IsSemiterm LAct 0 wq) :
    ctxAfter Γ (mkStep W 24 ?[wp, wq]) =
      insert (neg LAct (andFact (^&0) (termShift LAct wp) (termShift LAct wq))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqAndTotal : ℕ) : V) = (24 : V) := by simp [rIdx_qqAndTotal]
  have hstep := mkStep_qqAndTotal (V := V) ?[wp, wq]
  rw [hk] at hstep
  rw [hstep, show (?[wp, wq] : V) = vecOf [wp, wq] from rfl,
    ctxAfter_introFact [wp, wq] row_qqAndTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqAndTotal_R)
      (List.forall_mem_cons.mpr ⟨hwp, List.forall_mem_cons.mpr ⟨hwq, List.forall_mem_nil _⟩⟩),
    show row_qqAndTotal_R = row_qqAndTotal_body from rfl, ← freeIter_one, (inst_qqAndTotal hwp hwq).2]
  simp

lemma ctx_qqOrTotal {Γ wp wq : V} (hwp : IsSemiterm LAct 0 wp) (hwq : IsSemiterm LAct 0 wq) :
    ctxAfter Γ (mkStep W 26 ?[wp, wq]) =
      insert (neg LAct (orFact (^&0) (termShift LAct wp) (termShift LAct wq))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqOrTotal : ℕ) : V) = (26 : V) := by simp [rIdx_qqOrTotal]
  have hstep := mkStep_qqOrTotal (V := V) ?[wp, wq]
  rw [hk] at hstep
  rw [hstep, show (?[wp, wq] : V) = vecOf [wp, wq] from rfl,
    ctxAfter_introFact [wp, wq] row_qqOrTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqOrTotal_R)
      (List.forall_mem_cons.mpr ⟨hwp, List.forall_mem_cons.mpr ⟨hwq, List.forall_mem_nil _⟩⟩),
    show row_qqOrTotal_R = row_qqOrTotal_body from rfl, ← freeIter_one, (inst_qqOrTotal hwp hwq).2]
  simp

lemma ctx_qqAllTotal {Γ wp : V} (hwp : IsSemiterm LAct 0 wp) :
    ctxAfter Γ (mkStep W 28 ?[wp]) = insert (neg LAct (allFact (^&0) (termShift LAct wp))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqAllTotal : ℕ) : V) = (28 : V) := by simp [rIdx_qqAllTotal]
  have hstep := mkStep_qqAllTotal (V := V) ?[wp]
  rw [hk] at hstep
  rw [hstep, show (?[wp] : V) = vecOf [wp] from rfl,
    ctxAfter_introFact [wp] row_qqAllTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqAllTotal_R)
      (List.forall_mem_cons.mpr ⟨hwp, List.forall_mem_nil _⟩),
    show row_qqAllTotal_R = row_qqAllTotal_body from rfl, ← freeIter_one, (inst_qqAllTotal hwp).2]
  simp

lemma ctx_qqExsTotal {Γ wp : V} (hwp : IsSemiterm LAct 0 wp) :
    ctxAfter Γ (mkStep W 30 ?[wp]) = insert (neg LAct (exsFact (^&0) (termShift LAct wp))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqExsTotal : ℕ) : V) = (30 : V) := by simp [rIdx_qqExsTotal]
  have hstep := mkStep_qqExsTotal (V := V) ?[wp]
  rw [hk] at hstep
  rw [hstep, show (?[wp] : V) = vecOf [wp] from rfl,
    ctxAfter_introFact [wp] row_qqExsTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqExsTotal_R)
      (List.forall_mem_cons.mpr ⟨hwp, List.forall_mem_nil _⟩),
    show row_qqExsTotal_R = row_qqExsTotal_body from rfl, ← freeIter_one, (inst_qqExsTotal hwp).2]
  simp

lemma ctx_qqRelTotal {Γ wk wR wv : V} (hwk : IsSemiterm LAct 0 wk) (hwR : IsSemiterm LAct 0 wR) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 32 ?[wk, wR, wv]) =
      insert (neg LAct (relFact (^&0) (termShift LAct wk) (termShift LAct wR) (termShift LAct wv))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqRelTotal : ℕ) : V) = (32 : V) := by simp [rIdx_qqRelTotal]
  have hstep := mkStep_qqRelTotal (V := V) ?[wk, wR, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wk, wR, wv] : V) = vecOf [wk, wR, wv] from rfl,
    ctxAfter_introFact [wk, wR, wv] row_qqRelTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqRelTotal_R)
      (List.forall_mem_cons.mpr ⟨hwk, List.forall_mem_cons.mpr ⟨hwR, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩⟩),
    show row_qqRelTotal_R = row_qqRelTotal_body from rfl, ← freeIter_one, (inst_qqRelTotal hwk hwR hwv).2]
  simp

lemma ctx_qqNRelTotal {Γ wk wR wv : V} (hwk : IsSemiterm LAct 0 wk) (hwR : IsSemiterm LAct 0 wR) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 34 ?[wk, wR, wv]) =
      insert (neg LAct (nrelFact (^&0) (termShift LAct wk) (termShift LAct wR) (termShift LAct wv))) (setShift LAct Γ) := by
  subst hWp
  have hk : ((rIdx_qqNRelTotal : ℕ) : V) = (34 : V) := by simp [rIdx_qqNRelTotal]
  have hstep := mkStep_qqNRelTotal (V := V) ?[wk, wR, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wk, wR, wv] : V) = vecOf [wk, wR, wv] from rfl,
    ctxAfter_introFact [wk, wR, wv] row_qqNRelTotal_as (by rw [← Nat.cast_succ]; exact isSemiformula_qqNRelTotal_R)
      (List.forall_mem_cons.mpr ⟨hwk, List.forall_mem_cons.mpr ⟨hwR, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩⟩),
    show row_qqNRelTotal_R = row_qqNRelTotal_body from rfl, ← freeIter_one, (inst_qqNRelTotal hwk hwR hwv).2]
  simp

/-- The Horn bridges: the `.pi` facts and `utvPi`. -/
lemma ctx_isSemitermSigmaPiLAct {Γ wn wt : V} (hwn : IsSemiterm LAct 0 wn) (hwt : IsSemiterm LAct 0 wt) :
    ctxAfter Γ (mkStep W 4 ?[wn, wt]) = insert (neg LAct (tPiFact wn wt)) Γ := by
  subst hWp
  have hk : ((rIdx_isSemitermSigmaPiLAct : ℕ) : V) = (4 : V) := by simp [rIdx_isSemitermSigmaPiLAct]
  have hstep := mkStep_isSemitermSigmaPiLAct (V := V) ?[wn, wt]
  rw [hk] at hstep
  rw [hstep, show (?[wn, wt] : V) = vecOf [wn, wt] from rfl,
    ctxAfter_useHorn [wn, wt] row_isSemitermSigmaPiLAct_as isSemiformula_isSemitermSigmaPiLAct_c
      (List.forall_mem_cons.mpr ⟨hwn, List.forall_mem_cons.mpr ⟨hwt, List.forall_mem_nil _⟩⟩),
    (inst_isSemitermSigmaPiLAct hwn hwt).2]

lemma ctx_isSemitermVecSigmaPiLAct {Γ wk wn wv : V} (hwk : IsSemiterm LAct 0 wk) (hwn : IsSemiterm LAct 0 wn) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 16 ?[wk, wn, wv]) = insert (neg LAct (tvPiFact wk wn wv)) Γ := by
  subst hWp
  have hk : ((rIdx_isSemitermVecSigmaPiLAct : ℕ) : V) = (16 : V) := by simp [rIdx_isSemitermVecSigmaPiLAct]
  have hstep := mkStep_isSemitermVecSigmaPiLAct (V := V) ?[wk, wn, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wk, wn, wv] : V) = vecOf [wk, wn, wv] from rfl,
    ctxAfter_useHorn [wk, wn, wv] row_isSemitermVecSigmaPiLAct_as isSemiformula_isSemitermVecSigmaPiLAct_c
      (List.forall_mem_cons.mpr ⟨hwk, List.forall_mem_cons.mpr ⟨hwn, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩⟩),
    (inst_isSemitermVecSigmaPiLAct hwk hwn hwv).2]

lemma ctx_isSemiformulaSigmaPi {Γ wn wp : V} (hwn : IsSemiterm LAct 0 wn) (hwp : IsSemiterm LAct 0 wp) :
    ctxAfter Γ (mkStep W 21 ?[wn, wp]) = insert (neg LAct (piFact wn wp)) Γ := by
  subst hWp
  have hk : ((rIdx_isSemiformulaSigmaPi : ℕ) : V) = (21 : V) := by simp [rIdx_isSemiformulaSigmaPi]
  have hstep := mkStep_isSemiformulaSigmaPi (V := V) ?[wn, wp]
  rw [hk] at hstep
  rw [hstep, show (?[wn, wp] : V) = vecOf [wn, wp] from rfl,
    ctxAfter_useHorn [wn, wp] row_isSemiformulaSigmaPi_as isSemiformula_isSemiformulaSigmaPi_c
      (List.forall_mem_cons.mpr ⟨hwn, List.forall_mem_cons.mpr ⟨hwp, List.forall_mem_nil _⟩⟩),
    (inst_isSemiformulaSigmaPi hwn hwp).2]

lemma ctx_isUTermVecSigmaPiLAct {Γ wk wv : V} (hwk : IsSemiterm LAct 0 wk) (hwv : IsSemiterm LAct 0 wv) :
    ctxAfter Γ (mkStep W 39 ?[wk, wv]) = insert (neg LAct (utvPiFact wk wv)) Γ := by
  subst hWp
  have hk : ((rIdx_isUTermVecSigmaPiLAct : ℕ) : V) = (39 : V) := by simp [rIdx_isUTermVecSigmaPiLAct]
  have hstep := mkStep_isUTermVecSigmaPiLAct (V := V) ?[wk, wv]
  rw [hk] at hstep
  rw [hstep, show (?[wk, wv] : V) = vecOf [wk, wv] from rfl,
    ctxAfter_useHorn [wk, wv] row_isUTermVecSigmaPiLAct_as isSemiformula_isUTermVecSigmaPiLAct_c
      (List.forall_mem_cons.mpr ⟨hwk, List.forall_mem_cons.mpr ⟨hwv, List.forall_mem_nil _⟩⟩),
    (inst_isUTermVecSigmaPiLAct hwk hwv).2]

end ctxSteps

/-! ### 0.4 Final contexts of the node lists -/

section nodeCtx

lemma finalCtx_three (Γ S a b c : V) :
    finalCtx Γ (appendV S ?[a, b, c]) = ctxAfter (ctxAfter (ctxAfter (finalCtx Γ S) a) b) c := by
  rw [finalCtx_appendV, finalCtx_cons, finalCtx_cons, finalCtx_single]

lemma finalCtx_six (Γ S a b c d e f : V) :
    finalCtx Γ (appendV S ?[a, b, c, d, e, f]) =
      ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (finalCtx Γ S) a) b) c) d) e) f := by
  rw [finalCtx_appendV, finalCtx_cons, finalCtx_cons, finalCtx_cons, finalCtx_cons, finalCtx_cons, finalCtx_single]

lemma mem_insert_self' {x s : V} : x ∈ insert x s := by simp
lemma mem_insert_of_mem' {x y s : V} (h : x ∈ s) : x ∈ insert y s := by simp [h]
lemma mem_setShift_of_mem {x Γ : V} (h : x ∈ Γ) : shift LAct x ∈ setShift LAct Γ :=
  mem_setShift_iff.mpr ⟨x, h, rfl⟩

end nodeCtx

/-! ### 0.5 Decomposition of a dossier: the node's shape facts and the children's dossiers -/

section decompose

lemma shiftIterV_one (f : V) : shiftIterV f 1 = shift LAct f := by
  rw [show (1 : V) = 0 + 1 by simp, shiftIterV_succ, shiftIterV_zero]
lemma shiftIterV_shift (f i : V) : shiftIterV (shift LAct f) i = shiftIterV f (i + 1) := by
  rw [add_comm, shiftIterV_add, shiftIterV_one]

/-- A fact about `&0` and closed chain numerals/vector references, read off a dossier at offset `i`. -/
lemma dossT_mem {W Γ n t i f : V} (h : DossT W Γ n t i) (hf : f ∈ finalCtx 0 (describeT W n t)) :
    shiftIterV f i ∈ Γ := h f hf
lemma dossF_mem {W Γ n r i f : V} (h : DossF W Γ n r i) (hf : f ∈ finalCtx 0 (describeF W n r)) :
    shiftIterV f i ∈ Γ := h f hf

variable {tbl N : V} (htbl : TableOK tbl N) (hW : WalkTable tbl) {W : V} (hWp : W = walkPieces)
include htbl hW hWp

/-- `#z` at offset `i`: `bvarF &i (cT z)` and `tPiF (cT n) &i`. -/
theorem dossT_bvar {Γ n z i : V} (h : DossT W Γ n (^#z) i) :
    neg LAct (bvarFact (^&i) (cTV z)) ∈ Γ ∧ neg LAct (tPiFact (cTV n) (^&i)) ∈ Γ := by
  have hS := describeT_bvar W n z
  have hctx : finalCtx 0 (describeT W n (^#z)) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx 0 (ltSteps W n z)) (mkStep W 2 ?[cTV z]))
        (mkStep W 3 ?[cTV n, cTV z, ^&0])) (mkStep W 4 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_three]
  have h1 : neg LAct (bvarFact (^&0) (cTV z)) ∈ finalCtx 0 (describeT W n (^#z)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermBvar hWp _)) ?_)
    rw [ctx_qqBvarTotal hWp (cTV_semiterm_LAct 0 _), termShift_cTV]
    exact mem_insert_self'
  have h2 : neg LAct (tPiFact (cTV n) (^&0)) ∈ finalCtx 0 (describeT W n (^#z)) := by
    rw [hctx, ctx_isSemitermSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have e1 := dossT_mem h h1
  have e2 := dossT_mem h h2
  rw [shiftIterV_neg (isFormula_bvarFact (by simp) (cTV_semiterm_LAct 0 _)), shiftIterV_bvarFact (by simp) (cTV_semiterm_LAct 0 _),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e1
  rw [shiftIterV_neg (isFormula_tPiFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_tPiFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  exact ⟨e1, e2⟩

/-- `&x` at offset `i`: `fvarF &i (cT x)` and `tPiF (cT n) &i`. -/
theorem dossT_fvar {Γ n x i : V} (h : DossT W Γ n (^&x) i) :
    neg LAct (fvarFact (^&i) (cTV x)) ∈ Γ ∧ neg LAct (tPiFact (cTV n) (^&i)) ∈ Γ := by
  have hS := describeT_fvar W n x
  have hctx : finalCtx 0 (describeT W n (^&x)) =
      ctxAfter (ctxAfter (ctxAfter 0 (mkStep W 5 ?[cTV x])) (mkStep W 6 ?[cTV n, cTV x, ^&0])) (mkStep W 4 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_cons, finalCtx_cons, finalCtx_single]
  have h1 : neg LAct (fvarFact (^&0) (cTV x)) ∈ finalCtx 0 (describeT W n (^&x)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermFvar hWp _)) ?_)
    rw [ctx_qqFvarTotal hWp (cTV_semiterm_LAct 0 _), termShift_cTV]
    exact mem_insert_self'
  have h2 : neg LAct (tPiFact (cTV n) (^&0)) ∈ finalCtx 0 (describeT W n (^&x)) := by
    rw [hctx, ctx_isSemitermSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have e1 := dossT_mem h h1
  have e2 := dossT_mem h h2
  rw [shiftIterV_neg (isFormula_fvarFact (by simp) (cTV_semiterm_LAct 0 _)), shiftIterV_fvarFact (by simp) (cTV_semiterm_LAct 0 _),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e1
  rw [shiftIterV_neg (isFormula_tPiFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_tPiFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  exact ⟨e1, e2⟩

/-- `func k f v` at offset `i`: `funcF &i (cT k) (cT f) ⟨v⟩`, `tPiF`, `utvPiF (cT k) ⟨v⟩` with
`⟨v⟩ = vRef (i + 1) k`, and the vector's dossier at `i + 1`. -/
theorem dossT_func {Γ n k f v i : V} (hkf : LAct.IsFunc k f) (hv : IsSemitermVec LAct k n v)
    (h : DossT W Γ n (^func k f v) i) :
    neg LAct (funcFact (^&i) (cTV k) (cTV f) (vRef (i + 1) k)) ∈ Γ ∧ neg LAct (tPiFact (cTV n) (^&i)) ∈ Γ ∧
    neg LAct (utvPiFact (cTV k) (vRef (i + 1) k)) ∈ Γ ∧ DossV W Γ n k v k (i + 1) := by
  have hS := describeT_func W n hkf hv.isUTerm
  set Sv := π₂ (descriptionsAux W n (descTVec W n k v) k) with hSv
  have hctx : finalCtx 0 (describeT W n (^func k f v)) =
      ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (finalCtx 0 Sv) (mkStep W (funcRow k f) 0))
        (mkStep W 7 ?[cTV k, cTV f, vRef 0 k])) (mkStep W 8 ?[cTV n, cTV k, cTV f, vRef 1 k, ^&0]))
        (mkStep W 4 ?[cTV n, ^&0])) (mkStep W 38 ?[cTV k, cTV n, vRef 1 k])) (mkStep W 39 ?[cTV k, vRef 1 k]) := by
    rw [hS, finalCtx_six]
  have hr0 : IsSemiterm LAct 0 (vRef 0 k) := isSemiterm_vRef _ _
  have hr1 : IsSemiterm LAct 0 (vRef 1 k) := isSemiterm_vRef _ _
  have h1 : neg LAct (funcFact (^&0) (cTV k) (cTV f) (vRef 1 k)) ∈ finalCtx 0 (describeT W n (^func k f v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermFunc hWp _)) ?_)))
    rw [ctx_qqFuncTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0, termShift_cTV, termShift_cTV,
      termShift_vRef, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (tPiFact (cTV n) (^&0)) ∈ finalCtx 0 (describeT W n (^func k f v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _)) ?_)
    rw [ctx_isSemitermSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have h3 : neg LAct (utvPiFact (cTV k) (vRef 1 k)) ∈ finalCtx 0 (describeT W n (^func k f v)) := by
    rw [hctx, ctx_isUTermVecSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) hr1]
    exact mem_insert_self'
  have h4 : ∀ g ∈ finalCtx 0 Sv, shift LAct g ∈ finalCtx 0 (describeT W n (^func k f v)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermFunc hWp _)) ?_)))
    rw [ctx_qqFuncTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0]
    exact mem_insert_of_mem' (mem_setShift_of_mem (mem_ctxAfter_of_noShift (Or.inl (tag_funcRow hWp k f _)) hg))
  have e1 := dossT_mem h h1
  have e2 := dossT_mem h h2
  have e3 := dossT_mem h h3
  rw [shiftIterV_neg (isFormula_funcFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1),
    shiftIterV_funcFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_fvar, termShiftIterV_cTV, termShiftIterV_cTV, termShiftIterV_vRef, zero_add, add_comm 1 i] at e1
  rw [shiftIterV_neg (isFormula_tPiFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_tPiFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  rw [shiftIterV_neg (isFormula_utvPiFact (cTV_semiterm_LAct 0 _) hr1), shiftIterV_utvPiFact (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_cTV, termShiftIterV_vRef, add_comm 1 i] at e3
  refine ⟨e1, e2, e3, ?_⟩
  intro g hg
  have := dossT_mem h (h4 g hg)
  rwa [shiftIterV_shift] at this

/-- The vector walk of `j + 1` entries at offset `i`: the entry `t := v.[k − (j+1)]` at `i + 1` (with
`ct := descCountT t` eigenvariables), the tail vector at `i + 1 + ct`, and the node's facts
`adjF &i &(i+1) (vRef (i + 1 + ct) j)`, `tvPiF (cT (j+1)) (cT n) &i`. -/
theorem dossV_succ {Γ n k v j i : V} (hv : IsSemitermVec LAct k n v) (hj : j + 1 ≤ k)
    (h : DossV W Γ n k v (j + 1) i) :
    neg LAct (adjFact (^&i) (^&(i + 1)) (vRef (i + 1 + descCountT W n v.[k - (j + 1)]) j)) ∈ Γ ∧
    neg LAct (tvPiFact (cTV (j + 1)) (cTV n) (^&i)) ∈ Γ ∧
    DossT W Γ n v.[k - (j + 1)] (i + 1) ∧
    DossV W Γ n k v j (i + 1 + descCountT W n v.[k - (j + 1)]) := by
  have hvlen : len v = k := hv.lh
  have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hj
  have hi : k - (j + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
  have ht : IsSemiterm LAct n v.[k - (j + 1)] := hv.nth hi
  have hnth : nthFromEnd (descTVec W n k v) j = descT W n v.[k - (j + 1)] := by
    rw [nthFromEnd_eq (a := k - (j + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hj]),
      nth_descTVec W n hv.isUTerm hi]
  set t := v.[k - (j + 1)] with htdef
  set ct := descCountT W n t with hct
  set Sv := π₂ (descriptionsAux W n (descTVec W n k v) j) with hSv
  have hS : π₂ (descriptionsAux W n (descTVec W n k v) (j + 1)) =
      appendV Sv (appendV (describeT W n t)
        ?[mkStep W 17 ?[^&0, vRef ct j], mkStep W 18 ?[cTV j, cTV n, vRef (ct + 1) j, ^&1, ^&0],
          mkStep W 16 ?[cTV (j + 1), cTV n, ^&0]]) := by
    rw [descriptionsAux_succ, hnth, adjNode, pi₂_pair]; rfl
  have hctx : finalCtx 0 (π₂ (descriptionsAux W n (descTVec W n k v) (j + 1))) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx 0 Sv) (describeT W n t)) (mkStep W 17 ?[^&0, vRef ct j]))
        (mkStep W 18 ?[cTV j, cTV n, vRef (ct + 1) j, ^&1, ^&0])) (mkStep W 16 ?[cTV (j + 1), cTV n, ^&0]) := by
    rw [hS, finalCtx_appendV, finalCtx_three]
  -- the term walk's facts (from the empty context)
  obtain ⟨_, hndT, hshT, _, _⟩ := describeT_ok htbl hW (n := n) (t := t) ht (E := 2 * n + 2 * termLen LAct t + 8) le_rfl
    (Γ := 0) IsFormulaSet.empty
  rw [← hWp] at hndT hshT
  have hr : IsSemiterm LAct 0 (vRef ct j) := isSemiterm_vRef _ _
  have h1 : neg LAct (adjFact (^&0) (^&1) (vRef (ct + 1) j)) ∈ finalCtx 0 (π₂ (descriptionsAux W n (descTVec W n k v) (j + 1))) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermVecAdjoin hWp _)) ?_)
    rw [ctx_adjoinTotal hWp (by simp) hr, termShift_fvar, zero_add, termShift_vRef]
    exact mem_insert_self'
  have h2 : neg LAct (tvPiFact (cTV (j + 1)) (cTV n) (^&0)) ∈ finalCtx 0 (π₂ (descriptionsAux W n (descTVec W n k v) (j + 1))) := by
    rw [hctx, ctx_isSemitermVecSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have hlift : ∀ g ∈ finalCtx (finalCtx 0 Sv) (describeT W n t),
      shift LAct g ∈ finalCtx 0 (π₂ (descriptionsAux W n (descTVec W n k v) (j + 1))) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemitermVecAdjoin hWp _)) ?_)
    rw [ctx_adjoinTotal hWp (by simp) hr]
    exact mem_insert_of_mem' (mem_setShift_of_mem hg)
  have e1 := h _ h1
  have e2 := h _ h2
  rw [shiftIterV_neg (isFormula_adjFact (by simp) (by simp) (isSemiterm_vRef _ _)),
    shiftIterV_adjFact (by simp) (by simp) (isSemiterm_vRef _ _), termShiftIterV_fvar, termShiftIterV_fvar,
    termShiftIterV_vRef, zero_add, add_comm 1 i, show ct + 1 + i = i + 1 + ct by ring] at e1
  rw [shiftIterV_neg (isFormula_tvPiFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (by simp)),
    shiftIterV_tvPiFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_cTV, termShiftIterV_cTV, termShiftIterV_fvar, zero_add] at e2
  refine ⟨e1, e2, ?_, ?_⟩
  · intro g hg
    have hg' : g ∈ finalCtx (finalCtx 0 Sv) (describeT W n t) :=
      finalCtx_mono hndT (fun x hx ↦ by simp at hx) hg
    have := h _ (hlift g hg')
    rwa [shiftIterV_shift] at this
  · intro g hg
    have hg' : shiftIterV g ct ∈ finalCtx (finalCtx 0 Sv) (describeT W n t) := by
      have := mem_finalCtx_of_mem hndT hg
      rwa [hshT] at this
    have := h _ (hlift _ hg')
    rw [shiftIterV_shift, ← shiftIterV_add] at this
    rwa [show i + 1 + ct = ct + (i + 1) by ring]

/-! #### The formula nodes -/

theorem dossF_verum {Γ n i : V} (h : DossF W Γ n ^⊤ i) :
    neg LAct (verumFact (^&i)) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ := by
  have hctx : finalCtx 0 (describeF W n ^⊤) =
      ctxAfter (ctxAfter (ctxAfter 0 (mkStep W 19 0)) (mkStep W 20 ?[cTV n, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [describeF, descFw_verum, constNode, pi₂_pair, finalCtx_cons, finalCtx_cons, finalCtx_single]
  have h1 : neg LAct (verumFact (^&0)) ∈ finalCtx 0 (describeF W n ^⊤) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaVerum hWp _)) ?_)
    rw [ctx_qqVerumTotal hWp]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n ^⊤) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_verumFact (by simp)), shiftIterV_verumFact (by simp), termShiftIterV_fvar, zero_add] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  exact ⟨e1, e2⟩

theorem dossF_falsum {Γ n i : V} (h : DossF W Γ n ^⊥ i) :
    neg LAct (falsumFact (^&i)) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ := by
  have hctx : finalCtx 0 (describeF W n ^⊥) =
      ctxAfter (ctxAfter (ctxAfter 0 (mkStep W 22 0)) (mkStep W 23 ?[cTV n, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [describeF, descFw_falsum, constNode, pi₂_pair, finalCtx_cons, finalCtx_cons, finalCtx_single]
  have h1 : neg LAct (falsumFact (^&0)) ∈ finalCtx 0 (describeF W n ^⊥) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaFalsum hWp _)) ?_)
    rw [ctx_qqFalsumTotal hWp]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n ^⊥) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_falsumFact (by simp)), shiftIterV_falsumFact (by simp), termShiftIterV_fvar, zero_add] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  exact ⟨e1, e2⟩

/-- The NoDrop/shift count of a walk from the empty context. -/
lemma describeF_noDrop_shifts {n r : V} (hr : IsSemiformula LAct n r) :
    NoDrop (describeF W n r) ∧ shiftsV (describeF W n r) = descCountF W n r := by
  obtain ⟨_, hnd, hsh, _, _⟩ := describeF_ok htbl hW hr (E := 2 * n + 2 * formulaLen LAct r + 8) le_rfl (Γ := 0) IsFormulaSet.empty
  rw [← hWp] at hnd hsh
  exact ⟨hnd, hsh⟩

/-- A binary node `p ⋏ q` / `p ⋎ q` at offset `i`: `q` at `i + 1`, `p` at `i + cq + 1`, the shape fact
about `&i`, `&(i + cq + 1)`, `&(i + 1)`, and `piF (cT n) &i`. -/
theorem dossF_and {Γ n p q i : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q)
    (h : DossF W Γ n (p ^⋏ q) i) :
    neg LAct (andFact (^&i) (^&(i + descCountF W n q + 1)) (^&(i + 1))) ∈ Γ ∧
    neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧ DossF W Γ n q (i + 1) ∧ DossF W Γ n p (i + descCountF W n q + 1) := by
  set cq := descCountF W n q with hcq
  have hS : describeF W n (p ^⋏ q) = appendV (describeF W n p) (appendV (describeF W n q)
      ?[mkStep W 24 ?[^&cq, ^&0], mkStep W 25 ?[cTV n, ^&(cq + 1), ^&1, ^&0], mkStep W 21 ?[cTV n, ^&0]]) := by
    rw [describeF, descFw_and W n hp hq, binNode, pi₂_pair]; rfl
  have hctx : finalCtx 0 (describeF W n (p ^⋏ q)) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q)) (mkStep W 24 ?[^&cq, ^&0]))
        (mkStep W 25 ?[cTV n, ^&(cq + 1), ^&1, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_appendV, finalCtx_three]
  obtain ⟨hndq, hshq⟩ := describeF_noDrop_shifts htbl hW hWp hq
  have h1 : neg LAct (andFact (^&0) (^&(cq + 1)) (^&1)) ∈ finalCtx 0 (describeF W n (p ^⋏ q)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaAnd hWp _)) ?_)
    rw [ctx_qqAndTotal hWp (by simp) (by simp), termShift_fvar, termShift_fvar, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (p ^⋏ q)) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have hlift : ∀ g ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q),
      shift LAct g ∈ finalCtx 0 (describeF W n (p ^⋏ q)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaAnd hWp _)) ?_)
    rw [ctx_qqAndTotal hWp (by simp) (by simp)]
    exact mem_insert_of_mem' (mem_setShift_of_mem hg)
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_andFact (by simp) (by simp) (by simp)), shiftIterV_andFact (by simp) (by simp) (by simp),
    termShiftIterV_fvar, termShiftIterV_fvar, termShiftIterV_fvar, zero_add, add_comm 1 i,
    show cq + 1 + i = i + cq + 1 by ring] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  refine ⟨e1, e2, ?_, ?_⟩
  · intro g hg
    have hg' : g ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q) :=
      finalCtx_mono hndq (fun x hx ↦ by simp at hx) hg
    have := dossF_mem h (hlift g hg')
    rwa [shiftIterV_shift] at this
  · intro g hg
    have hg' : shiftIterV g cq ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q) := by
      have := mem_finalCtx_of_mem hndq hg
      rwa [hshq] at this
    have := dossF_mem h (hlift _ hg')
    rw [shiftIterV_shift, ← shiftIterV_add] at this
    rwa [show i + cq + 1 = cq + (i + 1) by ring]

theorem dossF_or {Γ n p q i : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q)
    (h : DossF W Γ n (p ^⋎ q) i) :
    neg LAct (orFact (^&i) (^&(i + descCountF W n q + 1)) (^&(i + 1))) ∈ Γ ∧
    neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧ DossF W Γ n q (i + 1) ∧ DossF W Γ n p (i + descCountF W n q + 1) := by
  set cq := descCountF W n q with hcq
  have hS : describeF W n (p ^⋎ q) = appendV (describeF W n p) (appendV (describeF W n q)
      ?[mkStep W 26 ?[^&cq, ^&0], mkStep W 27 ?[cTV n, ^&(cq + 1), ^&1, ^&0], mkStep W 21 ?[cTV n, ^&0]]) := by
    rw [describeF, descFw_or W n hp hq, binNode, pi₂_pair]; rfl
  have hctx : finalCtx 0 (describeF W n (p ^⋎ q)) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q)) (mkStep W 26 ?[^&cq, ^&0]))
        (mkStep W 27 ?[cTV n, ^&(cq + 1), ^&1, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_appendV, finalCtx_three]
  obtain ⟨hndq, hshq⟩ := describeF_noDrop_shifts htbl hW hWp hq
  have h1 : neg LAct (orFact (^&0) (^&(cq + 1)) (^&1)) ∈ finalCtx 0 (describeF W n (p ^⋎ q)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaOr hWp _)) ?_)
    rw [ctx_qqOrTotal hWp (by simp) (by simp), termShift_fvar, termShift_fvar, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (p ^⋎ q)) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have hlift : ∀ g ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q),
      shift LAct g ∈ finalCtx 0 (describeF W n (p ^⋎ q)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaOr hWp _)) ?_)
    rw [ctx_qqOrTotal hWp (by simp) (by simp)]
    exact mem_insert_of_mem' (mem_setShift_of_mem hg)
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_orFact (by simp) (by simp) (by simp)), shiftIterV_orFact (by simp) (by simp) (by simp),
    termShiftIterV_fvar, termShiftIterV_fvar, termShiftIterV_fvar, zero_add, add_comm 1 i,
    show cq + 1 + i = i + cq + 1 by ring] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  refine ⟨e1, e2, ?_, ?_⟩
  · intro g hg
    have hg' : g ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q) :=
      finalCtx_mono hndq (fun x hx ↦ by simp at hx) hg
    have := dossF_mem h (hlift g hg')
    rwa [shiftIterV_shift] at this
  · intro g hg
    have hg' : shiftIterV g cq ∈ finalCtx (finalCtx 0 (describeF W n p)) (describeF W n q) := by
      have := mem_finalCtx_of_mem hndq hg
      rwa [hshq] at this
    have := dossF_mem h (hlift _ hg')
    rw [shiftIterV_shift, ← shiftIterV_add] at this
    rwa [show i + cq + 1 = cq + (i + 1) by ring]

/-- A quantifier node at offset `i`: the body (arity `n + 1`) at `i + 1`. -/
theorem dossF_all {Γ n p i : V} (hp : IsSemiformula LAct (n + 1) p) (h : DossF W Γ n (^∀ p) i) :
    neg LAct (allFact (^&i) (^&(i + 1))) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧ DossF W Γ (n + 1) p (i + 1) := by
  have hS : describeF W n (^∀ p) = appendV (describeF W (n + 1) p)
      ?[mkStep W 28 ?[^&0], mkStep W 29 ?[cTV n, ^&1, ^&0], mkStep W 21 ?[cTV n, ^&0]] := by
    rw [describeF, descFw_all W n hp, quantNode, pi₂_pair]; rfl
  have hctx : finalCtx 0 (describeF W n (^∀ p)) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx 0 (describeF W (n + 1) p)) (mkStep W 28 ?[^&0]))
        (mkStep W 29 ?[cTV n, ^&1, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_three]
  have h1 : neg LAct (allFact (^&0) (^&1)) ∈ finalCtx 0 (describeF W n (^∀ p)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaAll hWp _)) ?_)
    rw [ctx_qqAllTotal hWp (by simp), termShift_fvar, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (^∀ p)) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have hlift : ∀ g ∈ finalCtx 0 (describeF W (n + 1) p), shift LAct g ∈ finalCtx 0 (describeF W n (^∀ p)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaAll hWp _)) ?_)
    rw [ctx_qqAllTotal hWp (by simp)]
    exact mem_insert_of_mem' (mem_setShift_of_mem hg)
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_allFact (by simp) (by simp)), shiftIterV_allFact (by simp) (by simp),
    termShiftIterV_fvar, termShiftIterV_fvar, zero_add, add_comm 1 i] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  refine ⟨e1, e2, ?_⟩
  intro g hg
  have := dossF_mem h (hlift g hg)
  rwa [shiftIterV_shift] at this

theorem dossF_exs {Γ n p i : V} (hp : IsSemiformula LAct (n + 1) p) (h : DossF W Γ n (^∃ p) i) :
    neg LAct (exsFact (^&i) (^&(i + 1))) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧ DossF W Γ (n + 1) p (i + 1) := by
  have hS : describeF W n (^∃ p) = appendV (describeF W (n + 1) p)
      ?[mkStep W 30 ?[^&0], mkStep W 31 ?[cTV n, ^&1, ^&0], mkStep W 21 ?[cTV n, ^&0]] := by
    rw [describeF, descFw_exs W n hp, quantNode, pi₂_pair]; rfl
  have hctx : finalCtx 0 (describeF W n (^∃ p)) =
      ctxAfter (ctxAfter (ctxAfter (finalCtx 0 (describeF W (n + 1) p)) (mkStep W 30 ?[^&0]))
        (mkStep W 31 ?[cTV n, ^&1, ^&0])) (mkStep W 21 ?[cTV n, ^&0]) := by
    rw [hS, finalCtx_three]
  have h1 : neg LAct (exsFact (^&0) (^&1)) ∈ finalCtx 0 (describeF W n (^∃ p)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaExs hWp _)) ?_)
    rw [ctx_qqExsTotal hWp (by simp), termShift_fvar, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (^∃ p)) := by
    rw [hctx, ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have hlift : ∀ g ∈ finalCtx 0 (describeF W (n + 1) p), shift LAct g ∈ finalCtx 0 (describeF W n (^∃ p)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaExs hWp _)) ?_)
    rw [ctx_qqExsTotal hWp (by simp)]
    exact mem_insert_of_mem' (mem_setShift_of_mem hg)
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  rw [shiftIterV_neg (isFormula_exsFact (by simp) (by simp)), shiftIterV_exsFact (by simp) (by simp),
    termShiftIterV_fvar, termShiftIterV_fvar, zero_add, add_comm 1 i] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  refine ⟨e1, e2, ?_⟩
  intro g hg
  have := dossF_mem h (hlift g hg)
  rwa [shiftIterV_shift] at this

/-- An atom at offset `i`: `relF &i (cT k) (cT R) ⟨v⟩`, `piF`, `utvPiF (cT k) ⟨v⟩` with `⟨v⟩ = vRef (i + 1) k`,
and the vector's dossier at `i + 1`. -/
theorem dossF_rel {Γ n k R v i : V} (hkR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v)
    (h : DossF W Γ n (^rel k R v) i) :
    neg LAct (relFact (^&i) (cTV k) (cTV R) (vRef (i + 1) k)) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧
    neg LAct (utvPiFact (cTV k) (vRef (i + 1) k)) ∈ Γ ∧ DossV W Γ n k v k (i + 1) := by
  set Sv := π₂ (descriptionsAux W n (descTVec W n k v) k) with hSv
  have hS : describeF W n (^rel k R v) = appendV Sv
      ?[mkStep W (relRow R) 0, mkStep W 32 ?[cTV k, cTV R, vRef 0 k], mkStep W 33 ?[cTV n, cTV k, cTV R, vRef 1 k, ^&0],
        mkStep W 21 ?[cTV n, ^&0], mkStep W 38 ?[cTV k, cTV n, vRef 1 k], mkStep W 39 ?[cTV k, vRef 1 k]] := by
    rw [describeF, descFw_rel W n hkR hv, atomNode, pi₂_pair]
  have hctx : finalCtx 0 (describeF W n (^rel k R v)) =
      ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (finalCtx 0 Sv) (mkStep W (relRow R) 0))
        (mkStep W 32 ?[cTV k, cTV R, vRef 0 k])) (mkStep W 33 ?[cTV n, cTV k, cTV R, vRef 1 k, ^&0]))
        (mkStep W 21 ?[cTV n, ^&0])) (mkStep W 38 ?[cTV k, cTV n, vRef 1 k])) (mkStep W 39 ?[cTV k, vRef 1 k]) := by
    rw [hS, finalCtx_six]
  have hr0 : IsSemiterm LAct 0 (vRef 0 k) := isSemiterm_vRef _ _
  have hr1 : IsSemiterm LAct 0 (vRef 1 k) := isSemiterm_vRef _ _
  have h1 : neg LAct (relFact (^&0) (cTV k) (cTV R) (vRef 1 k)) ∈ finalCtx 0 (describeF W n (^rel k R v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaRel hWp _)) ?_)))
    rw [ctx_qqRelTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0, termShift_cTV, termShift_cTV,
      termShift_vRef, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (^rel k R v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _)) ?_)
    rw [ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have h3 : neg LAct (utvPiFact (cTV k) (vRef 1 k)) ∈ finalCtx 0 (describeF W n (^rel k R v)) := by
    rw [hctx, ctx_isUTermVecSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) hr1]
    exact mem_insert_self'
  have h4 : ∀ g ∈ finalCtx 0 Sv, shift LAct g ∈ finalCtx 0 (describeF W n (^rel k R v)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaRel hWp _)) ?_)))
    rw [ctx_qqRelTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0]
    exact mem_insert_of_mem' (mem_setShift_of_mem (mem_ctxAfter_of_noShift (Or.inl (tag_relRow hWp R _)) hg))
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  have e3 := dossF_mem h h3
  rw [shiftIterV_neg (isFormula_relFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1),
    shiftIterV_relFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_fvar, termShiftIterV_cTV, termShiftIterV_cTV, termShiftIterV_vRef, zero_add, add_comm 1 i] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  rw [shiftIterV_neg (isFormula_utvPiFact (cTV_semiterm_LAct 0 _) hr1), shiftIterV_utvPiFact (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_cTV, termShiftIterV_vRef, add_comm 1 i] at e3
  refine ⟨e1, e2, e3, ?_⟩
  intro g hg
  have := dossF_mem h (h4 g hg)
  rwa [shiftIterV_shift] at this

theorem dossF_nrel {Γ n k R v i : V} (hkR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v)
    (h : DossF W Γ n (^nrel k R v) i) :
    neg LAct (nrelFact (^&i) (cTV k) (cTV R) (vRef (i + 1) k)) ∈ Γ ∧ neg LAct (piFact (cTV n) (^&i)) ∈ Γ ∧
    neg LAct (utvPiFact (cTV k) (vRef (i + 1) k)) ∈ Γ ∧ DossV W Γ n k v k (i + 1) := by
  set Sv := π₂ (descriptionsAux W n (descTVec W n k v) k) with hSv
  have hS : describeF W n (^nrel k R v) = appendV Sv
      ?[mkStep W (relRow R) 0, mkStep W 34 ?[cTV k, cTV R, vRef 0 k], mkStep W 35 ?[cTV n, cTV k, cTV R, vRef 1 k, ^&0],
        mkStep W 21 ?[cTV n, ^&0], mkStep W 38 ?[cTV k, cTV n, vRef 1 k], mkStep W 39 ?[cTV k, vRef 1 k]] := by
    rw [describeF, descFw_nrel W n hkR hv, atomNode, pi₂_pair]
  have hctx : finalCtx 0 (describeF W n (^nrel k R v)) =
      ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (ctxAfter (finalCtx 0 Sv) (mkStep W (relRow R) 0))
        (mkStep W 34 ?[cTV k, cTV R, vRef 0 k])) (mkStep W 35 ?[cTV n, cTV k, cTV R, vRef 1 k, ^&0]))
        (mkStep W 21 ?[cTV n, ^&0])) (mkStep W 38 ?[cTV k, cTV n, vRef 1 k])) (mkStep W 39 ?[cTV k, vRef 1 k]) := by
    rw [hS, finalCtx_six]
  have hr0 : IsSemiterm LAct 0 (vRef 0 k) := isSemiterm_vRef _ _
  have hr1 : IsSemiterm LAct 0 (vRef 1 k) := isSemiterm_vRef _ _
  have h1 : neg LAct (nrelFact (^&0) (cTV k) (cTV R) (vRef 1 k)) ∈ finalCtx 0 (describeF W n (^nrel k R v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaNRel hWp _)) ?_)))
    rw [ctx_qqNRelTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0, termShift_cTV, termShift_cTV,
      termShift_vRef, zero_add]
    exact mem_insert_self'
  have h2 : neg LAct (piFact (cTV n) (^&0)) ∈ finalCtx 0 (describeF W n (^nrel k R v)) := by
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _)) ?_)
    rw [ctx_isSemiformulaSigmaPi hWp (cTV_semiterm_LAct 0 _) (by simp)]
    exact mem_insert_self'
  have h3 : neg LAct (utvPiFact (cTV k) (vRef 1 k)) ∈ finalCtx 0 (describeF W n (^nrel k R v)) := by
    rw [hctx, ctx_isUTermVecSigmaPiLAct hWp (cTV_semiterm_LAct 0 _) hr1]
    exact mem_insert_self'
  have h4 : ∀ g ∈ finalCtx 0 Sv, shift LAct g ∈ finalCtx 0 (describeF W n (^nrel k R v)) := by
    intro g hg
    rw [hctx]
    refine mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecSigmaPiLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isUTermVecOfSemitermVecLAct hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaSigmaPi hWp _))
      (mem_ctxAfter_of_noShift (Or.inl (tag_isSemiformulaNRel hWp _)) ?_)))
    rw [ctx_qqNRelTotal hWp (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr0]
    exact mem_insert_of_mem' (mem_setShift_of_mem (mem_ctxAfter_of_noShift (Or.inl (tag_relRow hWp R _)) hg))
  have e1 := dossF_mem h h1
  have e2 := dossF_mem h h2
  have e3 := dossF_mem h h3
  rw [shiftIterV_neg (isFormula_nrelFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1),
    shiftIterV_nrelFact (by simp) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_fvar, termShiftIterV_cTV, termShiftIterV_cTV, termShiftIterV_vRef, zero_add, add_comm 1 i] at e1
  rw [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at e2
  rw [shiftIterV_neg (isFormula_utvPiFact (cTV_semiterm_LAct 0 _) hr1), shiftIterV_utvPiFact (cTV_semiterm_LAct 0 _) hr1,
    termShiftIterV_cTV, termShiftIterV_vRef, add_comm 1 i] at e3
  refine ⟨e1, e2, e3, ?_⟩
  intro g hg
  have := dossF_mem h (h4 g hg)
  rwa [shiftIterV_shift] at this

end decompose

/-! ## Part 1 — the term-level certification pass (shift `ν = 2` / identification otherwise)

A pass is SHIFT-FREE: a list of Horn steps (tags `0`) over two dossiers in context — the source
object's (top `&i`) and the derived object's (top `&j`), both in walk layout — certifying at each node
that the derived node is the image of the source node (`tshFact &j &i` for `ν = 2`, `eqFactB &i &j`
for every other `ν` — the IDENTIFICATION pass, used at `ν = 0` and, by the formula pass's `neg`
family, at `ν = 1`: `neg` changes no term, but the image's atoms were walked afresh, so their
vectors must be identified with the source's; `tshvFact`/`eqFactB` at the vector level). The indices of the two trees run in parallel: the
child at walk offset `o` of the source sits at `&(i + o)`, the corresponding child of the derived
object at `&(j + o)` (the images of `neg`/`shift`/identity have the walk's shape, `descCountT_termShift`).
-/

section termPass

/-- The row of a leaf certificate: `termShiftBvarCert/termShiftFvarCert` (`ν = 2`), `eqOfBvar/eqOfFvar` (else:
the identification pass, `ν = 0` or `ν = 1`). -/
noncomputable def tLeafRow (ν kind : V) : V :=
  if ν = 2 then (if kind = 0 then 118 else 119) else (if kind = 0 then 124 else 125)

def tLeafRowDef : 𝚺₀.Semisentence 3 := .mkSigma
  “y ν kind. (ν = 2 → ((kind = 0 → y = 118) ∧ (kind ≠ 0 → y = 119))) ∧ (ν ≠ 2 → ((kind = 0 → y = 124) ∧ (kind ≠ 0 → y = 125)))”

instance tLeafRow_defined : 𝚺₀-Function₂ (tLeafRow : V → V → V) via tLeafRowDef := .mk fun v ↦ by
  simp [tLeafRowDef, tLeafRow, numeral_eq_natCast]
  by_cases hν : v 1 = 2 <;> by_cases hk : v 2 = 0 <;> simp [hν, hk]

/-- The leaf certificate `[row [cT z, &i, &j]]`. -/
noncomputable def tLeafSteps (W ν kind z i j : V) : V := ?[mkStep W (tLeafRow ν kind) ?[cTV z, ^&i, ^&j]]

noncomputable def tLeafStepsDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y W ν kind z i j. ∃ ρ, !tLeafRowDef ρ ν kind ∧ ∃ cz, !cTVGraph cz z ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧
    ∃ e₀, !mkVec₂Def e₀ fi fj ∧ ∃ e, !adjoinDef e cz e₀ ∧ ∃ s, !mkStepDef s W ρ e ∧ !mkVec₁Def y s”

instance tLeafSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ tLeafSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) tLeafStepsDef := .mk
  fun v ↦ by simp [tLeafStepsDef, tLeafSteps, numeral_eq_natCast, tLeafRow_defined.iff, cTV.defined.iff, mkStep_defined.iff]

/-- The function-node certificate after the vector pass `yv`: the closed symbol row, then
`eqOfFunc`/`termShiftFuncCert [&i, cT k, cT f, ⟨v⟩ᵢ, ⟨v⟩ⱼ, &j]`. -/
noncomputable def tFuncSteps (W ν k f i j yv : V) : V :=
  appendV yv ?[mkStep W (funcRow k f) 0,
    mkStep W (if ν = 2 then 120 else 126) ?[^&i, cTV k, cTV f, vRef (i + 1) k, vRef (j + 1) k, ^&j]]

noncomputable def tFuncRow (ν : V) : V := if ν = 2 then 120 else 126
def tFuncRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y ν. (ν = 2 → y = 120) ∧ (ν ≠ 2 → y = 126)”
instance tFuncRow_defined : 𝚺₀-Function₁ (tFuncRow : V → V) via tFuncRowDef := .mk fun v ↦ by
  simp [tFuncRowDef, tFuncRow, numeral_eq_natCast]
  by_cases hν : v 1 = 2 <;> simp [hν]

lemma tFuncSteps_eq (W ν k f i j yv : V) : tFuncSteps W ν k f i j yv =
    appendV yv ?[mkStep W (funcRow k f) 0, mkStep W (tFuncRow ν) ?[^&i, cTV k, cTV f, vRef (i + 1) k, vRef (j + 1) k, ^&j]] := rfl

noncomputable def tFuncStepsDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W ν k f i j yv. ∃ ρ₁, !funcRowDef ρ₁ k f ∧ ∃ s₁, !mkStepDef s₁ W ρ₁ 0 ∧ ∃ ρ₂, !tFuncRowDef ρ₂ ν ∧
    ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ ck, !cTVGraph ck k ∧ ∃ cf, !cTVGraph cf f ∧
    ∃ ri, !vRefDef ri (i + 1) k ∧ ∃ rj, !vRefDef rj (j + 1) k ∧
    ∃ e₀, !mkVec₂Def e₀ rj fj ∧ ∃ e₁, !adjoinDef e₁ ri e₀ ∧ ∃ e₂, !adjoinDef e₂ cf e₁ ∧ ∃ e₃, !adjoinDef e₃ ck e₂ ∧
    ∃ e, !adjoinDef e fi e₃ ∧ ∃ s₂, !mkStepDef s₂ W ρ₂ e ∧ ∃ l, !mkVec₂Def l s₁ s₂ ∧ !appendVDef y yv l”

instance tFuncSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ tFuncSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) tFuncStepsDef := .mk
  fun v ↦ by
    simp [tFuncStepsDef, tFuncSteps_eq, numeral_eq_natCast, funcRow_defined.iff, tFuncRow_defined.iff, cTV.defined.iff,
      mkStep_defined.iff, vRef_defined.iff, appendV_defined.iff]

/-- The empty vector's certificate: `eqRefl [𝟎]` / `tshvNilCert [𝟎]`. -/
noncomputable def vNilRow (ν : V) : V := if ν = 2 then 116 else 121
def vNilRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y ν. (ν = 2 → y = 116) ∧ (ν ≠ 2 → y = 121)”
instance vNilRow_defined : 𝚺₀-Function₁ (vNilRow : V → V) via vNilRowDef := .mk fun v ↦ by
  simp [vNilRowDef, vNilRow, numeral_eq_natCast]
  by_cases hν : v 1 = 2 <;> simp [hν]

noncomputable def vNilSteps (W ν : V) : V := ?[mkStep W (vNilRow ν) ?[(𝟎 : V)]]
noncomputable def vNilStepsDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y W ν. ∃ ρ, !vNilRowDef ρ ν ∧ ∃ e, !mkVec₁Def e ↑Arithmetic.zero ∧ ∃ s, !mkStepDef s W ρ e ∧ !mkVec₁Def y s”
instance vNilSteps_defined : 𝚺₁-Function₂ (vNilSteps : V → V → V) via vNilStepsDef := .mk
  fun v ↦ by simp [vNilStepsDef, vNilSteps, numeral_eq_natCast, vNilRow_defined.iff, mkStep_defined.iff]

/-- The witnesses of the adjoin certificate at a vector node with `m` tail entries and the entry's count `ct`:
`tshvAdjCert [cT n, cT m, ⟨tail⟩ᵢ, &i, &(i+1), &(j+1), ⟨tail⟩ⱼ, &j]` (`ν = 2`), else
`eqOfAdj [&(i+1), ⟨tail⟩ᵢ, &i, &(j+1), ⟨tail⟩ⱼ, &j]`, with `⟨tail⟩ᵢ = vRef (i + 1 + ct) m`. -/
noncomputable def vAdjWits (ν n m ct i j : V) : V :=
  if ν = 2 then ?[cTV n, cTV m, vRef (i + 1 + ct) m, ^&i, ^&(i + 1), ^&(j + 1), vRef (j + 1 + ct) m, ^&j]
  else ?[^&(i + 1), vRef (i + 1 + ct) m, ^&i, ^&(j + 1), vRef (j + 1 + ct) m, ^&j]

noncomputable def vAdjWitsDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y ν n m ct i j. ∃ fi, !qqFvarDef fi i ∧ ∃ fi', !qqFvarDef fi' (i + 1) ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ fj', !qqFvarDef fj' (j + 1) ∧
    ∃ ri, !vRefDef ri (i + 1 + ct) m ∧ ∃ rj, !vRefDef rj (j + 1 + ct) m ∧ ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m ∧
    ∃ a₀, !mkVec₂Def a₀ rj fj ∧ ∃ a₁, !adjoinDef a₁ fj' a₀ ∧ ∃ a₂, !adjoinDef a₂ fi a₁ ∧ ∃ a₃, !adjoinDef a₃ ri a₂ ∧ ∃ a, !adjoinDef a fi' a₃ ∧
    ∃ b₀, !mkVec₂Def b₀ rj fj ∧ ∃ b₁, !adjoinDef b₁ fj' b₀ ∧ ∃ b₂, !adjoinDef b₂ fi' b₁ ∧ ∃ b₃, !adjoinDef b₃ fi b₂ ∧
    ∃ b₄, !adjoinDef b₄ ri b₃ ∧ ∃ b₅, !adjoinDef b₅ cm b₄ ∧ ∃ b, !adjoinDef b cn b₅ ∧
    ((ν = 2 → y = b) ∧ (ν ≠ 2 → y = a))”

instance vAdjWits_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ vAdjWits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) vAdjWitsDef := .mk
  fun v ↦ by
    simp [vAdjWitsDef, vAdjWits, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff]
    by_cases hν : v 1 = 2 <;> simp [hν]

noncomputable def vAdjRow (ν : V) : V := if ν = 2 then 117 else 127
def vAdjRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y ν. (ν = 2 → y = 117) ∧ (ν ≠ 2 → y = 127)”
instance vAdjRow_defined : 𝚺₀-Function₁ (vAdjRow : V → V) via vAdjRowDef := .mk fun v ↦ by
  simp [vAdjRowDef, vAdjRow, numeral_eq_natCast]
  by_cases hν : v 1 = 2 <;> simp [hν]

/-- The vector node's certificate: the entry's pass `yt`, the tail's pass `yv`, the tail's `utvPi` bridge
(rows 38/39 on the source tail), then the adjoin certificate. -/
noncomputable def vAdjSteps (W ν n m ct i j yt yv : V) : V :=
  appendV yt (appendV yv
    ?[mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + ct) m], mkStep W 39 ?[cTV m, vRef (i + 1 + ct) m],
      mkStep W (vAdjRow ν) (vAdjWits ν n m ct i j)])

noncomputable def vAdjStepsDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W ν n m ct i j yt yv. ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m ∧ ∃ ri, !vRefDef ri (i + 1 + ct) m ∧
    ∃ e₁₀, !mkVec₂Def e₁₀ cn ri ∧ ∃ e₁, !adjoinDef e₁ cm e₁₀ ∧ ∃ s₁, !mkStepDef s₁ W 38 e₁ ∧
    ∃ e₂, !mkVec₂Def e₂ cm ri ∧ ∃ s₂, !mkStepDef s₂ W 39 e₂ ∧
    ∃ ρ, !vAdjRowDef ρ ν ∧ ∃ e₃, !vAdjWitsDef e₃ ν n m ct i j ∧ ∃ s₃, !mkStepDef s₃ W ρ e₃ ∧
    ∃ l₃, !mkVec₁Def l₃ s₃ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ ∃ l, !adjoinDef l s₁ l₂ ∧
    ∃ S, !appendVDef S yv l ∧ !appendVDef y yt S”

instance vAdjSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ vAdjSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) vAdjStepsDef := .mk
  fun v ↦ by
    simp [vAdjStepsDef, vAdjSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff,
      vAdjRow_defined.iff, vAdjWits_defined.iff, appendV_defined.iff]

end termPass

/-! ### 1.1 The fixpoint on `⟪tag, ν, n, x, i, j, y⟫` (`tag = 0`: term `x`; `tag = 1`: `x = ⟪k, v, m⟫`, the
last `m` entries of the vector `v` of length `k`) -/

namespace PassT

/-- The cases of the pass operator on the unpacked tuple (`tg = 0`: term `x`; `tg = 1`: `x = ⟪k, v, m⟫`),
with the bounds the blueprint carries. -/
def Cases (W : V) (C : Set V) (tg ν n x i j y : V) : Prop :=
  (tg = 0 ∧ ∃ z < x, x = ^#z ∧ y = tLeafSteps W ν 0 z i j) ∨
  (tg = 0 ∧ ∃ a < x, x = ^&a ∧ y = tLeafSteps W ν 1 a i j) ∨
  (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, x = ^func k f w ∧ ∃ yv ≤ y,
    ⟪1, ν, n, ⟪k, w, k⟫, i + 1, j + 1, yv⟫ ∈ C ∧ y = tFuncSteps W ν k f i j yv) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m ≤ q, q = ⟪v, m⟫ ∧ m = 0 ∧ y = vNilSteps W ν) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m ≤ q, q = ⟪v, m⟫ ∧ ∃ m' < m, m = m' + 1 ∧
    ∃ yt ≤ y, ∃ yv ≤ y, ⟪0, ν, n, nthFromEnd v m', i + 1, j + 1, yt⟫ ∈ C ∧
    ⟪1, ν, n, ⟪k, v, m'⟫, i + 1 + descCountT W n (nthFromEnd v m'), j + 1 + descCountT W n (nthFromEnd v m'), yv⟫ ∈ C ∧
    y = vAdjSteps W ν n m' (descCountT W n (nthFromEnd v m')) i j yt yv)

/-- The pass operator on the packed tuples. -/
def Phi (W : V) (C : Set V) (pr : V) : Prop :=
  ∃ tg ≤ pr, ∃ q₁ ≤ pr, pr = ⟪tg, q₁⟫ ∧ ∃ ν ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪ν, q₂⟫ ∧ ∃ n ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪n, q₃⟫ ∧
  ∃ x ≤ q₃, ∃ q₄ ≤ q₃, q₃ = ⟪x, q₄⟫ ∧ ∃ i ≤ q₄, ∃ q₅ ≤ q₄, q₄ = ⟪i, q₅⟫ ∧ ∃ j ≤ q₅, ∃ y ≤ q₅, q₅ = ⟪j, y⟫ ∧
  Cases W C tg ν n x i j y

/-- `Phi` unpacked: the tuple's components and the cases. -/
lemma phi_unpack (W : V) (C : Set V) (pr : V) :
    Phi W C pr ↔ ∃ tg ν n x i j y, pr = ⟪tg, ν, n, x, i, j, y⟫ ∧ Cases W C tg ν n x i j y := by
  constructor
  · rintro ⟨tg, _, q₁, _, rfl, ν, _, q₂, _, rfl, n, _, q₃, _, rfl, x, _, q₄, _, rfl, i, _, q₅, _, rfl, j, _, y, _, rfl, h⟩
    exact ⟨tg, ν, n, x, i, j, y, rfl, h⟩
  · rintro ⟨tg, ν, n, x, i, j, y, rfl, h⟩
    exact ⟨tg, le_pair_left _ _, _, le_pair_right _ _, rfl, ν, le_pair_left _ _, _, le_pair_right _ _, rfl,
      n, le_pair_left _ _, _, le_pair_right _ _, rfl, x, le_pair_left _ _, _, le_pair_right _ _, rfl,
      i, le_pair_left _ _, _, le_pair_right _ _, rfl, j, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W : V} {C : Set V} {tg ν n x i j y : V} (h : Cases W C tg ν n x i j y) :
    Phi W C ⟪tg, ν, n, x, i, j, y⟫ := (phi_unpack W C _).mpr ⟨tg, ν, n, x, i, j, y, rfl, h⟩

lemma cases_of_phi {W : V} {C : Set V} {tg ν n x i j y : V} (h : Phi W C ⟪tg, ν, n, x, i, j, y⟫) :
    Cases W C tg ν n x i j y := by
  obtain ⟨tg', ν', n', x', i', j', y', e, h⟩ := (phi_unpack W C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 1 := ⟨.mkDelta
  (.mkSigma “pr C W.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ ν <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ ν q₂ ∧ ∃ n <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ n q₃ ∧
    ∃ x <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ x q₄ ∧ ∃ i <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ i q₅ ∧ ∃ j <⁺ q₅, ∃ y <⁺ q₅, !pairDef q₅ j y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∃ s, !tLeafStepsDef s W ν 0 z i j ∧ y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∃ s, !tLeafStepsDef s W ν 1 a i j ∧ y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, !qqFuncDef x k f w ∧ ∃ yv <⁺ y, ∃ x₁, !pairDef x₁ w k ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₅, !pairDef r₅ (j + 1) yv ∧ ∃ r₄, !pairDef r₄ (i + 1) r₅ ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧
        :⟪1, ν, r₂⟫:∈ C ∧ ∃ s, !tFuncStepsDef s W ν k f i j yv ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ m = 0 ∧ ∃ s, !vNilStepsDef s W ν ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ ∃ m' < m, m = m' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∃ t, !nthFromEndDef t v m' ∧ ∃ ct, !descCountTDef ct W n t ∧
        ∃ p₅, !pairDef p₅ (j + 1) yt ∧ ∃ p₄, !pairDef p₄ (i + 1) p₅ ∧ ∃ p₃, !pairDef p₃ t p₄ ∧ ∃ p₂, !pairDef p₂ n p₃ ∧
        :⟪0, ν, p₂⟫:∈ C ∧ ∃ x₁, !pairDef x₁ v m' ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₅, !pairDef r₅ (j + 1 + ct) yv ∧ ∃ r₄, !pairDef r₄ (i + 1 + ct) r₅ ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧
        :⟪1, ν, r₂⟫:∈ C ∧ ∃ s, !vAdjStepsDef s W ν n m' ct i j yt yv ∧ y = s) )”)
  (.mkPi “pr C W.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ ν <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ ν q₂ ∧ ∃ n <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ n q₃ ∧
    ∃ x <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ x q₄ ∧ ∃ i <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ i q₅ ∧ ∃ j <⁺ q₅, ∃ y <⁺ q₅, !pairDef q₅ j y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∀ s, !tLeafStepsDef s W ν 0 z i j → y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∀ s, !tLeafStepsDef s W ν 1 a i j → y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, !qqFuncDef x k f w ∧ ∃ yv <⁺ y, ∀ x₁, !pairDef x₁ w k → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₅, !pairDef r₅ (j + 1) yv → ∀ r₄, !pairDef r₄ (i + 1) r₅ → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ →
        :⟪1, ν, r₂⟫:∈ C ∧ ∀ s, !tFuncStepsDef s W ν k f i j yv → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ m = 0 ∧ ∀ s, !vNilStepsDef s W ν → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ ∃ m' < m, m = m' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∀ t, !nthFromEndDef t v m' → ∀ ct, !descCountTDef ct W n t →
        ∀ p₅, !pairDef p₅ (j + 1) yt → ∀ p₄, !pairDef p₄ (i + 1) p₅ → ∀ p₃, !pairDef p₃ t p₄ → ∀ p₂, !pairDef p₂ n p₃ →
        :⟪0, ν, p₂⟫:∈ C ∧ ∀ x₁, !pairDef x₁ v m' → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₅, !pairDef r₅ (j + 1 + ct) yv → ∀ r₄, !pairDef r₄ (i + 1 + ct) r₅ → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ →
        :⟪1, ν, r₂⟫:∈ C ∧ ∀ s, !vAdjStepsDef s W ν n m' ct i j yt yv → y = s) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, tLeafSteps_defined.iff, tFuncSteps_defined.iff, vNilSteps_defined.iff, vAdjSteps_defined.iff,
        nthFromEnd_defined.iff, descCountT_defined.iff, numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, tLeafSteps_defined.iff, tFuncSteps_defined.iff, vNilSteps_defined.iff, vAdjSteps_defined.iff,
        nthFromEnd_defined.iff, descCountT_defined.iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC w pr h
    change Phi (w 0) C pr at h
    change Phi (w 0) C' pr
    rw [phi_unpack] at h ⊢
    obtain ⟨tg, ν, n, x, i, j, y, rfl, h⟩ := h
    refine ⟨tg, ν, n, x, i, j, y, rfl, ?_⟩
    rcases h with h | h | ⟨h0, k, hk, f, hf, w', hw, rfl, yv, hyv, h₁, rfl⟩ | h |
      ⟨h1, k, hk, q, hq, rfl, v, hv, m, hm, rfl, m', hm', rfl, yt, hyt, yv, hyv, h₁, h₂, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h0, k, hk, f, hf, w', hw, rfl, yv, hyv, hC h₁, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, k, hk, _, hq, rfl, v, hv, _, hm, rfl, m', hm', rfl, yt, hyt, yv, hyv,
        hC h₁, hC h₂, rfl⟩)))

/-- Every referenced tuple is below the sum of the referenced tuples plus one. -/
instance : construction.Finite V where
  finite := by
    intro C w pr h
    change Phi (w 0) C pr at h
    change ∃ m, Phi (w 0) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨tg, ν, n, x, i, j, y, rfl, h⟩ := h
    rcases h with h | h | ⟨h0, k, hk, f, hf, w', hw, hx', yv, hyv, h₁, hy'⟩ | h |
      ⟨h1, k, hk, q, hq, hx', v, hv, m, hm, hq', m', hm', hmm, yt, hyt, yv, hyv, h₁, h₂, hy'⟩
    · exact ⟨0, tg, ν, n, x, i, j, y, rfl, Or.inl h⟩
    · exact ⟨0, tg, ν, n, x, i, j, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨⟪1, ν, n, ⟪k, w', k⟫, i + 1, j + 1, yv⟫ + 1, tg, ν, n, x, i, j, y, rfl,
        Or.inr (Or.inr (Or.inl ⟨h0, k, hk, f, hf, w', hw, hx', yv, hyv, ⟨h₁, lt_add_one _⟩, hy'⟩))⟩
    · exact ⟨0, tg, ν, n, x, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪0, ν, n, nthFromEnd v m', i + 1, j + 1, yt⟫ +
          ⟪1, ν, n, ⟪k, v, m'⟫, i + 1 + descCountT (w 0) n (nthFromEnd v m'), j + 1 + descCountT (w 0) n (nthFromEnd v m'), yv⟫ + 1,
        tg, ν, n, x, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, k, hk, q, hq, hx', v, hv, m, hm, hq', m', hm', hmm, yt, hyt, yv, hyv,
        ⟨h₁, ?_⟩, ⟨h₂, ?_⟩, hy'⟩)))⟩
      · exact lt_of_le_of_lt le_self_add (lt_add_one _)
      · exact lt_of_le_of_lt le_add_self (lt_add_one _)

/-- `Phi` at a term tuple, the bounds discharged. -/
lemma phi_term_iff (W : V) (C : Set V) (ν n t i j y : V) :
    Phi W C ⟪0, ν, n, t, i, j, y⟫ ↔
    ( (∃ z, t = ^#z ∧ y = tLeafSteps W ν 0 z i j) ∨
      (∃ a, t = ^&a ∧ y = tLeafSteps W ν 1 a i j) ∨
      (∃ k f w yv, t = ^func k f w ∧ yv ≤ y ∧ ⟪1, ν, n, ⟪k, w, k⟫, i + 1, j + 1, yv⟫ ∈ C ∧ y = tFuncSteps W ν k f i j yv) ) := by
  constructor
  · intro h
    rcases cases_of_phi h with ⟨_, z, _, rfl, rfl⟩ | ⟨_, a, _, rfl, rfl⟩ | ⟨_, k, _, f, _, w, _, rfl, yv, hyv, hmem, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨z, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, f, w, yv, rfl, hyv, hmem, rfl⟩)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · intro h
    refine phi_of_cases ?_
    rcases h with ⟨z, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨k, f, w, yv, rfl, hyv, hmem, rfl⟩
    · exact Or.inl ⟨rfl, z, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, a, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, k, by simp, f, by simp, w, by simp, rfl, yv, hyv, hmem, rfl⟩))

/-- `Phi` at a vector tuple, the bounds discharged. -/
lemma phi_vec_iff (W : V) (C : Set V) (ν n k v m i j y : V) :
    Phi W C ⟪1, ν, n, ⟪k, v, m⟫, i, j, y⟫ ↔
    ( (m = 0 ∧ y = vNilSteps W ν) ∨
      (∃ m' yt yv, m = m' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ ⟪0, ν, n, nthFromEnd v m', i + 1, j + 1, yt⟫ ∈ C ∧
        ⟪1, ν, n, ⟪k, v, m'⟫, i + 1 + descCountT W n (nthFromEnd v m'), j + 1 + descCountT W n (nthFromEnd v m'), yv⟫ ∈ C ∧
        y = vAdjSteps W ν n m' (descCountT W n (nthFromEnd v m')) i j yt yv) ) := by
  constructor
  · intro h
    rcases cases_of_phi h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k', _, q, _, hx, v', _, m'', _, hq, rfl, rfl⟩ |
      ⟨_, k', _, q, _, hx, v', _, m'', _, hq, m', _, rfl, yt, hyt, yv, hyv, hmem₁, hmem₂, rfl⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hx
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hq
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hx
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hq
      exact Or.inr ⟨m', yt, yv, rfl, hyt, hyv, hmem₁, hmem₂, rfl⟩
  · intro h
    refine phi_of_cases ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨m', yt, yv, rfl, hyt, hyv, hmem₁, hmem₂, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, 0, le_pair_right _ _, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, m' + 1, le_pair_right _ _, rfl, m',
        lt_add_one _, rfl, yt, hyt, yv, hyv, hmem₁, hmem₂, rfl⟩)))

end PassT

/-- **The graph of the term-level pass** on packed tuples. -/
def PassGraph (W pr : V) : Prop := PassT.construction.Fixpoint ![W] pr
/-- `PassTGraph W ν n t i j y`: the pass of the term `t` (source at `&i`, image at `&j`) is the step list `y`. -/
def PassTGraph (W ν n t i j y : V) : Prop := PassGraph W ⟪0, ν, n, t, i, j, y⟫
/-- `PassVGraph W ν n k v m i j y`: the pass of the last `m` entries of the vector `v` (of length `k`). -/
def PassVGraph (W ν n k v m i j y : V) : Prop := PassGraph W ⟪1, ν, n, ⟪k, v, m⟫, i, j, y⟫

noncomputable def passGraphDef : 𝚺₁.Semisentence 2 := .mkSigma “W pr. !PassT.blueprint.fixpointDef pr W”

-- TRAP (2026-09-14): a full `simp [passGraphDef, eval_fixpointDef, PassGraph]` HANGS here (the
-- blueprint has five disjuncts with long `pairDef` chains, and `simp` unfolds all of them; the
-- same one-liner is fine for `Describe`'s smaller `DescF`). Push the substitution through with a
-- targeted `simp only`, then rewrite with `eval_fixpointDef` — 40 s.
instance passGraph_defined : 𝚺₁-Relation (PassGraph : V → V → Prop) via passGraphDef := .mk
  fun v ↦ by
    simp only [passGraphDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [PassT.construction.eval_fixpointDef]
    rfl
instance passGraph_definable : 𝚺₁-Relation (PassGraph : V → V → Prop) := passGraph_defined.to_definable

noncomputable def passTGraphDef : 𝚺₁.Semisentence 7 := .mkSigma
  “W ν n t i j y. ∃ q₅, !pairDef q₅ j y ∧ ∃ q₄, !pairDef q₄ i q₅ ∧ ∃ q₃, !pairDef q₃ t q₄ ∧ ∃ q₂, !pairDef q₂ n q₃ ∧
    ∃ q₁, !pairDef q₁ ν q₂ ∧ ∃ pr, !pairDef pr 0 q₁ ∧ !passGraphDef W pr”
noncomputable def passVGraphDef : 𝚺₁.Semisentence 9 := .mkSigma
  “W ν n k v m i j y. ∃ x₁, !pairDef x₁ v m ∧ ∃ x, !pairDef x k x₁ ∧
    ∃ q₅, !pairDef q₅ j y ∧ ∃ q₄, !pairDef q₄ i q₅ ∧ ∃ q₃, !pairDef q₃ x q₄ ∧ ∃ q₂, !pairDef q₂ n q₃ ∧
    ∃ q₁, !pairDef q₁ ν q₂ ∧ ∃ pr, !pairDef pr 1 q₁ ∧ !passGraphDef W pr”

instance passTGraph_defined :
    𝚺₁.Defined (fun v : Fin 7 → V ↦ PassTGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) passTGraphDef := .mk
  fun v ↦ by simp [passTGraphDef, passGraph_defined.iff, PassTGraph, numeral_eq_natCast]
instance passVGraph_defined :
    𝚺₁.Defined (fun v : Fin 9 → V ↦ PassVGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) passVGraphDef := .mk
  fun v ↦ by simp [passVGraphDef, passGraph_defined.iff, PassVGraph, numeral_eq_natCast]

/-! ### 1.2 Case analysis, inversion, existence and uniqueness -/

lemma PassTGraph.case_iff {W ν n t i j y : V} :
    PassTGraph W ν n t i j y ↔
    ( (∃ z, t = ^#z ∧ y = tLeafSteps W ν 0 z i j) ∨
      (∃ a, t = ^&a ∧ y = tLeafSteps W ν 1 a i j) ∨
      (∃ k f w yv, t = ^func k f w ∧ yv ≤ y ∧ PassVGraph W ν n k w k (i + 1) (j + 1) yv ∧
        y = tFuncSteps W ν k f i j yv) ) := by
  unfold PassTGraph PassVGraph PassGraph
  rw [PassT.construction.case]
  exact PassT.phi_term_iff W _ ν n t i j y

lemma PassVGraph.case_iff {W ν n k v m i j y : V} :
    PassVGraph W ν n k v m i j y ↔
    ( (m = 0 ∧ y = vNilSteps W ν) ∨
      (∃ m' yt yv, m = m' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ PassTGraph W ν n (nthFromEnd v m') (i + 1) (j + 1) yt ∧
        PassVGraph W ν n k v m' (i + 1 + descCountT W n (nthFromEnd v m')) (j + 1 + descCountT W n (nthFromEnd v m')) yv ∧
        y = vAdjSteps W ν n m' (descCountT W n (nthFromEnd v m')) i j yt yv) ) := by
  unfold PassTGraph PassVGraph PassGraph
  rw [PassT.construction.case]
  exact PassT.phi_vec_iff W _ ν n k v m i j y

section inversion

attribute [local simp] qqBvar qqFvar qqFunc

lemma PassTGraph.bvar_iff {W ν n z i j y : V} : PassTGraph W ν n (^#z) i j y ↔ y = tLeafSteps W ν 0 z i j := by
  rw [PassTGraph.case_iff]; simp
lemma PassTGraph.fvar_iff {W ν n a i j y : V} : PassTGraph W ν n (^&a) i j y ↔ y = tLeafSteps W ν 1 a i j := by
  rw [PassTGraph.case_iff]; simp
lemma PassTGraph.func_iff {W ν n k f w i j y : V} :
    PassTGraph W ν n (^func k f w) i j y ↔
    ∃ yv, yv ≤ y ∧ PassVGraph W ν n k w k (i + 1) (j + 1) yv ∧ y = tFuncSteps W ν k f i j yv := by
  rw [PassTGraph.case_iff]; simp
lemma PassVGraph.zero_iff {W ν n k v i j y : V} : PassVGraph W ν n k v 0 i j y ↔ y = vNilSteps W ν := by
  rw [PassVGraph.case_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨m', _, _, h, _⟩)
    · rfl
    · exact absurd h.symm (succ_ne_zero' m')
  · intro h; exact Or.inl ⟨rfl, h⟩
lemma PassVGraph.succ_iff {W ν n k v m i j y : V} :
    PassVGraph W ν n k v (m + 1) i j y ↔
    ∃ yt yv, yt ≤ y ∧ yv ≤ y ∧ PassTGraph W ν n (nthFromEnd v m) (i + 1) (j + 1) yt ∧
      PassVGraph W ν n k v m (i + 1 + descCountT W n (nthFromEnd v m)) (j + 1 + descCountT W n (nthFromEnd v m)) yv ∧
      y = vAdjSteps W ν n m (descCountT W n (nthFromEnd v m)) i j yt yv := by
  rw [PassVGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨m', yt, yv, h, hyt, hyv, h₁, h₂, rfl⟩)
    · exact absurd h (succ_ne_zero' m)
    · obtain rfl : m = m' := add_right_cancel h
      exact ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
  · rintro ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
    exact Or.inr ⟨m, yt, yv, rfl, hyt, hyv, h₁, h₂, rfl⟩

end inversion

lemma le_tFuncSteps (W ν k f i j yv : V) : yv ≤ tFuncSteps W ν k f i j yv := le_appendV_left _ _
lemma le_vAdjSteps_left (W ν n m ct i j yt yv : V) : yt ≤ vAdjSteps W ν n m ct i j yt yv := le_appendV_left _ _
lemma le_vAdjSteps_right (W ν n m ct i j yt yv : V) : yv ≤ vAdjSteps W ν n m ct i j yt yv :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)

/-- **Existence**, with the offsets bounded by a parameter `B` (the motive must be Σ₁): the pass of `t` at
`(i, j)` exists whenever `i + descCountT t ≤ B` and `j + descCountT t ≤ B`. -/
lemma passTGraph_exists_bounded (W ν n B : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i ≤ B, ∀ j ≤ B, i + descCountT W n t ≤ B → j + descCountT W n t ≤ B → ∃ y, PassTGraph W ν n t i j y := by
  refine IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_
  · definability
  · intro z _ i _ j _ _ _; exact ⟨_, PassTGraph.bvar_iff.mpr rfl⟩
  · intro a i _ j _ _ _; exact ⟨_, PassTGraph.fvar_iff.mpr rfl⟩
  · intro k f v hkf hv ih i hi j hj hiB hjB
    have hk := arity_le_two hkf
    rw [descCountT_func W n hkf hv.isUTerm] at hiB hjB
    -- the vector level, by induction on the number of entries from the end
    have key : ∀ m ≤ k, ∀ i ≤ B, ∀ j ≤ B, i + π₁ (descriptionsAux W n (descTVec W n k v) m) ≤ B →
        j + π₁ (descriptionsAux W n (descTVec W n k v) m) ≤ B → ∃ yv, PassVGraph W ν n k v m i j yv := by
      intro m
      induction m using ISigma1.sigma1_succ_induction with
      | hP => definability
      | zero => intro _ i _ j _ _ _; exact ⟨_, PassVGraph.zero_iff.mpr rfl⟩
      | succ m ihm =>
        intro hm i hi j hj hiB hjB
        have hvlen : len v = k := hv.lh
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m + 1)) =
            π₁ (descriptionsAux W n (descTVec W n k v) m) + descCountT W n v.[k - (m + 1)] + 1 := by
          rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
        rw [hC] at hiB hjB
        set ct := descCountT W n v.[k - (m + 1)] with hct
        set cv := π₁ (descriptionsAux W n (descTVec W n k v) m) with hcv
        have hiB' : i + 1 + ct ≤ B :=
          le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1 ct]))
            (add_le_add (le_refl i) (add_le_add le_add_self (le_refl 1)))) hiB
        have hjB' : j + 1 + ct ≤ B :=
          le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1 ct]))
            (add_le_add (le_refl j) (add_le_add le_add_self (le_refl 1)))) hjB
        obtain ⟨yt, hyt⟩ := ih _ hlt (i + 1) (le_trans le_self_add hiB') (j + 1) (le_trans le_self_add hjB') hiB' hjB'
        obtain ⟨yv, hyv⟩ := ihm (le_trans le_self_add hm) (i + 1 + ct) hiB' (j + 1 + ct) hjB'
          (le_trans (le_of_eq (by
            rw [add_assoc, add_assoc, add_comm ct cv, add_comm 1 (cv + ct), ← add_assoc])) hiB)
          (le_trans (le_of_eq (by
            rw [add_assoc, add_assoc, add_comm ct cv, add_comm 1 (cv + ct), ← add_assoc])) hjB)
        refine ⟨_, PassVGraph.succ_iff.mpr ⟨yt, yv, le_vAdjSteps_left _ _ _ _ _ _ _ _ _, le_vAdjSteps_right _ _ _ _ _ _ _ _ _,
          ?_, ?_, rfl⟩⟩
        · rw [hnth']; exact hyt
        · rw [hnth']; exact hyv
    obtain ⟨yv, hyv⟩ := key k le_rfl (i + 1) (le_trans (add_le_add (le_refl i) le_add_self) hiB) (j + 1)
      (le_trans (add_le_add (le_refl j) le_add_self) hjB)
      (le_trans (le_of_eq (by rw [add_assoc, add_comm 1])) hiB)
      (le_trans (le_of_eq (by rw [add_assoc, add_comm 1])) hjB)
    exact ⟨_, PassTGraph.func_iff.mpr ⟨yv, le_tFuncSteps _ _ _ _ _ _ _, hyv, rfl⟩⟩

lemma passTGraph_exists (W ν n : V) {t : V} (ht : IsSemiterm LAct n t) (i j : V) : ∃ y, PassTGraph W ν n t i j y :=
  passTGraph_exists_bounded W ν n (i + j + descCountT W n t) t ht i (le_trans le_self_add le_self_add) j
    (le_trans le_add_self le_self_add) (add_le_add le_self_add (le_refl (descCountT W n t)))
    (add_le_add le_add_self (le_refl (descCountT W n t)))

set_option maxHeartbeats 1000000 in
/-- **Uniqueness of the pass.** The two levels are proved together: the term level by
`IsSemiterm.induction 𝚷` (the motive quantifies over both offsets and both outputs, so it is Π₁),
the vector level by an inner `pi1_succ_induction` on the number of entries still to walk. -/
lemma passTGraph_unique (W ν n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i j y₁ y₂, PassTGraph W ν n t i j y₁ → PassTGraph W ν n t i j y₂ → y₁ = y₂ := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z _ i j y₁ y₂ h₁ h₂
    rw [PassTGraph.bvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro a i j y₁ y₂ h₁ h₂
    rw [PassTGraph.fvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro k f v hkf hv ih i j y₁ y₂ h₁ h₂
    have hvlen : len v = k := hv.lh
    have key : ∀ m ≤ k, ∀ i j z₁ z₂, PassVGraph W ν n k v m i j z₁ → PassVGraph W ν n k v m i j z₂ → z₁ = z₂ := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero =>
        intro _ i j z₁ z₂ hz₁ hz₂
        rw [PassVGraph.zero_iff] at hz₁ hz₂; rw [hz₁, hz₂]
      | succ m ihm =>
        intro hm i j z₁ z₂ hz₁ hz₂
        obtain ⟨yt, yv, _, _, ht, hvv, rfl⟩ := PassVGraph.succ_iff.mp hz₁
        obtain ⟨yt', yv', _, _, ht', hvv', rfl⟩ := PassVGraph.succ_iff.mp hz₂
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at ht ht' hvv hvv'
        rw [ih _ hlt (i + 1) (j + 1) yt yt' ht ht',
          ihm (le_trans le_self_add hm) _ _ yv yv' hvv hvv']
    obtain ⟨yv, _, hyv, rfl⟩ := PassTGraph.func_iff.mp h₁
    obtain ⟨yv', _, hyv', rfl⟩ := PassTGraph.func_iff.mp h₂
    rw [key k le_rfl (i + 1) (j + 1) yv yv' hyv hyv']

set_option maxHeartbeats 1000000 in
/-- **Uniqueness at the vector level** (the shape the fragments use directly). -/
lemma passVGraph_unique {W ν n k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, ∀ i j y₁ y₂, PassVGraph W ν n k v m i j y₁ → PassVGraph W ν n k v m i j y₂ → y₁ = y₂ := by
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _ i j z₁ z₂ hz₁ hz₂
    rw [PassVGraph.zero_iff] at hz₁ hz₂; rw [hz₁, hz₂]
  | succ m ihm =>
    intro hm i j z₁ z₂ hz₁ hz₂
    obtain ⟨yt, yv, _, _, ht, hvv, rfl⟩ := PassVGraph.succ_iff.mp hz₁
    obtain ⟨yt', yv', _, _, ht', hvv', rfl⟩ := PassVGraph.succ_iff.mp hz₂
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at ht ht' hvv hvv'
    rw [passTGraph_unique W ν n _ (hv.nth hlt) (i + 1) (j + 1) yt yt' ht ht',
      ihm (le_trans le_self_add hm) _ _ yv yv' hvv hvv']

/-- **Existence at the vector level**, from the term level. The motive must be Σ₁, so the
offsets are bounded quantifiers; as at the term level (`passTGraph_exists_bounded`) the bound `B`
must dominate the offsets the descent reaches, i.e. `i + cv ≤ B` and `j + cv ≤ B` for
`cv = π₁ (descriptionsAux …)` the vector's own eigenvariable count. -/
lemma passVGraph_exists_bounded (W ν n B : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, ∀ i ≤ B, ∀ j ≤ B, i + π₁ (descriptionsAux W n (descTVec W n k v) m) ≤ B →
      j + π₁ (descriptionsAux W n (descTVec W n k v) m) ≤ B → ∃ y, PassVGraph W ν n k v m i j y := by
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => intro _ i _ j _ _ _; exact ⟨_, PassVGraph.zero_iff.mpr rfl⟩
  | succ m ihm =>
    intro hm i hi j hj hiB hjB
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
      rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
        nth_descTVec W n hv.isUTerm hlt]
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m + 1)) =
        π₁ (descriptionsAux W n (descTVec W n k v) m) + descCountT W n v.[k - (m + 1)] + 1 := by
      rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
    rw [hC] at hiB hjB
    set ct := descCountT W n v.[k - (m + 1)] with hct
    set cv := π₁ (descriptionsAux W n (descTVec W n k v) m) with hcv
    have hiB' : i + 1 + ct ≤ B :=
      le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1 ct]))
        (add_le_add (le_refl i) (add_le_add le_add_self (le_refl 1)))) hiB
    have hjB' : j + 1 + ct ≤ B :=
      le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1 ct]))
        (add_le_add (le_refl j) (add_le_add le_add_self (le_refl 1)))) hjB
    obtain ⟨yt, hyt⟩ := passTGraph_exists W ν n (hv.nth hlt) (i + 1) (j + 1)
    obtain ⟨yv, hyv⟩ := ihm (le_trans le_self_add hm) (i + 1 + ct) hiB' (j + 1 + ct) hjB'
      (le_trans (le_of_eq (by rw [add_assoc, add_assoc, add_comm ct cv, add_comm 1 (cv + ct), ← add_assoc])) hiB)
      (le_trans (le_of_eq (by rw [add_assoc, add_assoc, add_comm ct cv, add_comm 1 (cv + ct), ← add_assoc])) hjB)
    refine ⟨_, PassVGraph.succ_iff.mpr ⟨yt, yv, le_vAdjSteps_left _ _ _ _ _ _ _ _ _,
      le_vAdjSteps_right _ _ _ _ _ _ _ _ _, ?_, ?_, rfl⟩⟩
    · rw [hnth']; exact hyt
    · rw [hnth']; exact hyv

lemma passVGraph_exists (W ν n : V) {k v : V} (hv : IsSemitermVec LAct k n v)
    {m : V} (hm : m ≤ k) (i j : V) : ∃ y, PassVGraph W ν n k v m i j y := by
  set cv := π₁ (descriptionsAux W n (descTVec W n k v) m) with hcv
  exact passVGraph_exists_bounded W ν n (i + j + cv) hv m hm i (le_trans le_self_add le_self_add) j
    (le_trans le_add_self le_self_add) (add_le_add le_self_add (le_refl cv)) (add_le_add le_add_self (le_refl cv))

lemma passVGraph_existsUnique_total (W ν n k v m i j : V) :
    ∃! y, ((IsSemitermVec LAct k n v ∧ m ≤ k) → PassVGraph W ν n k v m i j y) ∧
      (¬(IsSemitermVec LAct k n v ∧ m ≤ k) → y = 0) := by
  by_cases h : IsSemitermVec LAct k n v ∧ m ≤ k
  · obtain ⟨y, hy⟩ := passVGraph_exists W ν n h.1 h.2 i j
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ passVGraph_unique h.1 m h.2 i j y' y hy' hy)
  · simp [h]

/-- **The vector-level certification pass as a function** (`0` off semiterm vectors / oversized `m`). -/
noncomputable def passV (W ν n k v m i j : V) : V :=
  Classical.choose! (passVGraph_existsUnique_total W ν n k v m i j)

theorem passV_graph {W ν n k v m i j : V} (hv : IsSemitermVec LAct k n v) (hm : m ≤ k) :
    PassVGraph W ν n k v m i j (passV W ν n k v m i j) :=
  (Classical.choose!_spec (passVGraph_existsUnique_total W ν n k v m i j)).1 ⟨hv, hm⟩

lemma passV_eq_of_graph {W ν n k v m i j y : V} (hv : IsSemitermVec LAct k n v) (hm : m ≤ k)
    (hy : PassVGraph W ν n k v m i j y) : passV W ν n k v m i j = y :=
  passVGraph_unique hv m hm i j _ _ (passV_graph hv hm) hy

noncomputable def passVDef : 𝚺₁.Semisentence 9 := .mkSigma
  “y W ν n k v m i j. ((!(isSemitermVec LAct).pi k n v ∧ m ≤ k) → !passVGraphDef W ν n k v m i j y) ∧
    ((!(isSemitermVec LAct).sigma k n v → k < m) → y = 0)”

instance passV_defined :
    𝚺₁.DefinedFunction (fun w : Fin 8 → V ↦ passV (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7)) passVDef := .mk
  fun w ↦ by
    simp [passVDef, HierarchySymbol.Semiformula.val_sigma, passVGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df, passV,
      Classical.choose!_eq_iff_right]

lemma passTGraph_existsUnique_total (W ν n t i j : V) :
    ∃! y, (IsSemiterm LAct n t → PassTGraph W ν n t i j y) ∧ (¬IsSemiterm LAct n t → y = 0) := by
  by_cases h : IsSemiterm LAct n t
  · obtain ⟨y, hy⟩ := passTGraph_exists W ν n h i j
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ passTGraph_unique W ν n t h i j y' y hy' hy)
  · simp [h]

/-- **The term-level certification pass as a function**: `passT W ν n t i j` is the step list the
pass `ν` (`0` = identification, `2` = shift) emits for the term `t` whose dossier sits at offset
`i` (and the output's at `j`); `0` off semiterms. -/
noncomputable def passT (W ν n t i j : V) : V := Classical.choose! (passTGraph_existsUnique_total W ν n t i j)

theorem passT_graph {W ν n t i j : V} (h : IsSemiterm LAct n t) : PassTGraph W ν n t i j (passT W ν n t i j) :=
  (Classical.choose!_spec (passTGraph_existsUnique_total W ν n t i j)).1 h

lemma passT_eq_of_graph {W ν n t i j y : V} (h : IsSemiterm LAct n t) (hy : PassTGraph W ν n t i j y) :
    passT W ν n t i j = y :=
  passTGraph_unique W ν n t h i j _ _ (passT_graph h) hy

noncomputable def passTDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y W ν n t i j. (!(isSemiterm LAct).pi n t → !passTGraphDef W ν n t i j y) ∧
    (¬!(isSemiterm LAct).sigma n t → y = 0)”

instance passT_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ passT (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) passTDef := .mk
  fun v ↦ by
    simp [passTDef, HierarchySymbol.Semiformula.val_sigma, passTGraph_defined.iff,
      (IsSemiterm.defined (L := LAct)).proper.iff', (IsSemiterm.defined (L := LAct)).df, passT,
      Classical.choose!_eq_iff_right]

/-! #### The equations of `passT` -/

/-! ## Part 2 — the formula-level certification pass (`ν = 1`: `neg`; `ν = 2`: `shift`)

The two families have the SAME shape: at every node ONE Horn step whose antecedents are the
source dossier's shape facts (top at `&i`), the output dossier's shape facts (top at `&j`) and
the children's already-certified `negFact`/`shiftFact` pairs; at an atom the vector level is
supplied by the TERM pass of Part 1 (`ν = 2` emits `passT … 2`; `ν = 1` changes no term, so the
atom row takes the source vector on both sides and no term pass runs). The rows are the generated
`cIdx_neg*Cert` (100–107) and `cIdx_shift*Cert` (108–115) of `CertRows.lean`.
-/

section formulaPass

/-- The row of a `verum`/`falsum`/`and`/`or`/`all`/`exs`/`rel`/`nrel` node, per family
(`ν = 1` → `neg*Cert` at `100 + c`; else `shift*Cert` at `108 + c`), where `c` is the
constructor code `0 = rel, 1 = nrel, 2 = verum, 3 = falsum, 4 = and, 5 = or, 6 = all, 7 = exs`. -/
noncomputable def fRow (ν c : V) : V := if ν = 1 then 100 + c else 108 + c

def fRowDef : 𝚺₀.Semisentence 3 := .mkSigma
  “y ν c. (ν = 1 → y = 100 + c) ∧ (ν ≠ 1 → y = 108 + c)”

instance fRow_defined : 𝚺₀-Function₂ (fRow : V → V → V) via fRowDef := .mk fun v ↦ by
  simp [fRowDef, fRow, numeral_eq_natCast]
  by_cases hν : v 1 = 1 <;> simp [hν]

/-- The certificate of a `verum` node: `[fRow ν 2 [&i, &j]]` (`negVerumCert`/`shiftVerumCert`). -/
noncomputable def fConstSteps (W ν c i j : V) : V := ?[mkStep W (fRow ν c) ?[^&i, ^&j]]

noncomputable def fConstStepsDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y W ν c i j. ∃ ρ, !fRowDef ρ ν c ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧
    ∃ e, !mkVec₂Def e fi fj ∧ ∃ s, !mkStepDef s W ρ e ∧ !mkVec₁Def y s”

instance fConstSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 5 → V ↦ fConstSteps (v 0) (v 1) (v 2) (v 3) (v 4)) fConstStepsDef := .mk
  fun v ↦ by simp [fConstStepsDef, fConstSteps, numeral_eq_natCast, fRow_defined.iff, mkStep_defined.iff]

/-- The certificate of a binary node after the two children's passes `yp` (LEFT) and `yq` (RIGHT):
`[fRow ν c [cT n, &(i+cq+1), &(i+1), &i, &(j+dq+1), &(j+1), &j]]` — the walk puts the RIGHT child
first (offset `+1`) and the LEFT child above it, so the source's left top is `&(i+cq+1)` for
`cq = descCountF n q`, and likewise `dq` on the output side. -/
noncomputable def fBinSteps (W ν c n cq dq i j yp yq : V) : V :=
  appendV yp (appendV yq
    ?[mkStep W (fRow ν c) ?[cTV n, ^&(i + cq + 1), ^&(i + 1), ^&i, ^&(j + dq + 1), ^&(j + 1), ^&j]])

noncomputable def fBinStepsDef : 𝚺₁.Semisentence 11 := .mkSigma
  “y W ν c n cq dq i j yp yq. ∃ ρ, !fRowDef ρ ν c ∧ ∃ cn, !cTVGraph cn n ∧
    ∃ a₁, !qqFvarDef a₁ (i + cq + 1) ∧ ∃ a₂, !qqFvarDef a₂ (i + 1) ∧ ∃ a₃, !qqFvarDef a₃ i ∧
    ∃ b₁, !qqFvarDef b₁ (j + dq + 1) ∧ ∃ b₂, !qqFvarDef b₂ (j + 1) ∧ ∃ b₃, !qqFvarDef b₃ j ∧
    ∃ e₀, !mkVec₂Def e₀ b₂ b₃ ∧ ∃ e₁, !adjoinDef e₁ b₁ e₀ ∧ ∃ e₂, !adjoinDef e₂ a₃ e₁ ∧
    ∃ e₃, !adjoinDef e₃ a₂ e₂ ∧ ∃ e₄, !adjoinDef e₄ a₁ e₃ ∧ ∃ e, !adjoinDef e cn e₄ ∧
    ∃ s, !mkStepDef s W ρ e ∧ ∃ l, !mkVec₁Def l s ∧ ∃ S, !appendVDef S yq l ∧ !appendVDef y yp S”

instance fBinSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 10 → V ↦ fBinSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) fBinStepsDef := .mk
  fun v ↦ by
    simp [fBinStepsDef, fBinSteps, numeral_eq_natCast, fRow_defined.iff, cTV.defined.iff,
      mkStep_defined.iff, appendV_defined.iff]

/-- The certificate of a quantifier node after the body's pass `yb`:
`[fRow ν c [cT n, &(i+1), &i, &(j+1), &j]]` (`negAllCert`/`shiftAllCert` shape). -/
noncomputable def fQuantSteps (W ν c n i j yb : V) : V :=
  appendV yb ?[mkStep W (fRow ν c) ?[cTV n, ^&(i + 1), ^&i, ^&(j + 1), ^&j]]

noncomputable def fQuantStepsDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W ν c n i j yb. ∃ ρ, !fRowDef ρ ν c ∧ ∃ cn, !cTVGraph cn n ∧
    ∃ a₁, !qqFvarDef a₁ (i + 1) ∧ ∃ a₂, !qqFvarDef a₂ i ∧ ∃ b₁, !qqFvarDef b₁ (j + 1) ∧ ∃ b₂, !qqFvarDef b₂ j ∧
    ∃ e₀, !mkVec₂Def e₀ b₁ b₂ ∧ ∃ e₁, !adjoinDef e₁ a₂ e₀ ∧ ∃ e₂, !adjoinDef e₂ a₁ e₁ ∧ ∃ e, !adjoinDef e cn e₂ ∧
    ∃ s, !mkStepDef s W ρ e ∧ ∃ l, !mkVec₁Def l s ∧ !appendVDef y yb l”

instance fQuantSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ fQuantSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) fQuantStepsDef := .mk
  fun v ↦ by
    simp [fQuantStepsDef, fQuantSteps, numeral_eq_natCast, fRow_defined.iff, cTV.defined.iff,
      mkStep_defined.iff, appendV_defined.iff]

/-- The row of the congruence step at a `neg` atom: `congNRel` (137) at a `rel` source (its image is
an `nrel`), `congRel` (136) at an `nrel` source. -/
noncomputable def congRow (c : V) : V := if c = 0 then 137 else 136
def congRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y c. (c = 0 → y = 137) ∧ (c ≠ 0 → y = 136)”
instance congRow_defined : 𝚺₀-Function₁ (congRow : V → V) via congRowDef := .mk fun v ↦ by
  simp [congRowDef, congRow, numeral_eq_natCast]
  by_cases hc : v 1 = 0 <;> simp [hc]

/-- The certificate of an ATOM (`rel`/`nrel`), after the term-level vector pass `yv` at `(i+1, j+1)`:
the closed relation-symbol row (`relRow R`, delivering `isRelFact`), then the family's row.
`ν = 2` (`shift`): `yv` is the SHIFT pass (`tshvFact ⟨v⟩ⱼ (cT k) ⟨v⟩ᵢ`) and the row is
`shiftRelCert [&i, cT k, cT R, ⟨v⟩ᵢ, ⟨v⟩ⱼ, &j]`. `ν = 1` (`neg`): `neg` changes no term, but the
image's dossier was walked AFRESH, so its atom fact names the image's OWN vector `⟨v⟩ⱼ`; `yv` is
therefore the IDENTIFICATION pass (`eqFactB ⟨v⟩ᵢ ⟨v⟩ⱼ`), followed by `eqRefl [&j]` and
`congNRel/congRel [&j, cT k, cT R, ⟨v⟩ⱼ, &j, ⟨v⟩ᵢ]` (moving the image's fact onto the source's
vector), and only then `negRelCert [&i, cT k, cT R, ⟨v⟩ᵢ, &j]`. (Until 2026-09-14 the `ν = 1`
branch was the single `negRelCert` step over the source vector, whose `nrelFact &j … ⟨v⟩ᵢ`
antecedent is NOT in the image's dossier — `certNeg_ok` was unprovable as designed.) -/
noncomputable def fAtomSteps (W ν c k R i j yv : V) : V :=
  if ν = 1 then
    appendV yv ?[mkStep W (relRow R) 0, mkStep W 121 ?[^&j],
      mkStep W (congRow c) ?[^&j, cTV k, cTV R, vRef (j + 1) k, ^&j, vRef (i + 1) k],
      mkStep W (fRow ν c) ?[^&i, cTV k, cTV R, vRef (i + 1) k, ^&j]]
  else appendV yv ?[mkStep W (relRow R) 0, mkStep W (fRow ν c) ?[^&i, cTV k, cTV R, vRef (i + 1) k, vRef (j + 1) k, ^&j]]

noncomputable def fAtomStepsDef : 𝚺₁.Semisentence 9 := .mkSigma
  “y W ν c k R i j yv. ∃ ρ, !fRowDef ρ ν c ∧ ∃ ρr, !relRowDef ρr R ∧ ∃ sr, !mkStepDef sr W ρr 0 ∧ ∃ ρc, !congRowDef ρc c ∧
    ∃ ck, !cTVGraph ck k ∧ ∃ cR, !cTVGraph cR R ∧
    ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ ri, !vRefDef ri (i + 1) k ∧ ∃ rj, !vRefDef rj (j + 1) k ∧
    ∃ a₀, !mkVec₂Def a₀ ri fj ∧ ∃ a₁, !adjoinDef a₁ cR a₀ ∧ ∃ a₂, !adjoinDef a₂ ck a₁ ∧ ∃ a, !adjoinDef a fi a₂ ∧
    ∃ sa, !mkStepDef sa W ρ a ∧
    ∃ e₀, !mkVec₁Def e₀ fj ∧ ∃ se, !mkStepDef se W 121 e₀ ∧
    ∃ g₀, !mkVec₂Def g₀ fj ri ∧ ∃ g₁, !adjoinDef g₁ rj g₀ ∧ ∃ g₂, !adjoinDef g₂ cR g₁ ∧ ∃ g₃, !adjoinDef g₃ ck g₂ ∧
    ∃ g, !adjoinDef g fj g₃ ∧ ∃ sg, !mkStepDef sg W ρc g ∧
    ∃ la₃, !mkVec₁Def la₃ sa ∧ ∃ la₂, !adjoinDef la₂ sg la₃ ∧ ∃ la₁, !adjoinDef la₁ se la₂ ∧ ∃ la, !adjoinDef la sr la₁ ∧
    ∃ A, !appendVDef A yv la ∧
    ∃ b₀, !mkVec₂Def b₀ rj fj ∧ ∃ b₁, !adjoinDef b₁ ri b₀ ∧ ∃ b₂, !adjoinDef b₂ cR b₁ ∧ ∃ b₃, !adjoinDef b₃ ck b₂ ∧
    ∃ b, !adjoinDef b fi b₃ ∧ ∃ sb, !mkStepDef sb W ρ b ∧ ∃ lb₁, !mkVec₁Def lb₁ sb ∧ ∃ lb, !adjoinDef lb sr lb₁ ∧
    ∃ B, !appendVDef B yv lb ∧
    ((ν = 1 → y = A) ∧ (ν ≠ 1 → y = B))”

instance fAtomSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 8 → V ↦ fAtomSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) fAtomStepsDef := .mk
  fun v ↦ by
    simp [fAtomStepsDef, fAtomSteps, numeral_eq_natCast, fRow_defined.iff, relRow_defined.iff, congRow_defined.iff,
      cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff, appendV_defined.iff]
    by_cases hν : v 2 = 1 <;> simp [hν]

end formulaPass

/-- The image of a formula code under the pass's family: `neg` at `ν = 1`, `shift` otherwise. -/
noncomputable def imgF (ν r : V) : V := if ν = 1 then neg LAct r else shift LAct r

noncomputable def imgFDef : 𝚺₁.Semisentence 3 := .mkSigma
  “y ν r. ∃ a, !(negGraph LAct) a r ∧ ∃ b, !(shiftGraph LAct) b r ∧ ((ν = 1 → y = a) ∧ (ν ≠ 1 → y = b))”

instance imgF_defined : 𝚺₁-Function₂ (imgF : V → V → V) via imgFDef := .mk fun v ↦ by
  simp [imgFDef, imgF, numeral_eq_natCast, neg.defined.iff, shift.defined.iff]
  by_cases hν : v 1 = 1 <;> simp [hν]
instance imgF_definable : 𝚺₁-Function₂ (imgF : V → V → V) := imgF_defined.to_definable

@[simp] lemma imgF_one (r : V) : imgF 1 r = neg LAct r := by simp [imgF]
lemma imgF_of_ne {ν : V} (h : ν ≠ 1) (r : V) : imgF ν r = shift LAct r := by simp [imgF, h]

/-- The OUTPUT-side count at a node: `descCountF W n (imgF ν r)`. -/
noncomputable def outCount (W ν n r : V) : V := descCountF W n (imgF ν r)

noncomputable def outCountDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y W ν n r. ∃ z, !imgFDef z ν r ∧ !descCountFDef y W n z”

instance outCount_defined : 𝚺₁-Function₄ (outCount : V → V → V → V → V) via outCountDef := .mk fun v ↦ by
  simp [outCountDef, outCount, imgF_defined.iff, descCountF_defined.iff]

/-! ### 2.1 The fixpoint on `⟪ν, n, r, i, j, y⟫` -/

namespace PassF

/-- The cases of the formula pass operator (the constructor codes are those of `fRow`). -/
def Cases (W : V) (C : Set V) (ν n r i j y : V) : Prop :=
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^rel k R v ∧ y = fAtomSteps W ν 0 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^nrel k R v ∧ y = fAtomSteps W ν 1 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
  (r = ^⊤ ∧ y = fConstSteps W ν 2 i j) ∨
  (r = ^⊥ ∧ y = fConstSteps W ν 3 i j) ∨
  (∃ p < r, ∃ q < r, r = p ^⋏ q ∧ ∃ yp ≤ y, ∃ yq ≤ y,
    ⟪ν, n, p, i + descCountF W n q + 1, j + outCount W ν n q + 1, yp⟫ ∈ C ∧ ⟪ν, n, q, i + 1, j + 1, yq⟫ ∈ C ∧
    y = fBinSteps W ν 4 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
  (∃ p < r, ∃ q < r, r = p ^⋎ q ∧ ∃ yp ≤ y, ∃ yq ≤ y,
    ⟪ν, n, p, i + descCountF W n q + 1, j + outCount W ν n q + 1, yp⟫ ∈ C ∧ ⟪ν, n, q, i + 1, j + 1, yq⟫ ∈ C ∧
    y = fBinSteps W ν 5 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
  (∃ p < r, r = ^∀ p ∧ ∃ yb ≤ y, ⟪ν, n + 1, p, i + 1, j + 1, yb⟫ ∈ C ∧ y = fQuantSteps W ν 6 n i j yb) ∨
  (∃ p < r, r = ^∃ p ∧ ∃ yb ≤ y, ⟪ν, n + 1, p, i + 1, j + 1, yb⟫ ∈ C ∧ y = fQuantSteps W ν 7 n i j yb)

/-- The pass operator on the packed tuples. -/
def Phi (W : V) (C : Set V) (pr : V) : Prop :=
  ∃ ν ≤ pr, ∃ q₁ ≤ pr, pr = ⟪ν, q₁⟫ ∧ ∃ n ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪n, q₂⟫ ∧ ∃ r ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪r, q₃⟫ ∧
  ∃ i ≤ q₃, ∃ q₄ ≤ q₃, q₃ = ⟪i, q₄⟫ ∧ ∃ j ≤ q₄, ∃ y ≤ q₄, q₄ = ⟪j, y⟫ ∧ Cases W C ν n r i j y

lemma phi_unpack (W : V) (C : Set V) (pr : V) :
    Phi W C pr ↔ ∃ ν n r i j y, pr = ⟪ν, n, r, i, j, y⟫ ∧ Cases W C ν n r i j y := by
  constructor
  · rintro ⟨ν, _, q₁, _, rfl, n, _, q₂, _, rfl, r, _, q₃, _, rfl, i, _, q₄, _, rfl, j, _, y, _, rfl, h⟩
    exact ⟨ν, n, r, i, j, y, rfl, h⟩
  · rintro ⟨ν, n, r, i, j, y, rfl, h⟩
    exact ⟨ν, le_pair_left _ _, _, le_pair_right _ _, rfl, n, le_pair_left _ _, _, le_pair_right _ _, rfl,
      r, le_pair_left _ _, _, le_pair_right _ _, rfl, i, le_pair_left _ _, _, le_pair_right _ _, rfl,
      j, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W : V} {C : Set V} {ν n r i j y : V} (h : Cases W C ν n r i j y) :
    Phi W C ⟪ν, n, r, i, j, y⟫ := (phi_unpack W C _).mpr ⟨ν, n, r, i, j, y, rfl, h⟩

lemma cases_of_phi {W : V} {C : Set V} {ν n r i j y : V} (h : Phi W C ⟪ν, n, r, i, j, y⟫) :
    Cases W C ν n r i j y := by
  obtain ⟨ν', n', r', i', j', y', e, h⟩ := (phi_unpack W C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 1 := ⟨.mkDelta
  (.mkSigma “pr C W.
    ∃ ν <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr ν q₁ ∧ ∃ n <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ n q₂ ∧ ∃ r <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ r q₃ ∧
    ∃ i <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ i q₄ ∧ ∃ j <⁺ q₄, ∃ y <⁺ q₄, !pairDef q₄ j y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∃ yv, !passVDef yv W ν n k v k (i + 1) (j + 1) ∧
        ∃ s, !fAtomStepsDef s W ν 0 k R i j yv ∧ y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∃ yv, !passVDef yv W ν n k v k (i + 1) (j + 1) ∧
        ∃ s, !fAtomStepsDef s W ν 1 k R i j yv ∧ y = s) ∨
      (!qqVerumDef r ∧ ∃ s, !fConstStepsDef s W ν 2 i j ∧ y = s) ∨
      (!qqFalsumDef r ∧ ∃ s, !fConstStepsDef s W ν 3 i j ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yp <⁺ y, ∃ yq <⁺ y, ∃ cq, !descCountFDef cq W n q ∧ ∃ dq, !outCountDef dq W ν n q ∧
        ∃ a₄, !pairDef a₄ (j + dq + 1) yp ∧ ∃ a₃, !pairDef a₃ (i + cq + 1) a₄ ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ ∃ a₁, !pairDef a₁ n a₂ ∧
        :⟪ν, a₁⟫:∈ C ∧ ∃ b₄, !pairDef b₄ (j + 1) yq ∧ ∃ b₃, !pairDef b₃ (i + 1) b₄ ∧ ∃ b₂, !pairDef b₂ q b₃ ∧ ∃ b₁, !pairDef b₁ n b₂ ∧
        :⟪ν, b₁⟫:∈ C ∧ ∃ s, !fBinStepsDef s W ν 4 n cq dq i j yp yq ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yp <⁺ y, ∃ yq <⁺ y, ∃ cq, !descCountFDef cq W n q ∧ ∃ dq, !outCountDef dq W ν n q ∧
        ∃ a₄, !pairDef a₄ (j + dq + 1) yp ∧ ∃ a₃, !pairDef a₃ (i + cq + 1) a₄ ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ ∃ a₁, !pairDef a₁ n a₂ ∧
        :⟪ν, a₁⟫:∈ C ∧ ∃ b₄, !pairDef b₄ (j + 1) yq ∧ ∃ b₃, !pairDef b₃ (i + 1) b₄ ∧ ∃ b₂, !pairDef b₂ q b₃ ∧ ∃ b₁, !pairDef b₁ n b₂ ∧
        :⟪ν, b₁⟫:∈ C ∧ ∃ s, !fBinStepsDef s W ν 5 n cq dq i j yp yq ∧ y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∃ a₄, !pairDef a₄ (j + 1) yb ∧ ∃ a₃, !pairDef a₃ (i + 1) a₄ ∧
        ∃ a₂, !pairDef a₂ p a₃ ∧ ∃ a₁, !pairDef a₁ (n + 1) a₂ ∧ :⟪ν, a₁⟫:∈ C ∧
        ∃ s, !fQuantStepsDef s W ν 6 n i j yb ∧ y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∃ a₄, !pairDef a₄ (j + 1) yb ∧ ∃ a₃, !pairDef a₃ (i + 1) a₄ ∧
        ∃ a₂, !pairDef a₂ p a₃ ∧ ∃ a₁, !pairDef a₁ (n + 1) a₂ ∧ :⟪ν, a₁⟫:∈ C ∧
        ∃ s, !fQuantStepsDef s W ν 7 n i j yb ∧ y = s) )”)
  (.mkPi “pr C W.
    ∃ ν <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr ν q₁ ∧ ∃ n <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ n q₂ ∧ ∃ r <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ r q₃ ∧
    ∃ i <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ i q₄ ∧ ∃ j <⁺ q₄, ∃ y <⁺ q₄, !pairDef q₄ j y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∀ yv, !passVDef yv W ν n k v k (i + 1) (j + 1) →
        ∀ s, !fAtomStepsDef s W ν 0 k R i j yv → y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∀ yv, !passVDef yv W ν n k v k (i + 1) (j + 1) →
        ∀ s, !fAtomStepsDef s W ν 1 k R i j yv → y = s) ∨
      (!qqVerumDef r ∧ ∀ s, !fConstStepsDef s W ν 2 i j → y = s) ∨
      (!qqFalsumDef r ∧ ∀ s, !fConstStepsDef s W ν 3 i j → y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yp <⁺ y, ∃ yq <⁺ y, ∀ cq, !descCountFDef cq W n q → ∀ dq, !outCountDef dq W ν n q →
        ∀ a₄, !pairDef a₄ (j + dq + 1) yp → ∀ a₃, !pairDef a₃ (i + cq + 1) a₄ → ∀ a₂, !pairDef a₂ p a₃ → ∀ a₁, !pairDef a₁ n a₂ →
        :⟪ν, a₁⟫:∈ C ∧ ∀ b₄, !pairDef b₄ (j + 1) yq → ∀ b₃, !pairDef b₃ (i + 1) b₄ → ∀ b₂, !pairDef b₂ q b₃ → ∀ b₁, !pairDef b₁ n b₂ →
        :⟪ν, b₁⟫:∈ C ∧ ∀ s, !fBinStepsDef s W ν 4 n cq dq i j yp yq → y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yp <⁺ y, ∃ yq <⁺ y, ∀ cq, !descCountFDef cq W n q → ∀ dq, !outCountDef dq W ν n q →
        ∀ a₄, !pairDef a₄ (j + dq + 1) yp → ∀ a₃, !pairDef a₃ (i + cq + 1) a₄ → ∀ a₂, !pairDef a₂ p a₃ → ∀ a₁, !pairDef a₁ n a₂ →
        :⟪ν, a₁⟫:∈ C ∧ ∀ b₄, !pairDef b₄ (j + 1) yq → ∀ b₃, !pairDef b₃ (i + 1) b₄ → ∀ b₂, !pairDef b₂ q b₃ → ∀ b₁, !pairDef b₁ n b₂ →
        :⟪ν, b₁⟫:∈ C ∧ ∀ s, !fBinStepsDef s W ν 5 n cq dq i j yp yq → y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∀ a₄, !pairDef a₄ (j + 1) yb → ∀ a₃, !pairDef a₃ (i + 1) a₄ →
        ∀ a₂, !pairDef a₂ p a₃ → ∀ a₁, !pairDef a₁ (n + 1) a₂ → :⟪ν, a₁⟫:∈ C ∧
        ∀ s, !fQuantStepsDef s W ν 6 n i j yb → y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∀ a₄, !pairDef a₄ (j + 1) yb → ∀ a₃, !pairDef a₃ (i + 1) a₄ →
        ∀ a₂, !pairDef a₂ p a₃ → ∀ a₁, !pairDef a₁ (n + 1) a₂ → :⟪ν, a₁⟫:∈ C ∧
        ∀ s, !fQuantStepsDef s W ν 7 n i j yb → y = s) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, passV_defined.iff, fAtomSteps_defined.iff, fConstSteps_defined.iff,
        fBinSteps_defined.iff, fQuantSteps_defined.iff, descCountF_defined.iff, outCount_defined.iff,
        numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, passV_defined.iff, fAtomSteps_defined.iff, fConstSteps_defined.iff,
        fBinSteps_defined.iff, fQuantSteps_defined.iff, descCountF_defined.iff, outCount_defined.iff,
        numeral_eq_natCast]
  monotone := by
    intro C C' hC w pr h
    change Phi (w 0) C pr at h
    rw [phi_unpack] at h ⊢
    obtain ⟨ν, n, r, i, j, y, rfl, h⟩ := h
    refine ⟨ν, n, r, i, j, y, rfl, ?_⟩
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩ | ⟨p, hp, q, hq, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩ |
      ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yp, hyp, yq, hyq, hC h₁, hC h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yp, hyp, yq, hyq, hC h₁, hC h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))

instance : construction.Finite V where
  finite := by
    intro C w pr h
    change Phi (w 0) C pr at h
    change ∃ m, Phi (w 0) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨ν, n, r, i, j, y, rfl, h⟩ := h
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, hr, yp, hyp, yq, hyq, h₁, h₂, hy⟩ | ⟨p, hp, q, hq, hr, yp, hyp, yq, hyq, h₁, h₂, hy⟩ |
      ⟨p, hp, hr, yb, hyb, h₁, hy⟩ | ⟨p, hp, hr, yb, hyb, h₁, hy⟩
    · exact ⟨0, ν, n, r, i, j, y, rfl, Or.inl h⟩
    · exact ⟨0, ν, n, r, i, j, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨0, ν, n, r, i, j, y, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨0, ν, n, r, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪ν, n, p, i + descCountF (w 0) n q + 1, j + outCount (w 0) ν n q + 1, yp⟫ +
          ⟪ν, n, q, i + 1, j + 1, yq⟫ + 1, ν, n, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yp, hyp, yq, hyq,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩))))⟩
    · refine ⟨⟪ν, n, p, i + descCountF (w 0) n q + 1, j + outCount (w 0) ν n q + 1, yp⟫ +
          ⟪ν, n, q, i + 1, j + 1, yq⟫ + 1, ν, n, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yp, hyp, yq, hyq,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩)))))⟩
    · exact ⟨⟪ν, n + 1, p, i + 1, j + 1, yb⟫ + 1, ν, n, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩
    · exact ⟨⟪ν, n + 1, p, i + 1, j + 1, yb⟫ + 1, ν, n, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩

/-- `Phi` at a tuple, the bounds discharged. -/
lemma phi_iff (W : V) (C : Set V) (ν n r i j y : V) :
    Phi W C ⟪ν, n, r, i, j, y⟫ ↔
    ( (∃ k R v, r = ^rel k R v ∧ y = fAtomSteps W ν 0 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧ y = fAtomSteps W ν 1 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
      (r = ^⊤ ∧ y = fConstSteps W ν 2 i j) ∨
      (r = ^⊥ ∧ y = fConstSteps W ν 3 i j) ∨
      (∃ p q yp yq, r = p ^⋏ q ∧ yp ≤ y ∧ yq ≤ y ∧
        ⟪ν, n, p, i + descCountF W n q + 1, j + outCount W ν n q + 1, yp⟫ ∈ C ∧ ⟪ν, n, q, i + 1, j + 1, yq⟫ ∈ C ∧
        y = fBinSteps W ν 4 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
      (∃ p q yp yq, r = p ^⋎ q ∧ yp ≤ y ∧ yq ≤ y ∧
        ⟪ν, n, p, i + descCountF W n q + 1, j + outCount W ν n q + 1, yp⟫ ∈ C ∧ ⟪ν, n, q, i + 1, j + 1, yq⟫ ∈ C ∧
        y = fBinSteps W ν 5 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧ ⟪ν, n + 1, p, i + 1, j + 1, yb⟫ ∈ C ∧ y = fQuantSteps W ν 6 n i j yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧ ⟪ν, n + 1, p, i + 1, j + 1, yb⟫ ∈ C ∧ y = fQuantSteps W ν 7 n i j yb) ) := by
  rw [show Phi W C ⟪ν, n, r, i, j, y⟫ ↔ Cases W C ν n r i j y from
    ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨k, _, R, _, v, _, rfl, rfl⟩ | ⟨k, _, R, _, v, _, rfl, rfl⟩ | h | h |
      ⟨p, _, q, _, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩ | ⟨p, _, q, _, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩ |
      ⟨p, _, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, _, rfl, yb, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, R, v, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, R, v, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yp, yq, rfl, hyp, hyq, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yp, yq, rfl, hyp, hyq, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
  · rintro (⟨k, R, v, rfl, rfl⟩ | ⟨k, R, v, rfl, rfl⟩ | h | h |
      ⟨p, q, yp, yq, rfl, hyp, hyq, h₁, h₂, rfl⟩ | ⟨p, q, yp, yq, rfl, hyp, hyq, h₁, h₂, rfl⟩ |
      ⟨p, yb, rfl, hyb, h₁, rfl⟩ | ⟨p, yb, rfl, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yp, hyp, yq, hyq, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))

end PassF

/-- The fixpoint on the PACKED tuples (kept separate so that instance search never unfolds it —
the `PassGraph` pattern of Part 1). -/
def PassFPacked (W pr : V) : Prop := PassF.construction.Fixpoint ![W] pr

/-- **The graph of the formula-level certification pass**. -/
def PassFGraph (W ν n r i j y : V) : Prop := PassFPacked W ⟪ν, n, r, i, j, y⟫

noncomputable def passFPackedDef : 𝚺₁.Semisentence 2 := .mkSigma “W pr. !PassF.blueprint.fixpointDef pr W”

-- TRAP (2026-09-14): the full `simp [passFPackedDef, eval_fixpointDef, PassFPacked]` HANGS (the
-- eight-disjunct blueprint); the fixed pattern is the one at `passGraph_defined` above.
instance passFPacked_defined : 𝚺₁-Relation (PassFPacked : V → V → Prop) via passFPackedDef := .mk
  fun v ↦ by
    simp only [passFPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [PassF.construction.eval_fixpointDef]
    rfl
instance passFPacked_definable : 𝚺₁-Relation (PassFPacked : V → V → Prop) := passFPacked_defined.to_definable

noncomputable def passFGraphDef : 𝚺₁.Semisentence 7 := .mkSigma
  “W ν n r i j y. ∃ q₄, !pairDef q₄ j y ∧ ∃ q₃, !pairDef q₃ i q₄ ∧ ∃ q₂, !pairDef q₂ r q₃ ∧
    ∃ q₁, !pairDef q₁ n q₂ ∧ ∃ pr, !pairDef pr ν q₁ ∧ !passFPackedDef W pr”

instance passFGraph_defined :
    𝚺₁.Defined (fun v : Fin 7 → V ↦ PassFGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) passFGraphDef := .mk
  fun v ↦ by simp [passFGraphDef, passFPacked_defined.iff, PassFGraph]

/-! ### 2.1b The missing `descCountF` equations and the OUTPUT-side counts -/

lemma descCountF_or (W n : V) {p q : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q) :
    descCountF W n (p ^⋎ q) = descCountF W n p + descCountF W n q + 1 := by
  rw [descCountF, descFw_or W n hp hq, binNode, pi₁_pair]; rfl
lemma descCountF_exs (W n : V) {p : V} (hp : IsSemiformula LAct (n + 1) p) :
    descCountF W n (^∃ p) = descCountF W (n + 1) p + 1 := by
  rw [descCountF, descFw_exs W n hp, quantNode, pi₁_pair]; rfl
lemma descCountF_falsum (W n : V) : descCountF W n ^⊥ = 1 := by
  rw [descCountF, descFw_falsum, constNode, pi₁_pair]
lemma descCountF_rel (W n : V) {k R v : V} (hR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v) :
    descCountF W n (^rel k R v) = π₁ (descriptionsAux W n (descTVec W n k v) k) + 1 := by
  rw [descCountF, descFw_rel W n hR hv, atomNode, pi₁_pair]
lemma descCountF_nrel (W n : V) {k R v : V} (hR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v) :
    descCountF W n (^nrel k R v) = π₁ (descriptionsAux W n (descTVec W n k v) k) + 1 := by
  rw [descCountF, descFw_nrel W n hR hv, atomNode, pi₁_pair]

/-- The image of an `and` under the pass's family is a binary node with the corresponding children. -/
lemma outCount_and {W ν n p q : V} (hν : ν = 1 ∨ ν = 2) (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q) :
    outCount W ν n (p ^⋏ q) = outCount W ν n p + outCount W ν n q + 1 := by
  rcases hν with rfl | rfl
  · simp only [outCount, imgF_one, neg_and hp.isUFormula hq.isUFormula]
    exact descCountF_or W n hp.neg hq.neg
  · simp only [outCount, imgF_of_ne (V := V) (ν := 2) (by simp), shift_and hp.isUFormula hq.isUFormula]
    exact descCountF_and W n hp.shift hq.shift

lemma outCount_or {W ν n p q : V} (hν : ν = 1 ∨ ν = 2) (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q) :
    outCount W ν n (p ^⋎ q) = outCount W ν n p + outCount W ν n q + 1 := by
  rcases hν with rfl | rfl
  · simp only [outCount, imgF_one, neg_or hp.isUFormula hq.isUFormula]
    exact descCountF_and W n hp.neg hq.neg
  · simp only [outCount, imgF_of_ne (V := V) (ν := 2) (by simp), shift_or hp.isUFormula hq.isUFormula]
    exact descCountF_or W n hp.shift hq.shift

lemma outCount_all {W ν n p : V} (hν : ν = 1 ∨ ν = 2) (hp : IsSemiformula LAct (n + 1) p) :
    outCount W ν n (^∀ p) = outCount W ν (n + 1) p + 1 := by
  rcases hν with rfl | rfl
  · simp only [outCount, imgF_one, neg_all hp.isUFormula]
    exact descCountF_exs W n hp.neg
  · simp only [outCount, imgF_of_ne (V := V) (ν := 2) (by simp), shift_all hp.isUFormula]
    exact descCountF_all W n hp.shift

lemma outCount_exs {W ν n p : V} (hν : ν = 1 ∨ ν = 2) (hp : IsSemiformula LAct (n + 1) p) :
    outCount W ν n (^∃ p) = outCount W ν (n + 1) p + 1 := by
  rcases hν with rfl | rfl
  · simp only [outCount, imgF_one, neg_ex hp.isUFormula]
    exact descCountF_all W n hp.neg
  · simp only [outCount, imgF_of_ne (V := V) (ν := 2) (by simp), shift_exs hp.isUFormula]
    exact descCountF_exs W n hp.shift

/-! ### 2.2 Case analysis and inversion -/

lemma PassFGraph.case_iff {W ν n r i j y : V} :
    PassFGraph W ν n r i j y ↔
    ( (∃ k R v, r = ^rel k R v ∧ y = fAtomSteps W ν 0 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧ y = fAtomSteps W ν 1 k R i j (passV W ν n k v k (i + 1) (j + 1))) ∨
      (r = ^⊤ ∧ y = fConstSteps W ν 2 i j) ∨
      (r = ^⊥ ∧ y = fConstSteps W ν 3 i j) ∨
      (∃ p q yp yq, r = p ^⋏ q ∧ yp ≤ y ∧ yq ≤ y ∧
        PassFGraph W ν n p (i + descCountF W n q + 1) (j + outCount W ν n q + 1) yp ∧
        PassFGraph W ν n q (i + 1) (j + 1) yq ∧
        y = fBinSteps W ν 4 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
      (∃ p q yp yq, r = p ^⋎ q ∧ yp ≤ y ∧ yq ≤ y ∧
        PassFGraph W ν n p (i + descCountF W n q + 1) (j + outCount W ν n q + 1) yp ∧
        PassFGraph W ν n q (i + 1) (j + 1) yq ∧
        y = fBinSteps W ν 5 n (descCountF W n q) (outCount W ν n q) i j yp yq) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧ PassFGraph W ν (n + 1) p (i + 1) (j + 1) yb ∧ y = fQuantSteps W ν 6 n i j yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧ PassFGraph W ν (n + 1) p (i + 1) (j + 1) yb ∧ y = fQuantSteps W ν 7 n i j yb) ) := by
  unfold PassFGraph PassFPacked
  rw [PassF.construction.case]
  exact PassF.phi_iff W _ ν n r i j y

section finversion

attribute [local simp] qqRel qqNRel qqVerum qqFalsum qqAnd qqOr qqAll qqExs

lemma PassFGraph.rel_iff {W ν n k R v i j y : V} :
    PassFGraph W ν n (^rel k R v) i j y ↔ y = fAtomSteps W ν 0 k R i j (passV W ν n k v k (i + 1) (j + 1)) := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.nrel_iff {W ν n k R v i j y : V} :
    PassFGraph W ν n (^nrel k R v) i j y ↔ y = fAtomSteps W ν 1 k R i j (passV W ν n k v k (i + 1) (j + 1)) := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.verum_iff {W ν n i j y : V} :
    PassFGraph W ν n ^⊤ i j y ↔ y = fConstSteps W ν 2 i j := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.falsum_iff {W ν n i j y : V} :
    PassFGraph W ν n ^⊥ i j y ↔ y = fConstSteps W ν 3 i j := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.and_iff {W ν n p q i j y : V} :
    PassFGraph W ν n (p ^⋏ q) i j y ↔
    ∃ yp yq, yp ≤ y ∧ yq ≤ y ∧
      PassFGraph W ν n p (i + descCountF W n q + 1) (j + outCount W ν n q + 1) yp ∧
      PassFGraph W ν n q (i + 1) (j + 1) yq ∧
      y = fBinSteps W ν 4 n (descCountF W n q) (outCount W ν n q) i j yp yq := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.or_iff {W ν n p q i j y : V} :
    PassFGraph W ν n (p ^⋎ q) i j y ↔
    ∃ yp yq, yp ≤ y ∧ yq ≤ y ∧
      PassFGraph W ν n p (i + descCountF W n q + 1) (j + outCount W ν n q + 1) yp ∧
      PassFGraph W ν n q (i + 1) (j + 1) yq ∧
      y = fBinSteps W ν 5 n (descCountF W n q) (outCount W ν n q) i j yp yq := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.all_iff {W ν n p i j y : V} :
    PassFGraph W ν n (^∀ p) i j y ↔
    ∃ yb, yb ≤ y ∧ PassFGraph W ν (n + 1) p (i + 1) (j + 1) yb ∧ y = fQuantSteps W ν 6 n i j yb := by
  rw [PassFGraph.case_iff]; simp
lemma PassFGraph.exs_iff {W ν n p i j y : V} :
    PassFGraph W ν n (^∃ p) i j y ↔
    ∃ yb, yb ≤ y ∧ PassFGraph W ν (n + 1) p (i + 1) (j + 1) yb ∧ y = fQuantSteps W ν 7 n i j yb := by
  rw [PassFGraph.case_iff]; simp

end finversion

lemma le_fBinSteps_left (W ν c n cq dq i j yp yq : V) : yp ≤ fBinSteps W ν c n cq dq i j yp yq :=
  le_appendV_left _ _
lemma le_fBinSteps_right (W ν c n cq dq i j yp yq : V) : yq ≤ fBinSteps W ν c n cq dq i j yp yq :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)
lemma le_fQuantSteps (W ν c n i j yb : V) : yb ≤ fQuantSteps W ν c n i j yb := le_appendV_left _ _

/-! ### 2.3 Existence, uniqueness, and the function `passF` -/

set_option maxHeartbeats 1000000 in
/-- **Existence**, with the offsets bounded by a parameter `B` (the motive must be Σ₁). -/
lemma passFGraph_exists_bounded (W B : V) {ν : V} (hν : ν = 1 ∨ ν = 2) :
    ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i ≤ B, ∀ j ≤ B, i + descCountF W n r ≤ B → j + outCount W ν n r ≤ B →
      ∃ y, PassFGraph W ν n r i j y := by
  intro n r
  apply IsSemiformula.sigma1_structural_induction
    (P := fun n r ↦ ∀ i ≤ B, ∀ j ≤ B, i + descCountF W n r ≤ B → j + outCount W ν n r ≤ B →
      ∃ y, PassFGraph W ν n r i j y)
  · definability
  · intro n k R v _ _ i _ j _ _ _; exact ⟨_, PassFGraph.rel_iff.mpr rfl⟩
  · intro n k R v _ _ i _ j _ _ _; exact ⟨_, PassFGraph.nrel_iff.mpr rfl⟩
  · intro n i _ j _ _ _; exact ⟨_, PassFGraph.verum_iff.mpr rfl⟩
  · intro n i _ j _ _ _; exact ⟨_, PassFGraph.falsum_iff.mpr rfl⟩
  · intro n p q hp hq ihp ihq i hi j hj hiB hjB
    rw [descCountF_and W n hp hq] at hiB
    rw [outCount_and hν hp hq] at hjB
    set cp := descCountF W n p with hcp
    set cq := descCountF W n q with hcq
    set dp := outCount W ν n p with hdp
    set dq := outCount W ν n q with hdq
    have hcq1 : cq + 1 ≤ cp + cq + 1 := add_le_add le_add_self (le_refl 1)
    have hdq1 : dq + 1 ≤ dp + dq + 1 := add_le_add le_add_self (le_refl 1)
    have hiq : i + 1 + cq ≤ B := le_trans (le_trans (le_of_eq (show i + 1 + cq = i + (cq + 1) by ring))
      (add_le_add (le_refl i) hcq1)) hiB
    have hjq : j + 1 + dq ≤ B := le_trans (le_trans (le_of_eq (show j + 1 + dq = j + (dq + 1) by ring))
      (add_le_add (le_refl j) hdq1)) hjB
    have hip : i + cq + 1 + cp ≤ B := le_trans (le_of_eq (show i + cq + 1 + cp = i + (cp + cq + 1) by ring)) hiB
    have hjp : j + dq + 1 + dp ≤ B := le_trans (le_of_eq (show j + dq + 1 + dp = j + (dp + dq + 1) by ring)) hjB
    obtain ⟨yq, hyq⟩ := ihq (i + 1) (le_trans le_self_add hiq) (j + 1) (le_trans le_self_add hjq) hiq hjq
    obtain ⟨yp, hyp⟩ := ihp (i + cq + 1) (le_trans le_self_add hip) (j + dq + 1) (le_trans le_self_add hjp) hip hjp
    exact ⟨_, PassFGraph.and_iff.mpr ⟨yp, yq, le_fBinSteps_left _ _ _ _ _ _ _ _ _ _,
      le_fBinSteps_right _ _ _ _ _ _ _ _ _ _, hyp, hyq, rfl⟩⟩
  · intro n p q hp hq ihp ihq i hi j hj hiB hjB
    rw [descCountF_or W n hp hq] at hiB
    rw [outCount_or hν hp hq] at hjB
    set cp := descCountF W n p with hcp
    set cq := descCountF W n q with hcq
    set dp := outCount W ν n p with hdp
    set dq := outCount W ν n q with hdq
    have hcq1 : cq + 1 ≤ cp + cq + 1 := add_le_add le_add_self (le_refl 1)
    have hdq1 : dq + 1 ≤ dp + dq + 1 := add_le_add le_add_self (le_refl 1)
    have hiq : i + 1 + cq ≤ B := le_trans (le_trans (le_of_eq (show i + 1 + cq = i + (cq + 1) by ring))
      (add_le_add (le_refl i) hcq1)) hiB
    have hjq : j + 1 + dq ≤ B := le_trans (le_trans (le_of_eq (show j + 1 + dq = j + (dq + 1) by ring))
      (add_le_add (le_refl j) hdq1)) hjB
    have hip : i + cq + 1 + cp ≤ B := le_trans (le_of_eq (show i + cq + 1 + cp = i + (cp + cq + 1) by ring)) hiB
    have hjp : j + dq + 1 + dp ≤ B := le_trans (le_of_eq (show j + dq + 1 + dp = j + (dp + dq + 1) by ring)) hjB
    obtain ⟨yq, hyq⟩ := ihq (i + 1) (le_trans le_self_add hiq) (j + 1) (le_trans le_self_add hjq) hiq hjq
    obtain ⟨yp, hyp⟩ := ihp (i + cq + 1) (le_trans le_self_add hip) (j + dq + 1) (le_trans le_self_add hjp) hip hjp
    exact ⟨_, PassFGraph.or_iff.mpr ⟨yp, yq, le_fBinSteps_left _ _ _ _ _ _ _ _ _ _,
      le_fBinSteps_right _ _ _ _ _ _ _ _ _ _, hyp, hyq, rfl⟩⟩
  · intro n p hp ih i hi j hj hiB hjB
    rw [descCountF_all W n hp] at hiB
    rw [outCount_all hν hp] at hjB
    have hiB' : i + 1 + descCountF W (n + 1) p ≤ B :=
      le_trans (le_of_eq (show i + 1 + descCountF W (n + 1) p = i + (descCountF W (n + 1) p + 1) by ring)) hiB
    have hjB' : j + 1 + outCount W ν (n + 1) p ≤ B :=
      le_trans (le_of_eq (show j + 1 + outCount W ν (n + 1) p = j + (outCount W ν (n + 1) p + 1) by ring)) hjB
    obtain ⟨yb, hyb⟩ := ih (i + 1) (le_trans le_self_add hiB') (j + 1) (le_trans le_self_add hjB') hiB' hjB'
    exact ⟨_, PassFGraph.all_iff.mpr ⟨yb, le_fQuantSteps _ _ _ _ _ _ _, hyb, rfl⟩⟩
  · intro n p hp ih i hi j hj hiB hjB
    rw [descCountF_exs W n hp] at hiB
    rw [outCount_exs hν hp] at hjB
    have hiB' : i + 1 + descCountF W (n + 1) p ≤ B :=
      le_trans (le_of_eq (show i + 1 + descCountF W (n + 1) p = i + (descCountF W (n + 1) p + 1) by ring)) hiB
    have hjB' : j + 1 + outCount W ν (n + 1) p ≤ B :=
      le_trans (le_of_eq (show j + 1 + outCount W ν (n + 1) p = j + (outCount W ν (n + 1) p + 1) by ring)) hjB
    obtain ⟨yb, hyb⟩ := ih (i + 1) (le_trans le_self_add hiB') (j + 1) (le_trans le_self_add hjB') hiB' hjB'
    exact ⟨_, PassFGraph.exs_iff.mpr ⟨yb, le_fQuantSteps _ _ _ _ _ _ _, hyb, rfl⟩⟩

lemma passFGraph_exists (W : V) {ν : V} (hν : ν = 1 ∨ ν = 2) {n r : V} (hr : IsSemiformula LAct n r)
    (i j : V) : ∃ y, PassFGraph W ν n r i j y :=
  passFGraph_exists_bounded W (i + descCountF W n r + (j + outCount W ν n r)) hν hr
    i (le_trans le_self_add le_self_add) j (le_trans le_self_add le_add_self) le_self_add le_add_self

set_option maxHeartbeats 1000000 in
/-- **Uniqueness** of the formula pass (the motive is Π₁: `PassFGraph` is Σ₁ and appears only
in antecedents). -/
lemma passFGraph_unique (W ν : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i j y₁ y₂, PassFGraph W ν n r i j y₁ → PassFGraph W ν n r i j y₂ → y₁ = y₂ := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i j y₁ y₂, PassFGraph W ν n r i j y₁ → PassFGraph W ν n r i j y₂ → y₁ = y₂)
  · definability
  · intro n k R v _ _ i j y₁ y₂ h₁ h₂; rw [PassFGraph.rel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n k R v _ _ i j y₁ y₂ h₁ h₂; rw [PassFGraph.nrel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n i j y₁ y₂ h₁ h₂; rw [PassFGraph.verum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n i j y₁ y₂ h₁ h₂; rw [PassFGraph.falsum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n p q _ _ ihp ihq i j y₁ y₂ h₁ h₂
    obtain ⟨yp, yq, _, _, hp₁, hq₁, rfl⟩ := PassFGraph.and_iff.mp h₁
    obtain ⟨yp', yq', _, _, hp₂, hq₂, rfl⟩ := PassFGraph.and_iff.mp h₂
    rw [ihp _ _ yp yp' hp₁ hp₂, ihq _ _ yq yq' hq₁ hq₂]
  · intro n p q _ _ ihp ihq i j y₁ y₂ h₁ h₂
    obtain ⟨yp, yq, _, _, hp₁, hq₁, rfl⟩ := PassFGraph.or_iff.mp h₁
    obtain ⟨yp', yq', _, _, hp₂, hq₂, rfl⟩ := PassFGraph.or_iff.mp h₂
    rw [ihp _ _ yp yp' hp₁ hp₂, ihq _ _ yq yq' hq₁ hq₂]
  · intro n p _ ih i j y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := PassFGraph.all_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := PassFGraph.all_iff.mp h₂
    rw [ih _ _ yb yb' hb₁ hb₂]
  · intro n p _ ih i j y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := PassFGraph.exs_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := PassFGraph.exs_iff.mp h₂
    rw [ih _ _ yb yb' hb₁ hb₂]

lemma passFGraph_existsUnique_total (W ν n r i j : V) :
    ∃! y, ((IsSemiformula LAct n r ∧ (ν = 1 ∨ ν = 2)) → PassFGraph W ν n r i j y) ∧
      (¬(IsSemiformula LAct n r ∧ (ν = 1 ∨ ν = 2)) → y = 0) := by
  by_cases h : IsSemiformula LAct n r ∧ (ν = 1 ∨ ν = 2)
  · obtain ⟨y, hy⟩ := passFGraph_exists W h.2 h.1 i j
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ passFGraph_unique W ν h.1 i j y' y hy' hy)
  · simp [h]

/-- **The formula-level certification pass as a function**: for `ν ∈ {1, 2}` (`neg`, `shift`),
the step list certifying `imgF ν r` against `r` when `r`'s dossier is at offset `i` and
`imgF ν r`'s at offset `j`; `0` off semiformulas and off the two families. -/
noncomputable def passF (W ν n r i j : V) : V := Classical.choose! (passFGraph_existsUnique_total W ν n r i j)

theorem passF_graph {W ν n r i j : V} (hν : ν = 1 ∨ ν = 2) (hr : IsSemiformula LAct n r) :
    PassFGraph W ν n r i j (passF W ν n r i j) :=
  (Classical.choose!_spec (passFGraph_existsUnique_total W ν n r i j)).1 ⟨hr, hν⟩

lemma passF_eq_of_graph {W ν n r i j y : V} (hν : ν = 1 ∨ ν = 2) (hr : IsSemiformula LAct n r)
    (hy : PassFGraph W ν n r i j y) : passF W ν n r i j = y :=
  passFGraph_unique W ν hr i j _ _ (passF_graph hν hr) hy

noncomputable def passFDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y W ν n r i j. ((!(isSemiformula LAct).pi n r ∧ (ν = 1 ∨ ν = 2)) → !passFGraphDef W ν n r i j y) ∧
    ((!(isSemiformula LAct).sigma n r → (ν ≠ 1 ∧ ν ≠ 2)) → y = 0)”

instance passF_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ passF (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) passFDef := .mk
  fun v ↦ by
    simp [passFDef, HierarchySymbol.Semiformula.val_sigma, passFGraph_defined.iff,
      (IsSemiformula.defined (L := LAct)).proper.iff', (IsSemiformula.defined (L := LAct)).df, passF,
      Classical.choose!_eq_iff_right]

/-! ### 2.4 The equations of `passF` -/

section passFeq

variable {W ν n : V}

lemma passF_rel (hν : ν = 1 ∨ ν = 2) {k R v : V} (hR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v) (i j : V) :
    passF W ν n (^rel k R v) i j = fAtomSteps W ν 0 k R i j (passV W ν n k v k (i + 1) (j + 1)) :=
  passF_eq_of_graph hν (by simp [hR, hv]) (PassFGraph.rel_iff.mpr rfl)

lemma passF_and (hν : ν = 1 ∨ ν = 2) {p q : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q) (i j : V) :
    passF W ν n (p ^⋏ q) i j = fBinSteps W ν 4 n (descCountF W n q) (outCount W ν n q) i j
      (passF W ν n p (i + descCountF W n q + 1) (j + outCount W ν n q + 1)) (passF W ν n q (i + 1) (j + 1)) :=
  passF_eq_of_graph hν (by simp [hp, hq]) (PassFGraph.and_iff.mpr
    ⟨_, _, le_fBinSteps_left _ _ _ _ _ _ _ _ _ _, le_fBinSteps_right _ _ _ _ _ _ _ _ _ _,
      passF_graph hν hp, passF_graph hν hq, rfl⟩)

end passFeq

/-! ### 2.5 The two named producers: `certNeg` and `certShift` (§3.6) -/

/-- **`certNeg W n r i j`** — the certification pass of `neg r` (§3.6): with `r`'s walk dossier at
offset `i` and `neg r`'s at offset `j`, the step list whose final context holds `negFact &j &i`. -/
noncomputable def certNeg (W n r i j : V) : V := passF W 1 n r i j

/-- **`certShift W n r i j`** — the certification pass of `shift r` (§3.6): with `r`'s walk dossier
at offset `i` and `shift r`'s at offset `j`, the step list whose final context holds
`shiftFact &j &i`. -/
noncomputable def certShift (W n r i j : V) : V := passF W 2 n r i j

@[simp] lemma certNeg_eq (W n r i j : V) : certNeg W n r i j = passF W 1 n r i j := rfl
@[simp] lemma certShift_eq (W n r i j : V) : certShift W n r i j = passF W 2 n r i j := rfl

lemma certNeg_graph {W n r i j : V} (hr : IsSemiformula LAct n r) :
    PassFGraph W 1 n r i j (certNeg W n r i j) := passF_graph (Or.inl rfl) hr
lemma certShift_graph {W n r i j : V} (hr : IsSemiformula LAct n r) :
    PassFGraph W 2 n r i j (certShift W n r i j) := passF_graph (Or.inr rfl) hr

/-! ### 2.6 The structural invariant: the pass is SHIFT-FREE (`NoDrop`, `shiftsV = 0`)

Every step of a pass is a Horn step (tag `0`), so contexts only grow and the offsets never move.
-/

section passStruct

/-- Every row the formula pass emits is a Horn row (tag `0`). -/
lemma ctag_fRow {W : V} (hWp : W = certPieces) {ν c : V} (hν : ν = 1 ∨ ν = 2)
    (hc : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7) (ev : V) :
    sTag (mkStep W (fRow ν c) ev) = 0 := by
  have hf : fRow ν c = 100 ∨ fRow ν c = 101 ∨ fRow ν c = 102 ∨ fRow ν c = 103 ∨ fRow ν c = 104 ∨
      fRow ν c = 105 ∨ fRow ν c = 106 ∨ fRow ν c = 107 ∨ fRow ν c = 108 ∨ fRow ν c = 109 ∨
      fRow ν c = 110 ∨ fRow ν c = 111 ∨ fRow ν c = 112 ∨ fRow ν c = 113 ∨ fRow ν c = 114 ∨ fRow ν c = 115 := by
    rcases hν with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fRow] <;> norm_num
  rcases hf with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
  · exact ctag_negRelCert hWp ev
  · exact ctag_negNRelCert hWp ev
  · exact ctag_negVerumCert hWp ev
  · exact ctag_negFalsumCert hWp ev
  · exact ctag_negAndCert hWp ev
  · exact ctag_negOrCert hWp ev
  · exact ctag_negAllCert hWp ev
  · exact ctag_negExsCert hWp ev
  · exact ctag_shiftRelCert hWp ev
  · exact ctag_shiftNRelCert hWp ev
  · exact ctag_shiftVerumCert hWp ev
  · exact ctag_shiftFalsumCert hWp ev
  · exact ctag_shiftAndCert hWp ev
  · exact ctag_shiftOrCert hWp ev
  · exact ctag_shiftAllCert hWp ev
  · exact ctag_shiftExsCert hWp ev

/-- The rows of the TERM-level pass are Horn rows too (whatever `ν`). -/
lemma ctag_tLeafRow {W : V} (hWp : W = certPieces) (ν kind ev : V) :
    sTag (mkStep W (tLeafRow ν kind) ev) = 0 := by
  have hf : tLeafRow ν kind = 124 ∨ tLeafRow ν kind = 125 ∨ tLeafRow ν kind = 118 ∨ tLeafRow ν kind = 119 := by
    unfold tLeafRow
    by_cases hν : ν = 2 <;> by_cases hk : kind = 0 <;> simp [hν, hk]
  rcases hf with h | h | h | h <;> rw [h]
  · exact ctag_eqOfBvar hWp ev
  · exact ctag_eqOfFvar hWp ev
  · exact ctag_termShiftBvarCert hWp ev
  · exact ctag_termShiftFvarCert hWp ev

lemma ctag_tFuncRow {W : V} (hWp : W = certPieces) (ν ev : V) : sTag (mkStep W (tFuncRow ν) ev) = 0 := by
  have hf : tFuncRow ν = 126 ∨ tFuncRow ν = 120 := by
    unfold tFuncRow; by_cases hν : ν = 2 <;> simp [hν]
  rcases hf with h | h <;> rw [h]
  · exact ctag_eqOfFunc hWp ev
  · exact ctag_termShiftFuncCert hWp ev

lemma ctag_vNilRow' {W : V} (hWp : W = certPieces) (ν ev : V) : sTag (mkStep W (vNilRow ν) ev) = 0 := by
  have hf : vNilRow ν = 121 ∨ vNilRow ν = 116 := by
    unfold vNilRow; by_cases hν : ν = 2 <;> simp [hν]
  rcases hf with h | h <;> rw [h]
  · exact ctag_eqRefl hWp ev
  · exact ctag_tshvNilCert hWp ev

lemma ctag_vAdjRow {W : V} (hWp : W = certPieces) (ν ev : V) : sTag (mkStep W (vAdjRow ν) ev) = 0 := by
  have hf : vAdjRow ν = 127 ∨ vAdjRow ν = 117 := by
    unfold vAdjRow; by_cases hν : ν = 2 <;> simp [hν]
  rcases hf with h | h <;> rw [h]
  · exact ctag_eqOfAdj hWp ev
  · exact ctag_tshvAdjCert hWp ev

/-- The walk's two `utvPi` bridge rows and the closed-symbol rows, read from `certPieces`. -/
lemma ctag_cert38 {W : V} (hWp : W = certPieces) (ev : V) : sTag (mkStep W (38 : V) ev) = 0 := by
  subst hWp
  rw [show (38 : V) = ((38 : ℕ) : V) by simp, mkStep_certPieces_lt 38 (by decide)]
  exact tag_isUTermVecOfSemitermVecLAct rfl ev
lemma ctag_cert39 {W : V} (hWp : W = certPieces) (ev : V) : sTag (mkStep W (39 : V) ev) = 0 := by
  subst hWp
  rw [show (39 : V) = ((39 : ℕ) : V) by simp, mkStep_certPieces_lt 39 (by decide)]
  exact tag_isUTermVecSigmaPiLAct rfl ev
lemma ctag_certFuncRow {W : V} (hWp : W = certPieces) (k f ev : V) : sTag (mkStep W (funcRow k f) ev) = 0 := by
  subst hWp
  have hf : ∃ m : ℕ, m < walkRowCount ∧ funcRow k f = (m : V) := by
    unfold funcRow
    by_cases h1 : k = 0
    · by_cases h2 : f = 0
      · exact ⟨9, by decide, by simp [h1, h2]⟩
      by_cases h3 : f = 1
      · exact ⟨10, by decide, by simp [h1, h2, h3]⟩
      by_cases h4 : f = 2
      · exact ⟨13, by decide, by simp [h1, h2, h3, h4]⟩
      · exact ⟨14, by decide, by simp [h1, h2, h3, h4]⟩
    · by_cases h2 : f = 0
      · exact ⟨11, by decide, by simp [h1, h2]⟩
      · exact ⟨12, by decide, by simp [h1, h2]⟩
  obtain ⟨m, hm, hfm⟩ := hf
  rw [hfm, mkStep_certPieces_lt m hm, ← hfm]
  exact tag_funcRow rfl k f ev
lemma ctag_certRelRow {W : V} (hWp : W = certPieces) (R ev : V) : sTag (mkStep W (relRow R) ev) = 0 := by
  subst hWp
  by_cases hR : R = 0
  · rw [relRow, if_pos hR, show (36 : V) = ((36 : ℕ) : V) by simp, mkStep_certPieces_lt 36 (by decide)]
    exact tag_isRelConst_eq rfl ev
  · rw [relRow, if_neg hR, show (37 : V) = ((37 : ℕ) : V) by simp, mkStep_certPieces_lt 37 (by decide)]
    exact tag_isRelConst_lt rfl ev
lemma ctag_congRow {W : V} (hWp : W = certPieces) (c ev : V) : sTag (mkStep W (congRow c) ev) = 0 := by
  by_cases hc : c = 0
  · rw [congRow, if_pos hc]; exact ctag_congNRel hWp ev
  · rw [congRow, if_neg hc]; exact ctag_congRel hWp ev

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **The term pass drops nothing and introduces no eigenvariable.** Stated over the GRAPH (the
function `passT` inside a Π₁ motive makes `definability` diverge — TRAP). -/
lemma passTGraph_noDrop_shifts (W ν n : V) (hWp : W = certPieces) : ∀ t, IsSemiterm LAct n t →
    ∀ i j y : V, PassTGraph W ν n t i j y → NoDrop y ∧ shiftsV y = 0 := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z hz i j y hy
    rw [PassTGraph.bvar_iff.mp hy, tLeafSteps]
    exact ⟨noDrop_single (Or.inl (ctag_tLeafRow hWp _ _ _)),
      by rw [shiftsV_single, if_neg (by rw [ctag_tLeafRow hWp]; simp)]⟩
  · intro a i j y hy
    rw [PassTGraph.fvar_iff.mp hy, tLeafSteps]
    exact ⟨noDrop_single (Or.inl (ctag_tLeafRow hWp _ _ _)),
      by rw [shiftsV_single, if_neg (by rw [ctag_tLeafRow hWp]; simp)]⟩
  · intro k f v hkf hv ih i j y hy
    have key : ∀ m ≤ k, ∀ i j z : V, PassVGraph W ν n k v m i j z → NoDrop z ∧ shiftsV z = 0 := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero =>
        intro _ i j z hz
        rw [PassVGraph.zero_iff.mp hz, vNilSteps]
        exact ⟨noDrop_single (Or.inl (ctag_vNilRow' hWp _ _)),
          by rw [shiftsV_single, if_neg (by rw [ctag_vNilRow' hWp]; simp)]⟩
      | succ m ihm =>
        intro hm i j z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hv.lh, tsub_add_cancel_of_le hm])
        set ct := descCountT W n (nthFromEnd v m) with hct
        rw [hnth'] at hyt
        obtain ⟨hnt, hst⟩ := ih _ hlt (i + 1) (j + 1) yt hyt
        obtain ⟨hnv, hsv⟩ := ihm (le_trans le_self_add hm) (i + 1 + ct) (j + 1 + ct) yv hyv
        rw [vAdjSteps]
        refine ⟨noDrop_appendV hnt (noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_cert38 hWp _))
          (noDrop_cons (Or.inl (ctag_cert39 hWp _)) (noDrop_single (Or.inl (ctag_vAdjRow hWp _ _)))))), ?_⟩
        rw [shiftsV_appendV, shiftsV_appendV, hst, hsv]
        have h3 : shiftsV (?[mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + ct) m], mkStep W 39 ?[cTV m, vRef (i + 1 + ct) m],
            mkStep W (vAdjRow ν) (vAdjWits ν n m ct i j)] : V) = 0 := by
          rw [shiftsV_cons, if_neg (by rw [ctag_cert38 hWp]; simp), shiftsV_cons,
            if_neg (by rw [ctag_cert39 hWp]; simp), shiftsV_single,
            if_neg (by rw [ctag_vAdjRow hWp]; simp)]
          simp
        rw [h3]
        simp
    obtain ⟨yv, _, hyv, rfl⟩ := PassTGraph.func_iff.mp hy
    obtain ⟨hnv, hsv⟩ := key k le_rfl (i + 1) (j + 1) yv hyv
    rw [tFuncSteps_eq]
    refine ⟨noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_certFuncRow hWp _ _ _))
      (noDrop_single (Or.inl (ctag_tFuncRow hWp _ _)))), ?_⟩
    rw [shiftsV_appendV, hsv, shiftsV_cons, if_neg (by rw [ctag_certFuncRow hWp]; simp),
      shiftsV_single, if_neg (by rw [ctag_tFuncRow hWp]; simp)]
    simp

/-- The same at the vector level. -/
lemma passVGraph_noDrop_shifts {W ν n : V} (hWp : W = certPieces) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, ∀ i j z : V, PassVGraph W ν n k v m i j z → NoDrop z ∧ shiftsV z = 0 := by
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _ i j z hz
    rw [PassVGraph.zero_iff.mp hz, vNilSteps]
    exact ⟨noDrop_single (Or.inl (ctag_vNilRow' hWp _ _)),
      by rw [shiftsV_single, if_neg (by rw [ctag_vNilRow' hWp]; simp)]⟩
  | succ m ihm =>
    intro hm i j z hz
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hv.lh, tsub_add_cancel_of_le hm])
    set ct := descCountT W n (nthFromEnd v m) with hct
    have hyt' : PassTGraph W ν n v.[k - (m + 1)] (i + 1) (j + 1) yt := hnth' ▸ hyt
    obtain ⟨hnt, hst⟩ := passTGraph_noDrop_shifts W ν n hWp _ (hv.nth hlt) (i + 1) (j + 1) yt hyt'
    obtain ⟨hnv, hsv⟩ := ihm (le_trans le_self_add hm) (i + 1 + ct) (j + 1 + ct) yv hyv
    rw [vAdjSteps]
    refine ⟨noDrop_appendV hnt (noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_cert38 hWp _))
      (noDrop_cons (Or.inl (ctag_cert39 hWp _)) (noDrop_single (Or.inl (ctag_vAdjRow hWp _ _)))))), ?_⟩
    rw [shiftsV_appendV, shiftsV_appendV, hst, hsv]
    have h3 : shiftsV (?[mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + ct) m], mkStep W 39 ?[cTV m, vRef (i + 1 + ct) m],
        mkStep W (vAdjRow ν) (vAdjWits ν n m ct i j)] : V) = 0 := by
      rw [shiftsV_cons, if_neg (by rw [ctag_cert38 hWp]; simp), shiftsV_cons,
        if_neg (by rw [ctag_cert39 hWp]; simp), shiftsV_single,
        if_neg (by rw [ctag_vAdjRow hWp]; simp)]
      simp
    rw [h3]
    simp

set_option maxHeartbeats 2000000 in
/-- **The formula pass drops nothing and introduces no eigenvariable.** -/
lemma passFGraph_noDrop_shifts (W : V) {ν : V} (hν : ν = 1 ∨ ν = 2) (hWp : W = certPieces) :
    ∀ {n r : V}, IsSemiformula LAct n r → ∀ i j y : V, PassFGraph W ν n r i j y → NoDrop y ∧ shiftsV y = 0 := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i j y : V, PassFGraph W ν n r i j y → NoDrop y ∧ shiftsV y = 0)
  · definability
  · intro n k R v hR hv i j y hy
    rw [PassFGraph.rel_iff.mp hy]
    obtain ⟨hnv, hsv⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl (i + 1) (j + 1) _ (passV_graph hv le_rfl)
    unfold fAtomSteps
    by_cases hν1 : ν = 1
    · rw [if_pos hν1]
      refine ⟨noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_certRelRow hWp _ _)) (noDrop_cons (Or.inl (ctag_eqRefl hWp _))
        (noDrop_cons (Or.inl (ctag_congRow hWp _ _)) (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inl rfl) _)))))), ?_⟩
      rw [shiftsV_appendV, hsv, shiftsV_cons, if_neg (by rw [ctag_certRelRow hWp]; simp), shiftsV_cons,
        if_neg (by rw [ctag_eqRefl hWp]; simp), shiftsV_cons, if_neg (by rw [ctag_congRow hWp]; simp),
        shiftsV_single, if_neg (by rw [ctag_fRow hWp hν (Or.inl rfl)]; simp)]
      simp
    · rw [if_neg hν1]
      refine ⟨noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_certRelRow hWp _ _))
        (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inl rfl) _)))), ?_⟩
      rw [shiftsV_appendV, hsv, shiftsV_cons, if_neg (by rw [ctag_certRelRow hWp]; simp), shiftsV_single,
        if_neg (by rw [ctag_fRow hWp hν (Or.inl rfl)]; simp)]
      simp
  · intro n k R v hR hv i j y hy
    rw [PassFGraph.nrel_iff.mp hy]
    obtain ⟨hnv, hsv⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl (i + 1) (j + 1) _ (passV_graph hv le_rfl)
    unfold fAtomSteps
    by_cases hν1 : ν = 1
    · rw [if_pos hν1]
      refine ⟨noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_certRelRow hWp _ _)) (noDrop_cons (Or.inl (ctag_eqRefl hWp _))
        (noDrop_cons (Or.inl (ctag_congRow hWp _ _)) (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inl rfl)) _)))))), ?_⟩
      rw [shiftsV_appendV, hsv, shiftsV_cons, if_neg (by rw [ctag_certRelRow hWp]; simp), shiftsV_cons,
        if_neg (by rw [ctag_eqRefl hWp]; simp), shiftsV_cons, if_neg (by rw [ctag_congRow hWp]; simp),
        shiftsV_single, if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inl rfl))]; simp)]
      simp
    · rw [if_neg hν1]
      refine ⟨noDrop_appendV hnv (noDrop_cons (Or.inl (ctag_certRelRow hWp _ _))
        (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inl rfl)) _)))), ?_⟩
      rw [shiftsV_appendV, hsv, shiftsV_cons, if_neg (by rw [ctag_certRelRow hWp]; simp), shiftsV_single,
        if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inl rfl))]; simp)]
      simp
  · intro n i j y hy
    rw [PassFGraph.verum_iff.mp hy, fConstSteps]
    exact ⟨noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inl rfl))) _)),
      by rw [shiftsV_single, if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inl rfl)))]; simp)]⟩
  · intro n i j y hy
    rw [PassFGraph.falsum_iff.mp hy, fConstSteps]
    exact ⟨noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) _)),
      by rw [shiftsV_single, if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; simp)]⟩
  · intro n p q _ _ ihp ihq i j y hy
    obtain ⟨yp, yq, _, _, hp, hq, rfl⟩ := PassFGraph.and_iff.mp hy
    obtain ⟨hnp, hsp⟩ := ihp _ _ yp hp
    obtain ⟨hnq, hsq⟩ := ihq _ _ yq hq
    rw [fBinSteps]
    refine ⟨noDrop_appendV hnp (noDrop_appendV hnq
      (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) _)))), ?_⟩
    rw [shiftsV_appendV, shiftsV_appendV, hsp, hsq, shiftsV_single,
      if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; simp)]
    simp
  · intro n p q _ _ ihp ihq i j y hy
    obtain ⟨yp, yq, _, _, hp, hq, rfl⟩ := PassFGraph.or_iff.mp hy
    obtain ⟨hnp, hsp⟩ := ihp _ _ yp hp
    obtain ⟨hnq, hsq⟩ := ihq _ _ yq hq
    rw [fBinSteps]
    refine ⟨noDrop_appendV hnp (noDrop_appendV hnq
      (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) _)))), ?_⟩
    rw [shiftsV_appendV, shiftsV_appendV, hsp, hsq, shiftsV_single,
      if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]; simp)]
    simp
  · intro n p _ ih i j y hy
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.all_iff.mp hy
    obtain ⟨hnb, hsb⟩ := ih _ _ yb hb
    rw [fQuantSteps]
    refine ⟨noDrop_appendV hnb
      (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) _))), ?_⟩
    rw [shiftsV_appendV, hsb, shiftsV_single,
      if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))]; simp)]
    simp
  · intro n p _ ih i j y hy
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.exs_iff.mp hy
    obtain ⟨hnb, hsb⟩ := ih _ _ yb hb
    rw [fQuantSteps]
    refine ⟨noDrop_appendV hnb
      (noDrop_single (Or.inl (ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))) _))), ?_⟩
    rw [shiftsV_appendV, hsb, shiftsV_single,
      if_neg (by rw [ctag_fRow hWp hν (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))]; simp)]
    simp

/-- **`certShift` and `certNeg` drop nothing and introduce no eigenvariable** — so a pass runs in a
FIXED context layout: the offsets `i` and `j` never move. -/
theorem certShift_noDrop_shifts {W n r i j : V} (hWp : W = certPieces) (hr : IsSemiformula LAct n r) :
    NoDrop (certShift W n r i j) ∧ shiftsV (certShift W n r i j) = 0 :=
  passFGraph_noDrop_shifts W (Or.inr rfl) hWp hr i j _ (certShift_graph hr)

theorem certNeg_noDrop_shifts {W n r i j : V} (hWp : W = certPieces) (hr : IsSemiformula LAct n r) :
    NoDrop (certNeg W n r i j) ∧ shiftsV (certNeg W n r i j) = 0 :=
  passFGraph_noDrop_shifts W (Or.inl rfl) hWp hr i j _ (certNeg_graph hr)

end passStruct

/-! ### 2.7 Length bounds (the cost prerequisite)

A pass emits ONE Horn step per formula node, plus at an atom the term pass (one step per term
node, three per vector entry). The `len_describe*_le` bounds of `Describe.lean` are the template.
-/

section passLen

lemma len_tLeafSteps (W ν kind z i j : V) : len (tLeafSteps W ν kind z i j) = 1 := by
  simp [tLeafSteps]
lemma len_vNilSteps (W ν : V) : len (vNilSteps W ν) = 1 := by simp [vNilSteps]
lemma len_tFuncSteps (W ν k f i j yv : V) : len (tFuncSteps W ν k f i j yv) = len yv + 2 := by
  rw [tFuncSteps_eq, len_appendV]; simp; norm_num
lemma len_vAdjSteps (W ν n m ct i j yt yv : V) :
    len (vAdjSteps W ν n m ct i j yt yv) = len yt + (len yv + 3) := by
  rw [vAdjSteps, len_appendV, len_appendV]; simp; norm_num
lemma len_fConstSteps (W ν c i j : V) : len (fConstSteps W ν c i j) = 1 := by simp [fConstSteps]
lemma len_fBinSteps (W ν c n cq dq i j yp yq : V) :
    len (fBinSteps W ν c n cq dq i j yp yq) = len yp + (len yq + 1) := by
  rw [fBinSteps, len_appendV, len_appendV]; simp
lemma len_fQuantSteps (W ν c n i j yb : V) : len (fQuantSteps W ν c n i j yb) = len yb + 1 := by
  rw [fQuantSteps, len_appendV]; simp
lemma len_fAtomSteps_of_ne {ν : V} (h : ν ≠ 1) (W c k R i j yv : V) :
    len (fAtomSteps W ν c k R i j yv) = len yv + 2 := by
  rw [fAtomSteps, if_neg h, len_appendV]; simp; norm_num
lemma len_fAtomSteps_one {ν : V} (h : ν = 1) (W c k R i j yv : V) :
    len (fAtomSteps W ν c k R i j yv) = len yv + 4 := by
  rw [fAtomSteps, if_pos h, len_appendV]; simp; norm_num

set_option maxHeartbeats 1000000 in
/-- **The term pass has `≤ 12|t|` steps** (the same shape as the walk). -/
lemma len_passTGraph_le (W ν n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i j y : V, PassTGraph W ν n t i j y → len y + 4 ≤ 12 * termLen LAct t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z hz i j y hy
    rw [PassTGraph.bvar_iff.mp hy, len_tLeafSteps, termLen_bvar]
    calc (1 : V) + 4 = 5 := by norm_num
      _ ≤ 12 := by norm_num
      _ ≤ 12 * z + 12 := le_add_self
      _ = 12 * (z + 1) := by ring
  · intro a i j y hy
    rw [PassTGraph.fvar_iff.mp hy, len_tLeafSteps, termLen_fvar]
    calc (1 : V) + 4 = 5 := by norm_num
      _ ≤ 12 := by norm_num
      _ ≤ 12 * a + 12 := le_add_self
      _ = 12 * (a + 1) := by ring
  · intro k f v hkf hv ih i j y hy
    have key : ∀ m ≤ k, ∀ i j z : V, PassVGraph W ν n k v m i j z →
        IsUTermVec LAct m (takeLast v m) ∧
        len z + 2 ≤ 12 * listSum (termLenVec LAct m (takeLast v m)) + 4 := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero =>
        intro _ i j z hz
        refine ⟨by simp, ?_⟩
        rw [PassVGraph.zero_iff.mp hz, len_vNilSteps]
        simp; norm_num
      | succ m ihm =>
        intro hm i j z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
        have hvlen : len v = k := hv.lh
        have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt
        obtain ⟨hU, hl⟩ := ihm (le_trans le_self_add hm) _ _ yv hyv
        have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        have h1 := ih _ hlt (i + 1) (j + 1) yt hyt
        rw [len_vAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
        calc len yt + (len yv + 3) + 2
            ≤ (len yv + 2) + (len yt + 4) := by
              rw [show (len yv + 2) + (len yt + 4) = len yt + (len yv + 3) + 2 + 1 by ring]
              exact le_self_add
          _ ≤ (12 * listSum (termLenVec LAct m (takeLast v m)) + 4) + 12 * termLen LAct v.[k - (m + 1)] :=
            add_le_add hl h1
          _ = 12 * termLen LAct v.[k - (m + 1)] + 12 * listSum (termLenVec LAct m (takeLast v m)) + 4 := by ring
    obtain ⟨yv, _, hyv, rfl⟩ := PassTGraph.func_iff.mp hy
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨_, h⟩ := key k le_rfl (i + 1) (j + 1) yv hyv
    rw [htl] at h
    rw [len_tFuncSteps, termLen_func hkf hv.isUTerm]
    calc len yv + 2 + 4 = (len yv + 2) + 4 := by ring
      _ ≤ (12 * listSum (termLenVec LAct k v) + 4) + 4 := add_le_add h le_rfl
      _ = 12 * listSum (termLenVec LAct k v) + 8 := by ring
      _ ≤ 12 * listSum (termLenVec LAct k v) + 12 := add_le_add le_rfl (by norm_num)
      _ = 12 * (listSum (termLenVec LAct k v) + 1) := by ring

set_option maxHeartbeats 1000000 in
/-- The vector level of the term pass, as a standalone bound. -/
lemma len_passVGraph_le_aux (W ν n : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i j z : V, PassVGraph W ν n k v m i j z →
      len z + 2 ≤ 12 * listSum (termLenVec LAct m (takeLast v m)) + 4 := by
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i j z hz
    rw [PassVGraph.zero_iff.mp hz, len_vNilSteps]
    simp; norm_num
  | succ m ihm =>
    intro hm
    have hvlen : len v = k := hv.lh
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    obtain ⟨hU, hl⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i j z hz
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt
    have h1 := len_passTGraph_le W ν n _ ht (i + 1) (j + 1) yt hyt
    have h2 := hl _ _ yv hyv
    rw [len_vAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
    calc len yt + (len yv + 3) + 2
        ≤ (len yv + 2) + (len yt + 4) := by
          rw [show (len yv + 2) + (len yt + 4) = len yt + (len yv + 3) + 2 + 1 by ring]
          exact le_self_add
      _ ≤ (12 * listSum (termLenVec LAct m (takeLast v m)) + 4) + 12 * termLen LAct v.[k - (m + 1)] :=
        add_le_add h2 h1
      _ = 12 * termLen LAct v.[k - (m + 1)] + 12 * listSum (termLenVec LAct m (takeLast v m)) + 4 := by ring

lemma len_passVGraph_le (W ν n : V) {k v : V} (hv : IsSemitermVec LAct k n v) {m : V} (hm : m ≤ k)
    (i j z : V) (hz : PassVGraph W ν n k v m i j z) :
    len z + 2 ≤ 12 * listSum (termLenVec LAct m (takeLast v m)) + 4 :=
  (len_passVGraph_le_aux W ν n hv m hm).2 i j z hz

set_option maxHeartbeats 1000000 in
/-- **The formula pass has `≤ 12|r|` steps.** -/
lemma len_passFGraph_le (W : V) {ν : V} (hν : ν = 1 ∨ ν = 2) :
    ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i j y : V, PassFGraph W ν n r i j y → len y + 4 ≤ 12 * formulaLen LAct r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i j y : V, PassFGraph W ν n r i j y → len y + 4 ≤ 12 * formulaLen LAct r)
  · definability
  · intro n k R v hkR hv i j y hy
    rw [PassFGraph.rel_iff.mp hy, formulaLen_rel hkR hv.isUTerm]
    have hb := len_passVGraph_le W ν n hv (le_refl k) (i + 1) (j + 1) _ (passV_graph hv le_rfl)
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    rw [htl] at hb
    by_cases hν1 : ν = 1
    · rw [len_fAtomSteps_one hν1]
      calc len (passV W ν n k v k (i + 1) (j + 1)) + 4 + 4
          = (len (passV W ν n k v k (i + 1) (j + 1)) + 2) + 6 := by ring
        _ ≤ (12 * listSum (termLenVec LAct k v) + 4) + 6 := add_le_add hb le_rfl
        _ = 12 * listSum (termLenVec LAct k v) + 10 := by ring
        _ ≤ 12 * listSum (termLenVec LAct k v) + 12 := add_le_add le_rfl (by norm_num)
        _ = 12 * (listSum (termLenVec LAct k v) + 1) := by ring
    · rw [len_fAtomSteps_of_ne hν1]
      calc len (passV W ν n k v k (i + 1) (j + 1)) + 2 + 4
          = (len (passV W ν n k v k (i + 1) (j + 1)) + 2) + 4 := by ring
        _ ≤ (12 * listSum (termLenVec LAct k v) + 4) + 4 := add_le_add hb le_rfl
        _ = 12 * listSum (termLenVec LAct k v) + 8 := by ring
        _ ≤ 12 * listSum (termLenVec LAct k v) + 12 := add_le_add le_rfl (by norm_num)
        _ = 12 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n k R v hkR hv i j y hy
    rw [PassFGraph.nrel_iff.mp hy, formulaLen_nrel hkR hv.isUTerm]
    have hb := len_passVGraph_le W ν n hv (le_refl k) (i + 1) (j + 1) _ (passV_graph hv le_rfl)
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    rw [htl] at hb
    by_cases hν1 : ν = 1
    · rw [len_fAtomSteps_one hν1]
      calc len (passV W ν n k v k (i + 1) (j + 1)) + 4 + 4
          = (len (passV W ν n k v k (i + 1) (j + 1)) + 2) + 6 := by ring
        _ ≤ (12 * listSum (termLenVec LAct k v) + 4) + 6 := add_le_add hb le_rfl
        _ = 12 * listSum (termLenVec LAct k v) + 10 := by ring
        _ ≤ 12 * listSum (termLenVec LAct k v) + 12 := add_le_add le_rfl (by norm_num)
        _ = 12 * (listSum (termLenVec LAct k v) + 1) := by ring
    · rw [len_fAtomSteps_of_ne hν1]
      calc len (passV W ν n k v k (i + 1) (j + 1)) + 2 + 4
          = (len (passV W ν n k v k (i + 1) (j + 1)) + 2) + 4 := by ring
        _ ≤ (12 * listSum (termLenVec LAct k v) + 4) + 4 := add_le_add hb le_rfl
        _ = 12 * listSum (termLenVec LAct k v) + 8 := by ring
        _ ≤ 12 * listSum (termLenVec LAct k v) + 12 := add_le_add le_rfl (by norm_num)
        _ = 12 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n i j y hy
    rw [PassFGraph.verum_iff.mp hy, len_fConstSteps, formulaLen_verum]; norm_num
  · intro n i j y hy
    rw [PassFGraph.falsum_iff.mp hy, len_fConstSteps, formulaLen_falsum]; norm_num
  · intro n p q hp hq ihp ihq i j y hy
    obtain ⟨yp, yq, _, _, h₁, h₂, rfl⟩ := PassFGraph.and_iff.mp hy
    rw [len_fBinSteps, formulaLen_and hp.isUFormula hq.isUFormula]
    calc len yp + (len yq + 1) + 4 ≤ (len yp + 4) + (len yq + 4) := by
          rw [show (len yp + 4) + (len yq + 4) = len yp + (len yq + 1) + 4 + 3 by ring]; exact le_self_add
      _ ≤ 12 * formulaLen LAct p + 12 * formulaLen LAct q := add_le_add (ihp _ _ yp h₁) (ihq _ _ yq h₂)
      _ ≤ 12 * (formulaLen LAct p + formulaLen LAct q + 1) := by
          rw [show 12 * (formulaLen LAct p + formulaLen LAct q + 1)
            = 12 * formulaLen LAct p + 12 * formulaLen LAct q + 12 by ring]; exact le_self_add
  · intro n p q hp hq ihp ihq i j y hy
    obtain ⟨yp, yq, _, _, h₁, h₂, rfl⟩ := PassFGraph.or_iff.mp hy
    rw [len_fBinSteps, formulaLen_or hp.isUFormula hq.isUFormula]
    calc len yp + (len yq + 1) + 4 ≤ (len yp + 4) + (len yq + 4) := by
          rw [show (len yp + 4) + (len yq + 4) = len yp + (len yq + 1) + 4 + 3 by ring]; exact le_self_add
      _ ≤ 12 * formulaLen LAct p + 12 * formulaLen LAct q := add_le_add (ihp _ _ yp h₁) (ihq _ _ yq h₂)
      _ ≤ 12 * (formulaLen LAct p + formulaLen LAct q + 1) := by
          rw [show 12 * (formulaLen LAct p + formulaLen LAct q + 1)
            = 12 * formulaLen LAct p + 12 * formulaLen LAct q + 12 by ring]; exact le_self_add
  · intro n p hp ih i j y hy
    obtain ⟨yb, _, h₁, rfl⟩ := PassFGraph.all_iff.mp hy
    rw [len_fQuantSteps, formulaLen_all hp.isUFormula]
    calc len yb + 1 + 4 ≤ (len yb + 4) + 1 := le_of_eq (by ring)
      _ ≤ 12 * formulaLen LAct p + 1 := add_le_add (ih _ _ yb h₁) le_rfl
      _ ≤ 12 * (formulaLen LAct p + 1) := by
          rw [show 12 * (formulaLen LAct p + 1) = 12 * formulaLen LAct p + 12 by ring]
          exact add_le_add le_rfl (by norm_num)
  · intro n p hp ih i j y hy
    obtain ⟨yb, _, h₁, rfl⟩ := PassFGraph.exs_iff.mp hy
    rw [len_fQuantSteps, formulaLen_exs hp.isUFormula]
    calc len yb + 1 + 4 ≤ (len yb + 4) + 1 := le_of_eq (by ring)
      _ ≤ 12 * formulaLen LAct p + 1 := add_le_add (ih _ _ yb h₁) le_rfl
      _ ≤ 12 * (formulaLen LAct p + 1) := by
          rw [show 12 * (formulaLen LAct p + 1) = 12 * formulaLen LAct p + 12 by ring]
          exact add_le_add le_rfl (by norm_num)

/-- **`certShift`/`certNeg` have `≤ 12|r|` steps.** -/
theorem len_certShift_le {W n r i j : V} (hr : IsSemiformula LAct n r) :
    len (certShift W n r i j) + 4 ≤ 12 * formulaLen LAct r :=
  len_passFGraph_le W (Or.inr rfl) hr i j _ (certShift_graph hr)

theorem len_certNeg_le {W n r i j : V} (hr : IsSemiformula LAct n r) :
    len (certNeg W n r i j) + 4 ≤ 12 * formulaLen LAct r :=
  len_passFGraph_le W (Or.inl rfl) hr i j _ (certNeg_graph hr)

end passLen

/-! ## Part 3 — the bridge to `Layout.lean`'s identification template

`Layout.lean` (`:53`) records the bridge from the walk's final context to `DossierAt` as NOT in
that file. Its first half — that the two recursions count the SAME number of eigenvariables,
`eqCount r = descCountF W n r` — is proved here: the identification template `eqFT`
(`Layout.lean:4560ff`) and the walk `descFw` (`Describe.lean:3439ff`) have the same node arities
(`bvarT/fvarT/constT` emit `1`, `binT` `π₁ yp + π₁ yq + 1`, `quantT`/`atomT`/`funcT` `π₁ + 1`,
`nilT` `0`, `adjT` `π₁ ih + π₁ p + 1` — exactly `descCountT`/`descCountF`'s arities).
-/

section countBridge

lemma pi1_bvarT (z : V) : π₁ (bvarT z) = 1 := by rw [bvarT, pi₁_pair]
lemma pi1_fvarT (x : V) : π₁ (fvarT x) = 1 := by rw [fvarT, pi₁_pair]
lemma pi1_funcT (k f d : V) : π₁ (funcT k f d) = π₁ d + 1 := by rw [funcT, pi₁_pair]
lemma pi1_nilT (w : V) : π₁ (nilT w) = 0 := by rw [nilT, pi₁_pair]
lemma pi1_adjT (j p ih : V) : π₁ (adjT j p ih) = π₁ ih + π₁ p + 1 := by rw [adjT, pi₁_pair]
lemma pi1_constT (kind row : V) : π₁ (constT kind row) = 1 := by rw [constT, pi₁_pair]
lemma pi1_binT (kind row yp yq : V) : π₁ (binT kind row yp yq) = π₁ yp + π₁ yq + 1 := by
  rw [binT, pi₁_pair]
lemma pi1_quantT (kind row yp : V) : π₁ (quantT kind row yp) = π₁ yp + 1 := by rw [quantT, pi₁_pair]
lemma pi1_atomT (kind row k R d : V) : π₁ (atomT kind row k R d) = π₁ d + 1 := by rw [atomT, pi₁_pair]

/-- **The two term recursions have the same count.** -/
lemma pi1_eqT_eq_descCountT (W n : V) : ∀ t, IsSemiterm LAct n t → π₁ (eqT t) = descCountT W n t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z _; rw [eqT_bvar, pi1_bvarT, descCountT_bvar]
  · intro a; rw [eqT_fvar, pi1_fvarT, descCountT_fvar]
  · intro k f v hkf hv ih
    have key : ∀ m ≤ k, π₁ (eqVecAux (eqTVec k v) m) = π₁ (descriptionsAux W n (descTVec W n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [eqVecAux_zero, pi1_nilT, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (eqTVec k v) m = eqT v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_eqTVec hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_eqTVec hv.isUTerm hlt]
        have h2 : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        rw [eqVecAux_succ, h1, pi1_adjT, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm), ih _ hlt]
        rfl
    rw [eqT_func hkf hv.isUTerm, pi1_funcT, descCountT_func W n hkf hv.isUTerm, key k le_rfl]

/-- **The bridge: the identification template and the walk introduce the same number of
eigenvariables** (`Layout.lean:53`'s missing half). -/
theorem eqCount_eq_descCountF (W : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    eqCount r = descCountF W n r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction (P := fun n r ↦ eqCount r = descCountF W n r)
  · definability
  · intro n k R v hkR hv
    have key : ∀ m ≤ k, π₁ (eqVecAux (eqTVec k v) m) = π₁ (descriptionsAux W n (descTVec W n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [eqVecAux_zero, pi1_nilT, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (eqTVec k v) m = eqT v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_eqTVec hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_eqTVec hv.isUTerm hlt]
        have h2 : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        rw [eqVecAux_succ, h1, pi1_adjT, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm), pi1_eqT_eq_descCountT W n _ (hv.nth hlt)]
        rfl
    rw [eqCount, eqFT_rel hkR hv.isUTerm, pi1_atomT, descCountF_rel W n hkR hv, key k le_rfl]
  · intro n k R v hkR hv
    have key : ∀ m ≤ k, π₁ (eqVecAux (eqTVec k v) m) = π₁ (descriptionsAux W n (descTVec W n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [eqVecAux_zero, pi1_nilT, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (eqTVec k v) m = eqT v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_eqTVec hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_eqTVec hv.isUTerm hlt]
        have h2 : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        rw [eqVecAux_succ, h1, pi1_adjT, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm), pi1_eqT_eq_descCountT W n _ (hv.nth hlt)]
        rfl
    rw [eqCount, eqFT_nrel hkR hv.isUTerm, pi1_atomT, descCountF_nrel W n hkR hv, key k le_rfl]
  · intro n; rw [eqCount, eqFT_verum, pi1_constT, descCountF_verum]
  · intro n; rw [eqCount, eqFT_falsum, pi1_constT, descCountF_falsum]
  · intro n p q hp hq ihp ihq
    rw [eqCount, eqFT_and hp.isUFormula hq.isUFormula, pi1_binT, descCountF_and W n hp hq]
    rw [eqCount] at ihp ihq
    rw [ihp, ihq]
  · intro n p q hp hq ihp ihq
    rw [eqCount, eqFT_or hp.isUFormula hq.isUFormula, pi1_binT, descCountF_or W n hp hq]
    rw [eqCount] at ihp ihq
    rw [ihp, ihq]
  · intro n p hp ih
    rw [eqCount, eqFT_all hp.isUFormula, pi1_quantT, descCountF_all W n hp]
    rw [eqCount] at ih
    rw [ih]
  · intro n p hp ih
    rw [eqCount, eqFT_exs hp.isUFormula, pi1_quantT, descCountF_exs W n hp]
    rw [eqCount] at ih
    rw [ih]

end countBridge

/-! ## Part 4 — applicability: the pass runs and leaves the root fact

The remaining two conjuncts of `certShift_ok`. The pass runs in a context holding BOTH dossiers —
the source `t` at offset `i` and the image `termShift t` at offset `j` — and every emitted row's
antecedents are exactly the shape facts the `dossT_*`/`dossV_*` decomposition lemmas read off
them. Every step is then applicable and the final context holds `tshFact &j &i`.

**Two piece tables.** The dossiers are the WALK's output, so they are stated at `Wd = walkPieces`
(`dossT_*` demand it); the pass's own steps are read from `W = certPieces`. The offsets and the
`describeT` counts belong to `Wd`.

**`M = 9`.** `CertRows.lean`'s convention: `cok_tsvAdjCert` is stated at `M = 9`, every other
`cok_` at `M = 8`; the siblings are lifted with `StepOK.mono`/`ListOK.mono` through `h89`.
-/

/-! ### 4.-1 The walk is the same over `certPieces` as over `walkPieces`

The walk only ever names rows `< walkRowCount`, and `certPieces` extends `walkPieces` entrywise
(`mkStep_certPieces_lt`), so every walk object — `descT`, `descTVec`, `descriptionsAux`, `descFw` and
hence `describeT`/`describeF`/`descCountT`/`descCountF` — is UNCHANGED. The pass may therefore run
over ONE piece table, `certPieces`, with the dossiers stated at `walkPieces` and transported here.
-/

section pieceInvariance

/-- The walk's counts are the same over the two piece tables. -/
theorem descCountT_certPieces (n : V) : ∀ t, IsSemiterm LAct n t →
    descCountT (certPieces : V) n t = descCountT (walkPieces : V) n t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z _; rw [descCountT_bvar, descCountT_bvar]
  · intro a; rw [descCountT_fvar, descCountT_fvar]
  · intro k f v hkf hv ih
    have key : ∀ m ≤ k, π₁ (descriptionsAux (certPieces : V) n (descTVec (certPieces : V) n k v) m) =
        π₁ (descriptionsAux (walkPieces : V) n (descTVec (walkPieces : V) n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero =>
        intro _
        rw [descriptionsAux_zero, descriptionsAux_zero, nilNode, nilNode, pi₁_pair, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : ∀ Wx : V, nthFromEnd (descTVec Wx n k v) m = descT Wx n v.[k - (m + 1)] := fun Wx ↦ by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wx n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wx n hv.isUTerm hlt]
        rw [descriptionsAux_succ, h1, adjNode, pi₁_pair, descriptionsAux_succ, h1, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm)]
        have := ih _ hlt
        rw [descCountT, descCountT] at this
        rw [this]
    rw [descCountT_func _ n hkf hv.isUTerm, descCountT_func _ n hkf hv.isUTerm, key k le_rfl]

end pieceInvariance

/-! ### 4.0 Count preservation under `termShift`

The source and the image are walked in PARALLEL, so the two dossiers' offsets must advance in
lock-step: the walk of `termShift t` introduces exactly as many eigenvariables as the walk of `t`
(`termShift` is structure-preserving; only the `fvar` leaves change, and a leaf costs `1` either
way).
-/

section shiftCount

set_option maxHeartbeats 1000000 in
/-- **The walk of `termShift t` has the same eigenvariable count as the walk of `t`.** -/
theorem descCountT_termShift (Wd n : V) : ∀ t, IsSemiterm LAct n t →
    descCountT Wd n (termShift LAct t) = descCountT Wd n t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z hz; rw [termShift_bvar]
  · intro a; rw [termShift_fvar, descCountT_fvar, descCountT_fvar]
  · intro k f v hkf hv ih
    have hvs : IsSemitermVec LAct k n (termShiftVec LAct k v) := hv.termShiftVec
    have key : ∀ m ≤ k, π₁ (descriptionsAux Wd n (descTVec Wd n k (termShiftVec LAct k v)) m) =
        π₁ (descriptionsAux Wd n (descTVec Wd n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [descriptionsAux_zero, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (descTVec Wd n k (termShiftVec LAct k v)) m =
            descT Wd n (termShiftVec LAct k v).[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hvs.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hvs.isUTerm hlt]
        have h2 : nthFromEnd (descTVec Wd n k v) m = descT Wd n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hv.isUTerm hlt]
        have h3 : (termShiftVec LAct k v).[k - (m + 1)] = termShift LAct v.[k - (m + 1)] :=
          nth_termShiftVec hv.isUTerm hlt
        rw [descriptionsAux_succ, h1, h3, adjNode, pi₁_pair, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm)]
        have := ih _ hlt
        rw [descCountT, descCountT] at this
        rw [this]
    rw [termShift_func hkf hv.isUTerm, descCountT_func Wd n hkf hvs.isUTerm,
      descCountT_func Wd n hkf hv.isUTerm, key k le_rfl]

set_option maxHeartbeats 1000000 in
/-- **The walk of `shift r` has the same eigenvariable count as the walk of `r`** — the formula-level
twin, i.e. `outCount Wd 2 n r = descCountF Wd n r`, so the shift pass's two offsets advance in
lock-step. -/
theorem descCountF_shift (Wd : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    descCountF Wd n (shift LAct r) = descCountF Wd n r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ descCountF Wd n (shift LAct r) = descCountF Wd n r)
  · definability
  · intro n k R v hkR hv
    have hvs : IsSemitermVec LAct k n (termShiftVec LAct k v) := hv.termShiftVec
    have key : ∀ m ≤ k, π₁ (descriptionsAux Wd n (descTVec Wd n k (termShiftVec LAct k v)) m) =
        π₁ (descriptionsAux Wd n (descTVec Wd n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [descriptionsAux_zero, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (descTVec Wd n k (termShiftVec LAct k v)) m =
            descT Wd n (termShiftVec LAct k v).[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hvs.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hvs.isUTerm hlt]
        have h2 : nthFromEnd (descTVec Wd n k v) m = descT Wd n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hv.isUTerm hlt]
        have h3 : (termShiftVec LAct k v).[k - (m + 1)] = termShift LAct v.[k - (m + 1)] :=
          nth_termShiftVec hv.isUTerm hlt
        rw [descriptionsAux_succ, h1, h3, adjNode, pi₁_pair, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm)]
        have := descCountT_termShift Wd n _ (hv.nth hlt)
        rw [descCountT, descCountT] at this
        rw [this]
    rw [shift_rel hkR hv.isUTerm, descCountF_rel Wd n hkR hvs, descCountF_rel Wd n hkR hv, key k le_rfl]
  · intro n k R v hkR hv
    have hvs : IsSemitermVec LAct k n (termShiftVec LAct k v) := hv.termShiftVec
    have key : ∀ m ≤ k, π₁ (descriptionsAux Wd n (descTVec Wd n k (termShiftVec LAct k v)) m) =
        π₁ (descriptionsAux Wd n (descTVec Wd n k v) m) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => definability
      | zero => intro _; rw [descriptionsAux_zero, descriptionsAux_zero, nilNode, pi₁_pair]
      | succ m ihm =>
        intro hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have h1 : nthFromEnd (descTVec Wd n k (termShiftVec LAct k v)) m =
            descT Wd n (termShiftVec LAct k v).[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hvs.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hvs.isUTerm hlt]
        have h2 : nthFromEnd (descTVec Wd n k v) m = descT Wd n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1))
            (by rw [len_descTVec Wd n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec Wd n hv.isUTerm hlt]
        have h3 : (termShiftVec LAct k v).[k - (m + 1)] = termShift LAct v.[k - (m + 1)] :=
          nth_termShiftVec hv.isUTerm hlt
        rw [descriptionsAux_succ, h1, h3, adjNode, pi₁_pair, descriptionsAux_succ, h2, adjNode, pi₁_pair,
          ihm (le_trans le_self_add hm)]
        have := descCountT_termShift Wd n _ (hv.nth hlt)
        rw [descCountT, descCountT] at this
        rw [this]
    rw [shift_nrel hkR hv.isUTerm, descCountF_nrel Wd n hkR hvs, descCountF_nrel Wd n hkR hv, key k le_rfl]
  · intro n; rw [shift_verum]
  · intro n; rw [shift_falsum]
  · intro n p q hp hq ihp ihq
    rw [shift_and hp.isUFormula hq.isUFormula, descCountF_and Wd n hp.shift hq.shift,
      descCountF_and Wd n hp hq, ihp, ihq]
  · intro n p q hp hq ihp ihq
    rw [shift_or hp.isUFormula hq.isUFormula, descCountF_or Wd n hp.shift hq.shift,
      descCountF_or Wd n hp hq, ihp, ihq]
  · intro n p hp ih
    rw [shift_all hp.isUFormula, descCountF_all Wd n hp.shift, descCountF_all Wd n hp, ih]
  · intro n p hp ih
    rw [shift_exs hp.isUFormula, descCountF_exs Wd n hp.shift, descCountF_exs Wd n hp, ih]

/-- The shift pass's offsets advance in lock-step: `outCount Wd 2 n r = descCountF Wd n r`. -/
theorem outCount_shift {Wd n r : V} (hr : IsSemiformula LAct n r) :
    outCount Wd 2 n r = descCountF Wd n r := by
  rw [outCount, imgF_of_ne (V := V) (ν := 2) (by simp), descCountF_shift Wd hr]

end shiftCount

section certOK

/-- The `M = 8 ≤ 9` coercion the mixed-arity certification table needs. -/
lemma h89 : ((8 : ℕ) : V) ≤ ((9 : ℕ) : V) := by exact_mod_cast (by decide : (8 : ℕ) ≤ 9)

end certOK

/-! ### 4.1 Helpers: constructor-independent dossier facts, the count bridges, the E-bounds

The applicability proofs read three kinds of facts off the dossiers: the per-constructor shape
facts (`dossT_*`/`dossF_*`/`dossV_succ`), the constructor-INDEPENDENT `tPiFact`/`piFact` of every
node (`dossT_tPi`/`dossF_pi`, from the walk's own root fact) and the vector-level `tvPiFact`
(`dossV_tvPi`, uniform over the empty and the non-empty vector: `vRef i 0 = 𝟎 = cT 0`). The pass's
own offsets are computed over `certPieces` while the dossiers count over `walkPieces`
(`descCountF_certPieces` completes `descCountT_certPieces`), and the `neg` family's output side
counts like its input (`descCountF_neg`).
-/

section certHelpers

variable {tbl N : V} (htbl : TableOK tbl N) (hW : WalkTable tbl) {Wd : V} (hWd : Wd = walkPieces)
include htbl hW hWd

/-- Every term dossier holds `tPiF (cT n) &i` (the walk's root fact, transported). -/
lemma dossT_tPi {Γ n t i : V} (ht : IsSemiterm LAct n t) (h : DossT Wd Γ n t i) :
    neg LAct (tPiFact (cTV n) (^&i)) ∈ Γ := by
  obtain ⟨_, _, _, _, hmem⟩ := describeT_ok htbl hW ht (E := 2 * n + 2 * termLen LAct t + 8) le_rfl (Γ := 0) IsFormulaSet.empty
  rw [← hWd] at hmem
  have := h _ hmem
  rwa [shiftIterV_neg (isFormula_tPiFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_tPiFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at this

/-- Every formula dossier holds `piF (cT n) &i`. -/
lemma dossF_pi {Γ n r i : V} (hr : IsSemiformula LAct n r) (h : DossF Wd Γ n r i) :
    neg LAct (piFact (cTV n) (^&i)) ∈ Γ := by
  obtain ⟨_, _, _, _, hmem⟩ := describeF_ok htbl hW hr (E := 2 * n + 2 * formulaLen LAct r + 8) le_rfl (Γ := 0) IsFormulaSet.empty
  rw [← hWd] at hmem
  have := h _ hmem
  rwa [shiftIterV_neg (isFormula_piFact (cTV_semiterm_LAct 0 _) (by simp)), shiftIterV_piFact (cTV_semiterm_LAct 0 _) (by simp),
    termShiftIterV_fvar, termShiftIterV_cTV, zero_add] at this

/-- The walk's eigenvariable counts are bounded by the lengths (read off `describeT_ok`/`describeF_ok`). -/
lemma descCountT_walk_le {n t : V} (ht : IsSemiterm LAct n t) : descCountT Wd n t + 1 ≤ 2 * termLen LAct t := by
  have := (describeT_ok htbl hW ht (E := 2 * n + 2 * termLen LAct t + 8) le_rfl (Γ := 0) IsFormulaSet.empty).2.2.2.1
  rwa [← hWd] at this
lemma descCountF_walk_le {n r : V} (hr : IsSemiformula LAct n r) : descCountF Wd n r + 1 ≤ 2 * formulaLen LAct r := by
  have := (describeF_ok htbl hW hr (E := 2 * n + 2 * formulaLen LAct r + 8) le_rfl (Γ := 0) IsFormulaSet.empty).2.2.2.1
  rwa [← hWd] at this

/-- The empty vector's dossier: `tvPiF (cT 0) (cT n) (cT 0)` (the `nilNode`'s bridge row). -/
lemma dossV_zero {Γ n k v i : V} (h : DossV Wd Γ n k v 0 i) :
    neg LAct (tvPiFact (cTV 0) (cTV n) (cTV 0)) ∈ Γ := by
  have h2 : neg LAct (tvPiFact (cTV 0) (cTV n) (cTV 0)) ∈ finalCtx 0 (π₂ (descriptionsAux Wd n (descTVec Wd n k v) 0)) := by
    rw [descriptionsAux_zero, nilNode, pi₂_pair, finalCtx_cons, finalCtx_single,
      ctx_isSemitermVecSigmaPiLAct hWd (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _)]
    exact mem_insert_self'
  have := h _ h2
  rwa [shiftIterV_neg (isFormula_tvPiFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _)),
    shiftIterV_tvPiFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _),
    termShiftIterV_cTV, termShiftIterV_cTV] at this

/-- The vector-level `tvPiF (cT m) (cT n) ⟨v⟩` of a vector dossier, uniformly in `m`. -/
lemma dossV_tvPi {Γ n k v m i : V} (hv : IsSemitermVec LAct k n v) (hm : m ≤ k) (h : DossV Wd Γ n k v m i) :
    neg LAct (tvPiFact (cTV m) (cTV n) (vRef i m)) ∈ Γ := by
  rcases zero_or_succ m with rfl | ⟨m, rfl⟩
  · rw [vRef_zero, ← cTV_zero]; exact dossV_zero htbl hW hWd h
  · rw [vRef_of_ne (ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self))]
    exact (dossV_succ htbl hW hWd hv hm h).2.1

end certHelpers

section countBridges

/-- The vector walk's count is the same over the two piece tables. -/
theorem descriptionsAux_count_certPieces (n : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, π₁ (descriptionsAux (certPieces : V) n (descTVec (certPieces : V) n k v) m) =
      π₁ (descriptionsAux (walkPieces : V) n (descTVec (walkPieces : V) n k v) m) := by
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _
    rw [descriptionsAux_zero, descriptionsAux_zero, nilNode, nilNode, pi₁_pair, pi₁_pair]
  | succ m ihm =>
    intro hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have h1 : ∀ Wx : V, nthFromEnd (descTVec Wx n k v) m = descT Wx n v.[k - (m + 1)] := fun Wx ↦ by
      rw [nthFromEnd_eq (a := k - (m + 1))
        (by rw [len_descTVec Wx n hv.isUTerm, tsub_add_cancel_of_le hm]),
        nth_descTVec Wx n hv.isUTerm hlt]
    rw [descriptionsAux_succ, h1, adjNode, pi₁_pair, descriptionsAux_succ, h1, adjNode, pi₁_pair,
      ihm (le_trans le_self_add hm)]
    have := descCountT_certPieces n _ (hv.nth hlt)
    rw [descCountT, descCountT] at this
    rw [this]

/-- The formula walk's count is the same over the two piece tables. -/
theorem descCountF_certPieces : ∀ {n r : V}, IsSemiformula LAct n r →
    descCountF (certPieces : V) n r = descCountF (walkPieces : V) n r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ descCountF (certPieces : V) n r = descCountF (walkPieces : V) n r)
  · definability
  · intro n k R v hkR hv
    rw [descCountF_rel _ n hkR hv, descCountF_rel _ n hkR hv, descriptionsAux_count_certPieces n hv k le_rfl]
  · intro n k R v hkR hv
    rw [descCountF_nrel _ n hkR hv, descCountF_nrel _ n hkR hv, descriptionsAux_count_certPieces n hv k le_rfl]
  · intro n; rw [descCountF_verum, descCountF_verum]
  · intro n; rw [descCountF_falsum, descCountF_falsum]
  · intro n p q hp hq ihp ihq
    rw [descCountF_and _ n hp hq, descCountF_and _ n hp hq, ihp, ihq]
  · intro n p q hp hq ihp ihq
    rw [descCountF_or _ n hp hq, descCountF_or _ n hp hq, ihp, ihq]
  · intro n p hp ih
    rw [descCountF_all _ n hp, descCountF_all _ n hp, ih]
  · intro n p hp ih
    rw [descCountF_exs _ n hp, descCountF_exs _ n hp, ih]

/-- **The walk of `neg r` has the same eigenvariable count as the walk of `r`** (`neg` swaps
constructors pairwise and leaves the atoms' vectors alone). -/
theorem descCountF_neg (Wd : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    descCountF Wd n (neg LAct r) = descCountF Wd n r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ descCountF Wd n (neg LAct r) = descCountF Wd n r)
  · definability
  · intro n k R v hkR hv
    rw [neg_rel hkR hv.isUTerm, descCountF_nrel Wd n hkR hv, descCountF_rel Wd n hkR hv]
  · intro n k R v hkR hv
    rw [neg_nrel hkR hv.isUTerm, descCountF_rel Wd n hkR hv, descCountF_nrel Wd n hkR hv]
  · intro n; rw [neg_verum, descCountF_falsum, descCountF_verum]
  · intro n; rw [neg_falsum, descCountF_verum, descCountF_falsum]
  · intro n p q hp hq ihp ihq
    rw [neg_and hp.isUFormula hq.isUFormula, descCountF_or Wd n hp.neg hq.neg, descCountF_and Wd n hp hq, ihp, ihq]
  · intro n p q hp hq ihp ihq
    rw [neg_or hp.isUFormula hq.isUFormula, descCountF_and Wd n hp.neg hq.neg, descCountF_or Wd n hp hq, ihp, ihq]
  · intro n p hp ih
    rw [neg_all hp.isUFormula, descCountF_exs Wd n hp.neg, descCountF_all Wd n hp, ih]
  · intro n p hp ih
    rw [neg_ex hp.isUFormula, descCountF_all Wd n hp.neg, descCountF_exs Wd n hp, ih]

/-- The neg pass's offsets advance in lock-step too: `outCount Wd 1 n r = descCountF Wd n r`. -/
theorem outCount_neg {Wd n r : V} (hr : IsSemiformula LAct n r) :
    outCount Wd 1 n r = descCountF Wd n r := by
  rw [outCount, imgF_one, descCountF_neg Wd hr]

/-- A shift-free non-dropping list only grows its context. -/
lemma subset_finalCtx_of_shiftsV_zero {Γ S : V} (hS : NoDrop S) (h0 : shiftsV S = 0) : Γ ⊆ finalCtx Γ S := by
  intro x hx
  have := mem_finalCtx_of_mem hS hx
  rwa [h0, shiftIterV_zero] at this

/-- The walk's closed-symbol and bridge rows, read from `certPieces`, are the walk's own steps. -/
lemma mkStep_certPieces_funcRow (k f ev : V) :
    mkStep (certPieces : V) (funcRow k f) ev = mkStep walkPieces (funcRow k f) ev := by
  have hf : ∃ m : ℕ, m < walkRowCount ∧ funcRow k f = (m : V) := by
    unfold funcRow
    by_cases h1 : k = 0
    · by_cases h2 : f = 0
      · exact ⟨9, by decide, by simp [h1, h2]⟩
      by_cases h3 : f = 1
      · exact ⟨10, by decide, by simp [h1, h2, h3]⟩
      by_cases h4 : f = 2
      · exact ⟨13, by decide, by simp [h1, h2, h3, h4]⟩
      · exact ⟨14, by decide, by simp [h1, h2, h3, h4]⟩
    · by_cases h2 : f = 0
      · exact ⟨11, by decide, by simp [h1, h2]⟩
      · exact ⟨12, by decide, by simp [h1, h2]⟩
  obtain ⟨m, hm, hfm⟩ := hf
  rw [hfm, mkStep_certPieces_lt m hm]
lemma mkStep_certPieces_relRow (R ev : V) :
    mkStep (certPieces : V) (relRow R) ev = mkStep walkPieces (relRow R) ev := by
  by_cases hR : R = 0
  · rw [relRow, if_pos hR, show (36 : V) = ((36 : ℕ) : V) by simp, mkStep_certPieces_lt 36 (by decide)]
  · rw [relRow, if_neg hR, show (37 : V) = ((37 : ℕ) : V) by simp, mkStep_certPieces_lt 37 (by decide)]
lemma mkStep_certPieces_38 (ev : V) : mkStep (certPieces : V) 38 ev = mkStep walkPieces 38 ev := by
  rw [show (38 : V) = ((38 : ℕ) : V) by simp, mkStep_certPieces_lt 38 (by decide)]
lemma mkStep_certPieces_39 (ev : V) : mkStep (certPieces : V) 39 ev = mkStep walkPieces 39 ev := by
  rw [show (39 : V) = ((39 : ℕ) : V) by simp, mkStep_certPieces_lt 39 (by decide)]

end countBridges

section eBounds

/-! The witness-length side conditions of the `cok_` lemmas, from the two offset bounds
`i + D + 1 ≤ E` (source) / `j + D + 1 ≤ E` (image) and the arity bound `2n + D + 8 ≤ E`. -/

lemma E_eight {n D E : V} (h : 2 * n + D + 8 ≤ E) : (8 : V) ≤ E := le_trans le_add_self h
lemma E_cT_n {n D E : V} (h : 2 * n + D + 8 ≤ E) : termLen LAct (cTV n) ≤ E :=
  termLen_cTV_le (le_trans (add_le_add (le_self_add : 2 * n ≤ 2 * n + D) (by norm_num : (1 : V) ≤ 8)) h)
lemma E_cT_le_two {m E : V} (hm : m ≤ 2) (h8 : (8 : V) ≤ E) : termLen LAct (cTV m) ≤ E :=
  termLen_cTV_le (le_trans (add_le_add (mul_le_mul_of_nonneg_left hm zero_le) (le_refl (1 : V)))
    (le_trans (by norm_num) h8))
lemma E_cT_leaf {x n E : V} (h : 2 * n + 2 * (x + 1) + 8 ≤ E) : termLen LAct (cTV x) ≤ E :=
  termLen_cTV_le (le_trans (show 2 * x + 1 ≤ 2 * (x + 1) by
      rw [mul_add, mul_one]; exact add_le_add (le_refl (2 * x)) (by norm_num))
    (le_trans le_add_self (le_trans le_self_add h)))
lemma E_fvar {i D E : V} (h : i + D + 1 ≤ E) : termLen LAct (^&i : V) ≤ E :=
  termLen_fvar_le (le_trans (add_le_add (le_self_add : i ≤ i + D) (le_refl (1 : V))) h)
lemma E_fvar_succ {i D E : V} (hD : 1 ≤ D) (h : i + D + 1 ≤ E) : termLen LAct (^&(i + 1) : V) ≤ E :=
  termLen_fvar_le (le_trans (add_le_add (add_le_add (le_refl i) hD) (le_refl (1 : V))) h)
lemma E_vRef_succ {i D E m : V} (hD : 1 ≤ D) (h : i + D + 1 ≤ E) : termLen LAct (vRef (i + 1) m) ≤ E :=
  termLen_vRef_le (le_trans (add_le_add (add_le_add (le_refl i) hD) (le_refl (1 : V))) h)
lemma E_vRef_ct {i ct D E m : V} (hct : ct + 1 ≤ D) (h : i + D + 1 ≤ E) :
    termLen LAct (vRef (i + 1 + ct) m) ≤ E :=
  termLen_vRef_le (le_trans (le_of_eq (show i + 1 + ct + 1 = i + (ct + 1) + 1 by ring))
    (le_trans (add_le_add (add_le_add (le_refl i) hct) (le_refl (1 : V))) h))
lemma E_zero_term {E : V} (h8 : (8 : V) ≤ E) : termLen LAct (𝟎 : V) ≤ E := by
  rw [← cTV_zero]; exact E_cT_le_two (by norm_num) h8

end eBounds

/-! ### 4.2 The term-level SHIFT pass is applicable and certifies `tshFact &j &i`

The invariant is stated over the GRAPH and quantifies the offsets, the cap `E` and the context.
`PassPre D n i j E Γ` packages the side conditions: `E` bounds the arity part (`2n + D + 8`, the
walk's own shape) and the two offset parts (`i + D + 1`, `j + D + 1`) — with `D = 2|t|` for a term
and `D = 2Σ|entries| + 1` for a vector, the deepest eigenvariable a pass names sits
`descCount < 2|·|` above the root. `PassPost tbl E Γ y F` is the conclusion: the list is applicable
at cap `8`, Horn-only, and leaves `neg F` in its final context. (The two packages exist because
`definability` on the inlined 8-conjunct motive times out at `whnf` — the `GoalOK` lesson.)
The dossiers live at `Wd = walkPieces`, the pass at `W = certPieces`.
-/

section termShiftOK

/-- The side conditions of a pass: the cap `E` bounds the arity part and both offset parts. -/
def PassPre (D n i j E Γ : V) : Prop :=
  2 * n + D + 8 ≤ E ∧ i + D + 1 ≤ E ∧ j + D + 1 ≤ E ∧ IsFormulaSet LAct Γ

/-- The conclusion of a pass: applicable at cap `8`, Horn-only, `neg F` in the final context. -/
def PassPost (tbl E Γ y F : V) : Prop := ListOK tbl E ((8 : ℕ) : V) Γ y ∧ HornOnly y ∧ neg LAct F ∈ finalCtx Γ y
instance passPost_definable : 𝚫₁-Relation₅ (PassPost : V → V → V → V → V → Prop) := by
  unfold PassPost; definability

/-- The term-level invariant of the shift pass (the Π₁ motive of the structural induction). -/
def TShiftOK (tbl Wd W n t : V) : Prop :=
  ∀ i j y E Γ : V, PassTGraph W 2 n t i j y → PassPre (2 * termLen LAct t) n i j E Γ →
    DossT Wd Γ n t i → DossT Wd Γ n (termShift LAct t) j → PassPost tbl E Γ y (tshFact (^&j) (^&i))
instance tShiftOK_definable : 𝚷₁-Relation₅ (TShiftOK : V → V → V → V → V → Prop) := by
  unfold TShiftOK; definability

set_option maxHeartbeats 4000000 in
/-- **The vector-level shift pass is applicable**, tail first (the entries' invariant as a hypothesis,
the `descriptionsAux_ok` pattern): it certifies `tshvFact ⟨v⟩ⱼ (cT m) ⟨v⟩ᵢ` for the last `m` entries. -/
lemma passVGraph_shift_ok_aux {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (n : V) {k v : V} (hk : k ≤ 2)
    (hv : IsSemitermVec LAct k n v) (ih : ∀ a < k, TShiftOK tbl Wd W n v.[a]) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i j z E Γ : V, PassVGraph W 2 n k v m i j z →
      PassPre (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) n i j E Γ →
      DossV Wd Γ n k v m i → DossV Wd Γ n k (termShiftVec LAct k v) m j →
      PassPost tbl E Γ z (tshvFact (vRef j m) (cTV m) (vRef i m)) := by
  have hW : WalkTable tbl := hC.walkTable
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i j z E Γ hz hP hDi hDj
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    -- TRAP: never hand `𝟎` to a `cok_` witness — `isDefEq` on the closed constant times out; name it `cTV 0`
    rw [PassVGraph.zero_iff.mp hz, vNilSteps, vNilRow, if_pos rfl, ← cTV_zero]
    have h8 : (8 : V) ≤ E := E_eight hE
    obtain ⟨hok, htag, hctx⟩ := cok_tshvNilCert htbl hC hWp hΓ (wx := cTV 0) (cTV_semiterm_LAct 0 0)
      (E_cT_le_two (by norm_num) h8)
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx, vRef_zero, vRef_zero, cTV_zero]
    exact mem_insert_self'
  | succ m ihm =>
    intro hm
    have hvlen : len v = k := hv.lh
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i j z E Γ hz hP hDi hDj
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hct : descCountT W n (nthFromEnd v m) = descCountT Wd n v.[k - (m + 1)] := by
      rw [hnth', hWp, hWd]; exact descCountT_certPieces n _ ht
    rw [hnth'] at hyt
    rw [hct] at hyv ⊢
    rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    have hct_le : descCountT Wd n v.[k - (m + 1)] + 1 ≤ 2 * termLen LAct v.[k - (m + 1)] :=
      descCountT_walk_le htbl hW hWd ht
    have h8 : (8 : V) ≤ E := E_eight hE
    have hmk : m ≤ k := le_trans le_self_add hm
    -- the dossiers' node facts (source and image)
    obtain ⟨hadjI, htvI, hDt, hDv⟩ := dossV_succ htbl hW hWd hv hm hDi
    have hvs : IsSemitermVec LAct k n (termShiftVec LAct k v) := hv.termShiftVec
    obtain ⟨hadjJ, htvJ, hDt', hDv'⟩ := dossV_succ htbl hW hWd hvs hm hDj
    rw [nth_termShiftVec hv.isUTerm hlt] at hadjJ hDt' hDv'
    rw [descCountT_termShift Wd n _ ht] at hadjJ hDv'
    -- the arithmetic of the bounds
    have h2t : 2 * termLen LAct v.[k - (m + 1)] ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) :=
      mul_le_mul_of_nonneg_left le_self_add zero_le
    have hD1 : (1 : V) ≤ 2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 := le_add_self
    have hctD : descCountT Wd n v.[k - (m + 1)] + 1 ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 :=
      le_trans hct_le (le_trans h2t le_self_add)
    -- the entry's pass
    obtain ⟨hokT, hhT, hfT⟩ := ih _ hlt (i + 1) (j + 1) yt E Γ hyt
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (le_trans h2t le_self_add)) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * termLen LAct v.[k - (m + 1)] + 1 = i + (2 * termLen LAct v.[k - (m + 1)] + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add h2t (le_refl (1 : V)))) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * termLen LAct v.[k - (m + 1)] + 1 = j + (2 * termLen LAct v.[k - (m + 1)] + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add h2t (le_refl (1 : V)))) (le_refl (1 : V))) hEj),
       hΓ⟩ hDt hDt'
    obtain ⟨hndT, hsT⟩ := passTGraph_noDrop_shifts W 2 n hWp _ ht (i + 1) (j + 1) yt hyt
    have hsub₁ : Γ ⊆ finalCtx Γ yt := subset_finalCtx_of_shiftsV_zero hndT hsT
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yt) := finalCtx_isFormulaSet 8 htbl hΓ hokT
    -- the tail's pass
    have hSig : 2 * listSum (termLenVec LAct m (takeLast v m)) + 1 ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left le_add_self zero_le) (le_refl (1 : V))
    obtain ⟨hokV, hhV, hfV⟩ := hrest (i + 1 + descCountT Wd n v.[k - (m + 1)]) (j + 1 + descCountT Wd n v.[k - (m + 1)])
      yv E (finalCtx Γ yt) hyv
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + descCountT Wd n v.[k - (m + 1)] + (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
          i + (descCountT Wd n v.[k - (m + 1)] + 1 + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i)
            (add_le_add (add_le_add hct_le (le_refl (2 * listSum (termLenVec LAct m (takeLast v m))))) (le_refl (1 : V))))
          (le_refl (1 : V)))
          (le_trans (le_of_eq (show i + (2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
            i + (2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1) + 1 by ring)) hEi)),
       le_trans (le_of_eq (show j + 1 + descCountT Wd n v.[k - (m + 1)] + (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
          j + (descCountT Wd n v.[k - (m + 1)] + 1 + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j)
            (add_le_add (add_le_add hct_le (le_refl (2 * listSum (termLenVec LAct m (takeLast v m))))) (le_refl (1 : V))))
          (le_refl (1 : V)))
          (le_trans (le_of_eq (show j + (2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
            j + (2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1) + 1 by ring)) hEj)),
       hΓ₁⟩ (hDv.mono hsub₁) (hDv'.mono hsub₁)
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv m hmk _ _ yv hyv
    have hsub₂ : finalCtx Γ yt ⊆ finalCtx (finalCtx Γ yt) yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yt) yv) := finalCtx_isFormulaSet 8 htbl hΓ₁ hokV
    -- the witness lengths
    have hcTm : termLen LAct (cTV m) ≤ E := E_cT_le_two (le_trans hmk hk) h8
    have hcTn : termLen LAct (cTV n) ≤ E := E_cT_n hE
    have hrI : termLen LAct (vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m) ≤ E := E_vRef_ct hctD hEi
    have hrJ : termLen LAct (vRef (j + 1 + descCountT Wd n v.[k - (m + 1)]) m) ≤ E := E_vRef_ct hctD hEj
    -- row 38 then row 39 on the source tail: `utvPiFact (cT m) ⟨tail⟩ᵢ`
    have e38 : mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] =
        mkStep walkPieces 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] := by
      rw [hWp, mkStep_certPieces_38]
    have htv : neg LAct (tvPiFact (cTV m) (cTV n) (vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m)) ∈
        finalCtx (finalCtx Γ yt) yv :=
      hsub₂ (hsub₁ (dossV_tvPi htbl hW hWd hv hmk hDv))
    obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) hcTm
      (cTV_semiterm_LAct 0 _) hcTn (isSemiterm_vRef _ _) hrI htv
    rw [← e38] at ok38 tag38 ctx38
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
    have e39 : mkStep W 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] =
        mkStep walkPieces 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] := by
      rw [hWp, mkStep_certPieces_39]
    obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) hcTm
      (isSemiterm_vRef _ _) hrI (by rw [ctx38]; exact mem_insert_self')
    rw [← e39] at ok39 tag39 ctx39
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
    have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ yt) yv →
        x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ yt) yv)
          (mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m]))
          (mkStep W 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m]) := by
      intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
    -- the adjoin certificate
    obtain ⟨okA, tagA, ctxA⟩ := cok_tshvAdjCert htbl hC hWp hΓ₄
      (cTV_semiterm_LAct 0 _) hcTn (cTV_semiterm_LAct 0 _) hcTm (isSemiterm_vRef _ _) hrI
      (by simp) (E_fvar hEi) (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar_succ hD1 hEj)
      (isSemiterm_vRef _ _) hrJ (by simp) (E_fvar hEj)
      (hlift _ (hsub₂ (hsub₁ (dossT_tPi htbl hW hWd ht hDt))))
      (by rw [ctx39]; exact mem_insert_self')
      (hlift _ (hsub₂ hfT))
      (hlift _ hfV)
      (hlift _ (hsub₂ (hsub₁ hadjI)))
      (hlift _ (hsub₂ (hsub₁ hadjJ)))
    rw [vAdjSteps, vAdjRow, if_pos rfl, vAdjWits, if_pos rfl]
    refine ⟨listOK_appendV hokT (listOK_appendV hokV (listOK_cons ok38 (listOK_cons ok39 (listOK_single okA)))),
      hornOnly_appendV hhT (hornOnly_appendV hhV (hornOnly_cons (Or.inl tag38)
        (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagA))))), ?_⟩
    rw [finalCtx_appendV, finalCtx_three, ctxA,
      vRef_of_ne (ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self)),
      vRef_of_ne (ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self)), cTV_succ]
    exact mem_insert_self'

set_option maxHeartbeats 4000000 in
/-- **The term-level shift pass is applicable and certifies `tshFact &j &i`.** -/
theorem passTGraph_shift_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (n : V) :
    ∀ t, IsSemiterm LAct n t → TShiftOK tbl Wd W n t := by
  have hW : WalkTable tbl := hC.walkTable
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z _ i j y E Γ hy hP hDi hDj
    rw [termLen_bvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassTGraph.bvar_iff.mp hy, tLeafSteps, tLeafRow, if_pos rfl, if_pos rfl]
    rw [termShift_bvar] at hDj
    obtain ⟨hbI, _⟩ := dossT_bvar htbl hW hWd hDi
    obtain ⟨hbJ, _⟩ := dossT_bvar htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_termShiftBvarCert htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
      (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hbI hbJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · intro a i j y E Γ hy hP hDi hDj
    rw [termLen_fvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassTGraph.fvar_iff.mp hy, tLeafSteps, tLeafRow, if_pos rfl, if_neg (by simp)]
    rw [termShift_fvar] at hDj
    obtain ⟨hfI, _⟩ := dossT_fvar htbl hW hWd hDi
    obtain ⟨hfJ, _⟩ := dossT_fvar htbl hW hWd hDj
    rw [cTV_succ] at hfJ
    obtain ⟨hok, htag, hctx⟩ := cok_termShiftFvarCert htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
      (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hfI hfJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · intro k f v hkf hv ih i j y E Γ hy hP hDi hDj
    rw [termLen_func hkf hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yv, _, hyv, rfl⟩ := PassTGraph.func_iff.mp hy
    rw [tFuncSteps_eq, tFuncRow, if_pos rfl]
    have h8 : (8 : V) ≤ E := E_eight hE
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨hfI, _, huI, hDvI⟩ := dossT_func htbl hW hWd hkf hv hDi
    rw [termShift_func hkf hv.isUTerm] at hDj
    obtain ⟨hfJ, _, _, hDvJ⟩ := dossT_func htbl hW hWd hkf hv.termShiftVec hDj
    obtain ⟨_, hrest⟩ := passVGraph_shift_ok_aux htbl hC hWd hWp n (arity_le_two hkf) hv ih k le_rfl
    rw [htl] at hrest
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hokV, hhV, hfV⟩ := hrest (i + 1) (j + 1) yv E Γ hyv
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl _ _ yv hyv
    have hsub₁ : Γ ⊆ finalCtx Γ yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yv) := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have ef : mkStep W (funcRow k f) 0 = mkStep walkPieces (funcRow k f) 0 := by rw [hWp, mkStep_certPieces_funcRow]
    obtain ⟨okF, tagF, ctxF, hEk, hEf⟩ := funcConst_ok htbl hW rfl hkf h8 hΓ₁
    rw [← ef] at okF tagF ctxF
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okF
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_termShiftFuncCert htbl hC hWp hΓ₂ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hEf (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj)
      (by simp) (E_fvar hEj)
      (by rw [ctxF]; exact mem_insert_self')
      (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ huI))
      (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfI))
      (by rw [ctxF]; exact mem_insert_of_mem' hfV)
      (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfJ))
    refine ⟨listOK_appendV hokV (listOK_cons okF (listOK_single okS)),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagF) (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'

/-- The vector-level shift pass, standalone. -/
theorem passVGraph_shift_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (n : V) {k v : V} (hk : k ≤ 2)
    (hv : IsSemitermVec LAct k n v) {m : V} (hm : m ≤ k) :
    ∀ i j z E Γ : V, PassVGraph W 2 n k v m i j z →
      PassPre (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) n i j E Γ →
      DossV Wd Γ n k v m i → DossV Wd Γ n k (termShiftVec LAct k v) m j →
      PassPost tbl E Γ z (tshvFact (vRef j m) (cTV m) (vRef i m)) :=
  (passVGraph_shift_ok_aux htbl hC hWd hWp n hk hv
    (fun a ha ↦ passTGraph_shift_ok htbl hC hWd hWp n _ (hv.nth ha)) m hm).2

end termShiftOK

/-! ### 4.3 The term-level IDENTIFICATION pass is applicable and certifies `eqFactB &i &j`

The same induction at every `ν ≠ 2`: two dossiers of the SAME term (at `i` and at `j`), the
`eqOf*` rows, conclusion `eqFactB &i &j` (`eqFactB ⟨v⟩ᵢ ⟨v⟩ⱼ` at the vector level). The formula
pass's `neg` family runs it at `ν = 1` under every atom.
-/

section termEqOK

/-- The term-level invariant of the identification pass. -/
def TEqOK (tbl Wd W ν n t : V) : Prop :=
  ∀ i j y E Γ : V, PassTGraph W ν n t i j y → PassPre (2 * termLen LAct t) n i j E Γ →
    DossT Wd Γ n t i → DossT Wd Γ n t j → PassPost tbl E Γ y (eqFactB (^&i) (^&j))

set_option maxHeartbeats 4000000 in
/-- **The vector-level identification pass is applicable**, tail first. -/
lemma passVGraph_eq_ok_aux {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {ν : V} (hν : ν ≠ 2) (n : V) {k v : V} (hk : k ≤ 2)
    (hv : IsSemitermVec LAct k n v) (ih : ∀ a < k, TEqOK tbl Wd W ν n v.[a]) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i j z E Γ : V, PassVGraph W ν n k v m i j z →
      PassPre (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) n i j E Γ →
      DossV Wd Γ n k v m i → DossV Wd Γ n k v m j →
      PassPost tbl E Γ z (eqFactB (vRef i m) (vRef j m)) := by
  have hW : WalkTable tbl := hC.walkTable
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i j z E Γ hz hP hDi hDj
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassVGraph.zero_iff.mp hz, vNilSteps, vNilRow, if_neg hν, vRef_zero, vRef_zero, ← cTV_zero]
    have h8 : (8 : V) ≤ E := E_eight hE
    obtain ⟨hok, htag, hctx⟩ := cok_eqRefl htbl hC hWp hΓ (wx := cTV 0) (cTV_semiterm_LAct 0 0)
      (E_cT_le_two (by norm_num) h8)
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]
    exact mem_insert_self'
  | succ m ihm =>
    intro hm
    have hvlen : len v = k := hv.lh
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i j z E Γ hz hP hDi hDj
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := PassVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hct : descCountT W n (nthFromEnd v m) = descCountT Wd n v.[k - (m + 1)] := by
      rw [hnth', hWp, hWd]; exact descCountT_certPieces n _ ht
    rw [hnth'] at hyt
    rw [hct] at hyv ⊢
    rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    have hct_le : descCountT Wd n v.[k - (m + 1)] + 1 ≤ 2 * termLen LAct v.[k - (m + 1)] :=
      descCountT_walk_le htbl hW hWd ht
    have h8 : (8 : V) ≤ E := E_eight hE
    have hmk : m ≤ k := le_trans le_self_add hm
    -- the dossiers' node facts (the same vector at `i` and at `j`)
    obtain ⟨hadjI, htvI, hDt, hDv⟩ := dossV_succ htbl hW hWd hv hm hDi
    obtain ⟨hadjJ, htvJ, hDt', hDv'⟩ := dossV_succ htbl hW hWd hv hm hDj
    -- the arithmetic of the bounds
    have h2t : 2 * termLen LAct v.[k - (m + 1)] ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) :=
      mul_le_mul_of_nonneg_left le_self_add zero_le
    have hD1 : (1 : V) ≤ 2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 := le_add_self
    have hctD : descCountT Wd n v.[k - (m + 1)] + 1 ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 :=
      le_trans hct_le (le_trans h2t le_self_add)
    -- the entry's pass
    obtain ⟨hokT, hhT, hfT⟩ := ih _ hlt (i + 1) (j + 1) yt E Γ hyt
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (le_trans h2t le_self_add)) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * termLen LAct v.[k - (m + 1)] + 1 = i + (2 * termLen LAct v.[k - (m + 1)] + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add h2t (le_refl (1 : V)))) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * termLen LAct v.[k - (m + 1)] + 1 = j + (2 * termLen LAct v.[k - (m + 1)] + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add h2t (le_refl (1 : V)))) (le_refl (1 : V))) hEj),
       hΓ⟩ hDt hDt'
    obtain ⟨hndT, hsT⟩ := passTGraph_noDrop_shifts W ν n hWp _ ht (i + 1) (j + 1) yt hyt
    have hsub₁ : Γ ⊆ finalCtx Γ yt := subset_finalCtx_of_shiftsV_zero hndT hsT
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yt) := finalCtx_isFormulaSet 8 htbl hΓ hokT
    -- the tail's pass
    have hSig : 2 * listSum (termLenVec LAct m (takeLast v m)) + 1 ≤
        2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1 :=
      add_le_add (mul_le_mul_of_nonneg_left le_add_self zero_le) (le_refl (1 : V))
    obtain ⟨hokV, hhV, hfV⟩ := hrest (i + 1 + descCountT Wd n v.[k - (m + 1)]) (j + 1 + descCountT Wd n v.[k - (m + 1)])
      yv E (finalCtx Γ yt) hyv
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + descCountT Wd n v.[k - (m + 1)] + (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
          i + (descCountT Wd n v.[k - (m + 1)] + 1 + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i)
            (add_le_add (add_le_add hct_le (le_refl (2 * listSum (termLenVec LAct m (takeLast v m))))) (le_refl (1 : V))))
          (le_refl (1 : V)))
          (le_trans (le_of_eq (show i + (2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
            i + (2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1) + 1 by ring)) hEi)),
       le_trans (le_of_eq (show j + 1 + descCountT Wd n v.[k - (m + 1)] + (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
          j + (descCountT Wd n v.[k - (m + 1)] + 1 + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j)
            (add_le_add (add_le_add hct_le (le_refl (2 * listSum (termLenVec LAct m (takeLast v m))))) (le_refl (1 : V))))
          (le_refl (1 : V)))
          (le_trans (le_of_eq (show j + (2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) + 1) + 1 =
            j + (2 * (termLen LAct v.[k - (m + 1)] + listSum (termLenVec LAct m (takeLast v m))) + 1) + 1 by ring)) hEj)),
       hΓ₁⟩ (hDv.mono hsub₁) (hDv'.mono hsub₁)
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv m hmk _ _ yv hyv
    have hsub₂ : finalCtx Γ yt ⊆ finalCtx (finalCtx Γ yt) yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yt) yv) := finalCtx_isFormulaSet 8 htbl hΓ₁ hokV
    -- the witness lengths
    have hcTm : termLen LAct (cTV m) ≤ E := E_cT_le_two (le_trans hmk hk) h8
    have hcTn : termLen LAct (cTV n) ≤ E := E_cT_n hE
    have hrI : termLen LAct (vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m) ≤ E := E_vRef_ct hctD hEi
    have hrJ : termLen LAct (vRef (j + 1 + descCountT Wd n v.[k - (m + 1)]) m) ≤ E := E_vRef_ct hctD hEj
    -- rows 38/39 on the source tail (emitted by the shared `vAdjSteps`; their facts are unused here)
    have e38 : mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] =
        mkStep walkPieces 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] := by
      rw [hWp, mkStep_certPieces_38]
    have htv : neg LAct (tvPiFact (cTV m) (cTV n) (vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m)) ∈
        finalCtx (finalCtx Γ yt) yv :=
      hsub₂ (hsub₁ (dossV_tvPi htbl hW hWd hv hmk hDv))
    obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) hcTm
      (cTV_semiterm_LAct 0 _) hcTn (isSemiterm_vRef _ _) hrI htv
    rw [← e38] at ok38 tag38 ctx38
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
    have e39 : mkStep W 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] =
        mkStep walkPieces 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m] := by
      rw [hWp, mkStep_certPieces_39]
    obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) hcTm
      (isSemiterm_vRef _ _) hrI (by rw [ctx38]; exact mem_insert_self')
    rw [← e39] at ok39 tag39 ctx39
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
    have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ yt) yv →
        x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ yt) yv)
          (mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m]))
          (mkStep W 39 ?[cTV m, vRef (i + 1 + descCountT Wd n v.[k - (m + 1)]) m]) := by
      intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
    -- the adjoin identification
    obtain ⟨okA, tagA, ctxA⟩ := cok_eqOfAdj htbl hC hWp hΓ₄
      (by simp) (E_fvar_succ hD1 hEi) (isSemiterm_vRef _ _) hrI (by simp) (E_fvar hEi)
      (by simp) (E_fvar_succ hD1 hEj) (isSemiterm_vRef _ _) hrJ (by simp) (E_fvar hEj)
      (hlift _ (hsub₂ (hsub₁ hadjI)))
      (hlift _ (hsub₂ (hsub₁ hadjJ)))
      (hlift _ (hsub₂ hfT))
      (hlift _ hfV)
    rw [vAdjSteps, vAdjRow, if_neg hν, vAdjWits, if_neg hν]
    refine ⟨listOK_appendV hokT (listOK_appendV hokV (listOK_cons ok38 (listOK_cons ok39 (listOK_single okA)))),
      hornOnly_appendV hhT (hornOnly_appendV hhV (hornOnly_cons (Or.inl tag38)
        (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagA))))), ?_⟩
    rw [finalCtx_appendV, finalCtx_three, ctxA,
      vRef_of_ne (ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self)),
      vRef_of_ne (ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self))]
    exact mem_insert_self'

set_option maxHeartbeats 4000000 in
/-- **The term-level identification pass is applicable and certifies `eqFactB &i &j`.** -/
theorem passTGraph_eq_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {ν : V} (hν : ν ≠ 2) (n : V) :
    ∀ t, IsSemiterm LAct n t → TEqOK tbl Wd W ν n t := by
  have hW : WalkTable tbl := hC.walkTable
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · definability
  · intro z _ i j y E Γ hy hP hDi hDj
    rw [termLen_bvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassTGraph.bvar_iff.mp hy, tLeafSteps, tLeafRow, if_neg hν, if_pos rfl]
    obtain ⟨hbI, _⟩ := dossT_bvar htbl hW hWd hDi
    obtain ⟨hbJ, _⟩ := dossT_bvar htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_eqOfBvar htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
      (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hbI hbJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · intro a i j y E Γ hy hP hDi hDj
    rw [termLen_fvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassTGraph.fvar_iff.mp hy, tLeafSteps, tLeafRow, if_neg hν, if_neg (by simp)]
    obtain ⟨hfI, _⟩ := dossT_fvar htbl hW hWd hDi
    obtain ⟨hfJ, _⟩ := dossT_fvar htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_eqOfFvar htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
      (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hfI hfJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · intro k f v hkf hv ih i j y E Γ hy hP hDi hDj
    rw [termLen_func hkf hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yv, _, hyv, rfl⟩ := PassTGraph.func_iff.mp hy
    rw [tFuncSteps_eq, tFuncRow, if_neg hν]
    have h8 : (8 : V) ≤ E := E_eight hE
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨hfI, _, _, hDvI⟩ := dossT_func htbl hW hWd hkf hv hDi
    obtain ⟨hfJ, _, _, hDvJ⟩ := dossT_func htbl hW hWd hkf hv hDj
    obtain ⟨_, hrest⟩ := passVGraph_eq_ok_aux htbl hC hWd hWp hν n (arity_le_two hkf) hv ih k le_rfl
    rw [htl] at hrest
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hokV, hhV, hfV⟩ := hrest (i + 1) (j + 1) yv E Γ hyv
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl _ _ yv hyv
    have hsub₁ : Γ ⊆ finalCtx Γ yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yv) := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have ef : mkStep W (funcRow k f) 0 = mkStep walkPieces (funcRow k f) 0 := by rw [hWp, mkStep_certPieces_funcRow]
    obtain ⟨okF, tagF, ctxF, hEk, hEf⟩ := funcConst_ok htbl hW rfl hkf h8 hΓ₁
    rw [← ef] at okF tagF ctxF
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okF
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_eqOfFunc htbl hC hWp hΓ₂ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hEf (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj)
      (by simp) (E_fvar hEj)
      (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfI))
      (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfJ))
      (by rw [ctxF]; exact mem_insert_of_mem' hfV)
    refine ⟨listOK_appendV hokV (listOK_cons okF (listOK_single okS)),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagF) (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'

/-- The vector-level identification pass, standalone. -/
theorem passVGraph_eq_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {ν : V} (hν : ν ≠ 2) (n : V) {k v : V} (hk : k ≤ 2)
    (hv : IsSemitermVec LAct k n v) {m : V} (hm : m ≤ k) :
    ∀ i j z E Γ : V, PassVGraph W ν n k v m i j z →
      PassPre (2 * listSum (termLenVec LAct m (takeLast v m)) + 1) n i j E Γ →
      DossV Wd Γ n k v m i → DossV Wd Γ n k v m j →
      PassPost tbl E Γ z (eqFactB (vRef i m) (vRef j m)) :=
  (passVGraph_eq_ok_aux htbl hC hWd hWp hν n hk hv
    (fun a ha ↦ passTGraph_eq_ok htbl hC hWd hWp hν n _ (hv.nth ha)) m hm).2

end termEqOK

/-! ### 4.4 The formula-level SHIFT pass is applicable and certifies `shiftFact &j &i`

`IsSemiformula.pi1_structural_induction` on the SOURCE; at each node the two dossiers'
decomposition lemmas supply the shape facts (`dossF_*`), the children's passes supply the certified
pairs, and the node's `cok_shift*Cert` row fires. The offsets of the pass are computed over
`certPieces`; the dossiers count over `walkPieces` (`descCountF_certPieces`, `outCount_shift`).
-/

section formulaShiftOK

lemma E_fvar_off {i c D E : V} (hc : c + 1 ≤ D) (h : i + D + 1 ≤ E) : termLen LAct (^&(i + c + 1) : V) ≤ E :=
  termLen_fvar_le (le_trans (le_of_eq (show i + c + 1 + 1 = i + (c + 1) + 1 by ring))
    (le_trans (add_le_add (add_le_add (le_refl i) hc) (le_refl (1 : V))) h))

/-- `|p| ≤ |p ⋏ q|`-shaped bounds, as the pass's `PassPre` needs them. -/
lemma two_left_le {a b : V} : 2 * a ≤ 2 * (a + b + 1) :=
  mul_le_mul_of_nonneg_left (le_trans le_self_add le_self_add) zero_le
lemma two_right_le {a b : V} : 2 * b ≤ 2 * (a + b + 1) :=
  mul_le_mul_of_nonneg_left (le_trans le_add_self le_self_add) zero_le
lemma two_succ_le {a : V} : 2 * a + 1 ≤ 2 * (a + 1) := by
  rw [mul_add, mul_one]; exact add_le_add (le_refl (2 * a)) (by norm_num)
lemma two_right_succ_le {a b : V} : 2 * b + 1 ≤ 2 * (a + b + 1) :=
  le_trans (add_le_add (le_refl (2 * b)) (by norm_num : (1 : V) ≤ 2))
    (le_trans (le_of_eq (show 2 * b + 2 = 2 * (b + 1) by ring))
      (mul_le_mul_of_nonneg_left (add_le_add le_add_self (le_refl (1 : V))) zero_le))

set_option maxHeartbeats 4000000 in
/-- **The shift pass of a formula is applicable and certifies `shiftFact &j &i`.** -/
theorem passFGraph_shift_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) :
    ∀ {n r : V}, IsSemiformula LAct n r → ∀ i j y E Γ : V, PassFGraph W 2 n r i j y →
      PassPre (2 * formulaLen LAct r) n i j E Γ → DossF Wd Γ n r i → DossF Wd Γ n (shift LAct r) j →
      PassPost tbl E Γ y (shiftFact (^&j) (^&i)) := by
  have hW : WalkTable tbl := hC.walkTable
  have h21 : (2 : V) ≠ 1 := by norm_num
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i j y E Γ : V, PassFGraph W 2 n r i j y →
      PassPre (2 * formulaLen LAct r) n i j E Γ → DossF Wd Γ n r i → DossF Wd Γ n (shift LAct r) j →
      PassPost tbl E Γ y (shiftFact (^&j) (^&i)))
  · definability
  · -- rel
    intro n k R v hkR hv i j y E Γ hy hP hDi hDj
    rw [formulaLen_rel hkR hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.rel_iff.mp hy, fAtomSteps, if_neg h21, show fRow (2 : V) 0 = 108 by norm_num [fRow]]
    have h8 : (8 : V) ≤ E := E_eight hE
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_rel htbl hW hWd hkR hv hDi
    rw [shift_rel hkR hv.isUTerm] at hDj
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_rel htbl hW hWd hkR hv.termShiftVec hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := passVGraph_shift_ok htbl hC hWd hWp n (rel_arity_le_two hkR) hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (passV_graph hv (le_refl k))
    rw [htl] at hV
    obtain ⟨hokV, hhV, hfV⟩ := hV
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl _ _ _ (passV_graph hv (le_refl k))
    have hsub₁ : Γ ⊆ finalCtx Γ (passV W 2 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk, hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftRelCert htbl hC hWp hΓ₂ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj)
      (by simp) (E_fvar hEj)
      (by rw [ctxR]; exact mem_insert_self')
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ huI))
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrI))
      (by rw [ctxR]; exact mem_insert_of_mem' hfV)
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrJ))
    refine ⟨listOK_appendV hokV (listOK_cons okR (listOK_single okS)),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- nrel
    intro n k R v hkR hv i j y E Γ hy hP hDi hDj
    rw [formulaLen_nrel hkR hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.nrel_iff.mp hy, fAtomSteps, if_neg h21, show fRow (2 : V) 1 = 109 by norm_num [fRow]]
    have h8 : (8 : V) ≤ E := E_eight hE
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_nrel htbl hW hWd hkR hv hDi
    rw [shift_nrel hkR hv.isUTerm] at hDj
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_nrel htbl hW hWd hkR hv.termShiftVec hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := passVGraph_shift_ok htbl hC hWd hWp n (rel_arity_le_two hkR) hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (passV_graph hv (le_refl k))
    rw [htl] at hV
    obtain ⟨hokV, hhV, hfV⟩ := hV
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts hWp hv k le_rfl _ _ _ (passV_graph hv (le_refl k))
    have hsub₁ : Γ ⊆ finalCtx Γ (passV W 2 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk, hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftNRelCert htbl hC hWp hΓ₂ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj)
      (by simp) (E_fvar hEj)
      (by rw [ctxR]; exact mem_insert_self')
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ huI))
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrI))
      (by rw [ctxR]; exact mem_insert_of_mem' hfV)
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrJ))
    refine ⟨listOK_appendV hokV (listOK_cons okR (listOK_single okS)),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- verum
    intro n i j y E Γ hy hP hDi hDj
    rw [formulaLen_verum] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.verum_iff.mp hy, fConstSteps, show fRow (2 : V) 2 = 110 by norm_num [fRow]]
    rw [shift_verum] at hDj
    obtain ⟨hvI, _⟩ := dossF_verum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_verum htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_shiftVerumCert htbl hC hWp hΓ (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hvI hvJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- falsum
    intro n i j y E Γ hy hP hDi hDj
    rw [formulaLen_falsum] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.falsum_iff.mp hy, fConstSteps, show fRow (2 : V) 3 = 111 by norm_num [fRow]]
    rw [shift_falsum] at hDj
    obtain ⟨hvI, _⟩ := dossF_falsum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_falsum htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_shiftFalsumCert htbl hC hWp hΓ (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hvI hvJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- and
    intro n p q hp hq ihp ihq i j y E Γ hy hP hDi hDj
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yp, yq, _, _, hp', hq', rfl⟩ := PassFGraph.and_iff.mp hy
    have hcq : descCountF W n q = descCountF Wd n q := by rw [hWp, hWd]; exact descCountF_certPieces hq
    have hdq : outCount W 2 n q = descCountF Wd n q := by rw [outCount_shift hq, hcq]
    rw [hcq, hdq] at hp' ⊢
    rw [fBinSteps, show fRow (2 : V) 4 = 112 by norm_num [fRow]]
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcqD : descCountF Wd n q + 1 ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) := le_trans hcq_le two_right_le
    obtain ⟨handI, _, hDq, hDp⟩ := dossF_and htbl hW hWd hp hq hDi
    rw [shift_and hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨handJ, _, hDq', hDp'⟩ := dossF_and htbl hW hWd hp.shift hq.shift hDj
    rw [descCountF_shift Wd hq] at handJ hDp'
    -- the left child's pass (at `i + cq + 1`)
    obtain ⟨hokP, hhP, hfP⟩ := ihp (i + descCountF Wd n q + 1) (j + descCountF Wd n q + 1) yp E Γ hp'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_left_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          i + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl i) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEi)),
       le_trans (le_of_eq (show j + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          j + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl j) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEj)),
       hΓ⟩ hDp hDp'
    obtain ⟨hndP, hsP⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hp _ _ yp hp'
    have hsub₁ : Γ ⊆ finalCtx Γ yp := subset_finalCtx_of_shiftsV_zero hndP hsP
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokP
    -- the right child's pass (at `i + 1`)
    obtain ⟨hokQ, hhQ, hfQ⟩ := ihq (i + 1) (j + 1) yq E (finalCtx Γ yp) hq'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_right_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct q + 1 = i + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_right_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct q + 1 = j + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_right_succ_le) (le_refl (1 : V))) hEj),
       hΓ₁⟩ (hDq.mono hsub₁) (hDq'.mono hsub₁)
    obtain ⟨hndQ, hsQ⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hq _ _ yq hq'
    have hsub₂ : finalCtx Γ yp ⊆ finalCtx (finalCtx Γ yp) yq := subset_finalCtx_of_shiftsV_zero hndQ hsQ
    have hΓ₂ := finalCtx_isFormulaSet 8 htbl hΓ₁ hokQ
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftAndCert htbl hC hWp hΓ₂ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_off hcqD hEi) (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi)
      (by simp) (E_fvar_off hcqD hEj) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hp hDp))) (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hq hDq)))
      (hsub₂ (hsub₁ handI)) (hsub₂ hfP) hfQ (hsub₂ (hsub₁ handJ))
    refine ⟨listOK_appendV hokP (listOK_appendV hokQ (listOK_single okS)),
      hornOnly_appendV hhP (hornOnly_appendV hhQ (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- or
    intro n p q hp hq ihp ihq i j y E Γ hy hP hDi hDj
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yp, yq, _, _, hp', hq', rfl⟩ := PassFGraph.or_iff.mp hy
    have hcq : descCountF W n q = descCountF Wd n q := by rw [hWp, hWd]; exact descCountF_certPieces hq
    have hdq : outCount W 2 n q = descCountF Wd n q := by rw [outCount_shift hq, hcq]
    rw [hcq, hdq] at hp' ⊢
    rw [fBinSteps, show fRow (2 : V) 5 = 113 by norm_num [fRow]]
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcqD : descCountF Wd n q + 1 ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) := le_trans hcq_le two_right_le
    obtain ⟨handI, _, hDq, hDp⟩ := dossF_or htbl hW hWd hp hq hDi
    rw [shift_or hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨handJ, _, hDq', hDp'⟩ := dossF_or htbl hW hWd hp.shift hq.shift hDj
    rw [descCountF_shift Wd hq] at handJ hDp'
    obtain ⟨hokP, hhP, hfP⟩ := ihp (i + descCountF Wd n q + 1) (j + descCountF Wd n q + 1) yp E Γ hp'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_left_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          i + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl i) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEi)),
       le_trans (le_of_eq (show j + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          j + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl j) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEj)),
       hΓ⟩ hDp hDp'
    obtain ⟨hndP, hsP⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hp _ _ yp hp'
    have hsub₁ : Γ ⊆ finalCtx Γ yp := subset_finalCtx_of_shiftsV_zero hndP hsP
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokP
    obtain ⟨hokQ, hhQ, hfQ⟩ := ihq (i + 1) (j + 1) yq E (finalCtx Γ yp) hq'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_right_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct q + 1 = i + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_right_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct q + 1 = j + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_right_succ_le) (le_refl (1 : V))) hEj),
       hΓ₁⟩ (hDq.mono hsub₁) (hDq'.mono hsub₁)
    obtain ⟨hndQ, hsQ⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hq _ _ yq hq'
    have hsub₂ : finalCtx Γ yp ⊆ finalCtx (finalCtx Γ yp) yq := subset_finalCtx_of_shiftsV_zero hndQ hsQ
    have hΓ₂ := finalCtx_isFormulaSet 8 htbl hΓ₁ hokQ
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftOrCert htbl hC hWp hΓ₂ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_off hcqD hEi) (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi)
      (by simp) (E_fvar_off hcqD hEj) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hp hDp))) (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hq hDq)))
      (hsub₂ (hsub₁ handI)) (hsub₂ hfP) hfQ (hsub₂ (hsub₁ handJ))
    refine ⟨listOK_appendV hokP (listOK_appendV hokQ (listOK_single okS)),
      hornOnly_appendV hhP (hornOnly_appendV hhQ (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- all
    intro n p hp ih i j y E Γ hy hP hDi hDj
    rw [formulaLen_all hp.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.all_iff.mp hy
    rw [fQuantSteps, show fRow (2 : V) 6 = 114 by norm_num [fRow]]
    obtain ⟨hallI, _, hDp⟩ := dossF_all htbl hW hWd hp hDi
    rw [shift_all hp.isUFormula] at hDj
    obtain ⟨hallJ, _, hDp'⟩ := dossF_all htbl hW hWd hp.shift hDj
    obtain ⟨hokB, hhB, hfB⟩ := ih (i + 1) (j + 1) yb E Γ hb
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 2 * formulaLen LAct p + 8 = 2 * n + 2 * (formulaLen LAct p + 1) + 8 by ring)) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct p + 1 = i + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct p + 1 = j + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_succ_le) (le_refl (1 : V))) hEj),
       hΓ⟩ hDp hDp'
    obtain ⟨hndB, hsB⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hp _ _ yb hb
    have hsub₁ : Γ ⊆ finalCtx Γ yb := subset_finalCtx_of_shiftsV_zero hndB hsB
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokB
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hpi := dossF_pi htbl hW hWd hp hDp
    rw [cTV_succ] at hpi
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftAllCert htbl hC hWp hΓ₁ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₁ hpi) (hsub₁ hallI) hfB (hsub₁ hallJ)
    refine ⟨listOK_appendV hokB (listOK_single okS), hornOnly_appendV hhB (hornOnly_single (Or.inl tagS)), ?_⟩
    rw [finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- exs
    intro n p hp ih i j y E Γ hy hP hDi hDj
    rw [formulaLen_exs hp.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.exs_iff.mp hy
    rw [fQuantSteps, show fRow (2 : V) 7 = 115 by norm_num [fRow]]
    obtain ⟨hallI, _, hDp⟩ := dossF_exs htbl hW hWd hp hDi
    rw [shift_exs hp.isUFormula] at hDj
    obtain ⟨hallJ, _, hDp'⟩ := dossF_exs htbl hW hWd hp.shift hDj
    obtain ⟨hokB, hhB, hfB⟩ := ih (i + 1) (j + 1) yb E Γ hb
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 2 * formulaLen LAct p + 8 = 2 * n + 2 * (formulaLen LAct p + 1) + 8 by ring)) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct p + 1 = i + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct p + 1 = j + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_succ_le) (le_refl (1 : V))) hEj),
       hΓ⟩ hDp hDp'
    obtain ⟨hndB, hsB⟩ := passFGraph_noDrop_shifts W (Or.inr rfl) hWp hp _ _ yb hb
    have hsub₁ : Γ ⊆ finalCtx Γ yb := subset_finalCtx_of_shiftsV_zero hndB hsB
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokB
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hpi := dossF_pi htbl hW hWd hp hDp
    rw [cTV_succ] at hpi
    obtain ⟨okS, tagS, ctxS⟩ := cok_shiftExsCert htbl hC hWp hΓ₁ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₁ hpi) (hsub₁ hallI) hfB (hsub₁ hallJ)
    refine ⟨listOK_appendV hokB (listOK_single okS), hornOnly_appendV hhB (hornOnly_single (Or.inl tagS)), ?_⟩
    rw [finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'

end formulaShiftOK

/-! ### 4.5 The formula-level NEG pass is applicable and certifies `negFact &j &i`

The same induction as §4.4 with the `neg*Cert` rows; the only structural difference is the atom,
where the image's `nrelFact`/`relFact` names the image's OWN vector: the identification pass
(§4.3, at `ν = 1`) certifies `eqFactB ⟨v⟩ᵢ ⟨v⟩ⱼ`, `eqRefl [&j]` and `congNRel/congRel` move the
image's fact onto the source vector, and only then `negRelCert/negNRelCert` fires.
-/

section formulaNegOK

set_option maxHeartbeats 4000000 in
/-- **The neg pass of a formula is applicable and certifies `negFact &j &i`.** -/
theorem passFGraph_neg_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) :
    ∀ {n r : V}, IsSemiformula LAct n r → ∀ i j y E Γ : V, PassFGraph W 1 n r i j y →
      PassPre (2 * formulaLen LAct r) n i j E Γ → DossF Wd Γ n r i → DossF Wd Γ n (neg LAct r) j →
      PassPost tbl E Γ y (negFact (^&j) (^&i)) := by
  have hW : WalkTable tbl := hC.walkTable
  have h12 : (1 : V) ≠ 2 := by norm_num
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i j y E Γ : V, PassFGraph W 1 n r i j y →
      PassPre (2 * formulaLen LAct r) n i j E Γ → DossF Wd Γ n r i → DossF Wd Γ n (neg LAct r) j →
      PassPost tbl E Γ y (negFact (^&j) (^&i)))
  · definability
  · -- rel: identify the two vectors, move the image's `nrelFact` onto the source vector, then `negRelCert`
    intro n k R v hkR hv i j y E Γ hy hP hDi hDj
    rw [formulaLen_rel hkR hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.rel_iff.mp hy, fAtomSteps, if_pos rfl, show congRow (0 : V) = 137 by norm_num [congRow],
      show fRow (1 : V) 0 = 100 by norm_num [fRow]]
    have h8 : (8 : V) ≤ E := E_eight hE
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_rel htbl hW hWd hkR hv hDi
    rw [neg_rel hkR hv.isUTerm] at hDj
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_nrel htbl hW hWd hkR hv hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := passVGraph_eq_ok htbl hC hWd hWp h12 n (rel_arity_le_two hkR) hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (passV_graph hv (le_refl k))
    rw [htl] at hV
    obtain ⟨hokV, hhV, hfV⟩ := hV
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts (ν := 1) hWp hv k le_rfl (i + 1) (j + 1) _ (passV_graph hv (le_refl k))
    have hsub₁ : Γ ⊆ finalCtx Γ (passV W 1 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk, hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    obtain ⟨okE, tagE, ctxE⟩ := cok_eqRefl htbl hC hWp hΓ₂ (wx := ^&j) (by simp) (E_fvar hEj)
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl okE
    obtain ⟨okC, tagC, ctxC⟩ := cok_congNRel htbl hC hWp hΓ₃ (by simp) (E_fvar hEj) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj) (by simp) (E_fvar hEj)
      (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi)
      (by rw [ctxE]; exact mem_insert_self')
      (by rw [ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' hfV))
      (by rw [ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ hrJ)))
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl okC
    obtain ⟨okS, tagS, ctxS⟩ := cok_negRelCert htbl hC hWp hΓ₄ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (by simp) (E_fvar hEj)
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' mem_insert_self'))
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ huI))))
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ hrI))))
      (by rw [ctxC]; exact mem_insert_self')
    refine ⟨listOK_appendV hokV (listOK_cons okR (listOK_cons okE (listOK_cons okC (listOK_single okS)))),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_cons (Or.inl tagE)
        (hornOnly_cons (Or.inl tagC) (hornOnly_single (Or.inl tagS))))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_cons, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- nrel
    intro n k R v hkR hv i j y E Γ hy hP hDi hDj
    rw [formulaLen_nrel hkR hv.isUTerm] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.nrel_iff.mp hy, fAtomSteps, if_pos rfl, show congRow (1 : V) = 136 by norm_num [congRow],
      show fRow (1 : V) 1 = 101 by norm_num [fRow]]
    have h8 : (8 : V) ≤ E := E_eight hE
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_nrel htbl hW hWd hkR hv hDi
    rw [neg_nrel hkR hv.isUTerm] at hDj
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_rel htbl hW hWd hkR hv hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := passVGraph_eq_ok htbl hC hWd hWp h12 n (rel_arity_le_two hkR) hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (passV_graph hv (le_refl k))
    rw [htl] at hV
    obtain ⟨hokV, hhV, hfV⟩ := hV
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = j + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEj,
       hΓ⟩ hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := passVGraph_noDrop_shifts (ν := 1) hWp hv k le_rfl (i + 1) (j + 1) _ (passV_graph hv (le_refl k))
    have hsub₁ : Γ ⊆ finalCtx Γ (passV W 1 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero hndV hsV
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk, hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    obtain ⟨okE, tagE, ctxE⟩ := cok_eqRefl htbl hC hWp hΓ₂ (wx := ^&j) (by simp) (E_fvar hEj)
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl okE
    obtain ⟨okC, tagC, ctxC⟩ := cok_congRel htbl hC hWp hΓ₃ (by simp) (E_fvar hEj) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEj) (by simp) (E_fvar hEj)
      (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi)
      (by rw [ctxE]; exact mem_insert_self')
      (by rw [ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' hfV))
      (by rw [ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ hrJ)))
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl okC
    obtain ⟨okS, tagS, ctxS⟩ := cok_negNRelCert htbl hC hWp hΓ₄ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) hEk
      (cTV_semiterm_LAct 0 _) hER (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi) (by simp) (E_fvar hEj)
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' mem_insert_self'))
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ huI))))
      (by rw [ctxC, ctxE, ctxR]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (hsub₁ hrI))))
      (by rw [ctxC]; exact mem_insert_self')
    refine ⟨listOK_appendV hokV (listOK_cons okR (listOK_cons okE (listOK_cons okC (listOK_single okS)))),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_cons (Or.inl tagE)
        (hornOnly_cons (Or.inl tagC) (hornOnly_single (Or.inl tagS))))), ?_⟩
    rw [finalCtx_appendV, finalCtx_cons, finalCtx_cons, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- verum
    intro n i j y E Γ hy hP hDi hDj
    rw [formulaLen_verum] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.verum_iff.mp hy, fConstSteps, show fRow (1 : V) 2 = 102 by norm_num [fRow]]
    rw [neg_verum] at hDj
    obtain ⟨hvI, _⟩ := dossF_verum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_falsum htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_negVerumCert htbl hC hWp hΓ (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hvI hvJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- falsum
    intro n i j y E Γ hy hP hDi hDj
    rw [formulaLen_falsum] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [PassFGraph.falsum_iff.mp hy, fConstSteps, show fRow (1 : V) 3 = 103 by norm_num [fRow]]
    rw [neg_falsum] at hDj
    obtain ⟨hvI, _⟩ := dossF_falsum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_verum htbl hW hWd hDj
    obtain ⟨hok, htag, hctx⟩ := cok_negFalsumCert htbl hC hWp hΓ (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hvI hvJ
    refine ⟨listOK_single hok, hornOnly_single (Or.inl htag), ?_⟩
    rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- and
    intro n p q hp hq ihp ihq i j y E Γ hy hP hDi hDj
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yp, yq, _, _, hp', hq', rfl⟩ := PassFGraph.and_iff.mp hy
    have hcq : descCountF W n q = descCountF Wd n q := by rw [hWp, hWd]; exact descCountF_certPieces hq
    have hdq : outCount W 1 n q = descCountF Wd n q := by rw [outCount_neg hq, hcq]
    rw [hcq, hdq] at hp' ⊢
    rw [fBinSteps, show fRow (1 : V) 4 = 104 by norm_num [fRow]]
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcqD : descCountF Wd n q + 1 ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) := le_trans hcq_le two_right_le
    obtain ⟨handI, _, hDq, hDp⟩ := dossF_and htbl hW hWd hp hq hDi
    rw [neg_and hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨handJ, _, hDq', hDp'⟩ := dossF_or htbl hW hWd hp.neg hq.neg hDj
    rw [descCountF_neg Wd hq] at handJ hDp'
    -- the left child's pass (at `i + cq + 1`)
    obtain ⟨hokP, hhP, hfP⟩ := ihp (i + descCountF Wd n q + 1) (j + descCountF Wd n q + 1) yp E Γ hp'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_left_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          i + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl i) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEi)),
       le_trans (le_of_eq (show j + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          j + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl j) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEj)),
       hΓ⟩ hDp hDp'
    obtain ⟨hndP, hsP⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hp _ _ yp hp'
    have hsub₁ : Γ ⊆ finalCtx Γ yp := subset_finalCtx_of_shiftsV_zero hndP hsP
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokP
    -- the right child's pass (at `i + 1`)
    obtain ⟨hokQ, hhQ, hfQ⟩ := ihq (i + 1) (j + 1) yq E (finalCtx Γ yp) hq'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_right_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct q + 1 = i + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_right_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct q + 1 = j + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_right_succ_le) (le_refl (1 : V))) hEj),
       hΓ₁⟩ (hDq.mono hsub₁) (hDq'.mono hsub₁)
    obtain ⟨hndQ, hsQ⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hq _ _ yq hq'
    have hsub₂ : finalCtx Γ yp ⊆ finalCtx (finalCtx Γ yp) yq := subset_finalCtx_of_shiftsV_zero hndQ hsQ
    have hΓ₂ := finalCtx_isFormulaSet 8 htbl hΓ₁ hokQ
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_negAndCert htbl hC hWp hΓ₂ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_off hcqD hEi) (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi)
      (by simp) (E_fvar_off hcqD hEj) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hp hDp))) (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hq hDq)))
      (hsub₂ (hsub₁ handI)) (hsub₂ hfP) hfQ (hsub₂ (hsub₁ handJ))
    refine ⟨listOK_appendV hokP (listOK_appendV hokQ (listOK_single okS)),
      hornOnly_appendV hhP (hornOnly_appendV hhQ (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- or
    intro n p q hp hq ihp ihq i j y E Γ hy hP hDi hDj
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yp, yq, _, _, hp', hq', rfl⟩ := PassFGraph.or_iff.mp hy
    have hcq : descCountF W n q = descCountF Wd n q := by rw [hWp, hWd]; exact descCountF_certPieces hq
    have hdq : outCount W 1 n q = descCountF Wd n q := by rw [outCount_neg hq, hcq]
    rw [hcq, hdq] at hp' ⊢
    rw [fBinSteps, show fRow (1 : V) 5 = 105 by norm_num [fRow]]
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcqD : descCountF Wd n q + 1 ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) := le_trans hcq_le two_right_le
    obtain ⟨handI, _, hDq, hDp⟩ := dossF_or htbl hW hWd hp hq hDi
    rw [neg_or hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨handJ, _, hDq', hDp'⟩ := dossF_and htbl hW hWd hp.neg hq.neg hDj
    rw [descCountF_neg Wd hq] at handJ hDp'
    obtain ⟨hokP, hhP, hfP⟩ := ihp (i + descCountF Wd n q + 1) (j + descCountF Wd n q + 1) yp E Γ hp'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_left_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          i + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl i) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEi)),
       le_trans (le_of_eq (show j + descCountF Wd n q + 1 + 2 * formulaLen LAct p + 1 =
          j + (descCountF Wd n q + 1 + 2 * formulaLen LAct p) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add hcq_le (le_refl (2 * formulaLen LAct p)))) (le_refl (1 : V)))
          (le_trans (add_le_add (add_le_add (le_refl j) (le_trans (le_of_eq (show 2 * formulaLen LAct q + 2 * formulaLen LAct p =
              2 * (formulaLen LAct p + formulaLen LAct q) by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))) (le_refl (1 : V))) hEj)),
       hΓ⟩ hDp hDp'
    obtain ⟨hndP, hsP⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hp _ _ yp hp'
    have hsub₁ : Γ ⊆ finalCtx Γ yp := subset_finalCtx_of_shiftsV_zero hndP hsP
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokP
    obtain ⟨hokQ, hhQ, hfQ⟩ := ihq (i + 1) (j + 1) yq E (finalCtx Γ yp) hq'
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) two_right_le) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct q + 1 = i + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_right_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct q + 1 = j + (2 * formulaLen LAct q + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_right_succ_le) (le_refl (1 : V))) hEj),
       hΓ₁⟩ (hDq.mono hsub₁) (hDq'.mono hsub₁)
    obtain ⟨hndQ, hsQ⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hq _ _ yq hq'
    have hsub₂ : finalCtx Γ yp ⊆ finalCtx (finalCtx Γ yp) yq := subset_finalCtx_of_shiftsV_zero hndQ hsQ
    have hΓ₂ := finalCtx_isFormulaSet 8 htbl hΓ₁ hokQ
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + formulaLen LAct q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    obtain ⟨okS, tagS, ctxS⟩ := cok_negOrCert htbl hC hWp hΓ₂ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_off hcqD hEi) (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi)
      (by simp) (E_fvar_off hcqD hEj) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hp hDp))) (hsub₂ (hsub₁ (dossF_pi htbl hW hWd hq hDq)))
      (hsub₂ (hsub₁ handI)) (hsub₂ hfP) hfQ (hsub₂ (hsub₁ handJ))
    refine ⟨listOK_appendV hokP (listOK_appendV hokQ (listOK_single okS)),
      hornOnly_appendV hhP (hornOnly_appendV hhQ (hornOnly_single (Or.inl tagS))), ?_⟩
    rw [finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- all
    intro n p hp ih i j y E Γ hy hP hDi hDj
    rw [formulaLen_all hp.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.all_iff.mp hy
    rw [fQuantSteps, show fRow (1 : V) 6 = 106 by norm_num [fRow]]
    obtain ⟨hallI, _, hDp⟩ := dossF_all htbl hW hWd hp hDi
    rw [neg_all hp.isUFormula] at hDj
    obtain ⟨hallJ, _, hDp'⟩ := dossF_exs htbl hW hWd hp.neg hDj
    obtain ⟨hokB, hhB, hfB⟩ := ih (i + 1) (j + 1) yb E Γ hb
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 2 * formulaLen LAct p + 8 = 2 * n + 2 * (formulaLen LAct p + 1) + 8 by ring)) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct p + 1 = i + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct p + 1 = j + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_succ_le) (le_refl (1 : V))) hEj),
       hΓ⟩ hDp hDp'
    obtain ⟨hndB, hsB⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hp _ _ yb hb
    have hsub₁ : Γ ⊆ finalCtx Γ yb := subset_finalCtx_of_shiftsV_zero hndB hsB
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokB
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hpi := dossF_pi htbl hW hWd hp hDp
    rw [cTV_succ] at hpi
    obtain ⟨okS, tagS, ctxS⟩ := cok_negAllCert htbl hC hWp hΓ₁ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₁ hpi) (hsub₁ hallI) hfB (hsub₁ hallJ)
    refine ⟨listOK_appendV hokB (listOK_single okS), hornOnly_appendV hhB (hornOnly_single (Or.inl tagS)), ?_⟩
    rw [finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- exs
    intro n p hp ih i j y E Γ hy hP hDi hDj
    rw [formulaLen_exs hp.isUFormula] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yb, _, hb, rfl⟩ := PassFGraph.exs_iff.mp hy
    rw [fQuantSteps, show fRow (1 : V) 7 = 107 by norm_num [fRow]]
    obtain ⟨hallI, _, hDp⟩ := dossF_exs htbl hW hWd hp hDi
    rw [neg_ex hp.isUFormula] at hDj
    obtain ⟨hallJ, _, hDp'⟩ := dossF_all htbl hW hWd hp.neg hDj
    obtain ⟨hokB, hhB, hfB⟩ := ih (i + 1) (j + 1) yb E Γ hb
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 2 * formulaLen LAct p + 8 = 2 * n + 2 * (formulaLen LAct p + 1) + 8 by ring)) hE,
       le_trans (le_of_eq (show i + 1 + 2 * formulaLen LAct p + 1 = i + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) two_succ_le) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * formulaLen LAct p + 1 = j + (2 * formulaLen LAct p + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) two_succ_le) (le_refl (1 : V))) hEj),
       hΓ⟩ hDp hDp'
    obtain ⟨hndB, hsB⟩ := passFGraph_noDrop_shifts W (Or.inl rfl) hWp hp _ _ yb hb
    have hsub₁ : Γ ⊆ finalCtx Γ yb := subset_finalCtx_of_shiftsV_zero hndB hsB
    have hΓ₁ := finalCtx_isFormulaSet 8 htbl hΓ hokB
    have hD1 : (1 : V) ≤ 2 * (formulaLen LAct p + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hpi := dossF_pi htbl hW hWd hp hDp
    rw [cTV_succ] at hpi
    obtain ⟨okS, tagS, ctxS⟩ := cok_negExsCert htbl hC hWp hΓ₁ (cTV_semiterm_LAct 0 _) (E_cT_n hE)
      (by simp) (E_fvar_succ hD1 hEi) (by simp) (E_fvar hEi) (by simp) (E_fvar_succ hD1 hEj) (by simp) (E_fvar hEj)
      (hsub₁ hpi) (hsub₁ hallI) hfB (hsub₁ hallJ)
    refine ⟨listOK_appendV hokB (listOK_single okS), hornOnly_appendV hhB (hornOnly_single (Or.inl tagS)), ?_⟩
    rw [finalCtx_appendV, finalCtx_single, ctxS]
    exact mem_insert_self'

end formulaNegOK

/-! ### 4.6 The named producers: `certShift_ok`, `certNeg_ok`, and their costs (§3.6)

With `r`'s walk dossier at offset `i` and the image's (`shift r` / `neg r`, freshly walked) at
offset `j`, in a formula-set context whose cap `E` bounds the arity part and both offsets, the pass
is applicable at cap `8`, drops nothing, is Horn-only, introduces no eigenvariable, and leaves the
root pair `shiftFact &j &i` / `negFact &j &i` in its final context; its cost is the walk's polynomial
(`costSum_describeF_le`'s shape) at `12|r|` steps.
-/

section certMain

theorem certShift_ok {tbl N Wd W n r i j E Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 2 * formulaLen LAct r + 8 ≤ E) (hEi : i + 2 * formulaLen LAct r + 1 ≤ E)
    (hEj : j + 2 * formulaLen LAct r + 1 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ n (shift LAct r) j) :
    ListOK tbl E ((8 : ℕ) : V) Γ (certShift W n r i j) ∧ NoDrop (certShift W n r i j) ∧
    HornOnly (certShift W n r i j) ∧ shiftsV (certShift W n r i j) = 0 ∧
    neg LAct (shiftFact (^&j) (^&i)) ∈ finalCtx Γ (certShift W n r i j) := by
  obtain ⟨hok, hh, hf⟩ := passFGraph_shift_ok htbl hC hWd hWp hr i j _ E Γ (certShift_graph hr) ⟨hE, hEi, hEj, hΓ⟩ hDi hDj
  obtain ⟨hnd, hs⟩ := certShift_noDrop_shifts hWp hr
  exact ⟨hok, hnd, hh, hs, hf⟩

theorem certNeg_ok {tbl N Wd W n r i j E Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 2 * formulaLen LAct r + 8 ≤ E) (hEi : i + 2 * formulaLen LAct r + 1 ≤ E)
    (hEj : j + 2 * formulaLen LAct r + 1 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ n (neg LAct r) j) :
    ListOK tbl E ((8 : ℕ) : V) Γ (certNeg W n r i j) ∧ NoDrop (certNeg W n r i j) ∧
    HornOnly (certNeg W n r i j) ∧ shiftsV (certNeg W n r i j) = 0 ∧
    neg LAct (negFact (^&j) (^&i)) ∈ finalCtx Γ (certNeg W n r i j) := by
  obtain ⟨hok, hh, hf⟩ := passFGraph_neg_ok htbl hC hWd hWp hr i j _ E Γ (certNeg_graph hr) ⟨hE, hEi, hEj, hΓ⟩ hDi hDj
  obtain ⟨hnd, hs⟩ := certNeg_noDrop_shifts hWp hr
  exact ⟨hok, hnd, hh, hs, hf⟩

/-- **The cost of the shift pass**: the walk's polynomial at `12|r|` steps. -/
theorem costSum_certShift_le {tbl N E B Wd W n r i j Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hB : ∀ a < len tbl, formulaLen LAct (rowB tbl.[a]) ≤ B)
    (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 2 * formulaLen LAct r + 8 ≤ E) (hEi : i + 2 * formulaLen LAct r + 1 ≤ E)
    (hEj : j + 2 * formulaLen LAct r + 1 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ n (shift LAct r) j) :
    costSum N E Γ (certShift W n r i j) ≤
      12 * formulaLen LAct r * (stepK N E B + 36 * ctxBound E B Γ (12 * formulaLen LAct r)) := by
  have hE1 : 1 ≤ E := le_trans (le_trans (by norm_num) (le_add_self : 8 ≤ 2 * n + 2 * formulaLen LAct r + 8)) hE
  obtain ⟨hok, _, ht, _, _⟩ := certShift_ok htbl hC hWd hWp hr hE hEi hEj hΓ hDi hDj
  have hlen : len (certShift W n r i j) ≤ 12 * formulaLen LAct r := le_trans le_self_add (len_certShift_le hr)
  have hB' : ∀ a < len (certShift W n r i j), formulaLen LAct (rowB tbl.[sRow (certShift W n r i j).[a]]) ≤ B :=
    fun a ha ↦ hB _ (sRow_lt_of_stepOK (hok a ha) (ht a ha))
  refine le_trans (costSum_le_of_hornOnly hE1 htbl hok ht hB') ?_
  unfold ctxBound
  gcongr

/-- **The cost of the neg pass**: the walk's polynomial at `12|r|` steps. -/
theorem costSum_certNeg_le {tbl N E B Wd W n r i j Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hB : ∀ a < len tbl, formulaLen LAct (rowB tbl.[a]) ≤ B)
    (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 2 * formulaLen LAct r + 8 ≤ E) (hEi : i + 2 * formulaLen LAct r + 1 ≤ E)
    (hEj : j + 2 * formulaLen LAct r + 1 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ n (neg LAct r) j) :
    costSum N E Γ (certNeg W n r i j) ≤
      12 * formulaLen LAct r * (stepK N E B + 36 * ctxBound E B Γ (12 * formulaLen LAct r)) := by
  have hE1 : 1 ≤ E := le_trans (le_trans (by norm_num) (le_add_self : 8 ≤ 2 * n + 2 * formulaLen LAct r + 8)) hE
  obtain ⟨hok, _, ht, _, _⟩ := certNeg_ok htbl hC hWd hWp hr hE hEi hEj hΓ hDi hDj
  have hlen : len (certNeg W n r i j) ≤ 12 * formulaLen LAct r := le_trans le_self_add (len_certNeg_le hr)
  have hB' : ∀ a < len (certNeg W n r i j), formulaLen LAct (rowB tbl.[sRow (certNeg W n r i j).[a]]) ≤ B :=
    fun a ha ↦ hB _ (sRow_lt_of_stepOK (hok a ha) (ht a ha))
  refine le_trans (costSum_le_of_hornOnly hE1 htbl hok ht hB') ?_
  unfold ctxBound
  gcongr

end certMain

/-! ### 4.7 Status of the remaining §3.6 producers (2026-09-14, recorded here so the next session starts from facts)

**`certSubst w` / `certFree` — NOT started; three obstacles, in order of size.**
1. The `PassT`/`PassF` template has no slot for the substitution vector, and the image's offsets do
   NOT advance in lock-step with the source's: the image of a leaf `#z` is `w.[z]` walked afresh
   (count `descCountT (w.[z])`, not `1`), so the third family cannot be a `ν` value of the existing
   fixpoints — it is a sibling fixpoint with parameters `(W, wv, wt)` (the vector CODE and the TERM
   naming it), whose image offset increments by `descCountT (termSubst wv t)` per node (the analogue
   of `outCount`). Everything from `blueprint` to the `_ok` proofs (~1500 lines) is new.
2. The bvar leaf: `termSubstBvarCert “e w z t. qqBvarDef t z → nthDef e w z → termSubstGraph e w t”`
   needs `nthFact e &w (cT z)` for the IMAGE's node `e`, but the image walks `w.[z]` afresh at some
   `&j'`, while `nthAdjoinZero/Succ` deliver `nthFact` only for the ORIGINAL entries of `w`
   (`&it` with `adjFact &w &it 𝟎`). No `congNth` row exists. The way out without a new row: apply
   `termSubstBvarCert` at `e := &it` (the original entry), identify `&it` with `&j'` by the
   identification pass (§4.3), and repair the parent vector's `adjFact &u' &j' &u` into
   `adjFact &u' &it &u` with `congAdj` (`Lib/Frag.lean:290`, a LAYOUT row — it is not in
   `certRows`; append it, and `eqSymm`, to `gen_cert.py`'s `TABLE`, index-stable) — every term
   occurs inside a vector, so the parent is always an adjoin.
3. Under a quantifier the vector becomes `qVec w = #0 ∷ termBShiftVec w`, which the rows need as an
   OBJECT (`qVecCert “u sw z w k. utvPi k w → termBShiftVecGraph sw k w → qqBvarDef z 0 →
   adjoinDef u z sw → qVecGraph u w”`): the pass must CONSTRUCT `sw`, `z`, `u` by totality steps
   (`adjoinTotal`, `qqBvarTotal`, `qqFuncTotal` for the shifted entries) — tag-2 steps, so the
   substitution pass is NOT shift-free and its offsets move with `shiftsV` (the `dossF_transport`
   discipline, not the fixed layout of §4.2–4.5). `exsIntro`'s `substs1 t p` needs this whenever `p`
   has inner quantifiers.

**`lenSteps` — NOT started; one missing row.** The bottom-up plan (§3.6 "lengths") is sound:
`formulaLenTotal [&i]` (`cok_formulaLenTotal`, tag 2 — one eigenvariable per node, offsets move),
the `formulaLen*` rows at NUMERAL child witnesses (`lenFact (binNumeral|p|) &p` from the children) giving
`eqFactB &0 (binNumeral|p| ^+ binNumeral|q| ^+ 𝟏)`, then the closed numeral fact, `eqTrans`, `congLenNum`.
The closed fact `binNumeral|p| ^+ binNumeral|q| ^+ 𝟏 = binNumeral (|p| + |q| + 1)` is NOT among `NumSteps`' lemma
facts (`addFact`, `succFact` are, `bin2Fact` is the `≤` version) and cannot be assembled from them
in context: the successor congruence `“y x. x = y → x + 1 = y + 1”` exists NOWHERE in the row
library (checked `Lib/*.lean`, `NumSteps`). Either add that row (`Lib/Frag` + `RowInstB`, then
`gen_cert.py`'s `TABLE`) or add an `addSuccFact a b : eqFact (binNumeral a ^+ binNumeral b ^+ 𝟏) (binNumeral (a + b + 1))`
lemma code to `NumSteps` (a cut of `addFact` and `succFact` through that same congruence — so the
row is needed either way). With the `≤` facts only, `leOfEqLe` yields `&0 ≤ binNumeral|r|`, an inexact
length no consumer row reads (`congLenNum` needs `=`). State `lenSteps_ok` with `NoDrop'`.
-/

/-! ## Part 5 — `lenSteps`: the exact-length producer (§3.6 "lengths")

Bottom-up over a dossier. The walk leaves NO length fact, so every node first INTRODUCES its length
object (`formulaLenTotal`/`termLenTotal`, tag 2 — one eigenvariable per node, the offsets move with
`shiftsV`), reads the exact equation off the table's `formulaLen*`/`termLen*` row at the children's
NUMERAL lengths, closes the arithmetic by `NumSteps`' `sLemma` facts (`addFact`, `succFact`, `cTEqFact`)
with the new `congSucc` row (cIdx 184) and `eqTrans`, and moves the numeral into the graph position
by `congLenNum`/`congTLenNum`. Atoms go through the vector: the length VECTOR is built by
`adjoinTotal` (walk row 17) + `termLenVecAdj`, the sum by the new intro row `listSumAdjI` (cIdx 185)
at numeral sums, then `formulaLenRelCert`/`termLenFuncCert`. NOT shift-free: `shiftsV + 1 ≤ 2|r|`.
-/

/-! ### 5.0 Preliminaries: numerals are shift-invariant; `NoDrop'` transport of dossiers -/

section lenPrelim

lemma termShiftIterV_binNumeral (z : V) : ∀ k : V, termShiftIterV (binNumeral z) k = binNumeral z := by
  intro k
  induction k using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp [termShiftIterV_zero]
  | succ k ih => rw [termShiftIterV_succ, ih, termShift_binNumeral]

/-- A dossier survives a cut-admitting list too, moved up by its eigenvariable count. -/
lemma dossF_transport' {W Γ n r i S : V} (hS : NoDrop' S) (h : DossF W Γ n r i) :
    DossF W (finalCtx Γ S) n r (i + shiftsV S) := by
  intro f hf
  rw [shiftIterV_add]
  exact mem_finalCtx_of_mem' hS (h f hf)
lemma dossT_transport' {W Γ n t i S : V} (hS : NoDrop' S) (h : DossT W Γ n t i) :
    DossT W (finalCtx Γ S) n t (i + shiftsV S) := by
  intro f hf
  rw [shiftIterV_add]
  exact mem_finalCtx_of_mem' hS (h f hf)
lemma dossV_transport' {W Γ n k v j i S : V} (hS : NoDrop' S) (h : DossV W Γ n k v j i) :
    DossV W (finalCtx Γ S) n k v j (i + shiftsV S) := by
  intro f hf
  rw [shiftIterV_add]
  exact mem_finalCtx_of_mem' hS (h f hf)

end lenPrelim

/-! ### 5.1 The step-list builders (one per node shape), each a Σ₁ function -/

section lenBuilders

/-- A constant node (`verum` at row `147`, `falsum` at `148`): introduce the length, read `l = 1`, move the
numeral `binNumeral 1` onto the node. -/
noncomputable def lnConstSteps (W c i : V) : V :=
  ?[mkStep W 155 ?[^&i], mkStep W c ?[^&(i + 1), ^&0], mkStep W 145 ?[^&(i + 1), ^&0, binNumeral 1]]

noncomputable def lnConstStepsDef : 𝚺₁.Semisentence 4 := .mkSigma
  “y W c i. ∃ fi, !qqFvarDef fi i ∧ ∃ fi', !qqFvarDef fi' (i + 1) ∧ ∃ f0, !qqFvarDef f0 0 ∧ ∃ b1, !binNumeralGraph b1 1 ∧
    ∃ e₁, !mkVec₁Def e₁ fi ∧ ∃ s₁, !mkStepDef s₁ W 155 e₁ ∧
    ∃ e₂, !mkVec₂Def e₂ fi' f0 ∧ ∃ s₂, !mkStepDef s₂ W c e₂ ∧
    ∃ e₃₀, !mkVec₂Def e₃₀ f0 b1 ∧ ∃ e₃, !adjoinDef e₃ fi' e₃₀ ∧ ∃ s₃, !mkStepDef s₃ W 145 e₃ ∧
    ∃ l₃, !mkVec₁Def l₃ s₃ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ !adjoinDef y s₁ l₂”

instance lnConstSteps_defined : 𝚺₁-Function₃ (lnConstSteps : V → V → V → V) via lnConstStepsDef := .mk
  fun v ↦ by simp [lnConstStepsDef, lnConstSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff]

/-- A binary node (`and` at row `149`, `or` at `150`) after the RIGHT child's list `yq` (offset `i + 1`,
shifts `sq`) and the LEFT child's `yp` (offset `i + cq + 1 + sq`, shifts `sp`), `S = sq + sp`: introduce the
length at `&(i + S)`, read `l = binNumeral lp + binNumeral lq + 1`, close by `addFact lp lq`, `congSucc`,
`succFact (lp + lq)` and two `eqTrans`, then `congLenNum`. -/
noncomputable def lnBinSteps (W T c n cq lp lq i sq sp yq yp : V) : V :=
  appendV yq (appendV yp
    ?[mkStep W 155 ?[^&(i + (sq + sp))],
      mkStep W c ?[cTV n, ^&(i + cq + 1 + (sq + sp) + 1), ^&(i + 1 + (sq + sp) + 1), ^&(i + (sq + sp) + 1), binNumeral lp, binNumeral lq, ^&0],
      sLemma (addFact lp lq) (addCode T lp lq),
      mkStep W 184 ?[binNumeral lp ^+ binNumeral lq, binNumeral (lp + lq)],
      sLemma (succFact (lp + lq)) (succCode T (lp + lq)),
      mkStep W 123 ?[^&0, binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V), binNumeral (lp + lq) ^+ (𝟏 : V)],
      mkStep W 123 ?[^&0, binNumeral (lp + lq) ^+ (𝟏 : V), binNumeral (lp + lq + 1)],
      mkStep W 145 ?[^&(i + (sq + sp) + 1), ^&0, binNumeral (lp + lq + 1)]])

noncomputable def lnBinStepsDef : 𝚺₁.Semisentence 13 := .mkSigma
  “y W T c n cq lp lq i sq sp yq yp. ∃ S, S = sq + sp ∧
    ∃ fS, !qqFvarDef fS (i + S) ∧ ∃ fp, !qqFvarDef fp (i + cq + 1 + S + 1) ∧ ∃ fq, !qqFvarDef fq (i + 1 + S + 1) ∧
    ∃ fr, !qqFvarDef fr (i + S + 1) ∧ ∃ f0, !qqFvarDef f0 0 ∧ ∃ cn, !cTVGraph cn n ∧
    ∃ bp, !binNumeralGraph bp lp ∧ ∃ bq, !binNumeralGraph bq lq ∧ ∃ bs, !binNumeralGraph bs (lp + lq) ∧ ∃ bs1, !binNumeralGraph bs1 (lp + lq + 1) ∧
    ∃ pq, !qqAddGraph pq bp bq ∧ ∃ pq1, !qqAddGraph pq1 pq ↑Arithmetic.one ∧ ∃ bs1', !qqAddGraph bs1' bs ↑Arithmetic.one ∧
    ∃ e₁, !mkVec₁Def e₁ fS ∧ ∃ s₁, !mkStepDef s₁ W 155 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ bq f0 ∧ ∃ e₂₁, !adjoinDef e₂₁ bp e₂₀ ∧ ∃ e₂₂, !adjoinDef e₂₂ fr e₂₁ ∧ ∃ e₂₃, !adjoinDef e₂₃ fq e₂₂ ∧
    ∃ e₂₄, !adjoinDef e₂₄ fp e₂₃ ∧ ∃ e₂, !adjoinDef e₂ cn e₂₄ ∧ ∃ s₂, !mkStepDef s₂ W c e₂ ∧
    ∃ A₃, !addFactDef A₃ lp lq ∧ ∃ d₃, !addCodeDef d₃ T lp lq ∧ ∃ q₃, !pairDef q₃ A₃ d₃ ∧ ∃ s₃, !pairDef s₃ 7 q₃ ∧
    ∃ e₄, !mkVec₂Def e₄ pq bs ∧ ∃ s₄, !mkStepDef s₄ W 184 e₄ ∧
    ∃ A₅, !succFactDef A₅ (lp + lq) ∧ ∃ d₅, !succCodeDef d₅ T (lp + lq) ∧ ∃ q₅, !pairDef q₅ A₅ d₅ ∧ ∃ s₅, !pairDef s₅ 7 q₅ ∧
    ∃ e₆₀, !mkVec₂Def e₆₀ pq1 bs1' ∧ ∃ e₆, !adjoinDef e₆ f0 e₆₀ ∧ ∃ s₆, !mkStepDef s₆ W 123 e₆ ∧
    ∃ e₇₀, !mkVec₂Def e₇₀ bs1' bs1 ∧ ∃ e₇, !adjoinDef e₇ f0 e₇₀ ∧ ∃ s₇, !mkStepDef s₇ W 123 e₇ ∧
    ∃ e₈₀, !mkVec₂Def e₈₀ f0 bs1 ∧ ∃ e₈, !adjoinDef e₈ fr e₈₀ ∧ ∃ s₈, !mkStepDef s₈ W 145 e₈ ∧
    ∃ l₈, !mkVec₁Def l₈ s₈ ∧ ∃ l₇, !adjoinDef l₇ s₇ l₈ ∧ ∃ l₆, !adjoinDef l₆ s₆ l₇ ∧ ∃ l₅, !adjoinDef l₅ s₅ l₆ ∧
    ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ ∃ l, !adjoinDef l s₁ l₂ ∧
    ∃ A, !appendVDef A yp l ∧ !appendVDef y yq A”

instance lnBinSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 12 → V ↦ lnBinSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      lnBinStepsDef := .mk
  fun v ↦ by
    simp [lnBinStepsDef, lnBinSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      qqAdd_defined.iff, addFact_defined.iff, addCode_defined.iff, succFact_defined.iff, succCode_defined.iff,
      appendV_defined.iff, sLemma]

/-- A quantifier node (`all` at row `151`, `exs` at `152`) after the body's list `yb` (offset `i + 1`, level
`n + 1`, shifts `sb`): introduce the length at `&(i + sb)`, read `l = binNumeral lp + 1`, close by
`succFact lp` and `eqTrans`, then `congLenNum`. -/
noncomputable def lnQuantSteps (W T c n lp i sb yb : V) : V :=
  appendV yb
    ?[mkStep W 155 ?[^&(i + sb)],
      mkStep W c ?[cTV n, ^&(i + 1 + sb + 1), ^&(i + sb + 1), binNumeral lp, ^&0],
      sLemma (succFact lp) (succCode T lp),
      mkStep W 123 ?[^&0, binNumeral lp ^+ (𝟏 : V), binNumeral (lp + 1)],
      mkStep W 145 ?[^&(i + sb + 1), ^&0, binNumeral (lp + 1)]]

noncomputable def lnQuantStepsDef : 𝚺₁.Semisentence 9 := .mkSigma
  “y W T c n lp i sb yb.
    ∃ fS, !qqFvarDef fS (i + sb) ∧ ∃ fp, !qqFvarDef fp (i + 1 + sb + 1) ∧ ∃ fr, !qqFvarDef fr (i + sb + 1) ∧
    ∃ f0, !qqFvarDef f0 0 ∧ ∃ cn, !cTVGraph cn n ∧ ∃ bp, !binNumeralGraph bp lp ∧ ∃ bp1, !binNumeralGraph bp1 (lp + 1) ∧
    ∃ bp1', !qqAddGraph bp1' bp ↑Arithmetic.one ∧
    ∃ e₁, !mkVec₁Def e₁ fS ∧ ∃ s₁, !mkStepDef s₁ W 155 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ bp f0 ∧ ∃ e₂₁, !adjoinDef e₂₁ fr e₂₀ ∧ ∃ e₂₂, !adjoinDef e₂₂ fp e₂₁ ∧ ∃ e₂, !adjoinDef e₂ cn e₂₂ ∧
    ∃ s₂, !mkStepDef s₂ W c e₂ ∧
    ∃ A₃, !succFactDef A₃ lp ∧ ∃ d₃, !succCodeDef d₃ T lp ∧ ∃ q₃, !pairDef q₃ A₃ d₃ ∧ ∃ s₃, !pairDef s₃ 7 q₃ ∧
    ∃ e₄₀, !mkVec₂Def e₄₀ bp1' bp1 ∧ ∃ e₄, !adjoinDef e₄ f0 e₄₀ ∧ ∃ s₄, !mkStepDef s₄ W 123 e₄ ∧
    ∃ e₅₀, !mkVec₂Def e₅₀ f0 bp1 ∧ ∃ e₅, !adjoinDef e₅ fr e₅₀ ∧ ∃ s₅, !mkStepDef s₅ W 145 e₅ ∧
    ∃ l₅, !mkVec₁Def l₅ s₅ ∧ ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧
    ∃ l, !adjoinDef l s₁ l₂ ∧ !appendVDef y yb l”

instance lnQuantSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 8 → V ↦ lnQuantSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) lnQuantStepsDef := .mk
  fun v ↦ by
    simp [lnQuantStepsDef, lnQuantSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      qqAdd_defined.iff, succFact_defined.iff, succCode_defined.iff, appendV_defined.iff, sLemma]

/-- An atom (`rel` at row `142`, `nrel` at `143`) after the vector's list `yv` (offset `i + 1`, shifts `sv`,
leaving the length vector at `&0` (`vRef 0 k`) and `listSumFact (binNumeral σ) ⟨M⟩`): the closed symbol row, the
length at `&(i + sv)`, `formulaLenRelCert` at `[cT k, cT R, ⟨v⟩, &p, ⟨M⟩, binNumeral σ, &0]` reading
`l = binNumeral σ + 1`, `succFact σ`, `eqTrans`, `congLenNum`. -/
noncomputable def lnAtomSteps (W T c k R σ i sv yv : V) : V :=
  appendV yv
    ?[mkStep W (relRow R) 0,
      mkStep W 155 ?[^&(i + sv)],
      mkStep W c ?[cTV k, cTV R, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0],
      sLemma (succFact σ) (succCode T σ),
      mkStep W 123 ?[^&0, binNumeral σ ^+ (𝟏 : V), binNumeral (σ + 1)],
      mkStep W 145 ?[^&(i + sv + 1), ^&0, binNumeral (σ + 1)]]

noncomputable def lnAtomStepsDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W T c k R σ i sv yv. ∃ ρ, !relRowDef ρ R ∧ ∃ s₀, !mkStepDef s₀ W ρ 0 ∧
    ∃ fS, !qqFvarDef fS (i + sv) ∧ ∃ fr, !qqFvarDef fr (i + sv + 1) ∧ ∃ f0, !qqFvarDef f0 0 ∧
    ∃ ck, !cTVGraph ck k ∧ ∃ cR, !cTVGraph cR R ∧ ∃ rv, !vRefDef rv (i + 1 + sv + 1) k ∧ ∃ rM, !vRefDef rM 1 k ∧
    ∃ bσ, !binNumeralGraph bσ σ ∧ ∃ bσ1, !binNumeralGraph bσ1 (σ + 1) ∧ ∃ bσ1', !qqAddGraph bσ1' bσ ↑Arithmetic.one ∧
    ∃ e₁, !mkVec₁Def e₁ fS ∧ ∃ s₁, !mkStepDef s₁ W 155 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ bσ f0 ∧ ∃ e₂₁, !adjoinDef e₂₁ rM e₂₀ ∧ ∃ e₂₂, !adjoinDef e₂₂ fr e₂₁ ∧ ∃ e₂₃, !adjoinDef e₂₃ rv e₂₂ ∧
    ∃ e₂₄, !adjoinDef e₂₄ cR e₂₃ ∧ ∃ e₂, !adjoinDef e₂ ck e₂₄ ∧ ∃ s₂, !mkStepDef s₂ W c e₂ ∧
    ∃ A₃, !succFactDef A₃ σ ∧ ∃ d₃, !succCodeDef d₃ T σ ∧ ∃ q₃, !pairDef q₃ A₃ d₃ ∧ ∃ s₃, !pairDef s₃ 7 q₃ ∧
    ∃ e₄₀, !mkVec₂Def e₄₀ bσ1' bσ1 ∧ ∃ e₄, !adjoinDef e₄ f0 e₄₀ ∧ ∃ s₄, !mkStepDef s₄ W 123 e₄ ∧
    ∃ e₅₀, !mkVec₂Def e₅₀ f0 bσ1 ∧ ∃ e₅, !adjoinDef e₅ fr e₅₀ ∧ ∃ s₅, !mkStepDef s₅ W 145 e₅ ∧
    ∃ l₅, !mkVec₁Def l₅ s₅ ∧ ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧
    ∃ l₁, !adjoinDef l₁ s₁ l₂ ∧ ∃ l, !adjoinDef l s₀ l₁ ∧ !appendVDef y yv l”

instance lnAtomSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ lnAtomSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) lnAtomStepsDef := .mk
  fun v ↦ by
    simp [lnAtomStepsDef, lnAtomSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      vRef_defined.iff, relRow_defined.iff, qqAdd_defined.iff, succFact_defined.iff, succCode_defined.iff,
      appendV_defined.iff, sLemma]

/-- A term leaf (`bvar` at row `153`, `fvar` at `154`, index `z`): `termLenTotal`, the row reading
`l = cT z + 1`, the closed `cTEqFact (z + 1)` (`cT (z + 1) = binNumeral (z + 1)`, and `cT (z + 1) = cT z + 1`
syntactically), `eqTrans`, `congTLenNum`. -/
noncomputable def lnLeafSteps (W T c z i : V) : V :=
  ?[mkStep W 156 ?[^&i],
    mkStep W c ?[cTV z, ^&(i + 1), ^&0],
    sLemma (cTEqFact (z + 1)) (cTEqCode T (z + 1)),
    mkStep W 123 ?[^&0, cTV (z + 1), binNumeral (z + 1)],
    mkStep W 146 ?[^&(i + 1), ^&0, binNumeral (z + 1)]]

noncomputable def lnLeafStepsDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y W T c z i. ∃ fi, !qqFvarDef fi i ∧ ∃ fi', !qqFvarDef fi' (i + 1) ∧ ∃ f0, !qqFvarDef f0 0 ∧
    ∃ cz, !cTVGraph cz z ∧ ∃ cz1, !cTVGraph cz1 (z + 1) ∧ ∃ bz1, !binNumeralGraph bz1 (z + 1) ∧
    ∃ e₁, !mkVec₁Def e₁ fi ∧ ∃ s₁, !mkStepDef s₁ W 156 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ fi' f0 ∧ ∃ e₂, !adjoinDef e₂ cz e₂₀ ∧ ∃ s₂, !mkStepDef s₂ W c e₂ ∧
    ∃ A₃, !cTEqFactDef A₃ (z + 1) ∧ ∃ d₃, !cTEqCodeDef d₃ T (z + 1) ∧ ∃ q₃, !pairDef q₃ A₃ d₃ ∧ ∃ s₃, !pairDef s₃ 7 q₃ ∧
    ∃ e₄₀, !mkVec₂Def e₄₀ cz1 bz1 ∧ ∃ e₄, !adjoinDef e₄ f0 e₄₀ ∧ ∃ s₄, !mkStepDef s₄ W 123 e₄ ∧
    ∃ e₅₀, !mkVec₂Def e₅₀ f0 bz1 ∧ ∃ e₅, !adjoinDef e₅ fi' e₅₀ ∧ ∃ s₅, !mkStepDef s₅ W 146 e₅ ∧
    ∃ l₅, !mkVec₁Def l₅ s₅ ∧ ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧
    !adjoinDef y s₁ l₂”

instance lnLeafSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 5 → V ↦ lnLeafSteps (v 0) (v 1) (v 2) (v 3) (v 4)) lnLeafStepsDef := .mk
  fun v ↦ by
    simp [lnLeafStepsDef, lnLeafSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      cTEqFact_defined.iff, cTEqCode_defined.iff, sLemma]

/-- A function node after the vector's list `yv` (as `lnAtomSteps`, with `termLenFuncCert` (row `144`) and
`congTLenNum` (`146`)). -/
noncomputable def lnFuncSteps (W T k f σ i sv yv : V) : V :=
  appendV yv
    ?[mkStep W (funcRow k f) 0,
      mkStep W 156 ?[^&(i + sv)],
      mkStep W 144 ?[cTV k, cTV f, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0],
      sLemma (succFact σ) (succCode T σ),
      mkStep W 123 ?[^&0, binNumeral σ ^+ (𝟏 : V), binNumeral (σ + 1)],
      mkStep W 146 ?[^&(i + sv + 1), ^&0, binNumeral (σ + 1)]]

noncomputable def lnFuncStepsDef : 𝚺₁.Semisentence 9 := .mkSigma
  “y W T k f σ i sv yv. ∃ ρ, !funcRowDef ρ k f ∧ ∃ s₀, !mkStepDef s₀ W ρ 0 ∧
    ∃ fS, !qqFvarDef fS (i + sv) ∧ ∃ fr, !qqFvarDef fr (i + sv + 1) ∧ ∃ f0, !qqFvarDef f0 0 ∧
    ∃ ck, !cTVGraph ck k ∧ ∃ cf, !cTVGraph cf f ∧ ∃ rv, !vRefDef rv (i + 1 + sv + 1) k ∧ ∃ rM, !vRefDef rM 1 k ∧
    ∃ bσ, !binNumeralGraph bσ σ ∧ ∃ bσ1, !binNumeralGraph bσ1 (σ + 1) ∧ ∃ bσ1', !qqAddGraph bσ1' bσ ↑Arithmetic.one ∧
    ∃ e₁, !mkVec₁Def e₁ fS ∧ ∃ s₁, !mkStepDef s₁ W 156 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ bσ f0 ∧ ∃ e₂₁, !adjoinDef e₂₁ rM e₂₀ ∧ ∃ e₂₂, !adjoinDef e₂₂ fr e₂₁ ∧ ∃ e₂₃, !adjoinDef e₂₃ rv e₂₂ ∧
    ∃ e₂₄, !adjoinDef e₂₄ cf e₂₃ ∧ ∃ e₂, !adjoinDef e₂ ck e₂₄ ∧ ∃ s₂, !mkStepDef s₂ W 144 e₂ ∧
    ∃ A₃, !succFactDef A₃ σ ∧ ∃ d₃, !succCodeDef d₃ T σ ∧ ∃ q₃, !pairDef q₃ A₃ d₃ ∧ ∃ s₃, !pairDef s₃ 7 q₃ ∧
    ∃ e₄₀, !mkVec₂Def e₄₀ bσ1' bσ1 ∧ ∃ e₄, !adjoinDef e₄ f0 e₄₀ ∧ ∃ s₄, !mkStepDef s₄ W 123 e₄ ∧
    ∃ e₅₀, !mkVec₂Def e₅₀ f0 bσ1 ∧ ∃ e₅, !adjoinDef e₅ fr e₅₀ ∧ ∃ s₅, !mkStepDef s₅ W 146 e₅ ∧
    ∃ l₅, !mkVec₁Def l₅ s₅ ∧ ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧
    ∃ l₁, !adjoinDef l₁ s₁ l₂ ∧ ∃ l, !adjoinDef l s₀ l₁ ∧ !appendVDef y yv l”

instance lnFuncSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 8 → V ↦ lnFuncSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) lnFuncStepsDef := .mk
  fun v ↦ by
    simp [lnFuncStepsDef, lnFuncSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      vRef_defined.iff, funcRow_defined.iff, qqAdd_defined.iff, succFact_defined.iff, succCode_defined.iff,
      appendV_defined.iff, sLemma]

/-- The empty vector: `termLenVecNil` (row `138`) and `listSumNil` (`140`), their dummy witness `cT 0`. -/
noncomputable def lnNilSteps (W : V) : V := ?[mkStep W 138 ?[cTV 0], mkStep W 140 ?[cTV 0]]

noncomputable def lnNilStepsDef : 𝚺₁.Semisentence 2 := .mkSigma
  “y W. ∃ c0, !cTVGraph c0 0 ∧ ∃ e, !mkVec₁Def e c0 ∧ ∃ s₁, !mkStepDef s₁ W 138 e ∧ ∃ s₂, !mkStepDef s₂ W 140 e ∧
    ∃ l₂, !mkVec₁Def l₂ s₂ ∧ !adjoinDef y s₁ l₂”

instance lnNilSteps_defined : 𝚺₁-Function₁ (lnNilSteps : V → V) via lnNilStepsDef := .mk
  fun v ↦ by simp [lnNilStepsDef, lnNilSteps, numeral_eq_natCast, mkStep_defined.iff, cTV.defined.iff]

/-- A vector node with `m` tail entries: the entry's list `yt` (offset `i + 1`, shifts `st`), the tail's `yv`
(offset `i + 1 + ct + st`, shifts `sv`; its length vector at `&0` = `vRef 0 m`, sum `binNumeral σ'`), `S = st + sv + 1`:
`adjoinTotal [binNumeral lt, ⟨M⟩]` (the new length vector `&0`), the tail's `utvPi` bridge (rows 38/39),
`termLenVecAdj [cT n, cT m, ⟨tail⟩, &v', &t, binNumeral lt, ⟨M⟩, &0]`, `addFact lt σ'`, and
`listSumAdjI [&0, ⟨M⟩, binNumeral lt, binNumeral σ', binNumeral (lt + σ')]`. -/
noncomputable def lnAdjSteps (W T n m ct lt σ' i st sv yt yv : V) : V :=
  appendV yt (appendV yv
    ?[mkStep W 17 ?[binNumeral lt, vRef 0 m],
      mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + ct + (st + sv + 1)) m],
      mkStep W 39 ?[cTV m, vRef (i + 1 + ct + (st + sv + 1)) m],
      mkStep W 139 ?[cTV n, cTV m, vRef (i + 1 + ct + (st + sv + 1)) m, ^&(i + (st + sv + 1)), ^&(i + 1 + (st + sv + 1)),
        binNumeral lt, vRef 1 m, ^&0],
      sLemma (addFact lt σ') (addCode T lt σ'),
      mkStep W 185 ?[^&0, vRef 1 m, binNumeral lt, binNumeral σ', binNumeral (lt + σ')]])

noncomputable def lnAdjStepsDef : 𝚺₁.Semisentence 13 := .mkSigma
  “y W T n m ct lt σ' i st sv yt yv. ∃ S, S = st + sv + 1 ∧
    ∃ bt, !binNumeralGraph bt lt ∧ ∃ bσ, !binNumeralGraph bσ σ' ∧ ∃ bs, !binNumeralGraph bs (lt + σ') ∧
    ∃ r0, !vRefDef r0 0 m ∧ ∃ r1, !vRefDef r1 1 m ∧ ∃ rt, !vRefDef rt (i + 1 + ct + S) m ∧
    ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m ∧ ∃ fv, !qqFvarDef fv (i + S) ∧ ∃ ft, !qqFvarDef ft (i + 1 + S) ∧
    ∃ f0, !qqFvarDef f0 0 ∧
    ∃ e₁, !mkVec₂Def e₁ bt r0 ∧ ∃ s₁, !mkStepDef s₁ W 17 e₁ ∧
    ∃ e₂₀, !mkVec₂Def e₂₀ cn rt ∧ ∃ e₂, !adjoinDef e₂ cm e₂₀ ∧ ∃ s₂, !mkStepDef s₂ W 38 e₂ ∧
    ∃ e₃, !mkVec₂Def e₃ cm rt ∧ ∃ s₃, !mkStepDef s₃ W 39 e₃ ∧
    ∃ e₄₀, !mkVec₂Def e₄₀ r1 f0 ∧ ∃ e₄₁, !adjoinDef e₄₁ bt e₄₀ ∧ ∃ e₄₂, !adjoinDef e₄₂ ft e₄₁ ∧ ∃ e₄₃, !adjoinDef e₄₃ fv e₄₂ ∧
    ∃ e₄₄, !adjoinDef e₄₄ rt e₄₃ ∧ ∃ e₄₅, !adjoinDef e₄₅ cm e₄₄ ∧ ∃ e₄, !adjoinDef e₄ cn e₄₅ ∧ ∃ s₄, !mkStepDef s₄ W 139 e₄ ∧
    ∃ A₅, !addFactDef A₅ lt σ' ∧ ∃ d₅, !addCodeDef d₅ T lt σ' ∧ ∃ q₅, !pairDef q₅ A₅ d₅ ∧ ∃ s₅, !pairDef s₅ 7 q₅ ∧
    ∃ e₆₀, !mkVec₂Def e₆₀ bσ bs ∧ ∃ e₆₁, !adjoinDef e₆₁ bt e₆₀ ∧ ∃ e₆₂, !adjoinDef e₆₂ r1 e₆₁ ∧ ∃ e₆, !adjoinDef e₆ f0 e₆₂ ∧
    ∃ s₆, !mkStepDef s₆ W 185 e₆ ∧
    ∃ l₆, !mkVec₁Def l₆ s₆ ∧ ∃ l₅, !adjoinDef l₅ s₅ l₆ ∧ ∃ l₄, !adjoinDef l₄ s₄ l₅ ∧ ∃ l₃, !adjoinDef l₃ s₃ l₄ ∧
    ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ ∃ l, !adjoinDef l s₁ l₂ ∧ ∃ A, !appendVDef A yv l ∧ !appendVDef y yt A”

instance lnAdjSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 12 → V ↦ lnAdjSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      lnAdjStepsDef := .mk
  fun v ↦ by
    simp [lnAdjStepsDef, lnAdjSteps, numeral_eq_natCast, mkStep_defined.iff, binNumeral.defined.iff, cTV.defined.iff,
      vRef_defined.iff, addFact_defined.iff, addCode_defined.iff, appendV_defined.iff, sLemma]

end lenBuilders

/-! ### 5.2 The term/vector fixpoint `LenT` on `⟪tg, n, x, i, y⟫` (`tg = 0`: term `x`; `tg = 1`: `x = ⟪k, v, m⟫`),
parameters `W` (the pieces) and `T` (the `NumSteps` table of the `sLemma` codes) -/

namespace LenT

/-- The cases of the length operator on the unpacked tuple. -/
def Cases (W T : V) (C : Set V) (tg n x i y : V) : Prop :=
  (tg = 0 ∧ ∃ z < x, x = ^#z ∧ y = lnLeafSteps W T 153 z i) ∨
  (tg = 0 ∧ ∃ a < x, x = ^&a ∧ y = lnLeafSteps W T 154 a i) ∨
  (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, x = ^func k f w ∧ ∃ yv ≤ y,
    ⟪1, n, ⟪k, w, k⟫, i + 1, yv⟫ ∈ C ∧ y = lnFuncSteps W T k f (listSum (termLenVec LAct k w)) i (shiftsV yv) yv) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m ≤ q, q = ⟪v, m⟫ ∧ m = 0 ∧ y = lnNilSteps W) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m ≤ q, q = ⟪v, m⟫ ∧ ∃ m' < m, m = m' + 1 ∧
    ∃ yt ≤ y, ∃ yv ≤ y, ⟪0, n, nthFromEnd v m', i + 1, yt⟫ ∈ C ∧
    ⟪1, n, ⟪k, v, m'⟫, i + 1 + descCountT W n (nthFromEnd v m') + shiftsV yt, yv⟫ ∈ C ∧
    y = lnAdjSteps W T n m' (descCountT W n (nthFromEnd v m')) (termLen LAct (nthFromEnd v m'))
      (listSum (termLenVec LAct m' (takeLast v m'))) i (shiftsV yt) (shiftsV yv) yt yv)

/-- The operator on the packed tuples. -/
def Phi (W T : V) (C : Set V) (pr : V) : Prop :=
  ∃ tg ≤ pr, ∃ q₁ ≤ pr, pr = ⟪tg, q₁⟫ ∧ ∃ n ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪n, q₂⟫ ∧
  ∃ x ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪x, q₃⟫ ∧ ∃ i ≤ q₃, ∃ y ≤ q₃, q₃ = ⟪i, y⟫ ∧ Cases W T C tg n x i y

lemma phi_unpack (W T : V) (C : Set V) (pr : V) :
    Phi W T C pr ↔ ∃ tg n x i y, pr = ⟪tg, n, x, i, y⟫ ∧ Cases W T C tg n x i y := by
  constructor
  · rintro ⟨tg, _, q₁, _, rfl, n, _, q₂, _, rfl, x, _, q₃, _, rfl, i, _, y, _, rfl, h⟩
    exact ⟨tg, n, x, i, y, rfl, h⟩
  · rintro ⟨tg, n, x, i, y, rfl, h⟩
    exact ⟨tg, le_pair_left _ _, _, le_pair_right _ _, rfl, n, le_pair_left _ _, _, le_pair_right _ _, rfl,
      x, le_pair_left _ _, _, le_pair_right _ _, rfl, i, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W T : V} {C : Set V} {tg n x i y : V} (h : Cases W T C tg n x i y) :
    Phi W T C ⟪tg, n, x, i, y⟫ := (phi_unpack W T C _).mpr ⟨tg, n, x, i, y, rfl, h⟩

lemma cases_of_phi {W T : V} {C : Set V} {tg n x i y : V} (h : Phi W T C ⟪tg, n, x, i, y⟫) :
    Cases W T C tg n x i y := by
  obtain ⟨tg', n', x', i', y', e, h⟩ := (phi_unpack W T C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 2 := ⟨.mkDelta
  (.mkSigma “pr C W T.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ n <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ n q₂ ∧
    ∃ x <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ x q₃ ∧ ∃ i <⁺ q₃, ∃ y <⁺ q₃, !pairDef q₃ i y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∃ s, !lnLeafStepsDef s W T 153 z i ∧ y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∃ s, !lnLeafStepsDef s W T 154 a i ∧ y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, !qqFuncDef x k f w ∧ ∃ yv <⁺ y, ∃ x₁, !pairDef x₁ w k ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₄, !pairDef r₄ (i + 1) yv ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧ :⟪1, r₂⟫:∈ C ∧
        ∃ M, !(termLenVecGraph LAct) M k w ∧ ∃ σ, !listSumDef σ M ∧ ∃ sv, !shiftsVDef sv yv ∧
        ∃ s, !lnFuncStepsDef s W T k f σ i sv yv ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ m = 0 ∧ ∃ s, !lnNilStepsDef s W ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ ∃ m' < m, m = m' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∃ t, !nthFromEndDef t v m' ∧ ∃ ct, !descCountTDef ct W n t ∧ ∃ st, !shiftsVDef st yt ∧
        ∃ p₄, !pairDef p₄ (i + 1) yt ∧ ∃ p₃, !pairDef p₃ t p₄ ∧ ∃ p₂, !pairDef p₂ n p₃ ∧ :⟪0, p₂⟫:∈ C ∧
        ∃ x₁, !pairDef x₁ v m' ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₄, !pairDef r₄ (i + 1 + ct + st) yv ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧ :⟪1, r₂⟫:∈ C ∧
        ∃ lt, !(termLenGraph LAct) lt t ∧ ∃ u, !takeLastDef u v m' ∧ ∃ M, !(termLenVecGraph LAct) M m' u ∧
        ∃ σ, !listSumDef σ M ∧ ∃ sv, !shiftsVDef sv yv ∧
        ∃ s, !lnAdjStepsDef s W T n m' ct lt σ i st sv yt yv ∧ y = s) )”)
  (.mkPi “pr C W T.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ n <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ n q₂ ∧
    ∃ x <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ x q₃ ∧ ∃ i <⁺ q₃, ∃ y <⁺ q₃, !pairDef q₃ i y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∀ s, !lnLeafStepsDef s W T 153 z i → y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∀ s, !lnLeafStepsDef s W T 154 a i → y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ w < x, !qqFuncDef x k f w ∧ ∃ yv <⁺ y, ∀ x₁, !pairDef x₁ w k → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₄, !pairDef r₄ (i + 1) yv → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ → :⟪1, r₂⟫:∈ C ∧
        ∀ M, !(termLenVecGraph LAct) M k w → ∀ σ, !listSumDef σ M → ∀ sv, !shiftsVDef sv yv →
        ∀ s, !lnFuncStepsDef s W T k f σ i sv yv → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ m = 0 ∧ ∀ s, !lnNilStepsDef s W → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m <⁺ q, !pairDef q v m ∧ ∃ m' < m, m = m' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∀ t, !nthFromEndDef t v m' → ∀ ct, !descCountTDef ct W n t → ∀ st, !shiftsVDef st yt →
        ∀ p₄, !pairDef p₄ (i + 1) yt → ∀ p₃, !pairDef p₃ t p₄ → ∀ p₂, !pairDef p₂ n p₃ → :⟪0, p₂⟫:∈ C ∧
        ∀ x₁, !pairDef x₁ v m' → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₄, !pairDef r₄ (i + 1 + ct + st) yv → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ → :⟪1, r₂⟫:∈ C ∧
        ∀ lt, !(termLenGraph LAct) lt t → ∀ u, !takeLastDef u v m' → ∀ M, !(termLenVecGraph LAct) M m' u →
        ∀ σ, !listSumDef σ M → ∀ sv, !shiftsVDef sv yv →
        ∀ s, !lnAdjStepsDef s W T n m' ct lt σ i st sv yt yv → y = s) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0) (v 1)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, lnLeafSteps_defined.iff, lnFuncSteps_defined.iff, lnNilSteps_defined.iff, lnAdjSteps_defined.iff,
        nthFromEnd_defined.iff, descCountT_defined.iff, shiftsV_defined.iff, listSum_defined.iff, takeLast_defined.iff,
        (termLenVec.defined (L := LAct)).iff, (termLen.defined (L := LAct)).iff, numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, lnLeafSteps_defined.iff, lnFuncSteps_defined.iff, lnNilSteps_defined.iff, lnAdjSteps_defined.iff,
        nthFromEnd_defined.iff, descCountT_defined.iff, shiftsV_defined.iff, listSum_defined.iff, takeLast_defined.iff,
        (termLenVec.defined (L := LAct)).iff, (termLen.defined (L := LAct)).iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC w pr h
    change Phi (w 0) (w 1) C pr at h
    rw [phi_unpack] at h ⊢
    obtain ⟨tg, n, x, i, y, rfl, h⟩ := h
    refine ⟨tg, n, x, i, y, rfl, ?_⟩
    rcases h with h | h | ⟨htg, k, hk, f, hf, w', hw, rfl, yv, hyv, h₁, rfl⟩ | h |
      ⟨htg, k, hk, q, hq, rfl, v, hv, m, hm, rfl, m', hm', rfl, yt, hyt, yv, hyv, h₁, h₂, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨htg, k, hk, f, hf, w', hw, rfl, yv, hyv, hC h₁, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨htg, k, hk, _, hq, rfl, v, hv, _, hm, rfl, m', hm', rfl, yt, hyt, yv, hyv, hC h₁, hC h₂, rfl⟩)))

instance : construction.Finite V where
  finite := by
    intro C w pr h
    change Phi (w 0) (w 1) C pr at h
    change ∃ m, Phi (w 0) (w 1) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨tg, n, x, i, y, rfl, h⟩ := h
    rcases h with h | h | ⟨htg, k, hk, f, hf, w', hw, hx, yv, hyv, h₁, hy⟩ | h |
      ⟨htg, k, hk, q, hq, hx, v, hv, m, hm, hq', m', hm', hmm, yt, hyt, yv, hyv, h₁, h₂, hy⟩
    · exact ⟨0, tg, n, x, i, y, rfl, Or.inl h⟩
    · exact ⟨0, tg, n, x, i, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨⟪1, n, ⟪k, w', k⟫, i + 1, yv⟫ + 1, tg, n, x, i, y, rfl,
        Or.inr (Or.inr (Or.inl ⟨htg, k, hk, f, hf, w', hw, hx, yv, hyv, ⟨h₁, lt_add_one _⟩, hy⟩))⟩
    · exact ⟨0, tg, n, x, i, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪0, n, nthFromEnd v m', i + 1, yt⟫ + ⟪1, n, ⟪k, v, m'⟫, i + 1 + descCountT (w 0) n (nthFromEnd v m') + shiftsV yt, yv⟫ + 1,
        tg, n, x, i, y, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨htg, k, hk, q, hq, hx, v, hv, m, hm, hq', m', hm', hmm, yt, hyt, yv, hyv,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩)))⟩

/-- `Phi` at a term tuple. -/
lemma phi_term_iff (W T : V) (C : Set V) (n t i y : V) :
    Phi W T C ⟪0, n, t, i, y⟫ ↔
    ( (∃ z, t = ^#z ∧ y = lnLeafSteps W T 153 z i) ∨
      (∃ a, t = ^&a ∧ y = lnLeafSteps W T 154 a i) ∨
      (∃ k f w yv, t = ^func k f w ∧ yv ≤ y ∧ ⟪1, n, ⟪k, w, k⟫, i + 1, yv⟫ ∈ C ∧
        y = lnFuncSteps W T k f (listSum (termLenVec LAct k w)) i (shiftsV yv) yv) ) := by
  rw [show Phi W T C ⟪0, n, t, i, y⟫ ↔ Cases W T C 0 n t i y from ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨_, z, _, rfl, rfl⟩ | ⟨_, a, _, rfl, rfl⟩ | ⟨_, k, _, f, _, w, _, rfl, yv, hyv, h₁, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
    · exact Or.inl ⟨z, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, f, w, yv, rfl, hyv, h₁, rfl⟩)
    · exact absurd h zero_ne_one
    · exact absurd h zero_ne_one
  · rintro (⟨z, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨k, f, w, yv, rfl, hyv, h₁, rfl⟩)
    · exact Or.inl ⟨rfl, z, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, a, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, k, by simp, f, by simp, w, by simp, rfl, yv, hyv, h₁, rfl⟩))

/-- `Phi` at a vector tuple. -/
lemma phi_vec_iff (W T : V) (C : Set V) (n k v m i y : V) :
    Phi W T C ⟪1, n, ⟪k, v, m⟫, i, y⟫ ↔
    ( (m = 0 ∧ y = lnNilSteps W) ∨
      (∃ m' yt yv, m = m' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ ⟪0, n, nthFromEnd v m', i + 1, yt⟫ ∈ C ∧
        ⟪1, n, ⟪k, v, m'⟫, i + 1 + descCountT W n (nthFromEnd v m') + shiftsV yt, yv⟫ ∈ C ∧
        y = lnAdjSteps W T n m' (descCountT W n (nthFromEnd v m')) (termLen LAct (nthFromEnd v m'))
          (listSum (termLenVec LAct m' (takeLast v m'))) i (shiftsV yt) (shiftsV yv) yt yv) ) := by
  rw [show Phi W T C ⟪1, n, ⟪k, v, m⟫, i, y⟫ ↔ Cases W T C 1 n ⟪k, v, m⟫ i y from ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k', _, q, _, e, v', _, m'', _, e', hm, rfl⟩ |
      ⟨_, k', _, q, _, e, v', _, m'', _, e', m', hm', hmm, yt, hyt, yv, hyv, h₁, h₂, rfl⟩)
    · exact absurd h _root_.one_ne_zero
    · exact absurd h _root_.one_ne_zero
    · exact absurd h _root_.one_ne_zero
    · rw [pair_ext_iff] at e; obtain ⟨rfl, rfl⟩ := e
      rw [pair_ext_iff] at e'; obtain ⟨rfl, rfl⟩ := e'
      exact Or.inl ⟨hm, rfl⟩
    · rw [pair_ext_iff] at e; obtain ⟨rfl, rfl⟩ := e
      rw [pair_ext_iff] at e'; obtain ⟨rfl, rfl⟩ := e'
      exact Or.inr ⟨m', yt, yv, hmm, hyt, hyv, h₁, h₂, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨m', yt, yv, rfl, hyt, hyv, h₁, h₂, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, 0,
        le_pair_right _ _, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, m' + 1,
        le_pair_right _ _, rfl, m', lt_add_one _, rfl, yt, hyt, yv, hyv, h₁, h₂, rfl⟩)))

end LenT

/-- The fixpoint on the PACKED tuples (kept separate so that instance search never unfolds it). -/
def LenTPacked (W T pr : V) : Prop := LenT.construction.Fixpoint ![W, T] pr
/-- `LenTGraph W T n t i y`: the length steps of the term `t` (at `&i`) are the list `y`. -/
def LenTGraph (W T n t i y : V) : Prop := LenTPacked W T ⟪0, n, t, i, y⟫
/-- `LenVGraph W T n k v m i y`: the length steps of the last `m` entries of the vector `v` (of length `k`, at `&i`). -/
def LenVGraph (W T n k v m i y : V) : Prop := LenTPacked W T ⟪1, n, ⟪k, v, m⟫, i, y⟫

noncomputable def lenTPackedDef : 𝚺₁.Semisentence 3 := .mkSigma “W T pr. !LenT.blueprint.fixpointDef pr W T”

-- The house pattern (`Cert.lean:1679`): never let `simp` unfold the blueprint here.
instance lenTPacked_defined : 𝚺₁-Relation₃ (LenTPacked : V → V → V → Prop) via lenTPackedDef := .mk
  fun v ↦ by
    simp only [lenTPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [LenT.construction.eval_fixpointDef]
    rfl
instance lenTPacked_definable : 𝚺₁-Relation₃ (LenTPacked : V → V → V → Prop) := lenTPacked_defined.to_definable

noncomputable def lenTGraphDef : 𝚺₁.Semisentence 6 := .mkSigma
  “W T n t i y. ∃ q₃, !pairDef q₃ i y ∧ ∃ q₂, !pairDef q₂ t q₃ ∧ ∃ q₁, !pairDef q₁ n q₂ ∧ ∃ pr, !pairDef pr 0 q₁ ∧
    !lenTPackedDef W T pr”
instance lenTGraph_defined :
    𝚺₁.Defined (fun v : Fin 6 → V ↦ LenTGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) lenTGraphDef := .mk
  fun v ↦ by simp [lenTGraphDef, lenTPacked_defined.iff, LenTGraph]

noncomputable def lenVGraphDef : 𝚺₁.Semisentence 8 := .mkSigma
  “W T n k v m i y. ∃ q₃, !pairDef q₃ i y ∧ ∃ x₁, !pairDef x₁ v m ∧ ∃ x, !pairDef x k x₁ ∧ ∃ q₂, !pairDef q₂ x q₃ ∧
    ∃ q₁, !pairDef q₁ n q₂ ∧ ∃ pr, !pairDef pr 1 q₁ ∧ !lenTPackedDef W T pr”
instance lenVGraph_defined :
    𝚺₁.Defined (fun v : Fin 8 → V ↦ LenVGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) lenVGraphDef := .mk
  fun v ↦ by simp [lenVGraphDef, lenTPacked_defined.iff, LenVGraph]

/-! #### Case analysis and inversion -/

lemma LenTGraph.case_iff {W T n t i y : V} :
    LenTGraph W T n t i y ↔
    ( (∃ z, t = ^#z ∧ y = lnLeafSteps W T 153 z i) ∨
      (∃ a, t = ^&a ∧ y = lnLeafSteps W T 154 a i) ∨
      (∃ k f w yv, t = ^func k f w ∧ yv ≤ y ∧ LenVGraph W T n k w k (i + 1) yv ∧
        y = lnFuncSteps W T k f (listSum (termLenVec LAct k w)) i (shiftsV yv) yv) ) := by
  unfold LenTGraph LenVGraph LenTPacked
  rw [LenT.construction.case]
  exact LenT.phi_term_iff W T _ n t i y

lemma LenVGraph.case_iff {W T n k v m i y : V} :
    LenVGraph W T n k v m i y ↔
    ( (m = 0 ∧ y = lnNilSteps W) ∨
      (∃ m' yt yv, m = m' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ LenTGraph W T n (nthFromEnd v m') (i + 1) yt ∧
        LenVGraph W T n k v m' (i + 1 + descCountT W n (nthFromEnd v m') + shiftsV yt) yv ∧
        y = lnAdjSteps W T n m' (descCountT W n (nthFromEnd v m')) (termLen LAct (nthFromEnd v m'))
          (listSum (termLenVec LAct m' (takeLast v m'))) i (shiftsV yt) (shiftsV yv) yt yv) ) := by
  unfold LenTGraph LenVGraph LenTPacked
  rw [LenT.construction.case]
  exact LenT.phi_vec_iff W T _ n k v m i y

section lenInversion

attribute [local simp] qqBvar qqFvar qqFunc

lemma LenTGraph.bvar_iff {W T n z i y : V} : LenTGraph W T n (^#z) i y ↔ y = lnLeafSteps W T 153 z i := by
  rw [LenTGraph.case_iff]; simp
lemma LenTGraph.fvar_iff {W T n a i y : V} : LenTGraph W T n (^&a) i y ↔ y = lnLeafSteps W T 154 a i := by
  rw [LenTGraph.case_iff]; simp
lemma LenTGraph.func_iff {W T n k f w i y : V} :
    LenTGraph W T n (^func k f w) i y ↔
    ∃ yv, yv ≤ y ∧ LenVGraph W T n k w k (i + 1) yv ∧ y = lnFuncSteps W T k f (listSum (termLenVec LAct k w)) i (shiftsV yv) yv := by
  rw [LenTGraph.case_iff]; simp
lemma LenVGraph.zero_iff {W T n k v i y : V} : LenVGraph W T n k v 0 i y ↔ y = lnNilSteps W := by
  rw [LenVGraph.case_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨m', _, _, h, _⟩)
    · rfl
    · exact absurd h.symm (succ_ne_zero' m')
  · intro h; exact Or.inl ⟨rfl, h⟩
lemma LenVGraph.succ_iff {W T n k v m i y : V} :
    LenVGraph W T n k v (m + 1) i y ↔
    ∃ yt yv, yt ≤ y ∧ yv ≤ y ∧ LenTGraph W T n (nthFromEnd v m) (i + 1) yt ∧
      LenVGraph W T n k v m (i + 1 + descCountT W n (nthFromEnd v m) + shiftsV yt) yv ∧
      y = lnAdjSteps W T n m (descCountT W n (nthFromEnd v m)) (termLen LAct (nthFromEnd v m))
        (listSum (termLenVec LAct m (takeLast v m))) i (shiftsV yt) (shiftsV yv) yt yv := by
  rw [LenVGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨m', yt, yv, h, hyt, hyv, h₁, h₂, rfl⟩)
    · exact absurd h (succ_ne_zero' m)
    · obtain rfl : m = m' := add_right_cancel h
      exact ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
  · rintro ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
    exact Or.inr ⟨m, yt, yv, rfl, hyt, hyv, h₁, h₂, rfl⟩

end lenInversion

lemma le_lnFuncSteps (W T k f σ i sv yv : V) : yv ≤ lnFuncSteps W T k f σ i sv yv := le_appendV_left _ _
lemma le_lnAdjSteps_left (W T n m ct lt σ' i st sv yt yv : V) : yt ≤ lnAdjSteps W T n m ct lt σ' i st sv yt yv :=
  le_appendV_left _ _
lemma le_lnAdjSteps_right (W T n m ct lt σ' i st sv yt yv : V) : yv ≤ lnAdjSteps W T n m ct lt σ' i st sv yt yv :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)

/-! ### 5.3 Structure of the term/vector lists: tags, `NoDrop'`, shifts, lengths -/

section lenTStruct

lemma noDrop'_tag0 {s : V} (h : sTag s = 0) :
    sTag s = 0 ∨ sTag s = 1 ∨ sTag s = 2 ∨ sTag s = 3 ∨ sTag s = 4 ∨ sTag s = 6 ∨ sTag s = 7 := Or.inl h
lemma noDrop'_tag2 {s : V} (h : sTag s = 2) :
    sTag s = 0 ∨ sTag s = 1 ∨ sTag s = 2 ∨ sTag s = 3 ∨ sTag s = 4 ∨ sTag s = 6 ∨ sTag s = 7 := Or.inr (Or.inr (Or.inl h))
lemma noDrop'_tag7 {s : V} (h : sTag s = 7) :
    sTag s = 0 ∨ sTag s = 1 ∨ sTag s = 2 ∨ sTag s = 3 ∨ sTag s = 4 ∨ sTag s = 6 ∨ sTag s = 7 :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

lemma shiftsV_cons_tag0 {s : V} (h : sTag s = 0) (S : V) : shiftsV (s ∷ S) = shiftsV S := by
  rw [shiftsV_cons, if_neg (by rw [h]; simp), zero_add]
lemma shiftsV_cons_tag2 {s : V} (h : sTag s = 2) (S : V) : shiftsV (s ∷ S) = 1 + shiftsV S := by
  rw [shiftsV_cons, if_pos (Or.inl h)]
lemma shiftsV_cons_sLemma (A d S : V) : shiftsV (sLemma A d ∷ S) = shiftsV S := by
  rw [shiftsV_cons, if_neg (by rw [sTag_sLemma]; norm_num), zero_add]
lemma shiftsV_single_tag0 {s : V} (h : sTag s = 0) : shiftsV (?[s] : V) = 0 := by
  rw [shiftsV_single, if_neg (by rw [h]; simp)]

/-- Every step shifts at most once. -/
lemma shiftsAux_le (S : V) : ∀ j, shiftsAux S j ≤ j := by
  intro j
  induction j using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => simp
  | succ j ih =>
    rw [shiftsAux_succ]
    split_ifs
    · exact add_le_add ih (le_refl (1 : V))
    · exact le_trans ih le_self_add
lemma shiftsV_le_len (S : V) : shiftsV S ≤ len S := shiftsAux_le S (len S)

/-- The walk's `adjoinTotal` (row 17) read from the certification pieces: an intro step. -/
lemma ctag_cert17 {W : V} (hWp : W = certPieces) (ev : V) : sTag (mkStep W (17 : V) ev) = 2 := by
  subst hWp
  rw [show (17 : V) = ((17 : ℕ) : V) by simp, mkStep_certPieces_lt 17 (by decide)]
  exact tag_adjoinTotal rfl ev
lemma ctag_lnLeafRow {W : V} (hWp : W = certPieces) {c : V} (hc : c = 153 ∨ c = 154) (ev : V) :
    sTag (mkStep W c ev) = 0 := by
  rcases hc with rfl | rfl
  · exact ctag_termLenBvar hWp ev
  · exact ctag_termLenFvar hWp ev

lemma lnLeafSteps_struct {W : V} (hWp : W = certPieces) {c : V} (hc : c = 153 ∨ c = 154) (T z i : V) :
    NoDrop' (lnLeafSteps W T c z i) ∧ shiftsV (lnLeafSteps W T c z i) = 1 := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_cons (noDrop'_tag2 (ctag_termLenTotal hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_lnLeafRow hWp hc _))
      (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _)) (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _))
      (noDrop'_single (noDrop'_tag0 (ctag_congTLenNum hWp _))))))
  · rw [lnLeafSteps, shiftsV_cons_tag2 (ctag_termLenTotal hWp _), shiftsV_cons_tag0 (ctag_lnLeafRow hWp hc _),
      shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_eqTrans hWp _), shiftsV_single_tag0 (ctag_congTLenNum hWp _), add_zero]
lemma len_lnLeafSteps (W T c z i : V) : len (lnLeafSteps W T c z i) = 5 := by
  rw [lnLeafSteps, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_nil]; norm_num

lemma lnFuncSteps_struct {W : V} (hWp : W = certPieces) (T k f σ i sv yv : V) (hv : NoDrop' yv) :
    NoDrop' (lnFuncSteps W T k f σ i sv yv) ∧ shiftsV (lnFuncSteps W T k f σ i sv yv) = shiftsV yv + 1 := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_appendV hv (noDrop'_cons (noDrop'_tag0 (ctag_certFuncRow hWp _ _ _))
      (noDrop'_cons (noDrop'_tag2 (ctag_termLenTotal hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_termLenFuncCert hWp _))
      (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _)) (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _))
      (noDrop'_single (noDrop'_tag0 (ctag_congTLenNum hWp _))))))))
  · rw [lnFuncSteps, shiftsV_appendV, shiftsV_cons_tag0 (ctag_certFuncRow hWp _ _ _), shiftsV_cons_tag2 (ctag_termLenTotal hWp _),
      shiftsV_cons_tag0 (ctag_termLenFuncCert hWp _), shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_eqTrans hWp _),
      shiftsV_single_tag0 (ctag_congTLenNum hWp _), add_zero]
lemma len_lnFuncSteps (W T k f σ i sv yv : V) : len (lnFuncSteps W T k f σ i sv yv) = len yv + 6 := by
  rw [lnFuncSteps, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

lemma lnNilSteps_struct {W : V} (hWp : W = certPieces) : NoDrop' (lnNilSteps W) ∧ shiftsV (lnNilSteps W) = 0 := by
  refine ⟨noDrop'_cons (noDrop'_tag0 (ctag_termLenVecNil hWp _)) (noDrop'_single (noDrop'_tag0 (ctag_listSumNil hWp _))), ?_⟩
  rw [lnNilSteps, shiftsV_cons_tag0 (ctag_termLenVecNil hWp _), shiftsV_single_tag0 (ctag_listSumNil hWp _)]
lemma len_lnNilSteps (W : V) : len (lnNilSteps W) = 2 := by
  rw [lnNilSteps, len_adjoin, len_adjoin, len_nil]; norm_num

lemma lnAdjSteps_struct {W : V} (hWp : W = certPieces) (T n m ct lt σ' i st sv yt yv : V) (ht : NoDrop' yt) (hv : NoDrop' yv) :
    NoDrop' (lnAdjSteps W T n m ct lt σ' i st sv yt yv) ∧
    shiftsV (lnAdjSteps W T n m ct lt σ' i st sv yt yv) = shiftsV yt + (shiftsV yv + 1) := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_appendV ht (noDrop'_appendV hv (noDrop'_cons (noDrop'_tag2 (ctag_cert17 hWp _))
      (noDrop'_cons (noDrop'_tag0 (ctag_cert38 hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_cert39 hWp _))
      (noDrop'_cons (noDrop'_tag0 (ctag_termLenVecAdj hWp _)) (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _))
      (noDrop'_single (noDrop'_tag0 (ctag_listSumAdjI hWp _)))))))))
  · rw [lnAdjSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_cons_tag2 (ctag_cert17 hWp _), shiftsV_cons_tag0 (ctag_cert38 hWp _),
      shiftsV_cons_tag0 (ctag_cert39 hWp _), shiftsV_cons_tag0 (ctag_termLenVecAdj hWp _), shiftsV_cons_sLemma,
      shiftsV_single_tag0 (ctag_listSumAdjI hWp _), add_zero]
lemma len_lnAdjSteps (W T n m ct lt σ' i st sv yt yv : V) :
    len (lnAdjSteps W T n m ct lt σ' i st sv yt yv) = len yt + (len yv + 6) := by
  rw [lnAdjSteps, len_appendV, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

set_option maxHeartbeats 2000000 in
/-- **Length bound, `W`-free** (the existence proof needs it for every `W`): `len y + 6 ≤ 14|t|`; at the vector
level `len z ≤ 14·Σ + 2` over the last `m` entries. -/
lemma lenTGraph_len (W T n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i y : V, LenTGraph W T n t i y → len y + 6 ≤ 14 * termLen LAct t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [LenTGraph, LenVGraph]; definability
  · intro z _ i y hy
    rw [LenTGraph.bvar_iff.mp hy, len_lnLeafSteps, termLen_bvar]
    calc (5 : V) + 6 = 11 := by norm_num
      _ ≤ 14 * 1 := by norm_num
      _ ≤ 14 * (z + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
  · intro a i y hy
    rw [LenTGraph.fvar_iff.mp hy, len_lnLeafSteps, termLen_fvar]
    calc (5 : V) + 6 = 11 := by norm_num
      _ ≤ 14 * 1 := by norm_num
      _ ≤ 14 * (a + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
  · intro k f v hkf hv ih i y hy
    have key : ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i z : V, LenVGraph W T n k v m i z →
        len z ≤ 14 * listSum (termLenVec LAct m (takeLast v m)) + 2 := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => simp only [LenTGraph, LenVGraph]; definability
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        intro i z hz
        rw [LenVGraph.zero_iff.mp hz, len_lnNilSteps]
        exact le_add_self
      | succ m ihm =>
        intro hm
        have hvlen : len v = k := hv.lh
        have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
        obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
        have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        intro i z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt
        have hlT := ih _ hlt (i + 1) yt hyt
        have hlV := hrest _ yv hyv
        rw [len_lnAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
        calc len yt + (len yv + 6) = (len yt + 6) + len yv := by ring
          _ ≤ 14 * termLen LAct v.[k - (m + 1)] + (14 * listSum (termLenVec LAct m (takeLast v m)) + 2) := add_le_add hlT hlV
          _ = 14 * termLen LAct v.[k - (m + 1)] + 14 * listSum (termLenVec LAct m (takeLast v m)) + 2 := by ring
    obtain ⟨yv, _, hyv, rfl⟩ := LenTGraph.func_iff.mp hy
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hlV := (key k le_rfl).2 (i + 1) yv hyv
    rw [htl] at hlV
    rw [len_lnFuncSteps, termLen_func hkf hv.isUTerm]
    calc len yv + 6 + 6 = len yv + 12 := by ring
      _ ≤ (14 * listSum (termLenVec LAct k v) + 2) + 12 := add_le_add hlV (le_refl (12 : V))
      _ = 14 * (listSum (termLenVec LAct k v) + 1) := by ring

set_option maxHeartbeats 2000000 in
lemma lenVGraph_len (W T n : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i z : V, LenVGraph W T n k v m i z →
      len z ≤ 14 * listSum (termLenVec LAct m (takeLast v m)) + 2 := by
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => simp only [LenTGraph, LenVGraph]; definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i z hz
    rw [LenVGraph.zero_iff.mp hz, len_lnNilSteps]
    exact le_add_self
  | succ m ihm =>
    intro hm
    have hvlen : len v = k := hv.lh
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i z hz
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt
    have hlT := lenTGraph_len W T n _ ht (i + 1) yt hyt
    have hlV := hrest _ yv hyv
    rw [len_lnAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
    calc len yt + (len yv + 6) = (len yt + 6) + len yv := by ring
      _ ≤ 14 * termLen LAct v.[k - (m + 1)] + (14 * listSum (termLenVec LAct m (takeLast v m)) + 2) := add_le_add hlT hlV
      _ = 14 * termLen LAct v.[k - (m + 1)] + 14 * listSum (termLenVec LAct m (takeLast v m)) + 2 := by ring

set_option maxHeartbeats 2000000 in
/-- **`NoDrop'` and the shift count** (over the certification pieces): `shiftsV y + 1 ≤ 2|t|`; at the vector
level `shiftsV z ≤ 2·Σ`. -/
lemma lenTGraph_noDrop_shifts {W : V} (hWp : W = certPieces) (T n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i y : V, LenTGraph W T n t i y → NoDrop' y ∧ shiftsV y + 1 ≤ 2 * termLen LAct t := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [LenTGraph, LenVGraph]; definability
  · intro z _ i y hy
    rw [LenTGraph.bvar_iff.mp hy, termLen_bvar]
    obtain ⟨h1, h2⟩ := lnLeafSteps_struct hWp (Or.inl rfl) T z i
    refine ⟨h1, ?_⟩
    rw [h2]
    calc (1 : V) + 1 = 2 * 1 := by norm_num
      _ ≤ 2 * (z + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
  · intro a i y hy
    rw [LenTGraph.fvar_iff.mp hy, termLen_fvar]
    obtain ⟨h1, h2⟩ := lnLeafSteps_struct hWp (Or.inr rfl) T a i
    refine ⟨h1, ?_⟩
    rw [h2]
    calc (1 : V) + 1 = 2 * 1 := by norm_num
      _ ≤ 2 * (a + 1) := mul_le_mul_of_nonneg_left le_add_self zero_le
  · intro k f v hkf hv ih i y hy
    have key : ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i z : V, LenVGraph W T n k v m i z →
        NoDrop' z ∧ shiftsV z ≤ 2 * listSum (termLenVec LAct m (takeLast v m)) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => simp only [LenTGraph, LenVGraph]; definability
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        intro i z hz
        rw [LenVGraph.zero_iff.mp hz]
        obtain ⟨h1, h2⟩ := lnNilSteps_struct hWp
        exact ⟨h1, by rw [h2]; exact zero_le⟩
      | succ m ihm =>
        intro hm
        have hvlen : len v = k := hv.lh
        have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
        obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
        have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        intro i z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt
        obtain ⟨hnT, hsT⟩ := ih _ hlt (i + 1) yt hyt
        obtain ⟨hnV, hsV⟩ := hrest _ yv hyv
        obtain ⟨h1, h2⟩ := lnAdjSteps_struct hWp T n m _ _ _ i _ _ yt yv hnT hnV
        refine ⟨h1, ?_⟩
        rw [h2, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
        calc shiftsV yt + (shiftsV yv + 1) = (shiftsV yt + 1) + shiftsV yv := by ring
          _ ≤ 2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) := add_le_add hsT hsV
    obtain ⟨yv, _, hyv, rfl⟩ := LenTGraph.func_iff.mp hy
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨hnV, hsV⟩ := (key k le_rfl).2 (i + 1) yv hyv
    rw [htl] at hsV
    obtain ⟨h1, h2⟩ := lnFuncSteps_struct hWp T k f _ i _ yv hnV
    refine ⟨h1, ?_⟩
    rw [h2, termLen_func hkf hv.isUTerm]
    calc shiftsV yv + 1 + 1 = shiftsV yv + 2 := by ring
      _ ≤ 2 * listSum (termLenVec LAct k v) + 2 := add_le_add hsV (le_refl (2 : V))
      _ = 2 * (listSum (termLenVec LAct k v) + 1) := by ring

set_option maxHeartbeats 2000000 in
lemma lenVGraph_noDrop_shifts {W : V} (hWp : W = certPieces) (T n : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, ∀ i z : V, LenVGraph W T n k v m i z →
      NoDrop' z ∧ shiftsV z ≤ 2 * listSum (termLenVec LAct m (takeLast v m)) := by
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => simp only [LenTGraph, LenVGraph]; definability
  | zero =>
    intro _ i z hz
    rw [LenVGraph.zero_iff.mp hz]
    obtain ⟨h1, h2⟩ := lnNilSteps_struct hWp
    exact ⟨h1, by rw [h2]; exact zero_le⟩
  | succ m ihm =>
    intro hm i z hz
    have hvlen : len v = k := hv.lh
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    have hU : IsUTermVec LAct m (takeLast v m) := (lenVGraph_len W T n hv m (le_trans le_self_add hm)).1
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt
    obtain ⟨hnT, hsT⟩ := lenTGraph_noDrop_shifts hWp T n _ ht (i + 1) yt hyt
    obtain ⟨hnV, hsV⟩ := ihm (le_trans le_self_add hm) _ yv hyv
    obtain ⟨h1, h2⟩ := lnAdjSteps_struct hWp T n m _ _ _ i _ _ yt yv hnT hnV
    refine ⟨h1, ?_⟩
    rw [h2, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
    calc shiftsV yt + (shiftsV yv + 1) = (shiftsV yt + 1) + shiftsV yv := by ring
      _ ≤ 2 * termLen LAct v.[k - (m + 1)] + 2 * listSum (termLenVec LAct m (takeLast v m)) := add_le_add hsT hsV

end lenTStruct

/-! ### 5.4 Existence, uniqueness, and the functions `lenT`/`lenV` -/

section lenTFun

set_option maxHeartbeats 1000000 in
/-- **Existence**, offsets bounded by `B` (the motive must be Σ₁); `W`-free — the sub-call offsets involve
`shiftsV`, bounded through `shiftsV_le_len` and `lenTGraph_len`. -/
lemma lenTGraph_exists_bounded (W T n B : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i ≤ B, i + descCountT W n t + 16 * termLen LAct t ≤ B → ∃ y, LenTGraph W T n t i y := by
  refine IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_
  · simp only [LenTGraph, LenVGraph]; definability
  · intro z _ i _ _; exact ⟨_, LenTGraph.bvar_iff.mpr rfl⟩
  · intro a i _ _; exact ⟨_, LenTGraph.fvar_iff.mpr rfl⟩
  · intro k f v hkf hv ih i hi hiB
    rw [descCountT_func W n hkf hv.isUTerm, termLen_func hkf hv.isUTerm] at hiB
    have key : ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i ≤ B,
        i + π₁ (descriptionsAux W n (descTVec W n k v) m) + 16 * listSum (termLenVec LAct m (takeLast v m)) + 1 ≤ B →
        ∃ yv, LenVGraph W T n k v m i yv := by
      intro m
      induction m using ISigma1.sigma1_succ_induction with
      | hP => simp only [LenTGraph, LenVGraph]; definability
      | zero => intro _; exact ⟨by simp, fun i _ _ ↦ ⟨_, LenVGraph.zero_iff.mpr rfl⟩⟩
      | succ m ihm =>
        intro hm
        have hvlen : len v = k := hv.lh
        have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
        obtain ⟨hU, ihm'⟩ := ihm (le_trans le_self_add hm)
        have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        intro i hi hiB
        have hnth : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
          rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m + 1)) =
            π₁ (descriptionsAux W n (descTVec W n k v) m) + descCountT W n v.[k - (m + 1)] + 1 := by
          rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
        rw [hC, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hiB
        set ct := descCountT W n v.[k - (m + 1)] with hct
        set cv := π₁ (descriptionsAux W n (descTVec W n k v) m) with hcv
        set lt := termLen LAct v.[k - (m + 1)] with hlt'
        set σ' := listSum (termLenVec LAct m (takeLast v m)) with hσ'
        -- hiB : i + (cv + ct + 1) + 16 * (lt + σ') + 1 ≤ B
        have hiT : i + 1 + ct + 16 * lt ≤ B :=
          le_trans (le_of_eq (show i + 1 + ct + 16 * lt = i + (0 + ct + 1) + 16 * (lt + 0) + 0 by ring))
            (le_trans (add_le_add (add_le_add (add_le_add (le_refl i) (add_le_add (add_le_add zero_le (le_refl ct)) (le_refl 1)))
              (mul_le_mul_of_nonneg_left (add_le_add (le_refl lt) zero_le) zero_le)) zero_le) hiB)
        obtain ⟨yt, hyt⟩ := ih _ hlt (i + 1) (le_trans (le_trans le_self_add le_self_add) hiT) hiT
        have hst : shiftsV yt ≤ 14 * lt := by
          have h1 := shiftsV_le_len yt
          have h2 := lenTGraph_len W T n _ ht (i + 1) yt hyt
          exact le_trans h1 (le_trans le_self_add h2)
        have hiV : i + 1 + ct + shiftsV yt + cv + 16 * σ' + 1 ≤ B := by
          calc i + 1 + ct + shiftsV yt + cv + 16 * σ' + 1 ≤ i + 1 + ct + 14 * lt + cv + 16 * σ' + 1 := by
                gcongr
            _ ≤ i + 1 + ct + 16 * lt + cv + 16 * σ' + 1 := by gcongr; norm_num
            _ = i + (cv + ct + 1) + 16 * (lt + σ') + 1 := by ring
            _ ≤ B := hiB
        obtain ⟨yv, hyv⟩ := ihm' (i + 1 + ct + shiftsV yt) (le_trans (le_trans le_self_add le_self_add) (le_trans le_self_add hiV)) hiV
        refine ⟨_, LenVGraph.succ_iff.mpr ⟨yt, yv, le_lnAdjSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
          le_lnAdjSteps_right _ _ _ _ _ _ _ _ _ _ _ _, ?_, ?_, rfl⟩⟩
        · rw [hnth']; exact hyt
        · rw [hnth']; exact hyv
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hiV : i + 1 + π₁ (descriptionsAux W n (descTVec W n k v) k) + 16 * listSum (termLenVec LAct k (takeLast v k)) + 1 ≤ B := by
      rw [htl]
      calc i + 1 + π₁ (descriptionsAux W n (descTVec W n k v) k) + 16 * listSum (termLenVec LAct k v) + 1
          = i + (π₁ (descriptionsAux W n (descTVec W n k v) k) + 1) + 16 * listSum (termLenVec LAct k v) + 1 := by ring
        _ ≤ i + (π₁ (descriptionsAux W n (descTVec W n k v) k) + 1) + 16 * listSum (termLenVec LAct k v) + 16 := by gcongr; norm_num
        _ = i + (π₁ (descriptionsAux W n (descTVec W n k v) k) + 1) + 16 * (listSum (termLenVec LAct k v) + 1) := by ring
        _ ≤ B := hiB
    obtain ⟨yv, hyv⟩ := (key k le_rfl).2 (i + 1) (le_trans (le_trans le_self_add le_self_add) (le_trans le_self_add hiV)) hiV
    exact ⟨_, LenTGraph.func_iff.mpr ⟨yv, le_lnFuncSteps _ _ _ _ _ _ _ _, hyv, rfl⟩⟩

lemma lenTGraph_exists (W T n : V) {t : V} (ht : IsSemiterm LAct n t) (i : V) : ∃ y, LenTGraph W T n t i y :=
  lenTGraph_exists_bounded W T n (i + descCountT W n t + 16 * termLen LAct t) t ht i
    (le_trans le_self_add le_self_add) le_rfl

set_option maxHeartbeats 2000000 in
lemma lenVGraph_exists_bounded (W T n B : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i ≤ B,
      i + π₁ (descriptionsAux W n (descTVec W n k v) m) + 16 * listSum (termLenVec LAct m (takeLast v m)) + 1 ≤ B →
      ∃ y, LenVGraph W T n k v m i y := by
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.sigma1_succ_induction with
  | hP => simp only [LenTGraph, LenVGraph]; definability
  | zero => intro _; exact ⟨by simp, fun i _ _ ↦ ⟨_, LenVGraph.zero_iff.mpr rfl⟩⟩
  | succ m ihm =>
    intro hm
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    obtain ⟨hU, ihm'⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i hi hiB
    have hnth : nthFromEnd (descTVec W n k v) m = descT W n v.[k - (m + 1)] := by
      rw [nthFromEnd_eq (a := k - (m + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
        nth_descTVec W n hv.isUTerm hlt]
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m + 1)) =
        π₁ (descriptionsAux W n (descTVec W n k v) m) + descCountT W n v.[k - (m + 1)] + 1 := by
      rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
    rw [hC, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hiB
    set ct := descCountT W n v.[k - (m + 1)] with hct
    set cv := π₁ (descriptionsAux W n (descTVec W n k v) m) with hcv
    set lt := termLen LAct v.[k - (m + 1)] with hlt'
    set σ' := listSum (termLenVec LAct m (takeLast v m)) with hσ'
    obtain ⟨yt, hyt⟩ := lenTGraph_exists W T n ht (i + 1)
    have hst : shiftsV yt ≤ 14 * lt := by
      have h1 := shiftsV_le_len yt
      have h2 := lenTGraph_len W T n _ ht (i + 1) yt hyt
      exact le_trans h1 (le_trans le_self_add h2)
    have hiV : i + 1 + ct + shiftsV yt + cv + 16 * σ' + 1 ≤ B := by
      calc i + 1 + ct + shiftsV yt + cv + 16 * σ' + 1 ≤ i + 1 + ct + 14 * lt + cv + 16 * σ' + 1 := by
            gcongr
        _ ≤ i + 1 + ct + 16 * lt + cv + 16 * σ' + 1 := by gcongr; norm_num
        _ = i + (cv + ct + 1) + 16 * (lt + σ') + 1 := by ring
        _ ≤ B := hiB
    obtain ⟨yv, hyv⟩ := ihm' (i + 1 + ct + shiftsV yt) (le_trans (le_trans le_self_add le_self_add) (le_trans le_self_add hiV)) hiV
    refine ⟨_, LenVGraph.succ_iff.mpr ⟨yt, yv, le_lnAdjSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
      le_lnAdjSteps_right _ _ _ _ _ _ _ _ _ _ _ _, ?_, ?_, rfl⟩⟩
    · rw [hnth']; exact hyt
    · rw [hnth']; exact hyv

lemma lenVGraph_exists (W T n : V) {k v : V} (hv : IsSemitermVec LAct k n v) {m : V} (hm : m ≤ k) (i : V) :
    ∃ y, LenVGraph W T n k v m i y :=
  (lenVGraph_exists_bounded W T n
    (i + π₁ (descriptionsAux W n (descTVec W n k v) m) + 16 * listSum (termLenVec LAct m (takeLast v m)) + 1) hv m hm).2 i
    (le_trans (le_trans le_self_add le_self_add) le_self_add) le_rfl

set_option maxHeartbeats 2000000 in
/-- **Uniqueness** (Π₁ motive). -/
lemma lenTGraph_unique (W T n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i y₁ y₂, LenTGraph W T n t i y₁ → LenTGraph W T n t i y₂ → y₁ = y₂ := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [LenTGraph, LenVGraph]; definability
  · intro z _ i y₁ y₂ h₁ h₂; rw [LenTGraph.bvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro a i y₁ y₂ h₁ h₂; rw [LenTGraph.fvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro k f v hkf hv ih i y₁ y₂ h₁ h₂
    have hvlen : len v = k := hv.lh
    have key : ∀ m ≤ k, ∀ i z₁ z₂, LenVGraph W T n k v m i z₁ → LenVGraph W T n k v m i z₂ → z₁ = z₂ := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => simp only [LenTGraph, LenVGraph]; definability
      | zero => intro _ i z₁ z₂ h₁ h₂; rw [LenVGraph.zero_iff] at h₁ h₂; rw [h₁, h₂]
      | succ m ihm =>
        intro hm i z₁ z₂ h₁ h₂
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp h₁
        obtain ⟨yt', yv', _, _, hyt', hyv', rfl⟩ := LenVGraph.succ_iff.mp h₂
        rw [hnth'] at hyt hyt'
        obtain rfl := ih _ hlt (i + 1) yt yt' hyt hyt'
        obtain rfl := ihm (le_trans le_self_add hm) _ yv yv' hyv hyv'
        rfl
    obtain ⟨yv, _, hyv, rfl⟩ := LenTGraph.func_iff.mp h₁
    obtain ⟨yv', _, hyv', rfl⟩ := LenTGraph.func_iff.mp h₂
    rw [key k le_rfl (i + 1) yv yv' hyv hyv']

set_option maxHeartbeats 2000000 in
lemma lenVGraph_unique (W T n : V) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m ≤ k, ∀ i z₁ z₂, LenVGraph W T n k v m i z₁ → LenVGraph W T n k v m i z₂ → z₁ = z₂ := by
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => simp only [LenTGraph, LenVGraph]; definability
  | zero => intro _ i z₁ z₂ h₁ h₂; rw [LenVGraph.zero_iff] at h₁ h₂; rw [h₁, h₂]
  | succ m ihm =>
    intro hm i z₁ z₂ h₁ h₂
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp h₁
    obtain ⟨yt', yv', _, _, hyt', hyv', rfl⟩ := LenVGraph.succ_iff.mp h₂
    rw [hnth'] at hyt hyt'
    obtain rfl := lenTGraph_unique W T n _ ht (i + 1) yt yt' hyt hyt'
    obtain rfl := ihm (le_trans le_self_add hm) _ yv yv' hyv hyv'
    rfl

lemma lenTGraph_existsUnique_total (W T n t i : V) :
    ∃! y, (IsSemiterm LAct n t → LenTGraph W T n t i y) ∧ (¬IsSemiterm LAct n t → y = 0) := by
  by_cases h : IsSemiterm LAct n t
  · obtain ⟨y, hy⟩ := lenTGraph_exists W T n h i
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ lenTGraph_unique W T n t h i y' y hy' hy)
  · simp [h]

/-- **The term-level length producer as a function** (`0` off semiterms). -/
noncomputable def lenT (W T n t i : V) : V := Classical.choose! (lenTGraph_existsUnique_total W T n t i)

theorem lenT_graph {W T n t i : V} (h : IsSemiterm LAct n t) : LenTGraph W T n t i (lenT W T n t i) :=
  (Classical.choose!_spec (lenTGraph_existsUnique_total W T n t i)).1 h
lemma lenT_eq_of_graph {W T n t i y : V} (h : IsSemiterm LAct n t) (hy : LenTGraph W T n t i y) : lenT W T n t i = y :=
  lenTGraph_unique W T n t h i _ _ (lenT_graph h) hy

noncomputable def lenTDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y W T n t i. (!(isSemiterm LAct).pi n t → !lenTGraphDef W T n t i y) ∧ (¬!(isSemiterm LAct).sigma n t → y = 0)”

instance lenT_defined :
    𝚺₁.DefinedFunction (fun v : Fin 5 → V ↦ lenT (v 0) (v 1) (v 2) (v 3) (v 4)) lenTDef := .mk
  fun v ↦ by
    simp [lenTDef, HierarchySymbol.Semiformula.val_sigma, lenTGraph_defined.iff,
      (IsSemiterm.defined (L := LAct)).proper.iff', (IsSemiterm.defined (L := LAct)).df, lenT,
      Classical.choose!_eq_iff_right]

lemma lenVGraph_existsUnique_total (W T n k v m i : V) :
    ∃! y, ((IsSemitermVec LAct k n v ∧ m ≤ k) → LenVGraph W T n k v m i y) ∧
      (¬(IsSemitermVec LAct k n v ∧ m ≤ k) → y = 0) := by
  by_cases h : IsSemitermVec LAct k n v ∧ m ≤ k
  · obtain ⟨y, hy⟩ := lenVGraph_exists W T n h.1 h.2 i
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ lenVGraph_unique W T n h.1 m h.2 i y' y hy' hy)
  · simp [h]

/-- **The vector-level length producer as a function** (`0` off semiterm vectors / oversized `m`). -/
noncomputable def lenV (W T n k v m i : V) : V := Classical.choose! (lenVGraph_existsUnique_total W T n k v m i)

theorem lenV_graph {W T n k v m i : V} (hv : IsSemitermVec LAct k n v) (hm : m ≤ k) :
    LenVGraph W T n k v m i (lenV W T n k v m i) :=
  (Classical.choose!_spec (lenVGraph_existsUnique_total W T n k v m i)).1 ⟨hv, hm⟩
lemma lenV_eq_of_graph {W T n k v m i y : V} (hv : IsSemitermVec LAct k n v) (hm : m ≤ k)
    (hy : LenVGraph W T n k v m i y) : lenV W T n k v m i = y :=
  lenVGraph_unique W T n hv m hm i _ _ (lenV_graph hv hm) hy

noncomputable def lenVDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W T n k v m i. ((!(isSemitermVec LAct).pi k n v ∧ m ≤ k) → !lenVGraphDef W T n k v m i y) ∧
    ((!(isSemitermVec LAct).sigma k n v → k < m) → y = 0)”

instance lenV_defined :
    𝚺₁.DefinedFunction (fun w : Fin 7 → V ↦ lenV (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6)) lenVDef := .mk
  fun w ↦ by
    simp [lenVDef, HierarchySymbol.Semiformula.val_sigma, lenVGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df, lenV,
      Classical.choose!_eq_iff_right]

/-! #### The equations -/

end lenTFun

/-! ### 5.5 The formula fixpoint `LenF` on `⟪n, r, i, y⟫` (parameters `W`, `T`; atoms call `lenV`) -/

namespace LenF

def Cases (W T : V) (C : Set V) (n r i y : V) : Prop :=
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^rel k R v ∧
    y = lnAtomSteps W T 142 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^nrel k R v ∧
    y = lnAtomSteps W T 143 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
  (r = ^⊤ ∧ y = lnConstSteps W 147 i) ∨
  (r = ^⊥ ∧ y = lnConstSteps W 148 i) ∨
  (∃ p < r, ∃ q < r, r = p ^⋏ q ∧ ∃ yq ≤ y, ∃ yp ≤ y,
    ⟪n, q, i + 1, yq⟫ ∈ C ∧ ⟪n, p, i + descCountF W n q + 1 + shiftsV yq, yp⟫ ∈ C ∧
    y = lnBinSteps W T 149 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
  (∃ p < r, ∃ q < r, r = p ^⋎ q ∧ ∃ yq ≤ y, ∃ yp ≤ y,
    ⟪n, q, i + 1, yq⟫ ∈ C ∧ ⟪n, p, i + descCountF W n q + 1 + shiftsV yq, yp⟫ ∈ C ∧
    y = lnBinSteps W T 150 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
  (∃ p < r, r = ^∀ p ∧ ∃ yb ≤ y, ⟪n + 1, p, i + 1, yb⟫ ∈ C ∧ y = lnQuantSteps W T 151 n (formulaLen LAct p) i (shiftsV yb) yb) ∨
  (∃ p < r, r = ^∃ p ∧ ∃ yb ≤ y, ⟪n + 1, p, i + 1, yb⟫ ∈ C ∧ y = lnQuantSteps W T 152 n (formulaLen LAct p) i (shiftsV yb) yb)

def Phi (W T : V) (C : Set V) (pr : V) : Prop :=
  ∃ n ≤ pr, ∃ q₁ ≤ pr, pr = ⟪n, q₁⟫ ∧ ∃ r ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪r, q₂⟫ ∧
  ∃ i ≤ q₂, ∃ y ≤ q₂, q₂ = ⟪i, y⟫ ∧ Cases W T C n r i y

lemma phi_unpack (W T : V) (C : Set V) (pr : V) :
    Phi W T C pr ↔ ∃ n r i y, pr = ⟪n, r, i, y⟫ ∧ Cases W T C n r i y := by
  constructor
  · rintro ⟨n, _, q₁, _, rfl, r, _, q₂, _, rfl, i, _, y, _, rfl, h⟩
    exact ⟨n, r, i, y, rfl, h⟩
  · rintro ⟨n, r, i, y, rfl, h⟩
    exact ⟨n, le_pair_left _ _, _, le_pair_right _ _, rfl, r, le_pair_left _ _, _, le_pair_right _ _, rfl,
      i, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W T : V} {C : Set V} {n r i y : V} (h : Cases W T C n r i y) :
    Phi W T C ⟪n, r, i, y⟫ := (phi_unpack W T C _).mpr ⟨n, r, i, y, rfl, h⟩

lemma cases_of_phi {W T : V} {C : Set V} {n r i y : V} (h : Phi W T C ⟪n, r, i, y⟫) :
    Cases W T C n r i y := by
  obtain ⟨n', r', i', y', e, h⟩ := (phi_unpack W T C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 2 := ⟨.mkDelta
  (.mkSigma “pr C W T.
    ∃ n <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr n q₁ ∧ ∃ r <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ r q₂ ∧
    ∃ i <⁺ q₂, ∃ y <⁺ q₂, !pairDef q₂ i y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∃ yv, !lenVDef yv W T n k v k (i + 1) ∧
        ∃ M, !(termLenVecGraph LAct) M k v ∧ ∃ σ, !listSumDef σ M ∧ ∃ sv, !shiftsVDef sv yv ∧
        ∃ s, !lnAtomStepsDef s W T 142 k R σ i sv yv ∧ y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∃ yv, !lenVDef yv W T n k v k (i + 1) ∧
        ∃ M, !(termLenVecGraph LAct) M k v ∧ ∃ σ, !listSumDef σ M ∧ ∃ sv, !shiftsVDef sv yv ∧
        ∃ s, !lnAtomStepsDef s W T 143 k R σ i sv yv ∧ y = s) ∨
      (!qqVerumDef r ∧ ∃ s, !lnConstStepsDef s W 147 i ∧ y = s) ∨
      (!qqFalsumDef r ∧ ∃ s, !lnConstStepsDef s W 148 i ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∃ cq, !descCountFDef cq W n q ∧
        ∃ sq, !shiftsVDef sq yq ∧ ∃ sp, !shiftsVDef sp yp ∧ ∃ lp, !(formulaLenGraph LAct) lp p ∧ ∃ lq, !(formulaLenGraph LAct) lq q ∧
        ∃ b₃, !pairDef b₃ (i + 1) yq ∧ ∃ b₂, !pairDef b₂ q b₃ ∧ :⟪n, b₂⟫:∈ C ∧
        ∃ a₃, !pairDef a₃ (i + cq + 1 + sq) yp ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ :⟪n, a₂⟫:∈ C ∧
        ∃ s, !lnBinStepsDef s W T 149 n cq lp lq i sq sp yq yp ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∃ cq, !descCountFDef cq W n q ∧
        ∃ sq, !shiftsVDef sq yq ∧ ∃ sp, !shiftsVDef sp yp ∧ ∃ lp, !(formulaLenGraph LAct) lp p ∧ ∃ lq, !(formulaLenGraph LAct) lq q ∧
        ∃ b₃, !pairDef b₃ (i + 1) yq ∧ ∃ b₂, !pairDef b₂ q b₃ ∧ :⟪n, b₂⟫:∈ C ∧
        ∃ a₃, !pairDef a₃ (i + cq + 1 + sq) yp ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ :⟪n, a₂⟫:∈ C ∧
        ∃ s, !lnBinStepsDef s W T 150 n cq lp lq i sq sp yq yp ∧ y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∃ sb, !shiftsVDef sb yb ∧ ∃ lp, !(formulaLenGraph LAct) lp p ∧
        ∃ a₃, !pairDef a₃ (i + 1) yb ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ :⟪n + 1, a₂⟫:∈ C ∧
        ∃ s, !lnQuantStepsDef s W T 151 n lp i sb yb ∧ y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∃ sb, !shiftsVDef sb yb ∧ ∃ lp, !(formulaLenGraph LAct) lp p ∧
        ∃ a₃, !pairDef a₃ (i + 1) yb ∧ ∃ a₂, !pairDef a₂ p a₃ ∧ :⟪n + 1, a₂⟫:∈ C ∧
        ∃ s, !lnQuantStepsDef s W T 152 n lp i sb yb ∧ y = s) )”)
  (.mkPi “pr C W T.
    ∃ n <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr n q₁ ∧ ∃ r <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ r q₂ ∧
    ∃ i <⁺ q₂, ∃ y <⁺ q₂, !pairDef q₂ i y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∀ yv, !lenVDef yv W T n k v k (i + 1) →
        ∀ M, !(termLenVecGraph LAct) M k v → ∀ σ, !listSumDef σ M → ∀ sv, !shiftsVDef sv yv →
        ∀ s, !lnAtomStepsDef s W T 142 k R σ i sv yv → y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∀ yv, !lenVDef yv W T n k v k (i + 1) →
        ∀ M, !(termLenVecGraph LAct) M k v → ∀ σ, !listSumDef σ M → ∀ sv, !shiftsVDef sv yv →
        ∀ s, !lnAtomStepsDef s W T 143 k R σ i sv yv → y = s) ∨
      (!qqVerumDef r ∧ ∀ s, !lnConstStepsDef s W 147 i → y = s) ∨
      (!qqFalsumDef r ∧ ∀ s, !lnConstStepsDef s W 148 i → y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∀ cq, !descCountFDef cq W n q →
        ∀ sq, !shiftsVDef sq yq → ∀ sp, !shiftsVDef sp yp → ∀ lp, !(formulaLenGraph LAct) lp p → ∀ lq, !(formulaLenGraph LAct) lq q →
        ∀ b₃, !pairDef b₃ (i + 1) yq → ∀ b₂, !pairDef b₂ q b₃ → :⟪n, b₂⟫:∈ C ∧
        ∀ a₃, !pairDef a₃ (i + cq + 1 + sq) yp → ∀ a₂, !pairDef a₂ p a₃ → :⟪n, a₂⟫:∈ C ∧
        ∀ s, !lnBinStepsDef s W T 149 n cq lp lq i sq sp yq yp → y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∀ cq, !descCountFDef cq W n q →
        ∀ sq, !shiftsVDef sq yq → ∀ sp, !shiftsVDef sp yp → ∀ lp, !(formulaLenGraph LAct) lp p → ∀ lq, !(formulaLenGraph LAct) lq q →
        ∀ b₃, !pairDef b₃ (i + 1) yq → ∀ b₂, !pairDef b₂ q b₃ → :⟪n, b₂⟫:∈ C ∧
        ∀ a₃, !pairDef a₃ (i + cq + 1 + sq) yp → ∀ a₂, !pairDef a₂ p a₃ → :⟪n, a₂⟫:∈ C ∧
        ∀ s, !lnBinStepsDef s W T 150 n cq lp lq i sq sp yq yp → y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∀ sb, !shiftsVDef sb yb → ∀ lp, !(formulaLenGraph LAct) lp p →
        ∀ a₃, !pairDef a₃ (i + 1) yb → ∀ a₂, !pairDef a₂ p a₃ → :⟪n + 1, a₂⟫:∈ C ∧
        ∀ s, !lnQuantStepsDef s W T 151 n lp i sb yb → y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∀ sb, !shiftsVDef sb yb → ∀ lp, !(formulaLenGraph LAct) lp p →
        ∀ a₃, !pairDef a₃ (i + 1) yb → ∀ a₂, !pairDef a₂ p a₃ → :⟪n + 1, a₂⟫:∈ C ∧
        ∀ s, !lnQuantStepsDef s W T 152 n lp i sb yb → y = s) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0) (v 1)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, lenV_defined.iff, lnAtomSteps_defined.iff, lnConstSteps_defined.iff, lnBinSteps_defined.iff,
        lnQuantSteps_defined.iff, descCountF_defined.iff, shiftsV_defined.iff, listSum_defined.iff,
        (termLenVec.defined (L := LAct)).iff, (formulaLen.defined (L := LAct)).iff, numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, lenV_defined.iff, lnAtomSteps_defined.iff, lnConstSteps_defined.iff, lnBinSteps_defined.iff,
        lnQuantSteps_defined.iff, descCountF_defined.iff, shiftsV_defined.iff, listSum_defined.iff,
        (termLenVec.defined (L := LAct)).iff, (formulaLen.defined (L := LAct)).iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC w pr h
    change Phi (w 0) (w 1) C pr at h
    rw [phi_unpack] at h ⊢
    obtain ⟨n, r, i, y, rfl, h⟩ := h
    refine ⟨n, r, i, y, rfl, ?_⟩
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ | ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ |
      ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, hC h₁, hC h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, hC h₁, hC h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))

instance : construction.Finite V where
  finite := by
    intro C w pr h
    change Phi (w 0) (w 1) C pr at h
    change ∃ m, Phi (w 0) (w 1) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨n, r, i, y, rfl, h⟩ := h
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp, h₁, h₂, hy⟩ | ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp, h₁, h₂, hy⟩ |
      ⟨p, hp, hr, yb, hyb, h₁, hy⟩ | ⟨p, hp, hr, yb, hyb, h₁, hy⟩
    · exact ⟨0, n, r, i, y, rfl, Or.inl h⟩
    · exact ⟨0, n, r, i, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨0, n, r, i, y, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨0, n, r, i, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪n, q, i + 1, yq⟫ + ⟪n, p, i + descCountF (w 0) n q + 1 + shiftsV yq, yp⟫ + 1, n, r, i, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩))))⟩
    · refine ⟨⟪n, q, i + 1, yq⟫ + ⟪n, p, i + descCountF (w 0) n q + 1 + shiftsV yq, yp⟫ + 1, n, r, i, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩)))))⟩
    · exact ⟨⟪n + 1, p, i + 1, yb⟫ + 1, n, r, i, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩
    · exact ⟨⟪n + 1, p, i + 1, yb⟫ + 1, n, r, i, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩

lemma phi_iff (W T : V) (C : Set V) (n r i y : V) :
    Phi W T C ⟪n, r, i, y⟫ ↔
    ( (∃ k R v, r = ^rel k R v ∧
        y = lnAtomSteps W T 142 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧
        y = lnAtomSteps W T 143 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
      (r = ^⊤ ∧ y = lnConstSteps W 147 i) ∨
      (r = ^⊥ ∧ y = lnConstSteps W 148 i) ∨
      (∃ p q yq yp, r = p ^⋏ q ∧ yq ≤ y ∧ yp ≤ y ∧
        ⟪n, q, i + 1, yq⟫ ∈ C ∧ ⟪n, p, i + descCountF W n q + 1 + shiftsV yq, yp⟫ ∈ C ∧
        y = lnBinSteps W T 149 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p q yq yp, r = p ^⋎ q ∧ yq ≤ y ∧ yp ≤ y ∧
        ⟪n, q, i + 1, yq⟫ ∈ C ∧ ⟪n, p, i + descCountF W n q + 1 + shiftsV yq, yp⟫ ∈ C ∧
        y = lnBinSteps W T 150 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧ ⟪n + 1, p, i + 1, yb⟫ ∈ C ∧ y = lnQuantSteps W T 151 n (formulaLen LAct p) i (shiftsV yb) yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧ ⟪n + 1, p, i + 1, yb⟫ ∈ C ∧ y = lnQuantSteps W T 152 n (formulaLen LAct p) i (shiftsV yb) yb) ) := by
  rw [show Phi W T C ⟪n, r, i, y⟫ ↔ Cases W T C n r i y from ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨k, _, R, _, v, _, rfl, rfl⟩ | ⟨k, _, R, _, v, _, rfl, rfl⟩ | h | h |
      ⟨p, _, q, _, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ | ⟨p, _, q, _, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ |
      ⟨p, _, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, _, rfl, yb, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, R, v, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, R, v, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
  · rintro (⟨k, R, v, rfl, rfl⟩ | ⟨k, R, v, rfl, rfl⟩ | h | h |
      ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩ | ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩ |
      ⟨p, yb, rfl, hyb, h₁, rfl⟩ | ⟨p, yb, rfl, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))

end LenF

def LenFPacked (W T pr : V) : Prop := LenF.construction.Fixpoint ![W, T] pr
/-- `LenFGraph W T n r i y`: the length steps of the formula `r` (dossier at `&i`) are the list `y`. -/
def LenFGraph (W T n r i y : V) : Prop := LenFPacked W T ⟪n, r, i, y⟫

noncomputable def lenFPackedDef : 𝚺₁.Semisentence 3 := .mkSigma “W T pr. !LenF.blueprint.fixpointDef pr W T”

instance lenFPacked_defined : 𝚺₁-Relation₃ (LenFPacked : V → V → V → Prop) via lenFPackedDef := .mk
  fun v ↦ by
    simp only [lenFPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [LenF.construction.eval_fixpointDef]
    rfl
instance lenFPacked_definable : 𝚺₁-Relation₃ (LenFPacked : V → V → V → Prop) := lenFPacked_defined.to_definable

noncomputable def lenFGraphDef : 𝚺₁.Semisentence 6 := .mkSigma
  “W T n r i y. ∃ q₂, !pairDef q₂ i y ∧ ∃ q₁, !pairDef q₁ r q₂ ∧ ∃ pr, !pairDef pr n q₁ ∧ !lenFPackedDef W T pr”
instance lenFGraph_defined :
    𝚺₁.Defined (fun v : Fin 6 → V ↦ LenFGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) lenFGraphDef := .mk
  fun v ↦ by simp [lenFGraphDef, lenFPacked_defined.iff, LenFGraph]

lemma LenFGraph.case_iff {W T n r i y : V} :
    LenFGraph W T n r i y ↔
    ( (∃ k R v, r = ^rel k R v ∧
        y = lnAtomSteps W T 142 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧
        y = lnAtomSteps W T 143 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1))) ∨
      (r = ^⊤ ∧ y = lnConstSteps W 147 i) ∨
      (r = ^⊥ ∧ y = lnConstSteps W 148 i) ∨
      (∃ p q yq yp, r = p ^⋏ q ∧ yq ≤ y ∧ yp ≤ y ∧
        LenFGraph W T n q (i + 1) yq ∧ LenFGraph W T n p (i + descCountF W n q + 1 + shiftsV yq) yp ∧
        y = lnBinSteps W T 149 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p q yq yp, r = p ^⋎ q ∧ yq ≤ y ∧ yp ≤ y ∧
        LenFGraph W T n q (i + 1) yq ∧ LenFGraph W T n p (i + descCountF W n q + 1 + shiftsV yq) yp ∧
        y = lnBinSteps W T 150 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧ LenFGraph W T (n + 1) p (i + 1) yb ∧ y = lnQuantSteps W T 151 n (formulaLen LAct p) i (shiftsV yb) yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧ LenFGraph W T (n + 1) p (i + 1) yb ∧ y = lnQuantSteps W T 152 n (formulaLen LAct p) i (shiftsV yb) yb) ) := by
  unfold LenFGraph LenFPacked
  rw [LenF.construction.case]
  exact LenF.phi_iff W T _ n r i y

section lenFInversion

attribute [local simp] qqRel qqNRel qqVerum qqFalsum qqAnd qqOr qqAll qqExs

lemma LenFGraph.rel_iff {W T n k R v i y : V} :
    LenFGraph W T n (^rel k R v) i y ↔
    y = lnAtomSteps W T 142 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1)) := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.nrel_iff {W T n k R v i y : V} :
    LenFGraph W T n (^nrel k R v) i y ↔
    y = lnAtomSteps W T 143 k R (listSum (termLenVec LAct k v)) i (shiftsV (lenV W T n k v k (i + 1))) (lenV W T n k v k (i + 1)) := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.verum_iff {W T n i y : V} : LenFGraph W T n ^⊤ i y ↔ y = lnConstSteps W 147 i := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.falsum_iff {W T n i y : V} : LenFGraph W T n ^⊥ i y ↔ y = lnConstSteps W 148 i := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.and_iff {W T n p q i y : V} :
    LenFGraph W T n (p ^⋏ q) i y ↔
    ∃ yq yp, yq ≤ y ∧ yp ≤ y ∧ LenFGraph W T n q (i + 1) yq ∧ LenFGraph W T n p (i + descCountF W n q + 1 + shiftsV yq) yp ∧
      y = lnBinSteps W T 149 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.or_iff {W T n p q i y : V} :
    LenFGraph W T n (p ^⋎ q) i y ↔
    ∃ yq yp, yq ≤ y ∧ yp ≤ y ∧ LenFGraph W T n q (i + 1) yq ∧ LenFGraph W T n p (i + descCountF W n q + 1 + shiftsV yq) yp ∧
      y = lnBinSteps W T 150 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i (shiftsV yq) (shiftsV yp) yq yp := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.all_iff {W T n p i y : V} :
    LenFGraph W T n (^∀ p) i y ↔
    ∃ yb, yb ≤ y ∧ LenFGraph W T (n + 1) p (i + 1) yb ∧ y = lnQuantSteps W T 151 n (formulaLen LAct p) i (shiftsV yb) yb := by
  rw [LenFGraph.case_iff]; simp
lemma LenFGraph.exs_iff {W T n p i y : V} :
    LenFGraph W T n (^∃ p) i y ↔
    ∃ yb, yb ≤ y ∧ LenFGraph W T (n + 1) p (i + 1) yb ∧ y = lnQuantSteps W T 152 n (formulaLen LAct p) i (shiftsV yb) yb := by
  rw [LenFGraph.case_iff]; simp

end lenFInversion

lemma le_lnBinSteps_left (W T c n cq lp lq i sq sp yq yp : V) : yq ≤ lnBinSteps W T c n cq lp lq i sq sp yq yp :=
  le_appendV_left _ _
lemma le_lnBinSteps_right (W T c n cq lp lq i sq sp yq yp : V) : yp ≤ lnBinSteps W T c n cq lp lq i sq sp yq yp :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)
lemma le_lnQuantSteps (W T c n lp i sb yb : V) : yb ≤ lnQuantSteps W T c n lp i sb yb := le_appendV_left _ _

/-! ### 5.6 Structure of the formula lists; existence, uniqueness, and the producer `lenSteps` -/

section lenFStruct

lemma ctag_lnConstRow {W : V} (hWp : W = certPieces) {c : V} (hc : c = 147 ∨ c = 148) (ev : V) : sTag (mkStep W c ev) = 0 := by
  rcases hc with rfl | rfl
  · exact ctag_formulaLenVerum hWp ev
  · exact ctag_formulaLenFalsum hWp ev
lemma ctag_lnBinRow {W : V} (hWp : W = certPieces) {c : V} (hc : c = 149 ∨ c = 150) (ev : V) : sTag (mkStep W c ev) = 0 := by
  rcases hc with rfl | rfl
  · exact ctag_formulaLenAnd hWp ev
  · exact ctag_formulaLenOr hWp ev
lemma ctag_lnQuantRow {W : V} (hWp : W = certPieces) {c : V} (hc : c = 151 ∨ c = 152) (ev : V) : sTag (mkStep W c ev) = 0 := by
  rcases hc with rfl | rfl
  · exact ctag_formulaLenAll hWp ev
  · exact ctag_formulaLenExs hWp ev
lemma ctag_lnAtomRow {W : V} (hWp : W = certPieces) {c : V} (hc : c = 142 ∨ c = 143) (ev : V) : sTag (mkStep W c ev) = 0 := by
  rcases hc with rfl | rfl
  · exact ctag_formulaLenRelCert hWp ev
  · exact ctag_formulaLenNRelCert hWp ev

lemma lnConstSteps_struct {W : V} (hWp : W = certPieces) {c : V} (hc : c = 147 ∨ c = 148) (i : V) :
    NoDrop' (lnConstSteps W c i) ∧ shiftsV (lnConstSteps W c i) = 1 := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_cons (noDrop'_tag2 (ctag_formulaLenTotal hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_lnConstRow hWp hc _))
      (noDrop'_single (noDrop'_tag0 (ctag_congLenNum hWp _))))
  · rw [lnConstSteps, shiftsV_cons_tag2 (ctag_formulaLenTotal hWp _), shiftsV_cons_tag0 (ctag_lnConstRow hWp hc _),
      shiftsV_single_tag0 (ctag_congLenNum hWp _), add_zero]
lemma len_lnConstSteps (W c i : V) : len (lnConstSteps W c i) = 3 := by
  rw [lnConstSteps, len_adjoin, len_adjoin, len_adjoin, len_nil]; norm_num

lemma lnBinSteps_struct {W : V} (hWp : W = certPieces) {c : V} (hc : c = 149 ∨ c = 150) (T n cq lp lq i sq sp yq yp : V)
    (hq : NoDrop' yq) (hp : NoDrop' yp) :
    NoDrop' (lnBinSteps W T c n cq lp lq i sq sp yq yp) ∧
    shiftsV (lnBinSteps W T c n cq lp lq i sq sp yq yp) = shiftsV yq + (shiftsV yp + 1) := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_appendV hq (noDrop'_appendV hp (noDrop'_cons (noDrop'_tag2 (ctag_formulaLenTotal hWp _))
      (noDrop'_cons (noDrop'_tag0 (ctag_lnBinRow hWp hc _)) (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _))
      (noDrop'_cons (noDrop'_tag0 (ctag_congSucc hWp _)) (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _))
      (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _))
      (noDrop'_single (noDrop'_tag0 (ctag_congLenNum hWp _)))))))))))
  · rw [lnBinSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_cons_tag2 (ctag_formulaLenTotal hWp _),
      shiftsV_cons_tag0 (ctag_lnBinRow hWp hc _), shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_congSucc hWp _),
      shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_eqTrans hWp _), shiftsV_cons_tag0 (ctag_eqTrans hWp _),
      shiftsV_single_tag0 (ctag_congLenNum hWp _), add_zero]
lemma len_lnBinSteps (W T c n cq lp lq i sq sp yq yp : V) :
    len (lnBinSteps W T c n cq lp lq i sq sp yq yp) = len yq + (len yp + 8) := by
  rw [lnBinSteps, len_appendV, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin,
    len_adjoin, len_nil]; ring

lemma lnQuantSteps_struct {W : V} (hWp : W = certPieces) {c : V} (hc : c = 151 ∨ c = 152) (T n lp i sb yb : V)
    (hb : NoDrop' yb) :
    NoDrop' (lnQuantSteps W T c n lp i sb yb) ∧ shiftsV (lnQuantSteps W T c n lp i sb yb) = shiftsV yb + 1 := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_appendV hb (noDrop'_cons (noDrop'_tag2 (ctag_formulaLenTotal hWp _))
      (noDrop'_cons (noDrop'_tag0 (ctag_lnQuantRow hWp hc _)) (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _))
      (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _)) (noDrop'_single (noDrop'_tag0 (ctag_congLenNum hWp _)))))))
  · rw [lnQuantSteps, shiftsV_appendV, shiftsV_cons_tag2 (ctag_formulaLenTotal hWp _), shiftsV_cons_tag0 (ctag_lnQuantRow hWp hc _),
      shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_eqTrans hWp _), shiftsV_single_tag0 (ctag_congLenNum hWp _), add_zero]
lemma len_lnQuantSteps (W T c n lp i sb yb : V) : len (lnQuantSteps W T c n lp i sb yb) = len yb + 5 := by
  rw [lnQuantSteps, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

lemma lnAtomSteps_struct {W : V} (hWp : W = certPieces) {c : V} (hc : c = 142 ∨ c = 143) (T k R σ i sv yv : V)
    (hv : NoDrop' yv) :
    NoDrop' (lnAtomSteps W T c k R σ i sv yv) ∧ shiftsV (lnAtomSteps W T c k R σ i sv yv) = shiftsV yv + 1 := by
  refine ⟨?_, ?_⟩
  · exact noDrop'_appendV hv (noDrop'_cons (noDrop'_tag0 (ctag_certRelRow hWp _ _))
      (noDrop'_cons (noDrop'_tag2 (ctag_formulaLenTotal hWp _)) (noDrop'_cons (noDrop'_tag0 (ctag_lnAtomRow hWp hc _))
      (noDrop'_cons (noDrop'_tag7 (sTag_sLemma _ _)) (noDrop'_cons (noDrop'_tag0 (ctag_eqTrans hWp _))
      (noDrop'_single (noDrop'_tag0 (ctag_congLenNum hWp _))))))))
  · rw [lnAtomSteps, shiftsV_appendV, shiftsV_cons_tag0 (ctag_certRelRow hWp _ _), shiftsV_cons_tag2 (ctag_formulaLenTotal hWp _),
      shiftsV_cons_tag0 (ctag_lnAtomRow hWp hc _), shiftsV_cons_sLemma, shiftsV_cons_tag0 (ctag_eqTrans hWp _),
      shiftsV_single_tag0 (ctag_congLenNum hWp _), add_zero]
lemma len_lnAtomSteps (W T c k R σ i sv yv : V) : len (lnAtomSteps W T c k R σ i sv yv) = len yv + 6 := by
  rw [lnAtomSteps, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

set_option maxHeartbeats 2000000 in
/-- **Length bound, `W`-free**: `len y ≤ 14|r|`. -/
lemma lenFGraph_len (W T : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i y : V, LenFGraph W T n r i y → len y ≤ 14 * formulaLen LAct r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i y : V, LenFGraph W T n r i y → len y ≤ 14 * formulaLen LAct r)
  · simp only [LenFGraph]; definability
  · intro n k R v hkR hv i y hy
    rw [LenFGraph.rel_iff.mp hy, len_lnAtomSteps, formulaLen_rel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hl := (lenVGraph_len W T n hv k le_rfl).2 (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hl
    calc len (lenV W T n k v k (i + 1)) + 6 ≤ (14 * listSum (termLenVec LAct k v) + 2) + 6 := add_le_add hl (le_refl (6 : V))
      _ = 14 * listSum (termLenVec LAct k v) + 8 := by ring
      _ ≤ 14 * listSum (termLenVec LAct k v) + 14 := add_le_add (le_refl _) (by norm_num)
      _ = 14 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n k R v hkR hv i y hy
    rw [LenFGraph.nrel_iff.mp hy, len_lnAtomSteps, formulaLen_nrel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hl := (lenVGraph_len W T n hv k le_rfl).2 (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hl
    calc len (lenV W T n k v k (i + 1)) + 6 ≤ (14 * listSum (termLenVec LAct k v) + 2) + 6 := add_le_add hl (le_refl (6 : V))
      _ = 14 * listSum (termLenVec LAct k v) + 8 := by ring
      _ ≤ 14 * listSum (termLenVec LAct k v) + 14 := add_le_add (le_refl _) (by norm_num)
      _ = 14 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n i y hy
    rw [LenFGraph.verum_iff.mp hy, len_lnConstSteps, formulaLen_verum]; norm_num
  · intro n i y hy
    rw [LenFGraph.falsum_iff.mp hy, len_lnConstSteps, formulaLen_falsum]; norm_num
  · intro n p q hp hq ihp ihq i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.and_iff.mp hy
    rw [len_lnBinSteps, formulaLen_and hp.isUFormula hq.isUFormula]
    calc len yq + (len yp + 8) ≤ 14 * formulaLen LAct q + (14 * formulaLen LAct p + 8) :=
          add_le_add (ihq _ _ hyq) (add_le_add (ihp _ _ hyp) (le_refl (8 : V)))
      _ ≤ 14 * formulaLen LAct q + (14 * formulaLen LAct p + 14) := by gcongr; norm_num
      _ = 14 * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p q hp hq ihp ihq i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.or_iff.mp hy
    rw [len_lnBinSteps, formulaLen_or hp.isUFormula hq.isUFormula]
    calc len yq + (len yp + 8) ≤ 14 * formulaLen LAct q + (14 * formulaLen LAct p + 8) :=
          add_le_add (ihq _ _ hyq) (add_le_add (ihp _ _ hyp) (le_refl (8 : V)))
      _ ≤ 14 * formulaLen LAct q + (14 * formulaLen LAct p + 14) := by gcongr; norm_num
      _ = 14 * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p hp ih i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.all_iff.mp hy
    rw [len_lnQuantSteps, formulaLen_all hp.isUFormula]
    calc len yb + 5 ≤ 14 * formulaLen LAct p + 5 := add_le_add (ih _ _ hyb) (le_refl (5 : V))
      _ ≤ 14 * formulaLen LAct p + 14 := by gcongr; norm_num
      _ = 14 * (formulaLen LAct p + 1) := by ring
  · intro n p hp ih i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.exs_iff.mp hy
    rw [len_lnQuantSteps, formulaLen_exs hp.isUFormula]
    calc len yb + 5 ≤ 14 * formulaLen LAct p + 5 := add_le_add (ih _ _ hyb) (le_refl (5 : V))
      _ ≤ 14 * formulaLen LAct p + 14 := by gcongr; norm_num
      _ = 14 * (formulaLen LAct p + 1) := by ring

set_option maxHeartbeats 2000000 in
/-- **`NoDrop'` and the shift count**: `shiftsV y + 1 ≤ 2|r|`. -/
lemma lenFGraph_noDrop_shifts {W : V} (hWp : W = certPieces) (T : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i y : V, LenFGraph W T n r i y → NoDrop' y ∧ shiftsV y + 1 ≤ 2 * formulaLen LAct r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i y : V, LenFGraph W T n r i y → NoDrop' y ∧ shiftsV y + 1 ≤ 2 * formulaLen LAct r)
  · simp only [LenFGraph]; definability
  · intro n k R v hkR hv i y hy
    rw [LenFGraph.rel_iff.mp hy, formulaLen_rel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨hnV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hsV
    obtain ⟨h1, h2⟩ := lnAtomSteps_struct hWp (Or.inl rfl) T k R _ i _ _ hnV
    refine ⟨h1, ?_⟩
    rw [h2]
    calc shiftsV (lenV W T n k v k (i + 1)) + 1 + 1 = shiftsV (lenV W T n k v k (i + 1)) + 2 := by ring
      _ ≤ 2 * listSum (termLenVec LAct k v) + 2 := add_le_add hsV (le_refl (2 : V))
      _ = 2 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n k R v hkR hv i y hy
    rw [LenFGraph.nrel_iff.mp hy, formulaLen_nrel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨hnV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hsV
    obtain ⟨h1, h2⟩ := lnAtomSteps_struct hWp (Or.inr rfl) T k R _ i _ _ hnV
    refine ⟨h1, ?_⟩
    rw [h2]
    calc shiftsV (lenV W T n k v k (i + 1)) + 1 + 1 = shiftsV (lenV W T n k v k (i + 1)) + 2 := by ring
      _ ≤ 2 * listSum (termLenVec LAct k v) + 2 := add_le_add hsV (le_refl (2 : V))
      _ = 2 * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n i y hy
    rw [LenFGraph.verum_iff.mp hy, formulaLen_verum]
    obtain ⟨h1, h2⟩ := lnConstSteps_struct hWp (Or.inl rfl) i
    exact ⟨h1, by rw [h2]; norm_num⟩
  · intro n i y hy
    rw [LenFGraph.falsum_iff.mp hy, formulaLen_falsum]
    obtain ⟨h1, h2⟩ := lnConstSteps_struct hWp (Or.inr rfl) i
    exact ⟨h1, by rw [h2]; norm_num⟩
  · intro n p q hp hq ihp ihq i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.and_iff.mp hy
    obtain ⟨hnq, hsq⟩ := ihq _ _ hyq
    obtain ⟨hnp, hsp⟩ := ihp _ _ hyp
    obtain ⟨h1, h2⟩ := lnBinSteps_struct hWp (Or.inl rfl) T n _ _ _ i _ _ yq yp hnq hnp
    refine ⟨h1, ?_⟩
    rw [h2, formulaLen_and hp.isUFormula hq.isUFormula]
    calc shiftsV yq + (shiftsV yp + 1) + 1 = (shiftsV yq + 1) + (shiftsV yp + 1) := by ring
      _ ≤ 2 * formulaLen LAct q + 2 * formulaLen LAct p := add_le_add hsq hsp
      _ ≤ 2 * formulaLen LAct q + 2 * formulaLen LAct p + 2 := le_self_add
      _ = 2 * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p q hp hq ihp ihq i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.or_iff.mp hy
    obtain ⟨hnq, hsq⟩ := ihq _ _ hyq
    obtain ⟨hnp, hsp⟩ := ihp _ _ hyp
    obtain ⟨h1, h2⟩ := lnBinSteps_struct hWp (Or.inr rfl) T n _ _ _ i _ _ yq yp hnq hnp
    refine ⟨h1, ?_⟩
    rw [h2, formulaLen_or hp.isUFormula hq.isUFormula]
    calc shiftsV yq + (shiftsV yp + 1) + 1 = (shiftsV yq + 1) + (shiftsV yp + 1) := by ring
      _ ≤ 2 * formulaLen LAct q + 2 * formulaLen LAct p := add_le_add hsq hsp
      _ ≤ 2 * formulaLen LAct q + 2 * formulaLen LAct p + 2 := le_self_add
      _ = 2 * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p hp ih i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.all_iff.mp hy
    obtain ⟨hnb, hsb⟩ := ih _ _ hyb
    obtain ⟨h1, h2⟩ := lnQuantSteps_struct hWp (Or.inl rfl) T n _ i _ yb hnb
    refine ⟨h1, ?_⟩
    rw [h2, formulaLen_all hp.isUFormula]
    calc shiftsV yb + 1 + 1 ≤ 2 * formulaLen LAct p + 1 := add_le_add hsb (le_refl (1 : V))
      _ ≤ 2 * formulaLen LAct p + 2 := by gcongr; norm_num
      _ = 2 * (formulaLen LAct p + 1) := by ring
  · intro n p hp ih i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.exs_iff.mp hy
    obtain ⟨hnb, hsb⟩ := ih _ _ hyb
    obtain ⟨h1, h2⟩ := lnQuantSteps_struct hWp (Or.inr rfl) T n _ i _ yb hnb
    refine ⟨h1, ?_⟩
    rw [h2, formulaLen_exs hp.isUFormula]
    calc shiftsV yb + 1 + 1 ≤ 2 * formulaLen LAct p + 1 := add_le_add hsb (le_refl (1 : V))
      _ ≤ 2 * formulaLen LAct p + 2 := by gcongr; norm_num
      _ = 2 * (formulaLen LAct p + 1) := by ring

end lenFStruct

section lenFFun

set_option maxHeartbeats 2000000 in
/-- **Existence**, offsets bounded by `B` (Σ₁ motive; `W`-free through `shiftsV_le_len` + `lenFGraph_len`). -/
lemma lenFGraph_exists_bounded (W T B : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i ≤ B, i + descCountF W n r + 16 * formulaLen LAct r ≤ B → ∃ y, LenFGraph W T n r i y := by
  intro n r
  apply IsSemiformula.sigma1_structural_induction
    (P := fun n r ↦ ∀ i ≤ B, i + descCountF W n r + 16 * formulaLen LAct r ≤ B → ∃ y, LenFGraph W T n r i y)
  · simp only [LenFGraph]; definability
  · intro n k R v _ _ i _ _; exact ⟨_, LenFGraph.rel_iff.mpr rfl⟩
  · intro n k R v _ _ i _ _; exact ⟨_, LenFGraph.nrel_iff.mpr rfl⟩
  · intro n i _ _; exact ⟨_, LenFGraph.verum_iff.mpr rfl⟩
  · intro n i _ _; exact ⟨_, LenFGraph.falsum_iff.mpr rfl⟩
  · intro n p q hp hq ihp ihq i hi hiB
    rw [descCountF_and W n hp hq, formulaLen_and hp.isUFormula hq.isUFormula] at hiB
    set cp := descCountF W n p with hcp
    set cq := descCountF W n q with hcq
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    have hiq : i + 1 + cq + 16 * lq ≤ B := by
      calc i + 1 + cq + 16 * lq ≤ i + (cp + cq + 1) + 16 * (lp + lq + 1) := by
            rw [show i + (cp + cq + 1) + 16 * (lp + lq + 1) = (i + 1 + cq + 16 * lq) + (cp + 16 * lp + 16) by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yq, hyq⟩ := ihq (i + 1) (le_trans (le_trans le_self_add le_self_add) hiq) hiq
    have hsq : shiftsV yq ≤ 14 * lq := le_trans (shiftsV_le_len yq) (lenFGraph_len W T hq (i + 1) yq hyq)
    have hip : i + cq + 1 + shiftsV yq + cp + 16 * lp ≤ B := by
      calc i + cq + 1 + shiftsV yq + cp + 16 * lp ≤ i + cq + 1 + 14 * lq + cp + 16 * lp := by gcongr
        _ ≤ i + (cp + cq + 1) + 16 * (lp + lq + 1) := by
            rw [show i + (cp + cq + 1) + 16 * (lp + lq + 1) = (i + cq + 1 + 14 * lq + cp + 16 * lp) + (2 * lq + 16) by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yp, hyp⟩ := ihp (i + cq + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hip) hip
    exact ⟨_, LenFGraph.and_iff.mpr ⟨yq, yp, le_lnBinSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
      le_lnBinSteps_right _ _ _ _ _ _ _ _ _ _ _ _, hyq, hyp, rfl⟩⟩
  · intro n p q hp hq ihp ihq i hi hiB
    rw [descCountF_or W n hp hq, formulaLen_or hp.isUFormula hq.isUFormula] at hiB
    set cp := descCountF W n p with hcp
    set cq := descCountF W n q with hcq
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    have hiq : i + 1 + cq + 16 * lq ≤ B := by
      calc i + 1 + cq + 16 * lq ≤ i + (cp + cq + 1) + 16 * (lp + lq + 1) := by
            rw [show i + (cp + cq + 1) + 16 * (lp + lq + 1) = (i + 1 + cq + 16 * lq) + (cp + 16 * lp + 16) by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yq, hyq⟩ := ihq (i + 1) (le_trans (le_trans le_self_add le_self_add) hiq) hiq
    have hsq : shiftsV yq ≤ 14 * lq := le_trans (shiftsV_le_len yq) (lenFGraph_len W T hq (i + 1) yq hyq)
    have hip : i + cq + 1 + shiftsV yq + cp + 16 * lp ≤ B := by
      calc i + cq + 1 + shiftsV yq + cp + 16 * lp ≤ i + cq + 1 + 14 * lq + cp + 16 * lp := by gcongr
        _ ≤ i + (cp + cq + 1) + 16 * (lp + lq + 1) := by
            rw [show i + (cp + cq + 1) + 16 * (lp + lq + 1) = (i + cq + 1 + 14 * lq + cp + 16 * lp) + (2 * lq + 16) by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yp, hyp⟩ := ihp (i + cq + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hip) hip
    exact ⟨_, LenFGraph.or_iff.mpr ⟨yq, yp, le_lnBinSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
      le_lnBinSteps_right _ _ _ _ _ _ _ _ _ _ _ _, hyq, hyp, rfl⟩⟩
  · intro n p hp ih i hi hiB
    rw [descCountF_all W n hp, formulaLen_all hp.isUFormula] at hiB
    have hib : i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p ≤ B := by
      calc i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p ≤ i + (descCountF W (n + 1) p + 1) + 16 * (formulaLen LAct p + 1) := by
            rw [show i + (descCountF W (n + 1) p + 1) + 16 * (formulaLen LAct p + 1) =
              (i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p) + 16 by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yb, hyb⟩ := ih (i + 1) (le_trans (le_trans le_self_add le_self_add) hib) hib
    exact ⟨_, LenFGraph.all_iff.mpr ⟨yb, le_lnQuantSteps _ _ _ _ _ _ _ _, hyb, rfl⟩⟩
  · intro n p hp ih i hi hiB
    rw [descCountF_exs W n hp, formulaLen_exs hp.isUFormula] at hiB
    have hib : i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p ≤ B := by
      calc i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p ≤ i + (descCountF W (n + 1) p + 1) + 16 * (formulaLen LAct p + 1) := by
            rw [show i + (descCountF W (n + 1) p + 1) + 16 * (formulaLen LAct p + 1) =
              (i + 1 + descCountF W (n + 1) p + 16 * formulaLen LAct p) + 16 by ring]
            exact le_self_add
        _ ≤ B := hiB
    obtain ⟨yb, hyb⟩ := ih (i + 1) (le_trans (le_trans le_self_add le_self_add) hib) hib
    exact ⟨_, LenFGraph.exs_iff.mpr ⟨yb, le_lnQuantSteps _ _ _ _ _ _ _ _, hyb, rfl⟩⟩

lemma lenFGraph_exists (W T : V) {n r : V} (hr : IsSemiformula LAct n r) (i : V) : ∃ y, LenFGraph W T n r i y :=
  lenFGraph_exists_bounded W T (i + descCountF W n r + 16 * formulaLen LAct r) hr i (le_trans le_self_add le_self_add) le_rfl

set_option maxHeartbeats 2000000 in
/-- **Uniqueness** (Π₁ motive). -/
lemma lenFGraph_unique (W T : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ i y₁ y₂, LenFGraph W T n r i y₁ → LenFGraph W T n r i y₂ → y₁ = y₂ := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ i y₁ y₂, LenFGraph W T n r i y₁ → LenFGraph W T n r i y₂ → y₁ = y₂)
  · simp only [LenFGraph]; definability
  · intro n k R v _ _ i y₁ y₂ h₁ h₂; rw [LenFGraph.rel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n k R v _ _ i y₁ y₂ h₁ h₂; rw [LenFGraph.nrel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n i y₁ y₂ h₁ h₂; rw [LenFGraph.verum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n i y₁ y₂ h₁ h₂; rw [LenFGraph.falsum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n p q _ _ ihp ihq i y₁ y₂ h₁ h₂
    obtain ⟨yq, yp, _, _, hq₁, hp₁, rfl⟩ := LenFGraph.and_iff.mp h₁
    obtain ⟨yq', yp', _, _, hq₂, hp₂, rfl⟩ := LenFGraph.and_iff.mp h₂
    obtain rfl := ihq _ yq yq' hq₁ hq₂
    obtain rfl := ihp _ yp yp' hp₁ hp₂
    rfl
  · intro n p q _ _ ihp ihq i y₁ y₂ h₁ h₂
    obtain ⟨yq, yp, _, _, hq₁, hp₁, rfl⟩ := LenFGraph.or_iff.mp h₁
    obtain ⟨yq', yp', _, _, hq₂, hp₂, rfl⟩ := LenFGraph.or_iff.mp h₂
    obtain rfl := ihq _ yq yq' hq₁ hq₂
    obtain rfl := ihp _ yp yp' hp₁ hp₂
    rfl
  · intro n p _ ih i y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := LenFGraph.all_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := LenFGraph.all_iff.mp h₂
    rw [ih _ yb yb' hb₁ hb₂]
  · intro n p _ ih i y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := LenFGraph.exs_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := LenFGraph.exs_iff.mp h₂
    rw [ih _ yb yb' hb₁ hb₂]

lemma lenFGraph_existsUnique_total (W T n r i : V) :
    ∃! y, (IsSemiformula LAct n r → LenFGraph W T n r i y) ∧ (¬IsSemiformula LAct n r → y = 0) := by
  by_cases h : IsSemiformula LAct n r
  · obtain ⟨y, hy⟩ := lenFGraph_exists W T h i
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ lenFGraph_unique W T h i y' y hy' hy)
  · simp [h]

/-- **The exact-length producer `lenSteps W T n r i`** (§3.6 "lengths"): the step list which, from the walk
dossier of `r` at offset `i`, derives `lenFact (binNumeral |r|) (^&(i + shiftsV (lenSteps …)))` — the numeral length
in the graph position; `W` the certification pieces, `T` the `NumSteps` table; `0` off semiformulas. -/
noncomputable def lenSteps (W T n r i : V) : V := Classical.choose! (lenFGraph_existsUnique_total W T n r i)

theorem lenSteps_graph {W T n r i : V} (hr : IsSemiformula LAct n r) : LenFGraph W T n r i (lenSteps W T n r i) :=
  (Classical.choose!_spec (lenFGraph_existsUnique_total W T n r i)).1 hr
lemma lenSteps_eq_of_graph {W T n r i y : V} (hr : IsSemiformula LAct n r) (hy : LenFGraph W T n r i y) :
    lenSteps W T n r i = y :=
  lenFGraph_unique W T hr i _ _ (lenSteps_graph hr) hy

noncomputable def lenStepsDef : 𝚺₁.Semisentence 6 := .mkSigma
  “y W T n r i. (!(isSemiformula LAct).pi n r → !lenFGraphDef W T n r i y) ∧ (¬!(isSemiformula LAct).sigma n r → y = 0)”

instance lenSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 5 → V ↦ lenSteps (v 0) (v 1) (v 2) (v 3) (v 4)) lenStepsDef := .mk
  fun v ↦ by
    simp [lenStepsDef, HierarchySymbol.Semiformula.val_sigma, lenFGraph_defined.iff,
      (IsSemiformula.defined (L := LAct)).proper.iff', (IsSemiformula.defined (L := LAct)).df, lenSteps,
      Classical.choose!_eq_iff_right]

/-! #### The equations of `lenSteps` -/

variable {W T n : V}

lemma lenSteps_and {p q : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q) (i : V) :
    lenSteps W T n (p ^⋏ q) i =
      lnBinSteps W T 149 n (descCountF W n q) (formulaLen LAct p) (formulaLen LAct q) i
        (shiftsV (lenSteps W T n q (i + 1))) (shiftsV (lenSteps W T n p (i + descCountF W n q + 1 + shiftsV (lenSteps W T n q (i + 1)))))
        (lenSteps W T n q (i + 1)) (lenSteps W T n p (i + descCountF W n q + 1 + shiftsV (lenSteps W T n q (i + 1)))) :=
  lenSteps_eq_of_graph (by simp [hp, hq]) (LenFGraph.and_iff.mpr ⟨_, _, le_lnBinSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
    le_lnBinSteps_right _ _ _ _ _ _ _ _ _ _ _ _, lenSteps_graph hq, lenSteps_graph hp, rfl⟩)

/-- The structural facts of the producer, packaged: `NoDrop'`, `shiftsV + 1 ≤ 2|r|`, `len ≤ 14|r|`. -/
theorem lenSteps_struct {W : V} (hWp : W = certPieces) (T : V) {n r : V} (hr : IsSemiformula LAct n r) (i : V) :
    NoDrop' (lenSteps W T n r i) ∧ shiftsV (lenSteps W T n r i) + 1 ≤ 2 * formulaLen LAct r ∧
    len (lenSteps W T n r i) ≤ 14 * formulaLen LAct r :=
  ⟨(lenFGraph_noDrop_shifts hWp T hr i _ (lenSteps_graph hr)).1, (lenFGraph_noDrop_shifts hWp T hr i _ (lenSteps_graph hr)).2,
    lenFGraph_len W T hr i _ (lenSteps_graph hr)⟩

end lenFFun

/-! ### 5.7 Applicability: the term/vector lists run and leave the numeral length facts -/

section lenOKHelpers

/-- The side conditions of a length pass: the cap `E` bounds the arity part (`13·D` — the numeral sums
`binNumeral a + binNumeral b + 1` at `a, b ≤ D`) and the offset part (`5·D` — the eigenvariable indices, which move
with the shifts). -/
def LenPre (D n i E Γ : V) : Prop := 2 * n + 13 * D + 8 ≤ E ∧ i + 5 * D + 2 ≤ E ∧ IsFormulaSet LAct Γ
instance lenPre_definable : 𝚫₁-Relation₅ (LenPre : V → V → V → V → V → Prop) := by
  unfold LenPre; definability
/-- The vector-level side conditions (one more unit of offset room). -/
def LenPreV (D n i E Γ : V) : Prop := 2 * n + 13 * D + 8 ≤ E ∧ i + 5 * D + 3 ≤ E ∧ IsFormulaSet LAct Γ
instance lenPreV_definable : 𝚫₁-Relation₅ (LenPreV : V → V → V → V → V → Prop) := by
  unfold LenPreV; definability
/-- The conclusion: applicable at cap `8`, `neg F` in the final context. -/
def LenPost (tbl E Γ y F : V) : Prop := ListOK tbl E ((8 : ℕ) : V) Γ y ∧ neg LAct F ∈ finalCtx Γ y
instance lenPost_definable : 𝚫₁-Relation₅ (LenPost : V → V → V → V → V → Prop) := by
  unfold LenPost; definability
/-- The vector conclusion: applicable, the length vector's graph fact and its sum fact in the final context. -/
def LenPostV (tbl E Γ y F₁ F₂ : V) : Prop :=
  ListOK tbl E ((8 : ℕ) : V) Γ y ∧ neg LAct F₁ ∈ finalCtx Γ y ∧ neg LAct F₂ ∈ finalCtx Γ y

lemma isSemiterm_binNumeral_add (a b : V) : IsSemiterm LAct 0 (binNumeral a ^+ binNumeral b) := by simp [isSemiterm_binNumeral_LAct]
lemma isSemiterm_binNumeral_succ (a : V) : IsSemiterm LAct 0 (binNumeral a ^+ (𝟏 : V)) := by simp [isSemiterm_binNumeral_LAct]
lemma isSemiterm_binNumeral_add_succ (a b : V) : IsSemiterm LAct 0 (binNumeral a ^+ binNumeral b ^+ (𝟏 : V)) := by simp [isSemiterm_binNumeral_LAct]

lemma E_binNumeral {z D E : V} (hz : z ≤ D) (hE : 6 * D + 1 ≤ E) : termLen LAct (binNumeral z) ≤ E :=
  le_trans (termLen_binNumeral_le z)
    (le_trans (add_le_add (mul_le_mul_of_nonneg_left (le_trans (length_le z) hz) zero_le) (le_refl (1 : V))) hE)
lemma E_binNumeral_add {a b D E : V} (ha : a ≤ D) (hb : b ≤ D) (hE : 12 * D + 3 ≤ E) : termLen LAct (binNumeral a ^+ binNumeral b) ≤ E := by
  rw [termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_binNumeral_LAct 0 a).isUTerm (isSemiterm_binNumeral_LAct 0 b).isUTerm]
  calc termLen LAct (binNumeral a) + termLen LAct (binNumeral b) + 1 ≤ (6 * D + 1) + (6 * D + 1) + 1 :=
        add_le_add (add_le_add (E_binNumeral ha le_rfl) (E_binNumeral hb le_rfl)) (le_refl (1 : V))
    _ = 12 * D + 3 := by ring
    _ ≤ E := hE
lemma E_binNumeral_succ {a D E : V} (ha : a ≤ D) (hE : 6 * D + 3 ≤ E) : termLen LAct (binNumeral a ^+ (𝟏 : V)) ≤ E := by
  rw [termLen_binNumeral_add_one]
  calc termLen LAct (binNumeral a) + 2 ≤ (6 * D + 1) + 2 := add_le_add (E_binNumeral ha le_rfl) (le_refl (2 : V))
    _ = 6 * D + 3 := by ring
    _ ≤ E := hE
lemma E_binNumeral_add_succ {a b D E : V} (ha : a ≤ D) (hb : b ≤ D) (hE : 12 * D + 5 ≤ E) :
    termLen LAct (binNumeral a ^+ binNumeral b ^+ (𝟏 : V)) ≤ E := by
  rw [termLen_qqAdd isFunc_LAct_addIndex (isSemiterm_binNumeral_add a b).isUTerm qqOne_uterm_LAct, termLen_qqOne isFunc_LAct_oneIndex]
  calc termLen LAct (binNumeral a ^+ binNumeral b) + 1 + 1 ≤ (12 * D + 3) + 1 + 1 :=
        add_le_add (add_le_add (E_binNumeral_add ha hb le_rfl) (le_refl (1 : V))) (le_refl (1 : V))
    _ = 12 * D + 5 := by ring
    _ ≤ E := hE

lemma LenPre.fset {D n i E Γ : V} (h : LenPre D n i E Γ) : IsFormulaSet LAct Γ := h.2.2
lemma LenPre.arityD {D n i E Γ : V} (h : LenPre D n i E Γ) : 13 * D + 8 ≤ E :=
  le_trans (by rw [add_assoc]; exact le_add_self) h.1
lemma LenPre.eight {D n i E Γ : V} (h : LenPre D n i E Γ) : (8 : V) ≤ E := le_trans le_add_self h.1
lemma LenPre.one {D n i E Γ : V} (h : LenPre D n i E Γ) : (1 : V) ≤ E := le_trans (by norm_num) h.eight
lemma LenPre.eCTVn {D n i E Γ : V} (h : LenPre D n i E Γ) : termLen LAct (cTV n) ≤ E :=
  termLen_cTV_le (le_trans (add_le_add (le_self_add : 2 * n ≤ 2 * n + 13 * D) (by norm_num : (1 : V) ≤ 8)) h.1)
lemma LenPre.eCTVle {D n i E Γ : V} (h : LenPre D n i E Γ) {m : V} (hm : m ≤ D) : termLen LAct (cTV m) ≤ E :=
  termLen_cTV_le (le_trans (add_le_add (le_trans (mul_le_mul_of_nonneg_left hm zero_le)
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : V) ≤ 13) zero_le)) (by norm_num : (1 : V) ≤ 8)) h.arityD)
lemma LenPre.eCTVsmall {D n i E Γ : V} (h : LenPre D n i E Γ) {m : V} (hm : m ≤ 3) : termLen LAct (cTV m) ≤ E :=
  termLen_cTV_le (le_trans (add_le_add (mul_le_mul_of_nonneg_left hm zero_le) (le_refl (1 : V)))
    (le_trans (by norm_num) h.eight))
lemma LenPre.eBnum {D n i E Γ : V} (h : LenPre D n i E Γ) {z : V} (hz : z ≤ D) : termLen LAct (binNumeral z) ≤ E :=
  E_binNumeral hz (le_trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (6 : V) ≤ 13) zero_le)
    (by norm_num : (1 : V) ≤ 8)) h.arityD)
lemma LenPre.eBnumAdd {D n i E Γ : V} (h : LenPre D n i E Γ) {a b : V} (ha : a ≤ D) (hb : b ≤ D) :
    termLen LAct (binNumeral a ^+ binNumeral b) ≤ E :=
  E_binNumeral_add ha hb (le_trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (12 : V) ≤ 13) zero_le)
    (by norm_num : (3 : V) ≤ 8)) h.arityD)
lemma LenPre.eBnumSucc {D n i E Γ : V} (h : LenPre D n i E Γ) {a : V} (ha : a ≤ D) : termLen LAct (binNumeral a ^+ (𝟏 : V)) ≤ E :=
  E_binNumeral_succ ha (le_trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (6 : V) ≤ 13) zero_le)
    (by norm_num : (3 : V) ≤ 8)) h.arityD)
lemma LenPre.eBnumAddSucc {D n i E Γ : V} (h : LenPre D n i E Γ) {a b : V} (ha : a ≤ D) (hb : b ≤ D) :
    termLen LAct (binNumeral a ^+ binNumeral b ^+ (𝟏 : V)) ≤ E :=
  E_binNumeral_add_succ ha hb (le_trans (add_le_add (mul_le_mul_of_nonneg_right (by norm_num : (12 : V) ≤ 13) zero_le)
    (by norm_num : (5 : V) ≤ 8)) h.arityD)
/-- Two offset bounds used at every leaf: `i + 1 ≤ i + 5D + 2` and `i + 1 + 1 ≤ i + 5D + 2`. -/
lemma off_i {i D : V} : i + 1 ≤ i + 5 * D + 2 :=
  le_trans (add_le_add (le_refl i) (by norm_num : (1 : V) ≤ 2)) (add_le_add le_self_add (le_refl (2 : V)))
lemma off_i1 {i D : V} : i + 1 + 1 ≤ i + 5 * D + 2 :=
  le_trans (le_of_eq (show i + 1 + 1 = i + 2 by ring)) (add_le_add le_self_add (le_refl (2 : V)))
/-- An eigenvariable index `m` with `m + 1 ≤ i + 5D + 2` fits. -/
lemma LenPre.eFvar {D n i E Γ : V} (h : LenPre D n i E Γ) {m : V} (hm : m + 1 ≤ i + 5 * D + 2) : termLen LAct (^&m : V) ≤ E :=
  termLen_fvar_le (le_trans hm h.2.1)
lemma LenPre.eVRef {D n i E Γ : V} (h : LenPre D n i E Γ) {c j : V} (hc : c + 1 ≤ i + 5 * D + 2) : termLen LAct (vRef c j) ≤ E :=
  termLen_vRef_le (le_trans hc h.2.1)
lemma LenPre.eFvar0 {D n i E Γ : V} (h : LenPre D n i E Γ) : termLen LAct (^&(0 : V) : V) ≤ E :=
  termLen_fvar_le (by rw [zero_add]; exact h.one)

lemma LenPreV.toPre {D n i E Γ : V} (h : LenPreV D n i E Γ) : LenPre D n i E Γ :=
  ⟨h.1, le_trans (add_le_add (le_refl (i + 5 * D)) (by norm_num)) h.2.1, h.2.2⟩
lemma LenPreV.fset {D n i E Γ : V} (h : LenPreV D n i E Γ) : IsFormulaSet LAct Γ := h.2.2
lemma LenPreV.eFvar {D n i E Γ : V} (h : LenPreV D n i E Γ) {m : V} (hm : m + 1 ≤ i + 5 * D + 3) : termLen LAct (^&m : V) ≤ E :=
  termLen_fvar_le (le_trans hm h.2.1)
lemma LenPreV.eVRef {D n i E Γ : V} (h : LenPreV D n i E Γ) {c j : V} (hc : c + 1 ≤ i + 5 * D + 3) : termLen LAct (vRef c j) ≤ E :=
  termLen_vRef_le (le_trans hc h.2.1)
/-- Replace the context of a `LenPre`/`LenPreV` (the bounds are context-free). -/
lemma LenPre.ctx {D n i E Γ Γ' : V} (h : LenPre D n i E Γ) (hΓ' : IsFormulaSet LAct Γ') : LenPre D n i E Γ' := ⟨h.1, h.2.1, hΓ'⟩
lemma LenPreV.ctx {D n i E Γ Γ' : V} (h : LenPreV D n i E Γ) (hΓ' : IsFormulaSet LAct Γ') : LenPreV D n i E Γ' := ⟨h.1, h.2.1, hΓ'⟩

/-! Transport of the four RESULT fact shapes through a cut-admitting list. -/

lemma termLenMetaFact_transport {Γ S l m : V} (hS : NoDrop' S) (h : neg LAct (termLenMetaFact (binNumeral l) (^&m)) ∈ Γ) :
    neg LAct (termLenMetaFact (binNumeral l) (^&(m + shiftsV S))) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem' hS h
  rwa [shiftIterV_neg (isFormula_termLenMetaFact (isSemiterm_binNumeral_LAct 0 l) (by simp)),
    shiftIterV_termLenMetaFact (isSemiterm_binNumeral_LAct 0 l) (by simp), termShiftIterV_binNumeral, termShiftIterV_fvar] at this
lemma lenFact_transport {Γ S l m : V} (hS : NoDrop' S) (h : neg LAct (lenFact (binNumeral l) (^&m)) ∈ Γ) :
    neg LAct (lenFact (binNumeral l) (^&(m + shiftsV S))) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem' hS h
  rwa [shiftIterV_neg (isFormula_lenFact (isSemiterm_binNumeral_LAct 0 l) (by simp)),
    shiftIterV_lenFact (isSemiterm_binNumeral_LAct 0 l) (by simp), termShiftIterV_binNumeral, termShiftIterV_fvar] at this
lemma tlvFact_transport {Γ S m c : V} (hS : NoDrop' S) (h : neg LAct (tlvFact (vRef 0 m) (cTV m) (vRef c m)) ∈ Γ) :
    neg LAct (tlvFact (vRef (shiftsV S) m) (cTV m) (vRef (c + shiftsV S) m)) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem' hS h
  rwa [shiftIterV_neg (isFormula_tlvFact (isSemiterm_vRef _ _) (cTV_semiterm_LAct 0 _) (isSemiterm_vRef _ _)),
    shiftIterV_tlvFact (isSemiterm_vRef _ _) (cTV_semiterm_LAct 0 _) (isSemiterm_vRef _ _),
    termShiftIterV_vRef, termShiftIterV_vRef, termShiftIterV_cTV, zero_add] at this
lemma listSumFact_transport {Γ S σ m : V} (hS : NoDrop' S) (h : neg LAct (listSumFact (binNumeral σ) (vRef 0 m)) ∈ Γ) :
    neg LAct (listSumFact (binNumeral σ) (vRef (shiftsV S) m)) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem' hS h
  rwa [shiftIterV_neg (isFormula_listSumFact (isSemiterm_binNumeral_LAct 0 σ) (isSemiterm_vRef _ _)),
    shiftIterV_listSumFact (isSemiterm_binNumeral_LAct 0 σ) (isSemiterm_vRef _ _), termShiftIterV_binNumeral, termShiftIterV_vRef,
    zero_add] at this
lemma isFuncFact_transport {Γ S k f : V} (hS : NoDrop' S) (h : neg LAct (isFuncFact (cTV k) (cTV f)) ∈ Γ) :
    neg LAct (isFuncFact (cTV k) (cTV f)) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem' hS h
  rwa [shiftIterV_neg (isFormula_isFuncFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _)),
    shiftIterV_isFuncFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _), termShiftIterV_cTV, termShiftIterV_cTV] at this

/-- A single intro step as a one-element list: its `shiftsV` is `1`. -/
lemma shiftsV_single_tag2 {s : V} (h : sTag s = 2) : shiftsV (?[s] : V) = 1 := by
  rw [shiftsV_single, if_pos (Or.inl h)]
lemma noDrop'_single_tag2 {s : V} (h : sTag s = 2) : NoDrop' (?[s] : V) := noDrop'_single (noDrop'_tag2 h)

end lenOKHelpers

section lenTOK

/-- The term-level invariant (Π₁ motive): with the dossier at `i`, the list is applicable and leaves
`termLenMetaFact (binNumeral |t|) &(i + shifts)`. -/
def TLenOK (tbl Wd W T n t : V) : Prop :=
  ∀ i y E Γ : V, LenTGraph W T n t i y → LenPre (termLen LAct t) n i E Γ → DossT Wd Γ n t i →
    LenPost tbl E Γ y (termLenMetaFact (binNumeral (termLen LAct t)) (^&(i + shiftsV y)))

/-- The leaf lists are applicable (`bvar` at row 153 with `termLen_bvar`, `fvar` at 154 with `termLen_fvar`):
the leaf's own shape fact is needed in the SHIFTED context (after `termLenTotal`). -/
lemma lnLeafSteps_ok {tbl N N' B' W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWp : W = certPieces) {n z i E Γ : V} {c : V}
    (hP : LenPre (z + 1) n i E Γ)
    (hfact : (c = 153 ∧ neg LAct (bvarFact (^&(i + 1)) (cTV z)) ∈ setShift LAct Γ) ∨
      (c = 154 ∧ neg LAct (fvarFact (^&(i + 1)) (cTV z)) ∈ setShift LAct Γ)) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnLeafSteps W T c z i) ∧
    neg LAct (termLenMetaFact (binNumeral (z + 1)) (^&(i + 1))) ∈ finalCtx Γ (lnLeafSteps W T c z i) := by
  have hΓ := hP.fset
  have hi0 : termLen LAct (^&i : V) ≤ E := hP.eFvar off_i
  have hi1 : termLen LAct (^&(i + 1) : V) ≤ E := hP.eFvar off_i1
  have hz : termLen LAct (cTV z) ≤ E := hP.eCTVle le_self_add
  have hz1' : termLen LAct (cTV (z + 1)) ≤ E := hP.eCTVle le_rfl
  have hb : termLen LAct (binNumeral (z + 1)) ≤ E := hP.eBnum le_rfl
  -- s₁ : termLenTotal [&i]
  obtain ⟨ok₁, _, cx₁⟩ := cok_termLenTotal htbl hC hWp hΓ (wt := ^&i) (by simp) hi0
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (termLenMetaFact (^&(0 : V)) (^&(i + 1)))) (setShift LAct Γ) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hlen₁ : neg LAct (termLenMetaFact (^&(0 : V)) (^&(i + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  -- s₂ : the leaf row at [cT z, &(i+1), &0]
  have step₂ : StepOK tbl E ((8 : ℕ) : V) Γ₁ (mkStep W c ?[cTV z, ^&(i + 1), ^&0]) ∧
      ctxAfter Γ₁ (mkStep W c ?[cTV z, ^&(i + 1), ^&0]) = insert (neg LAct (eqFactB (^&0) (cTV z ^+ (𝟏 : V)))) Γ₁ := by
    rcases hfact with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
    · obtain ⟨ok, _, cx⟩ := cok_termLenBvar htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 z) hz (by simp) hi1 (by simp) hP.eFvar0
        (by rw [hΓ₁]; exact mem_insert_of_mem' hf) hlen₁
      exact ⟨ok, cx⟩
    · obtain ⟨ok, _, cx⟩ := cok_termLenFvar htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 z) hz (by simp) hi1 (by simp) hP.eFvar0
        (by rw [hΓ₁]; exact mem_insert_of_mem' hf) hlen₁
      exact ⟨ok, cx⟩
  obtain ⟨ok₂, cx₂⟩ := step₂
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (cTV z ^+ (𝟏 : V)))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  -- s₃ : the closed cT (z+1) = binNumeral (z+1)
  have ok₃ : StepOK tbl E ((8 : ℕ) : V) Γ₂ (sLemma (cTEqFact (z + 1)) (cTEqCode T (z + 1))) :=
    stepOK_sLemma hΓ₂s (lemmaOK_cTEq htblN (z + 1))
  have cx₃ := ctxAfter_sLemma Γ₂ (cTEqFact (z + 1)) (cTEqCode T (z + 1))
  set Γ₃ := insert (neg LAct (cTEqFact (z + 1))) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  -- s₄ : eqTrans [&0, cT (z+1), binNumeral (z+1)]
  obtain ⟨ok₄, _, cx₄⟩ := cok_eqTrans htbl hC hWp hΓ₃s (by simp) hP.eFvar0 (cTV_semiterm_LAct 0 _) hz1' (isSemiterm_binNumeral_LAct 0 _) hb
    (by rw [hΓ₃, hΓ₂, cTV_succ]; exact mem_insert_of_mem' mem_insert_self')
    (by rw [hΓ₃]; exact mem_insert_self')
  set Γ₄ := insert (neg LAct (eqFactB (^&0) (binNumeral (z + 1)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  -- s₅ : congTLenNum [&(i+1), &0, binNumeral (z+1)]
  obtain ⟨ok₅, _, cx₅⟩ := cok_congTLenNum htbl hC hWp hΓ₄s (by simp) hi1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hb
    (by rw [hΓ₄]; exact mem_insert_self')
    (by rw [hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hlen₁)))
  refine ⟨?_, ?_⟩
  · rw [lnLeafSteps]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    exact listOK_single ok₅
  · rw [lnLeafSteps, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄, finalCtx_single, cx₅]
    exact mem_insert_self'

/-- The tails of the vector/function lists, named (definitional unfoldings of the builders). -/
noncomputable def lnAdjTail (W T n m ct lt σ' i st sv : V) : V :=
  ?[mkStep W 17 ?[binNumeral lt, vRef 0 m],
    mkStep W 38 ?[cTV m, cTV n, vRef (i + 1 + ct + (st + sv + 1)) m],
    mkStep W 39 ?[cTV m, vRef (i + 1 + ct + (st + sv + 1)) m],
    mkStep W 139 ?[cTV n, cTV m, vRef (i + 1 + ct + (st + sv + 1)) m, ^&(i + (st + sv + 1)), ^&(i + 1 + (st + sv + 1)),
      binNumeral lt, vRef 1 m, ^&0],
    sLemma (addFact lt σ') (addCode T lt σ'),
    mkStep W 185 ?[^&0, vRef 1 m, binNumeral lt, binNumeral σ', binNumeral (lt + σ')]]
lemma lnAdjSteps_eq (W T n m ct lt σ' i st sv yt yv : V) :
    lnAdjSteps W T n m ct lt σ' i st sv yt yv = appendV yt (appendV yv (lnAdjTail W T n m ct lt σ' i st sv)) := rfl
noncomputable def lnFuncTail (W T k f σ i sv : V) : V :=
  ?[mkStep W (funcRow k f) 0,
    mkStep W 156 ?[^&(i + sv)],
    mkStep W 144 ?[cTV k, cTV f, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0],
    sLemma (succFact σ) (succCode T σ),
    mkStep W 123 ?[^&0, binNumeral σ ^+ (𝟏 : V), binNumeral (σ + 1)],
    mkStep W 146 ?[^&(i + sv + 1), ^&0, binNumeral (σ + 1)]]
lemma lnFuncSteps_eq (W T k f σ i sv yv : V) : lnFuncSteps W T k f σ i sv yv = appendV yv (lnFuncTail W T k f σ i sv) := rfl

/-- The empty vector's list is applicable and leaves `tlvFact 𝟎 (cT 0) 𝟎`, `listSumFact (binNumeral 0) 𝟎`. -/
lemma lnNilSteps_ok {tbl N W : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (hWp : W = certPieces) {E Γ : V}
    (h8 : (8 : V) ≤ E) (hΓ : IsFormulaSet LAct Γ) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnNilSteps W) ∧
    neg LAct (tlvFact (vRef 0 0) (cTV 0) (vRef 0 0)) ∈ finalCtx Γ (lnNilSteps W) ∧
    neg LAct (listSumFact (binNumeral 0) (vRef 0 0)) ∈ finalCtx Γ (lnNilSteps W) := by
  have hc0 : termLen LAct (cTV 0) ≤ E := E_cT_le_two (by norm_num) h8
  obtain ⟨ok₁, _, cx₁⟩ := cok_termLenVecNil htbl hC hWp hΓ (wx := cTV 0) (cTV_semiterm_LAct 0 0) hc0
  have hΓ₁ : IsFormulaSet LAct (insert (neg LAct (tlvFact (𝟎 : V) (𝟎 : V) (𝟎 : V))) Γ) := by
    rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  obtain ⟨ok₂, _, cx₂⟩ := cok_listSumNil htbl hC hWp hΓ₁ (wx := cTV 0) (cTV_semiterm_LAct 0 0) hc0
  refine ⟨?_, ?_, ?_⟩
  · rw [lnNilSteps]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    exact listOK_single ok₂
  · rw [lnNilSteps, finalCtx_cons, cx₁, finalCtx_single, cx₂, vRef_zero, cTV_zero]
    exact mem_insert_of_mem' mem_insert_self'
  · rw [lnNilSteps, finalCtx_cons, cx₁, finalCtx_single, cx₂, vRef_zero, binNumeral_zero]
    exact mem_insert_self'

/-- The walk's `adjoinTotal` (row 17) and the two `utvPi` bridge rows (38/39), read from the certification pieces. -/
lemma mkStep_certPieces_17 {W : V} (hWp : W = certPieces) (ev : V) : mkStep W 17 ev = mkStep walkPieces 17 ev := by
  rw [hWp, show (17 : V) = ((17 : ℕ) : V) by simp, mkStep_certPieces_lt 17 (by decide)]

set_option maxHeartbeats 2000000 in
/-- **The adjoin tail is applicable**: in the context after the entry's and the tail's lists (their result
facts at the shifted offsets, the parent vector's dossier transported to `i + st + sv`), it leaves the new
length vector `&0` with `tlvFact &0 (cT m + 1) &(i + S)` and `listSumFact (binNumeral (lt + σ')) &0`. -/
lemma lnAdjTail_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {n k v m i E Γ : V} (hv : IsSemitermVec LAct k n v) (hm : m + 1 ≤ k) (hk : k ≤ 2)
    {ct lt σ' st sv : V} (hct : ct = descCountT Wd n v.[k - (m + 1)]) (hlt : lt = termLen LAct v.[k - (m + 1)])
    (hct_le : ct + 1 ≤ 2 * lt) (hst : st + 1 ≤ 2 * lt) (hsv : sv ≤ 2 * σ')
    (hP : LenPreV (lt + σ') n i E Γ)
    (hT : neg LAct (termLenMetaFact (binNumeral lt) (^&(i + 1 + st + sv))) ∈ Γ)
    (hM : neg LAct (tlvFact (vRef 0 m) (cTV m) (vRef (i + 1 + ct + st + sv) m)) ∈ Γ)
    (hSum : neg LAct (listSumFact (binNumeral σ') (vRef 0 m)) ∈ Γ)
    (hD : DossV Wd Γ n k v (m + 1) (i + st + sv)) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnAdjTail W T n m ct lt σ' i st sv) ∧
    neg LAct (tlvFact (^&0) (cTV m ^+ (𝟏 : V)) (^&(i + (st + sv + 1)))) ∈ finalCtx Γ (lnAdjTail W T n m ct lt σ' i st sv) ∧
    neg LAct (listSumFact (binNumeral (lt + σ')) (^&0)) ∈ finalCtx Γ (lnAdjTail W T n m ct lt σ' i st sv) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ := hP.fset
  have hmk : m ≤ k := le_trans le_self_add hm
  have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
  have hlt' : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
  have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt'
  set S := st + sv + 1 with hS
  -- the witness bounds
  have hD1 : lt ≤ lt + σ' := le_self_add
  have hD2 : σ' ≤ lt + σ' := le_add_self
  have hbt : termLen LAct (binNumeral lt) ≤ E := hP.toPre.eBnum hD1
  have hbσ : termLen LAct (binNumeral σ') ≤ E := hP.toPre.eBnum hD2
  have hbs : termLen LAct (binNumeral (lt + σ')) ≤ E := hP.toPre.eBnum le_rfl
  have hcm : termLen LAct (cTV m) ≤ E := hP.toPre.eCTVsmall (le_trans hmk (le_trans hk (by norm_num)))
  have hcn : termLen LAct (cTV n) ≤ E := hP.toPre.eCTVn
  have hr0 : termLen LAct (vRef 0 m) ≤ E := termLen_vRef_le (by rw [zero_add]; exact hP.toPre.one)
  have hr1 : termLen LAct (vRef 1 m) ≤ E := termLen_vRef_le (le_trans (by norm_num) hP.toPre.eight)
  have hctle : ct ≤ 2 * lt := le_trans le_self_add hct_le
  have hSle : S ≤ 2 * lt + 2 * σ' := by
    rw [hS]
    calc st + sv + 1 = (st + 1) + sv := by ring
      _ ≤ 2 * lt + 2 * σ' := add_le_add hst hsv
  have hoff : i + 1 + ct + S + 1 ≤ i + 5 * (lt + σ') + 3 :=
    calc i + 1 + ct + S + 1 ≤ i + 1 + 2 * lt + (2 * lt + 2 * σ') + 1 :=
          add_le_add (add_le_add (add_le_add (le_refl (i + 1)) hctle) hSle) (le_refl (1 : V))
      _ = i + (4 * lt + 2 * σ' + 2) := by ring
      _ ≤ i + (4 * lt + 2 * σ' + 2 + (lt + 3 * σ' + 1)) := add_le_add (le_refl i) le_self_add
      _ = i + 5 * (lt + σ') + 3 := by ring
  have hrt : termLen LAct (vRef (i + 1 + ct + S) m) ≤ E := hP.eVRef hoff
  have hfS : termLen LAct (^&(i + S) : V) ≤ E := hP.eFvar
    (calc i + S + 1 ≤ i + S + 1 + (1 + ct) := le_self_add
      _ = i + 1 + ct + S + 1 := by ring
      _ ≤ i + 5 * (lt + σ') + 3 := hoff)
  have hf1S : termLen LAct (^&(i + 1 + S) : V) ≤ E := hP.eFvar
    (calc i + 1 + S + 1 ≤ i + 1 + S + 1 + ct := le_self_add
      _ = i + 1 + ct + S + 1 := by ring
      _ ≤ i + 5 * (lt + σ') + 3 := hoff)
  -- s₁ : adjoinTotal [binNumeral lt, ⟨M⟩]  (walk row 17)
  have er := mkStep_certPieces_17 hWp (?[binNumeral lt, vRef 0 m] : V)
  obtain ⟨ok₁, tag₁, cx₁⟩ := ok_adjoinTotal htbl hW rfl hΓ (isSemiterm_binNumeral_LAct 0 lt) hbt (isSemiterm_vRef 0 m) hr0
  rw [← er] at ok₁ tag₁ cx₁
  rw [termShift_binNumeral, termShift_vRef, zero_add, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (adjFact (^&(0 : V)) (binNumeral lt) (vRef 1 m))) (setShift LAct Γ) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hnd₁ : NoDrop' (?[mkStep W 17 ?[binNumeral lt, vRef 0 m]] : V) := noDrop'_single_tag2 tag₁
  have hs₁ : shiftsV (?[mkStep W 17 ?[binNumeral lt, vRef 0 m]] : V) = 1 := shiftsV_single_tag2 tag₁
  -- the transported facts and dossier
  have hT₁ : neg LAct (termLenMetaFact (binNumeral lt) (^&(i + 1 + S))) ∈ Γ₁ := by
    have := termLenMetaFact_transport hnd₁ hT
    rwa [hs₁, finalCtx_single, cx₁, show i + 1 + st + sv + 1 = i + 1 + S by rw [hS]; ring] at this
  have hM₁ : neg LAct (tlvFact (vRef 1 m) (cTV m) (vRef (i + 1 + ct + S) m)) ∈ Γ₁ := by
    have := tlvFact_transport hnd₁ hM
    rwa [hs₁, finalCtx_single, cx₁, show i + 1 + ct + st + sv + 1 = i + 1 + ct + S by rw [hS]; ring] at this
  have hSum₁ : neg LAct (listSumFact (binNumeral σ') (vRef 1 m)) ∈ Γ₁ := by
    have := listSumFact_transport hnd₁ hSum
    rwa [hs₁, finalCtx_single, cx₁] at this
  have hadjM : neg LAct (adjFact (^&(0 : V)) (binNumeral lt) (vRef 1 m)) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have hD₁ : DossV Wd Γ₁ n k v (m + 1) (i + S) := by
    have := dossV_transport' hnd₁ hD
    rwa [hs₁, finalCtx_single, cx₁, show i + st + sv + 1 = i + S by rw [hS]; ring] at this
  obtain ⟨hadj, htvP, hDt, hDv⟩ := dossV_succ htbl hW hWd hv hm hD₁
  rw [← hct] at hadj hDv
  rw [show i + S + 1 = i + 1 + S by ring] at hadj hDt
  rw [show i + 1 + S + ct = i + 1 + ct + S by ring] at hadj
  rw [show i + S + 1 + ct = i + 1 + ct + S by ring] at hDv
  have htPi : neg LAct (tPiFact (cTV n) (^&(i + 1 + S))) ∈ Γ₁ := dossT_tPi htbl hW hWd ht hDt
  have htv : neg LAct (tvPiFact (cTV m) (cTV n) (vRef (i + 1 + ct + S) m)) ∈ Γ₁ := dossV_tvPi htbl hW hWd hv hmk hDv
  -- s₂ : row 38 on the tail
  have er₂ : mkStep W 38 (?[cTV m, cTV n, vRef (i + 1 + ct + S) m] : V) = mkStep walkPieces 38 ?[cTV m, cTV n, vRef (i + 1 + ct + S) m] := by
    rw [hWp, mkStep_certPieces_38]
  obtain ⟨ok₂, _, cx₂⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₁s (cTV_semiterm_LAct 0 _) hcm (cTV_semiterm_LAct 0 _) hcn
    (isSemiterm_vRef _ _) hrt htv
  rw [← er₂] at ok₂ cx₂
  set Γ₂ := insert (neg LAct (utvSigmaFact (cTV m) (vRef (i + 1 + ct + S) m))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  -- s₃ : row 39
  have er₃ : mkStep W 39 (?[cTV m, vRef (i + 1 + ct + S) m] : V) = mkStep walkPieces 39 ?[cTV m, vRef (i + 1 + ct + S) m] := by
    rw [hWp, mkStep_certPieces_39]
  obtain ⟨ok₃, _, cx₃⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₂s (cTV_semiterm_LAct 0 _) hcm (isSemiterm_vRef _ _) hrt
    (by rw [hΓ₂]; exact mem_insert_self')
  rw [← er₃] at ok₃ cx₃
  set Γ₃ := insert (neg LAct (utvPiFact (cTV m) (vRef (i + 1 + ct + S) m))) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  -- s₄ : termLenVecAdj
  obtain ⟨ok₄, _, cx₄⟩ := cok_termLenVecAdj htbl hC hWp hΓ₃s (cTV_semiterm_LAct 0 _) hcn (cTV_semiterm_LAct 0 _) hcm
    (isSemiterm_vRef _ _) hrt (by simp) hfS (by simp) hf1S (isSemiterm_binNumeral_LAct 0 _) hbt (isSemiterm_vRef _ _) hr1 (by simp) hP.toPre.eFvar0
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' htPi))
    (by rw [hΓ₃]; exact mem_insert_self')
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' hT₁))
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' hM₁))
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' hadj))
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' hadjM))
  set Γ₄ := insert (neg LAct (tlvFact (^&0) (cTV m ^+ (𝟏 : V)) (^&(i + S)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  -- s₅ : the closed addFact
  have ok₅ : StepOK tbl E ((8 : ℕ) : V) Γ₄ (sLemma (addFact lt σ') (addCode T lt σ')) :=
    stepOK_sLemma hΓ₄s (lemmaOK_add htblN lt σ')
  have cx₅ := ctxAfter_sLemma Γ₄ (addFact lt σ') (addCode T lt σ')
  set Γ₅ := insert (neg LAct (addFact lt σ')) Γ₄ with hΓ₅
  have hΓ₅s : IsFormulaSet LAct Γ₅ := by rw [← cx₅]; exact isFormulaSet_ctxAfter 8 htbl ok₅
  -- s₆ : listSumAdjI [&0, ⟨M⟩, binNumeral lt, binNumeral σ', binNumeral (lt + σ')]
  obtain ⟨ok₆, _, cx₆⟩ := cok_listSumAdjI htbl hC hWp hΓ₅s (by simp) hP.toPre.eFvar0 (isSemiterm_vRef _ _) hr1
    (isSemiterm_binNumeral_LAct 0 _) hbt (isSemiterm_binNumeral_LAct 0 _) hbσ (isSemiterm_binNumeral_LAct 0 _) hbs
    (by rw [hΓ₅, hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hSum₁))))
    (by rw [hΓ₅, hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hadjM))))
    (by rw [hΓ₅]; exact mem_insert_self')
  refine ⟨?_, ?_, ?_⟩
  · rw [lnAdjTail]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    refine listOK_cons ok₅ ?_
    rw [cx₅]
    exact listOK_single ok₆
  · rw [lnAdjTail, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄, finalCtx_cons, cx₅,
      finalCtx_single, cx₆]
    exact mem_insert_of_mem' (mem_insert_of_mem' mem_insert_self')
  · rw [lnAdjTail, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄, finalCtx_cons, cx₅,
      finalCtx_single, cx₆]
    exact mem_insert_self'

/-- A leaf's shape fact, moved into the shifted context (after the node's `termLenTotal`). -/
lemma bvarFact_setShift {Γ i z : V} (h : neg LAct (bvarFact (^&i) (cTV z)) ∈ Γ) :
    neg LAct (bvarFact (^&(i + 1)) (cTV z)) ∈ setShift LAct Γ := by
  have := mem_setShift_of_mem h
  rwa [← shiftIterV_one, shiftIterV_neg (isFormula_bvarFact (by simp) (cTV_semiterm_LAct 0 _)),
    shiftIterV_bvarFact (by simp) (cTV_semiterm_LAct 0 _), termShiftIterV_fvar, termShiftIterV_cTV] at this
lemma fvarFact_setShift {Γ i z : V} (h : neg LAct (fvarFact (^&i) (cTV z)) ∈ Γ) :
    neg LAct (fvarFact (^&(i + 1)) (cTV z)) ∈ setShift LAct Γ := by
  have := mem_setShift_of_mem h
  rwa [← shiftIterV_one, shiftIterV_neg (isFormula_fvarFact (by simp) (cTV_semiterm_LAct 0 _)),
    shiftIterV_fvarFact (by simp) (cTV_semiterm_LAct 0 _), termShiftIterV_fvar, termShiftIterV_cTV] at this

lemma subset_insert' {x Γ : V} : Γ ⊆ insert x Γ := fun _ h ↦ mem_insert_of_mem' h

set_option maxHeartbeats 2000000 in
/-- **The function tail is applicable**: after the vector's list (its two result facts, the node's dossier
transported to `i + sv`), it leaves `termLenMetaFact (binNumeral (σ + 1)) &(i + sv + 1)`. -/
lemma lnFuncTail_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {n k f v i E Γ : V} (hkf : LAct.IsFunc k f) (hv : IsSemitermVec LAct k n v)
    {σ sv : V} (hσ : σ = listSum (termLenVec LAct k v)) (hsv : sv ≤ 2 * σ) (hP : LenPre (σ + 1) n i E Γ)
    (hM : neg LAct (tlvFact (vRef 0 k) (cTV k) (vRef (i + 1 + sv) k)) ∈ Γ)
    (hSum : neg LAct (listSumFact (binNumeral σ) (vRef 0 k)) ∈ Γ)
    (hD : DossT Wd Γ n (^func k f v) (i + sv)) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnFuncTail W T k f σ i sv) ∧
    neg LAct (termLenMetaFact (binNumeral (σ + 1)) (^&(i + sv + 1))) ∈ finalCtx Γ (lnFuncTail W T k f σ i sv) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ := hP.fset
  -- witness bounds
  have hbσ : termLen LAct (binNumeral σ) ≤ E := hP.eBnum le_self_add
  have hbσ1 : termLen LAct (binNumeral (σ + 1)) ≤ E := hP.eBnum le_rfl
  have hbs : termLen LAct (binNumeral σ ^+ (𝟏 : V)) ≤ E := hP.eBnumSucc le_self_add
  have hr1 : termLen LAct (vRef 1 k) ≤ E := termLen_vRef_le (le_trans (by norm_num) hP.eight)
  have hoff : i + 1 + sv + 1 + 1 ≤ i + 5 * (σ + 1) + 2 :=
    calc i + 1 + sv + 1 + 1 ≤ i + 1 + 2 * σ + 1 + 1 := add_le_add (add_le_add (add_le_add (le_refl _) hsv) (le_refl _)) (le_refl _)
      _ = i + (2 * σ + 3) := by ring
      _ ≤ i + (2 * σ + 3 + (3 * σ + 4)) := add_le_add (le_refl i) le_self_add
      _ = i + 5 * (σ + 1) + 2 := by ring
  have hrv : termLen LAct (vRef (i + 1 + sv + 1) k) ≤ E := hP.eVRef hoff
  have hfsv : termLen LAct (^&(i + sv) : V) ≤ E := hP.eFvar
    (calc i + sv + 1 ≤ i + sv + 1 + 2 := le_self_add
      _ = i + 1 + sv + 1 + 1 := by ring
      _ ≤ i + 5 * (σ + 1) + 2 := hoff)
  have hfsv1 : termLen LAct (^&(i + sv + 1) : V) ≤ E := hP.eFvar
    (calc i + sv + 1 + 1 ≤ i + sv + 1 + 1 + 1 := le_self_add
      _ = i + 1 + sv + 1 + 1 := by ring
      _ ≤ i + 5 * (σ + 1) + 2 := hoff)
  -- s₀ : the closed symbol row
  have er₀ : mkStep W (funcRow k f) 0 = mkStep walkPieces (funcRow k f) 0 := by rw [hWp, mkStep_certPieces_funcRow]
  obtain ⟨ok₀, _, cx₀, hEk, hEf⟩ := funcConst_ok htbl hW rfl hkf hP.eight hΓ
  rw [← er₀] at ok₀ cx₀
  set Γ₀ := insert (neg LAct (isFuncFact (cTV k) (cTV f))) Γ with hΓ₀
  have hΓ₀s : IsFormulaSet LAct Γ₀ := by rw [← cx₀]; exact isFormulaSet_ctxAfter 8 htbl ok₀
  -- s₁ : termLenTotal [&(i + sv)]
  obtain ⟨ok₁, tag₁, cx₁⟩ := cok_termLenTotal htbl hC hWp hΓ₀s (wt := ^&(i + sv)) (by simp) hfsv
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (termLenMetaFact (^&(0 : V)) (^&(i + sv + 1)))) (setShift LAct Γ₀) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hnd₁ : NoDrop' (?[mkStep W 156 ?[^&(i + sv)]] : V) := noDrop'_single_tag2 tag₁
  have hs₁ : shiftsV (?[mkStep W 156 ?[^&(i + sv)]] : V) = 1 := shiftsV_single_tag2 tag₁
  have hlen₁ : neg LAct (termLenMetaFact (^&(0 : V)) (^&(i + sv + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have hM₁ : neg LAct (tlvFact (vRef 1 k) (cTV k) (vRef (i + 1 + sv + 1) k)) ∈ Γ₁ := by
    have := tlvFact_transport hnd₁ (mem_insert_of_mem' hM : _ ∈ Γ₀)
    rwa [hs₁, finalCtx_single, cx₁] at this
  have hSum₁ : neg LAct (listSumFact (binNumeral σ) (vRef 1 k)) ∈ Γ₁ := by
    have := listSumFact_transport hnd₁ (mem_insert_of_mem' hSum : _ ∈ Γ₀)
    rwa [hs₁, finalCtx_single, cx₁] at this
  have hisF₁ : neg LAct (isFuncFact (cTV k) (cTV f)) ∈ Γ₁ := by
    have := isFuncFact_transport hnd₁ (mem_insert_self' : _ ∈ Γ₀)
    rwa [finalCtx_single, cx₁] at this
  have hD₁ : DossT Wd Γ₁ n (^func k f v) (i + sv + 1) := by
    have := dossT_transport' hnd₁ (hD.mono (subset_insert' : Γ ⊆ Γ₀))
    rwa [hs₁, finalCtx_single, cx₁] at this
  obtain ⟨hfF, htPi, hutv, _⟩ := dossT_func htbl hW hWd hkf hv hD₁
  rw [show i + sv + 1 + 1 = i + 1 + sv + 1 by ring] at hfF hutv
  -- s₂ : termLenFuncCert [cT k, cT f, ⟨v⟩, &(i+sv+1), ⟨M⟩, binNumeral σ, &0]
  obtain ⟨ok₂, _, cx₂⟩ := cok_termLenFuncCert htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hEk (cTV_semiterm_LAct 0 _) hEf
    (isSemiterm_vRef _ _) hrv (by simp) hfsv1 (isSemiterm_vRef _ _) hr1 (isSemiterm_binNumeral_LAct 0 _) hbσ (by simp) hP.eFvar0
    hisF₁ hutv hfF hM₁ hSum₁ hlen₁
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (binNumeral σ ^+ (𝟏 : V)))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  -- s₃ : the closed succFact
  have ok₃ : StepOK tbl E ((8 : ℕ) : V) Γ₂ (sLemma (succFact σ) (succCode T σ)) := stepOK_sLemma hΓ₂s (lemmaOK_succ htblN σ)
  have cx₃ := ctxAfter_sLemma Γ₂ (succFact σ) (succCode T σ)
  set Γ₃ := insert (neg LAct (succFact σ)) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  -- s₄ : eqTrans [&0, binNumeral σ + 1, binNumeral (σ+1)]
  obtain ⟨ok₄, _, cx₄⟩ := cok_eqTrans htbl hC hWp hΓ₃s (by simp) hP.eFvar0 (isSemiterm_binNumeral_succ σ) hbs (isSemiterm_binNumeral_LAct 0 _) hbσ1
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' mem_insert_self')
    (by rw [hΓ₃]; exact mem_insert_self')
  set Γ₄ := insert (neg LAct (eqFactB (^&0) (binNumeral (σ + 1)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  -- s₅ : congTLenNum [&(i+sv+1), &0, binNumeral (σ+1)]
  obtain ⟨ok₅, _, cx₅⟩ := cok_congTLenNum htbl hC hWp hΓ₄s (by simp) hfsv1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hbσ1
    (by rw [hΓ₄]; exact mem_insert_self')
    (by rw [hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hlen₁)))
  refine ⟨?_, ?_⟩
  · rw [lnFuncTail]
    refine listOK_cons ok₀ ?_
    rw [cx₀]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    exact listOK_single ok₅
  · rw [lnFuncTail, finalCtx_cons, cx₀, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄,
      finalCtx_single, cx₅]
    exact mem_insert_self'

set_option maxHeartbeats 4000000 in
/-- **The vector-level length lists are applicable** (entries' invariant as a hypothesis, the
`descriptionsAux_ok` pattern): for the last `m` entries at `i` they leave the length vector at `&0` with
`tlvFact ⟨M⟩ (cT m) ⟨v⟩` and `listSumFact (binNumeral Σ) ⟨M⟩`. -/
lemma lenVGraph_ok_aux {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (n : V) {k v : V} (hk : k ≤ 2) (hv : IsSemitermVec LAct k n v)
    (ih : ∀ a < k, TLenOK tbl Wd W T n v.[a]) :
    ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ ∀ i z E Γ : V, LenVGraph W T n k v m i z →
      LenPreV (listSum (termLenVec LAct m (takeLast v m))) n i E Γ → DossV Wd Γ n k v m i →
      LenPostV tbl E Γ z (tlvFact (vRef 0 m) (cTV m) (vRef (i + shiftsV z) m))
        (listSumFact (binNumeral (listSum (termLenVec LAct m (takeLast v m)))) (vRef 0 m)) := by
  have hW : WalkTable tbl := hC.walkTable
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => simp only [LenVGraph]; definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i z E Γ hz hP hD
    rw [LenVGraph.zero_iff.mp hz, (lnNilSteps_struct hWp).2, add_zero]
    obtain ⟨ok, h1, h2⟩ := lnNilSteps_ok htbl hC hWp hP.toPre.eight hP.fset
    refine ⟨ok, ?_, ?_⟩
    · simpa [vRef_zero] using h1
    · simpa using h2
  | succ m ihm =>
    intro hm
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    have hmk : m ≤ k := le_trans le_self_add hm
    obtain ⟨hU, hrest⟩ := ihm hmk
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i z E Γ hz hP hD
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt hyv ⊢
    rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hP ⊢
    set ct := descCountT W n v.[k - (m + 1)] with hct'
    set lt := termLen LAct v.[k - (m + 1)] with hlt'
    set σ' := listSum (termLenVec LAct m (takeLast v m)) with hσ'
    have hct : ct = descCountT Wd n v.[k - (m + 1)] := by rw [hct', hWp, hWd]; exact descCountT_certPieces n _ ht
    have hct_le : ct + 1 ≤ 2 * lt := by rw [hct]; exact descCountT_walk_le htbl hW hWd ht
    obtain ⟨hndT, hsT⟩ := lenTGraph_noDrop_shifts hWp T n _ ht (i + 1) yt hyt
    obtain ⟨hndV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv m hmk _ yv hyv
    -- the entry's list
    have hPt : LenPre lt n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left le_self_add zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * lt + 2 = i + 5 * lt + 3 by ring))
         (le_trans (add_le_add (add_le_add (le_refl i) (mul_le_mul_of_nonneg_left le_self_add zero_le)) (le_refl 3)) hP.2.1),
       hP.fset⟩
    obtain ⟨hadjD, _, hDt, hDv⟩ := dossV_succ htbl hW hWd hv hm hD
    have hih := ih _ hlt
    unfold TLenOK at hih
    obtain ⟨okT, hfT⟩ := hih (i + 1) yt E Γ hyt hPt hDt
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yt) := finalCtx_isFormulaSet 8 htbl hP.fset okT
    -- the tail's list
    have hDv₁ : DossV Wd (finalCtx Γ yt) n k v m (i + 1 + ct + shiftsV yt) := by
      have := dossV_transport' hndT hDv
      rwa [← hct] at this
    have h4 : 1 + ct + shiftsV yt + 1 ≤ 4 * lt := by
      calc 1 + ct + shiftsV yt + 1 = (ct + 1) + (shiftsV yt + 1) := by ring
        _ ≤ 2 * lt + 2 * lt := add_le_add hct_le hsT
        _ = 4 * lt := by ring
    have hoffV : i + 1 + ct + shiftsV yt + 5 * σ' + 3 ≤ E :=
      calc i + 1 + ct + shiftsV yt + 5 * σ' + 3 = i + (1 + ct + shiftsV yt) + 5 * σ' + 3 := by ring
        _ ≤ i + 4 * lt + 5 * σ' + 3 :=
            add_le_add (add_le_add (add_le_add (le_refl i) (le_trans le_self_add h4)) (le_refl (5 * σ'))) (le_refl (3 : V))
        _ ≤ i + 5 * lt + 5 * σ' + 3 :=
            add_le_add (add_le_add (add_le_add (le_refl i) (mul_le_mul_of_nonneg_right (by norm_num : (4 : V) ≤ 5) zero_le))
              (le_refl (5 * σ'))) (le_refl (3 : V))
        _ = i + 5 * (lt + σ') + 3 := by ring
        _ ≤ E := hP.2.1
    have hPv : LenPreV σ' n (i + 1 + ct + shiftsV yt) E (finalCtx Γ yt) :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left le_add_self zero_le)) (le_refl 8)) hP.1,
       hoffV, hΓ₁⟩
    obtain ⟨okV, hM, hSum⟩ := hrest _ yv E _ hyv hPv hDv₁
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yt) yv) := finalCtx_isFormulaSet 8 htbl hΓ₁ okV
    have hT₂ : neg LAct (termLenMetaFact (binNumeral lt) (^&(i + 1 + shiftsV yt + shiftsV yv))) ∈ finalCtx (finalCtx Γ yt) yv :=
      termLenMetaFact_transport hndV hfT
    have hD₂ : DossV Wd (finalCtx (finalCtx Γ yt) yv) n k v (m + 1) (i + shiftsV yt + shiftsV yv) :=
      dossV_transport' hndV (dossV_transport' hndT hD)
    have hPv' : LenPreV (lt + σ') n i E (finalCtx (finalCtx Γ yt) yv) := hP.ctx hΓ₂
    obtain ⟨okTail, hres1, hres2⟩ := lnAdjTail_ok htbl hC htblN hWd hWp hv hm hk hct hlt' hct_le hsT hsV hPv' hT₂ hM hSum hD₂
    obtain ⟨_, hsh⟩ := lnAdjSteps_struct hWp T n m ct lt σ' i (shiftsV yt) (shiftsV yv) yt yv hndT hndV
    refine ⟨?_, ?_, ?_⟩
    · rw [lnAdjSteps_eq]; exact listOK_appendV okT (listOK_appendV okV okTail)
    · rw [hsh, lnAdjSteps_eq, finalCtx_appendV, finalCtx_appendV, vRef_of_ne (succ_ne_zero' m), vRef_of_ne (succ_ne_zero' m),
        cTV_succ, show i + (shiftsV yt + (shiftsV yv + 1)) = i + (shiftsV yt + shiftsV yv + 1) by ring]
      exact hres1
    · rw [lnAdjSteps_eq, finalCtx_appendV, finalCtx_appendV, vRef_of_ne (succ_ne_zero' m)]
      exact hres2

set_option maxHeartbeats 4000000 in
/-- **The term-level length lists are applicable** (with the vector level as the inner induction). -/
theorem lenTGraph_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (n : V) : ∀ t, IsSemiterm LAct n t → TLenOK tbl Wd W T n t := by
  have hW : WalkTable tbl := hC.walkTable
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · unfold TLenOK LenTGraph; definability
  · -- bvar
    intro z _ i y E Γ hy hP hD
    rw [LenTGraph.bvar_iff.mp hy, (lnLeafSteps_struct hWp (Or.inl rfl) T z i).2]
    rw [termLen_bvar] at hP ⊢
    obtain ⟨hb, _⟩ := dossT_bvar htbl hW hWd hD
    exact lnLeafSteps_ok htbl hC htblN hWp hP (Or.inl ⟨rfl, bvarFact_setShift hb⟩)
  · -- fvar
    intro a i y E Γ hy hP hD
    rw [LenTGraph.fvar_iff.mp hy, (lnLeafSteps_struct hWp (Or.inr rfl) T a i).2]
    rw [termLen_fvar] at hP ⊢
    obtain ⟨hb, _⟩ := dossT_fvar htbl hW hWd hD
    exact lnLeafSteps_ok htbl hC htblN hWp hP (Or.inr ⟨rfl, fvarFact_setShift hb⟩)
  · -- func
    intro k f v hkf hv ih i y E Γ hy hP hD
    have hk : k ≤ 2 := arity_le_two hkf
    have hvlen : len v = k := hv.lh
    have key := lenVGraph_ok_aux htbl hC htblN hWd hWp n hk hv ih
    -- the function node
    obtain ⟨yv, _, hyv, rfl⟩ := LenTGraph.func_iff.mp hy
    have htl : takeLast v k = v := by rw [← hvlen]; exact takeLast_len_self v
    obtain ⟨_, hrest⟩ := key k le_rfl
    rw [htl] at hrest
    rw [termLen_func hkf hv.isUTerm] at hP ⊢
    obtain ⟨_, _, _, hDv⟩ := dossT_func htbl hW hWd hkf hv hD
    have hPv : LenPreV (listSum (termLenVec LAct k v)) n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left le_self_add zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * listSum (termLenVec LAct k v) + 3 = i + 5 * listSum (termLenVec LAct k v) + 4 by ring))
         (le_trans (add_le_add (le_refl (i + 5 * listSum (termLenVec LAct k v))) (by norm_num : (4 : V) ≤ 7))
           (le_of_eq (by ring) |>.trans hP.2.1)),
       hP.fset⟩
    obtain ⟨okV, hM, hSum⟩ := hrest (i + 1) yv E Γ hyv hPv hDv
    obtain ⟨hndV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) yv hyv
    rw [htl] at hsV
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yv) := finalCtx_isFormulaSet 8 htbl hP.fset okV
    have hD₁ : DossT Wd (finalCtx Γ yv) n (^func k f v) (i + shiftsV yv) := dossT_transport' hndV hD
    obtain ⟨okTail, hres⟩ := lnFuncTail_ok htbl hC htblN hWd hWp hkf hv rfl hsV (hP.ctx hΓ₁) hM hSum hD₁
    obtain ⟨_, hsh⟩ := lnFuncSteps_struct hWp T k f _ i _ yv hndV
    refine ⟨by rw [lnFuncSteps_eq]; exact listOK_appendV okV okTail, ?_⟩
    rw [hsh, lnFuncSteps_eq, finalCtx_appendV, ← add_assoc]
    exact hres

end lenTOK

/-! ### 5.8 Applicability of the formula lists: `lenFGraph_ok` and the named `lenSteps_ok` -/

section lenFOK

/-- The tails of the formula lists, named. -/
noncomputable def lnAtomTail (W T c k R σ i sv : V) : V :=
  ?[mkStep W (relRow R) 0,
    mkStep W 155 ?[^&(i + sv)],
    mkStep W c ?[cTV k, cTV R, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0],
    sLemma (succFact σ) (succCode T σ),
    mkStep W 123 ?[^&0, binNumeral σ ^+ (𝟏 : V), binNumeral (σ + 1)],
    mkStep W 145 ?[^&(i + sv + 1), ^&0, binNumeral (σ + 1)]]
lemma lnAtomSteps_eq (W T c k R σ i sv yv : V) : lnAtomSteps W T c k R σ i sv yv = appendV yv (lnAtomTail W T c k R σ i sv) := rfl
noncomputable def lnBinTail (W T c n cq lp lq i sq sp : V) : V :=
  ?[mkStep W 155 ?[^&(i + (sq + sp))],
    mkStep W c ?[cTV n, ^&(i + cq + 1 + (sq + sp) + 1), ^&(i + 1 + (sq + sp) + 1), ^&(i + (sq + sp) + 1), binNumeral lp, binNumeral lq, ^&0],
    sLemma (addFact lp lq) (addCode T lp lq),
    mkStep W 184 ?[binNumeral lp ^+ binNumeral lq, binNumeral (lp + lq)],
    sLemma (succFact (lp + lq)) (succCode T (lp + lq)),
    mkStep W 123 ?[^&0, binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V), binNumeral (lp + lq) ^+ (𝟏 : V)],
    mkStep W 123 ?[^&0, binNumeral (lp + lq) ^+ (𝟏 : V), binNumeral (lp + lq + 1)],
    mkStep W 145 ?[^&(i + (sq + sp) + 1), ^&0, binNumeral (lp + lq + 1)]]
lemma lnBinSteps_eq (W T c n cq lp lq i sq sp yq yp : V) :
    lnBinSteps W T c n cq lp lq i sq sp yq yp = appendV yq (appendV yp (lnBinTail W T c n cq lp lq i sq sp)) := rfl
noncomputable def lnQuantTail (W T c n lp i sb : V) : V :=
  ?[mkStep W 155 ?[^&(i + sb)],
    mkStep W c ?[cTV n, ^&(i + 1 + sb + 1), ^&(i + sb + 1), binNumeral lp, ^&0],
    sLemma (succFact lp) (succCode T lp),
    mkStep W 123 ?[^&0, binNumeral lp ^+ (𝟏 : V), binNumeral (lp + 1)],
    mkStep W 145 ?[^&(i + sb + 1), ^&0, binNumeral (lp + 1)]]
lemma lnQuantSteps_eq (W T c n lp i sb yb : V) : lnQuantSteps W T c n lp i sb yb = appendV yb (lnQuantTail W T c n lp i sb) := rfl

lemma verumFact_setShift {Γ i : V} (h : neg LAct (verumFact (^&i)) ∈ Γ) : neg LAct (verumFact (^&(i + 1))) ∈ setShift LAct Γ := by
  have := mem_setShift_of_mem h
  rwa [← shiftIterV_one, shiftIterV_neg (isFormula_verumFact (by simp)), shiftIterV_verumFact (by simp), termShiftIterV_fvar] at this
lemma falsumFact_setShift {Γ i : V} (h : neg LAct (falsumFact (^&i)) ∈ Γ) : neg LAct (falsumFact (^&(i + 1))) ∈ setShift LAct Γ := by
  have := mem_setShift_of_mem h
  rwa [← shiftIterV_one, shiftIterV_neg (isFormula_falsumFact (by simp)), shiftIterV_falsumFact (by simp), termShiftIterV_fvar] at this

/-- The constant lists are applicable (`verum` at 147, `falsum` at 148). -/
lemma lnConstSteps_ok {tbl N W : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (hWp : W = certPieces) {n i E Γ : V} {c : V}
    (hP : LenPre 1 n i E Γ)
    (hfact : (c = 147 ∧ neg LAct (verumFact (^&(i + 1))) ∈ setShift LAct Γ) ∨
      (c = 148 ∧ neg LAct (falsumFact (^&(i + 1))) ∈ setShift LAct Γ)) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnConstSteps W c i) ∧
    neg LAct (lenFact (binNumeral 1) (^&(i + 1))) ∈ finalCtx Γ (lnConstSteps W c i) := by
  have hΓ := hP.fset
  have hi0 : termLen LAct (^&i : V) ≤ E := hP.eFvar off_i
  have hi1 : termLen LAct (^&(i + 1) : V) ≤ E := hP.eFvar off_i1
  have hb1 : termLen LAct (binNumeral 1) ≤ E := hP.eBnum le_rfl
  obtain ⟨ok₁, _, cx₁⟩ := cok_formulaLenTotal htbl hC hWp hΓ (wp := ^&i) (by simp) hi0
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (lenFact (^&(0 : V)) (^&(i + 1)))) (setShift LAct Γ) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hlen₁ : neg LAct (lenFact (^&(0 : V)) (^&(i + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have step₂ : StepOK tbl E ((8 : ℕ) : V) Γ₁ (mkStep W c ?[^&(i + 1), ^&0]) ∧
      ctxAfter Γ₁ (mkStep W c ?[^&(i + 1), ^&0]) = insert (neg LAct (eqFactB (^&0) (𝟏 : V))) Γ₁ := by
    rcases hfact with ⟨rfl, hf⟩ | ⟨rfl, hf⟩
    · obtain ⟨ok, _, cx⟩ := cok_formulaLenVerum htbl hC hWp hΓ₁s (by simp) hi1 (by simp) hP.eFvar0
        (by rw [hΓ₁]; exact mem_insert_of_mem' hf) hlen₁
      exact ⟨ok, cx⟩
    · obtain ⟨ok, _, cx⟩ := cok_formulaLenFalsum htbl hC hWp hΓ₁s (by simp) hi1 (by simp) hP.eFvar0
        (by rw [hΓ₁]; exact mem_insert_of_mem' hf) hlen₁
      exact ⟨ok, cx⟩
  obtain ⟨ok₂, cx₂⟩ := step₂
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (𝟏 : V))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  obtain ⟨ok₃, _, cx₃⟩ := cok_congLenNum htbl hC hWp hΓ₂s (by simp) hi1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hb1
    (by rw [hΓ₂, binNumeral_one]; exact mem_insert_self')
    (by rw [hΓ₂]; exact mem_insert_of_mem' hlen₁)
  refine ⟨?_, ?_⟩
  · rw [lnConstSteps]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    exact listOK_single ok₃
  · rw [lnConstSteps, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_single, cx₃]
    exact mem_insert_self'

set_option maxHeartbeats 2000000 in
/-- **The quantifier tail is applicable** (`all` at 151 via `dossF_all`, `exs` at 152 via `dossF_exs`). -/
lemma lnQuantTail_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {n p i E Γ : V} (hp : IsSemiformula LAct (n + 1) p) {c lp sb : V}
    (hlp : lp = formulaLen LAct p) (hsb : sb + 1 ≤ 2 * lp) (hP : LenPre (lp + 1) n i E Γ)
    (hb : neg LAct (lenFact (binNumeral lp) (^&(i + 1 + sb))) ∈ Γ)
    (hD : (c = 151 ∧ DossF Wd Γ n (^∀ p) (i + sb)) ∨ (c = 152 ∧ DossF Wd Γ n (^∃ p) (i + sb))) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnQuantTail W T c n lp i sb) ∧
    neg LAct (lenFact (binNumeral (lp + 1)) (^&(i + sb + 1))) ∈ finalCtx Γ (lnQuantTail W T c n lp i sb) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ := hP.fset
  have hbp : termLen LAct (binNumeral lp) ≤ E := hP.eBnum le_self_add
  have hbp1 : termLen LAct (binNumeral (lp + 1)) ≤ E := hP.eBnum le_rfl
  have hbs : termLen LAct (binNumeral lp ^+ (𝟏 : V)) ≤ E := hP.eBnumSucc le_self_add
  have hoff : i + 1 + sb + 1 + 1 ≤ i + 5 * (lp + 1) + 2 :=
    calc i + 1 + sb + 1 + 1 = i + (sb + 1) + 2 := by ring
      _ ≤ i + 2 * lp + 2 := add_le_add (add_le_add (le_refl i) hsb) (le_refl 2)
      _ ≤ i + 2 * lp + 2 + (3 * lp + 5) := le_self_add
      _ = i + 5 * (lp + 1) + 2 := by ring
  have hfsb : termLen LAct (^&(i + sb) : V) ≤ E := hP.eFvar
    (calc i + sb + 1 ≤ i + sb + 1 + 2 := le_self_add
      _ = i + 1 + sb + 1 + 1 := by ring
      _ ≤ i + 5 * (lp + 1) + 2 := hoff)
  have hfsb1 : termLen LAct (^&(i + sb + 1) : V) ≤ E := hP.eFvar
    (calc i + sb + 1 + 1 ≤ i + sb + 1 + 1 + 1 := le_self_add
      _ = i + 1 + sb + 1 + 1 := by ring
      _ ≤ i + 5 * (lp + 1) + 2 := hoff)
  have hf1sb1 : termLen LAct (^&(i + 1 + sb + 1) : V) ≤ E := hP.eFvar hoff
  -- s₁ : formulaLenTotal [&(i + sb)]
  obtain ⟨ok₁, tag₁, cx₁⟩ := cok_formulaLenTotal htbl hC hWp hΓ (wp := ^&(i + sb)) (by simp) hfsb
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (lenFact (^&(0 : V)) (^&(i + sb + 1)))) (setShift LAct Γ) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hnd₁ : NoDrop' (?[mkStep W 155 ?[^&(i + sb)]] : V) := noDrop'_single_tag2 tag₁
  have hs₁ : shiftsV (?[mkStep W 155 ?[^&(i + sb)]] : V) = 1 := shiftsV_single_tag2 tag₁
  have hlen₁ : neg LAct (lenFact (^&(0 : V)) (^&(i + sb + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have hb₁ : neg LAct (lenFact (binNumeral lp) (^&(i + 1 + sb + 1))) ∈ Γ₁ := by
    have := lenFact_transport hnd₁ hb
    rwa [hs₁, finalCtx_single, cx₁] at this
  -- the node's shape facts after the shift
  have hshape : StepOK tbl E ((8 : ℕ) : V) Γ₁ (mkStep W c ?[cTV n, ^&(i + 1 + sb + 1), ^&(i + sb + 1), binNumeral lp, ^&0]) ∧
      ctxAfter Γ₁ (mkStep W c ?[cTV n, ^&(i + 1 + sb + 1), ^&(i + sb + 1), binNumeral lp, ^&0]) =
        insert (neg LAct (eqFactB (^&0) (binNumeral lp ^+ (𝟏 : V)))) Γ₁ := by
    rcases hD with ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · have hD₁ : DossF Wd Γ₁ n (^∀ p) (i + sb + 1) := by
        have := dossF_transport' hnd₁ hD
        rwa [hs₁, finalCtx_single, cx₁] at this
      obtain ⟨hall, _, hDp⟩ := dossF_all htbl hW hWd hp hD₁
      rw [show i + sb + 1 + 1 = i + 1 + sb + 1 by ring] at hall hDp
      have hpi : neg LAct (piFact (cTV n ^+ (𝟏 : V)) (^&(i + 1 + sb + 1))) ∈ Γ₁ := by
        rw [← cTV_succ]; exact dossF_pi htbl hW hWd hp hDp
      obtain ⟨ok, _, cx⟩ := cok_formulaLenAll htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hP.eCTVn (by simp) hf1sb1 (by simp) hfsb1
        (isSemiterm_binNumeral_LAct 0 _) hbp (by simp) hP.eFvar0 hpi hall hb₁ hlen₁
      exact ⟨ok, cx⟩
    · have hD₁ : DossF Wd Γ₁ n (^∃ p) (i + sb + 1) := by
        have := dossF_transport' hnd₁ hD
        rwa [hs₁, finalCtx_single, cx₁] at this
      obtain ⟨hexs, _, hDp⟩ := dossF_exs htbl hW hWd hp hD₁
      rw [show i + sb + 1 + 1 = i + 1 + sb + 1 by ring] at hexs hDp
      have hpi : neg LAct (piFact (cTV n ^+ (𝟏 : V)) (^&(i + 1 + sb + 1))) ∈ Γ₁ := by
        rw [← cTV_succ]; exact dossF_pi htbl hW hWd hp hDp
      obtain ⟨ok, _, cx⟩ := cok_formulaLenExs htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hP.eCTVn (by simp) hf1sb1 (by simp) hfsb1
        (isSemiterm_binNumeral_LAct 0 _) hbp (by simp) hP.eFvar0 hpi hexs hb₁ hlen₁
      exact ⟨ok, cx⟩
  obtain ⟨ok₂, cx₂⟩ := hshape
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (binNumeral lp ^+ (𝟏 : V)))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  have ok₃ : StepOK tbl E ((8 : ℕ) : V) Γ₂ (sLemma (succFact lp) (succCode T lp)) := stepOK_sLemma hΓ₂s (lemmaOK_succ htblN lp)
  have cx₃ := ctxAfter_sLemma Γ₂ (succFact lp) (succCode T lp)
  set Γ₃ := insert (neg LAct (succFact lp)) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  obtain ⟨ok₄, _, cx₄⟩ := cok_eqTrans htbl hC hWp hΓ₃s (by simp) hP.eFvar0 (isSemiterm_binNumeral_succ lp) hbs (isSemiterm_binNumeral_LAct 0 _) hbp1
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' mem_insert_self')
    (by rw [hΓ₃]; exact mem_insert_self')
  set Γ₄ := insert (neg LAct (eqFactB (^&0) (binNumeral (lp + 1)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  obtain ⟨ok₅, _, cx₅⟩ := cok_congLenNum htbl hC hWp hΓ₄s (by simp) hfsb1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hbp1
    (by rw [hΓ₄]; exact mem_insert_self')
    (by rw [hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hlen₁)))
  refine ⟨?_, ?_⟩
  · rw [lnQuantTail]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    exact listOK_single ok₅
  · rw [lnQuantTail, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄, finalCtx_single, cx₅]
    exact mem_insert_self'

set_option maxHeartbeats 2000000 in
/-- **The binary tail is applicable** (`and` at 149 via `dossF_and`, `or` at 150 via `dossF_or`). -/
lemma lnBinTail_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {n p q i E Γ : V} (hp : IsSemiformula LAct n p) (hq : IsSemiformula LAct n q)
    {c cq lp lq sq sp : V} (hcq : cq = descCountF Wd n q) (hlp : lp = formulaLen LAct p) (hlq : lq = formulaLen LAct q)
    (hcq_le : cq + 1 ≤ 2 * lq) (hsq : sq + 1 ≤ 2 * lq) (hsp : sp + 1 ≤ 2 * lp) (hP : LenPre (lp + lq + 1) n i E Γ)
    (hfq : neg LAct (lenFact (binNumeral lq) (^&(i + 1 + sq + sp))) ∈ Γ)
    (hfp : neg LAct (lenFact (binNumeral lp) (^&(i + cq + 1 + sq + sp))) ∈ Γ)
    (hD : (c = 149 ∧ DossF Wd Γ n (p ^⋏ q) (i + sq + sp)) ∨ (c = 150 ∧ DossF Wd Γ n (p ^⋎ q) (i + sq + sp))) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnBinTail W T c n cq lp lq i sq sp) ∧
    neg LAct (lenFact (binNumeral (lp + lq + 1)) (^&(i + (sq + sp) + 1))) ∈ finalCtx Γ (lnBinTail W T c n cq lp lq i sq sp) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ := hP.fset
  set S := sq + sp with hS
  have hDp : lp ≤ lp + lq + 1 := le_trans le_self_add le_self_add
  have hDq : lq ≤ lp + lq + 1 := le_trans le_add_self le_self_add
  have hDs : lp + lq ≤ lp + lq + 1 := le_self_add
  have hbp : termLen LAct (binNumeral lp) ≤ E := hP.eBnum hDp
  have hbq : termLen LAct (binNumeral lq) ≤ E := hP.eBnum hDq
  have hbs : termLen LAct (binNumeral (lp + lq)) ≤ E := hP.eBnum hDs
  have hbs1 : termLen LAct (binNumeral (lp + lq + 1)) ≤ E := hP.eBnum le_rfl
  have hbpq : termLen LAct (binNumeral lp ^+ binNumeral lq) ≤ E := hP.eBnumAdd hDp hDq
  have hbpq1 : termLen LAct (binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V)) ≤ E := hP.eBnumAddSucc hDp hDq
  have hbs' : termLen LAct (binNumeral (lp + lq) ^+ (𝟏 : V)) ≤ E := hP.eBnumSucc hDs
  have hSle : S + 2 ≤ 2 * lq + 2 * lp := by
    rw [hS]
    calc sq + sp + 2 = (sq + 1) + (sp + 1) := by ring
      _ ≤ 2 * lq + 2 * lp := add_le_add hsq hsp
  have hcqle : cq ≤ 2 * lq := le_trans le_self_add hcq_le
  have hoff : i + cq + 1 + S + 1 + 1 ≤ i + 5 * (lp + lq + 1) + 2 :=
    calc i + cq + 1 + S + 1 + 1 = i + cq + (S + 2) + 1 := by ring
      _ ≤ i + 2 * lq + (2 * lq + 2 * lp) + 1 := add_le_add (add_le_add (add_le_add (le_refl i) hcqle) hSle) (le_refl 1)
      _ = i + (4 * lq + 2 * lp + 1) := by ring
      _ ≤ i + (4 * lq + 2 * lp + 1 + (lq + 3 * lp + 6)) := add_le_add (le_refl i) le_self_add
      _ = i + 5 * (lp + lq + 1) + 2 := by ring
  have hfS : termLen LAct (^&(i + S) : V) ≤ E := hP.eFvar
    (calc i + S + 1 ≤ i + S + 1 + (cq + 1 + 1) := le_self_add
      _ = i + cq + 1 + S + 1 + 1 := by ring
      _ ≤ i + 5 * (lp + lq + 1) + 2 := hoff)
  have hfS1 : termLen LAct (^&(i + S + 1) : V) ≤ E := hP.eFvar
    (calc i + S + 1 + 1 ≤ i + S + 1 + 1 + (cq + 1) := le_self_add
      _ = i + cq + 1 + S + 1 + 1 := by ring
      _ ≤ i + 5 * (lp + lq + 1) + 2 := hoff)
  have hf1S1 : termLen LAct (^&(i + 1 + S + 1) : V) ≤ E := hP.eFvar
    (calc i + 1 + S + 1 + 1 ≤ i + 1 + S + 1 + 1 + cq := le_self_add
      _ = i + cq + 1 + S + 1 + 1 := by ring
      _ ≤ i + 5 * (lp + lq + 1) + 2 := hoff)
  have hfcq : termLen LAct (^&(i + cq + 1 + S + 1) : V) ≤ E := hP.eFvar hoff
  -- s₁ : formulaLenTotal [&(i + S)]
  obtain ⟨ok₁, tag₁, cx₁⟩ := cok_formulaLenTotal htbl hC hWp hΓ (wp := ^&(i + S)) (by simp) hfS
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (lenFact (^&(0 : V)) (^&(i + S + 1)))) (setShift LAct Γ) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hnd₁ : NoDrop' (?[mkStep W 155 ?[^&(i + S)]] : V) := noDrop'_single_tag2 tag₁
  have hs₁ : shiftsV (?[mkStep W 155 ?[^&(i + S)]] : V) = 1 := shiftsV_single_tag2 tag₁
  have hlen₁ : neg LAct (lenFact (^&(0 : V)) (^&(i + S + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have hfq₁ : neg LAct (lenFact (binNumeral lq) (^&(i + 1 + S + 1))) ∈ Γ₁ := by
    have := lenFact_transport hnd₁ hfq
    rwa [hs₁, finalCtx_single, cx₁, show i + 1 + sq + sp + 1 = i + 1 + S + 1 by rw [hS]; ring] at this
  have hfp₁ : neg LAct (lenFact (binNumeral lp) (^&(i + cq + 1 + S + 1))) ∈ Γ₁ := by
    have := lenFact_transport hnd₁ hfp
    rwa [hs₁, finalCtx_single, cx₁, show i + cq + 1 + sq + sp + 1 = i + cq + 1 + S + 1 by rw [hS]; ring] at this
  -- s₂ : the row at [cT n, &p, &q, &r, binNumeral lp, binNumeral lq, &0]
  have hshape : StepOK tbl E ((8 : ℕ) : V) Γ₁
        (mkStep W c ?[cTV n, ^&(i + cq + 1 + S + 1), ^&(i + 1 + S + 1), ^&(i + S + 1), binNumeral lp, binNumeral lq, ^&0]) ∧
      ctxAfter Γ₁ (mkStep W c ?[cTV n, ^&(i + cq + 1 + S + 1), ^&(i + 1 + S + 1), ^&(i + S + 1), binNumeral lp, binNumeral lq, ^&0]) =
        insert (neg LAct (eqFactB (^&0) (binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V)))) Γ₁ := by
    rcases hD with ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · have hD₁ : DossF Wd Γ₁ n (p ^⋏ q) (i + S + 1) := by
        have := dossF_transport' hnd₁ hD
        rwa [hs₁, finalCtx_single, cx₁, show i + sq + sp + 1 = i + S + 1 by rw [hS]; ring] at this
      obtain ⟨hand, _, hDq, hDp⟩ := dossF_and htbl hW hWd hp hq hD₁
      rw [← hcq] at hand hDp
      rw [show i + S + 1 + cq + 1 = i + cq + 1 + S + 1 by ring, show i + S + 1 + 1 = i + 1 + S + 1 by ring] at hand
      rw [show i + S + 1 + cq + 1 = i + cq + 1 + S + 1 by ring] at hDp
      rw [show i + S + 1 + 1 = i + 1 + S + 1 by ring] at hDq
      have hpip : neg LAct (piFact (cTV n) (^&(i + cq + 1 + S + 1))) ∈ Γ₁ := dossF_pi htbl hW hWd hp hDp
      have hpiq : neg LAct (piFact (cTV n) (^&(i + 1 + S + 1))) ∈ Γ₁ := dossF_pi htbl hW hWd hq hDq
      obtain ⟨ok, _, cx⟩ := cok_formulaLenAnd htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hP.eCTVn (by simp) hfcq (by simp) hf1S1
        (by simp) hfS1 (isSemiterm_binNumeral_LAct 0 _) hbp (isSemiterm_binNumeral_LAct 0 _) hbq (by simp) hP.eFvar0
        hpip hpiq hand hfp₁ hfq₁ hlen₁
      exact ⟨ok, cx⟩
    · have hD₁ : DossF Wd Γ₁ n (p ^⋎ q) (i + S + 1) := by
        have := dossF_transport' hnd₁ hD
        rwa [hs₁, finalCtx_single, cx₁, show i + sq + sp + 1 = i + S + 1 by rw [hS]; ring] at this
      obtain ⟨hor, _, hDq, hDp⟩ := dossF_or htbl hW hWd hp hq hD₁
      rw [← hcq] at hor hDp
      rw [show i + S + 1 + cq + 1 = i + cq + 1 + S + 1 by ring, show i + S + 1 + 1 = i + 1 + S + 1 by ring] at hor
      rw [show i + S + 1 + cq + 1 = i + cq + 1 + S + 1 by ring] at hDp
      rw [show i + S + 1 + 1 = i + 1 + S + 1 by ring] at hDq
      have hpip : neg LAct (piFact (cTV n) (^&(i + cq + 1 + S + 1))) ∈ Γ₁ := dossF_pi htbl hW hWd hp hDp
      have hpiq : neg LAct (piFact (cTV n) (^&(i + 1 + S + 1))) ∈ Γ₁ := dossF_pi htbl hW hWd hq hDq
      obtain ⟨ok, _, cx⟩ := cok_formulaLenOr htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hP.eCTVn (by simp) hfcq (by simp) hf1S1
        (by simp) hfS1 (isSemiterm_binNumeral_LAct 0 _) hbp (isSemiterm_binNumeral_LAct 0 _) hbq (by simp) hP.eFvar0
        hpip hpiq hor hfp₁ hfq₁ hlen₁
      exact ⟨ok, cx⟩
  obtain ⟨ok₂, cx₂⟩ := hshape
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V)))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  -- s₃ : addFact lp lq
  have ok₃ : StepOK tbl E ((8 : ℕ) : V) Γ₂ (sLemma (addFact lp lq) (addCode T lp lq)) := stepOK_sLemma hΓ₂s (lemmaOK_add htblN lp lq)
  have cx₃ := ctxAfter_sLemma Γ₂ (addFact lp lq) (addCode T lp lq)
  set Γ₃ := insert (neg LAct (addFact lp lq)) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  -- s₄ : congSucc [binNumeral lp + binNumeral lq, binNumeral (lp + lq)]
  obtain ⟨ok₄, _, cx₄⟩ := cok_congSucc htbl hC hWp hΓ₃s (isSemiterm_binNumeral_add lp lq) hbpq (isSemiterm_binNumeral_LAct 0 _) hbs
    (by rw [hΓ₃]; exact mem_insert_self')
  set Γ₄ := insert (neg LAct (eqFactB (binNumeral lp ^+ binNumeral lq ^+ (𝟏 : V)) (binNumeral (lp + lq) ^+ (𝟏 : V)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  -- s₅ : succFact (lp + lq)
  have ok₅ : StepOK tbl E ((8 : ℕ) : V) Γ₄ (sLemma (succFact (lp + lq)) (succCode T (lp + lq))) :=
    stepOK_sLemma hΓ₄s (lemmaOK_succ htblN (lp + lq))
  have cx₅ := ctxAfter_sLemma Γ₄ (succFact (lp + lq)) (succCode T (lp + lq))
  set Γ₅ := insert (neg LAct (succFact (lp + lq))) Γ₄ with hΓ₅
  have hΓ₅s : IsFormulaSet LAct Γ₅ := by rw [← cx₅]; exact isFormulaSet_ctxAfter 8 htbl ok₅
  -- s₆ : eqTrans [&0, binNumeral lp + binNumeral lq + 1, binNumeral (lp+lq) + 1]
  obtain ⟨ok₆, _, cx₆⟩ := cok_eqTrans htbl hC hWp hΓ₅s (by simp) hP.eFvar0 (isSemiterm_binNumeral_add_succ lp lq) hbpq1
    (isSemiterm_binNumeral_succ _) hbs'
    (by rw [hΓ₅, hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' mem_insert_self')))
    (by rw [hΓ₅, hΓ₄]; exact mem_insert_of_mem' mem_insert_self')
  set Γ₆ := insert (neg LAct (eqFactB (^&0) (binNumeral (lp + lq) ^+ (𝟏 : V)))) Γ₅ with hΓ₆
  have hΓ₆s : IsFormulaSet LAct Γ₆ := by rw [← cx₆]; exact isFormulaSet_ctxAfter 8 htbl ok₆
  -- s₇ : eqTrans [&0, binNumeral (lp+lq) + 1, binNumeral (lp+lq+1)]
  obtain ⟨ok₇, _, cx₇⟩ := cok_eqTrans htbl hC hWp hΓ₆s (by simp) hP.eFvar0 (isSemiterm_binNumeral_succ _) hbs' (isSemiterm_binNumeral_LAct 0 _) hbs1
    (by rw [hΓ₆]; exact mem_insert_self')
    (by rw [hΓ₆, hΓ₅]; exact mem_insert_of_mem' mem_insert_self')
  set Γ₇ := insert (neg LAct (eqFactB (^&0) (binNumeral (lp + lq + 1)))) Γ₆ with hΓ₇
  have hΓ₇s : IsFormulaSet LAct Γ₇ := by rw [← cx₇]; exact isFormulaSet_ctxAfter 8 htbl ok₇
  -- s₈ : congLenNum [&(i + S + 1), &0, binNumeral (lp+lq+1)]
  obtain ⟨ok₈, _, cx₈⟩ := cok_congLenNum htbl hC hWp hΓ₇s (by simp) hfS1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hbs1
    (by rw [hΓ₇]; exact mem_insert_self')
    (by rw [hΓ₇, hΓ₆, hΓ₅, hΓ₄, hΓ₃, hΓ₂]
        exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hlen₁))))))
  refine ⟨?_, ?_⟩
  · rw [lnBinTail]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    refine listOK_cons ok₅ ?_
    rw [cx₅]
    refine listOK_cons ok₆ ?_
    rw [cx₆]
    refine listOK_cons ok₇ ?_
    rw [cx₇]
    exact listOK_single ok₈
  · rw [lnBinTail, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄, finalCtx_cons, cx₅,
      finalCtx_cons, cx₆, finalCtx_cons, cx₇, finalCtx_single, cx₈]
    exact mem_insert_self'

set_option maxHeartbeats 2000000 in
/-- **The atom tail is applicable** (`rel` at 142 via `dossF_rel`, `nrel` at 143 via `dossF_nrel`). -/
lemma lnAtomTail_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {n k R v i E Γ : V} (hkR : LAct.IsRel k R) (hv : IsSemitermVec LAct k n v)
    {c σ sv : V} (hσ : σ = listSum (termLenVec LAct k v)) (hsv : sv ≤ 2 * σ) (hP : LenPre (σ + 1) n i E Γ)
    (hM : neg LAct (tlvFact (vRef 0 k) (cTV k) (vRef (i + 1 + sv) k)) ∈ Γ)
    (hSum : neg LAct (listSumFact (binNumeral σ) (vRef 0 k)) ∈ Γ)
    (hD : (c = 142 ∧ DossF Wd Γ n (^rel k R v) (i + sv)) ∨ (c = 143 ∧ DossF Wd Γ n (^nrel k R v) (i + sv))) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lnAtomTail W T c k R σ i sv) ∧
    neg LAct (lenFact (binNumeral (σ + 1)) (^&(i + sv + 1))) ∈ finalCtx Γ (lnAtomTail W T c k R σ i sv) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ := hP.fset
  have hbσ : termLen LAct (binNumeral σ) ≤ E := hP.eBnum le_self_add
  have hbσ1 : termLen LAct (binNumeral (σ + 1)) ≤ E := hP.eBnum le_rfl
  have hbs : termLen LAct (binNumeral σ ^+ (𝟏 : V)) ≤ E := hP.eBnumSucc le_self_add
  have hr1 : termLen LAct (vRef 1 k) ≤ E := termLen_vRef_le (le_trans (by norm_num) hP.eight)
  have hoff : i + 1 + sv + 1 + 1 ≤ i + 5 * (σ + 1) + 2 :=
    calc i + 1 + sv + 1 + 1 ≤ i + 1 + 2 * σ + 1 + 1 := add_le_add (add_le_add (add_le_add (le_refl _) hsv) (le_refl _)) (le_refl _)
      _ = i + (2 * σ + 3) := by ring
      _ ≤ i + (2 * σ + 3 + (3 * σ + 4)) := add_le_add (le_refl i) le_self_add
      _ = i + 5 * (σ + 1) + 2 := by ring
  have hrv : termLen LAct (vRef (i + 1 + sv + 1) k) ≤ E := hP.eVRef hoff
  have hfsv : termLen LAct (^&(i + sv) : V) ≤ E := hP.eFvar
    (calc i + sv + 1 ≤ i + sv + 1 + 2 := le_self_add
      _ = i + 1 + sv + 1 + 1 := by ring
      _ ≤ i + 5 * (σ + 1) + 2 := hoff)
  have hfsv1 : termLen LAct (^&(i + sv + 1) : V) ≤ E := hP.eFvar
    (calc i + sv + 1 + 1 ≤ i + sv + 1 + 1 + 1 := le_self_add
      _ = i + 1 + sv + 1 + 1 := by ring
      _ ≤ i + 5 * (σ + 1) + 2 := hoff)
  -- s₀ : the closed relation-symbol row
  have er₀ : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
  obtain ⟨ok₀, _, cx₀, hEk, hER⟩ := relConst_ok htbl hW rfl hkR hP.eight hΓ
  rw [← er₀] at ok₀ cx₀
  set Γ₀ := insert (neg LAct (isRelFact (cTV k) (cTV R))) Γ with hΓ₀
  have hΓ₀s : IsFormulaSet LAct Γ₀ := by rw [← cx₀]; exact isFormulaSet_ctxAfter 8 htbl ok₀
  -- s₁ : formulaLenTotal [&(i + sv)]
  obtain ⟨ok₁, tag₁, cx₁⟩ := cok_formulaLenTotal htbl hC hWp hΓ₀s (wp := ^&(i + sv)) (by simp) hfsv
  rw [termShift_fvar, Nat.cast_zero] at cx₁
  set Γ₁ := insert (neg LAct (lenFact (^&(0 : V)) (^&(i + sv + 1)))) (setShift LAct Γ₀) with hΓ₁
  have hΓ₁s : IsFormulaSet LAct Γ₁ := by rw [← cx₁]; exact isFormulaSet_ctxAfter 8 htbl ok₁
  have hnd₁ : NoDrop' (?[mkStep W 155 ?[^&(i + sv)]] : V) := noDrop'_single_tag2 tag₁
  have hs₁ : shiftsV (?[mkStep W 155 ?[^&(i + sv)]] : V) = 1 := shiftsV_single_tag2 tag₁
  have hlen₁ : neg LAct (lenFact (^&(0 : V)) (^&(i + sv + 1))) ∈ Γ₁ := by rw [hΓ₁]; exact mem_insert_self'
  have hM₁ : neg LAct (tlvFact (vRef 1 k) (cTV k) (vRef (i + 1 + sv + 1) k)) ∈ Γ₁ := by
    have := tlvFact_transport hnd₁ (mem_insert_of_mem' hM : _ ∈ Γ₀)
    rwa [hs₁, finalCtx_single, cx₁] at this
  have hSum₁ : neg LAct (listSumFact (binNumeral σ) (vRef 1 k)) ∈ Γ₁ := by
    have := listSumFact_transport hnd₁ (mem_insert_of_mem' hSum : _ ∈ Γ₀)
    rwa [hs₁, finalCtx_single, cx₁] at this
  have hisR₁ : neg LAct (isRelFact (cTV k) (cTV R)) ∈ Γ₁ := by
    have := mem_finalCtx_of_mem' hnd₁ (mem_insert_self' : _ ∈ Γ₀)
    rwa [finalCtx_single, cx₁, shiftIterV_neg (isFormula_isRelFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _)),
      shiftIterV_isRelFact (cTV_semiterm_LAct 0 _) (cTV_semiterm_LAct 0 _), termShiftIterV_cTV, termShiftIterV_cTV] at this
  have hshape : StepOK tbl E ((8 : ℕ) : V) Γ₁
        (mkStep W c ?[cTV k, cTV R, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0]) ∧
      ctxAfter Γ₁ (mkStep W c ?[cTV k, cTV R, vRef (i + 1 + sv + 1) k, ^&(i + sv + 1), vRef 1 k, binNumeral σ, ^&0]) =
        insert (neg LAct (eqFactB (^&0) (binNumeral σ ^+ (𝟏 : V)))) Γ₁ := by
    rcases hD with ⟨rfl, hD⟩ | ⟨rfl, hD⟩
    · have hD₁ : DossF Wd Γ₁ n (^rel k R v) (i + sv + 1) := by
        have := dossF_transport' hnd₁ (hD.mono (subset_insert' : Γ ⊆ Γ₀))
        rwa [hs₁, finalCtx_single, cx₁] at this
      obtain ⟨hrel, _, hutv, _⟩ := dossF_rel htbl hW hWd hkR hv hD₁
      rw [show i + sv + 1 + 1 = i + 1 + sv + 1 by ring] at hrel hutv
      obtain ⟨ok, _, cx⟩ := cok_formulaLenRelCert htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hEk (cTV_semiterm_LAct 0 _) hER
        (isSemiterm_vRef _ _) hrv (by simp) hfsv1 (isSemiterm_vRef _ _) hr1 (isSemiterm_binNumeral_LAct 0 _) hbσ (by simp) hP.eFvar0
        hisR₁ hutv hrel hM₁ hSum₁ hlen₁
      exact ⟨ok, cx⟩
    · have hD₁ : DossF Wd Γ₁ n (^nrel k R v) (i + sv + 1) := by
        have := dossF_transport' hnd₁ (hD.mono (subset_insert' : Γ ⊆ Γ₀))
        rwa [hs₁, finalCtx_single, cx₁] at this
      obtain ⟨hrel, _, hutv, _⟩ := dossF_nrel htbl hW hWd hkR hv hD₁
      rw [show i + sv + 1 + 1 = i + 1 + sv + 1 by ring] at hrel hutv
      obtain ⟨ok, _, cx⟩ := cok_formulaLenNRelCert htbl hC hWp hΓ₁s (cTV_semiterm_LAct 0 _) hEk (cTV_semiterm_LAct 0 _) hER
        (isSemiterm_vRef _ _) hrv (by simp) hfsv1 (isSemiterm_vRef _ _) hr1 (isSemiterm_binNumeral_LAct 0 _) hbσ (by simp) hP.eFvar0
        hisR₁ hutv hrel hM₁ hSum₁ hlen₁
      exact ⟨ok, cx⟩
  obtain ⟨ok₂, cx₂⟩ := hshape
  set Γ₂ := insert (neg LAct (eqFactB (^&0) (binNumeral σ ^+ (𝟏 : V)))) Γ₁ with hΓ₂
  have hΓ₂s : IsFormulaSet LAct Γ₂ := by rw [← cx₂]; exact isFormulaSet_ctxAfter 8 htbl ok₂
  have ok₃ : StepOK tbl E ((8 : ℕ) : V) Γ₂ (sLemma (succFact σ) (succCode T σ)) := stepOK_sLemma hΓ₂s (lemmaOK_succ htblN σ)
  have cx₃ := ctxAfter_sLemma Γ₂ (succFact σ) (succCode T σ)
  set Γ₃ := insert (neg LAct (succFact σ)) Γ₂ with hΓ₃
  have hΓ₃s : IsFormulaSet LAct Γ₃ := by rw [← cx₃]; exact isFormulaSet_ctxAfter 8 htbl ok₃
  obtain ⟨ok₄, _, cx₄⟩ := cok_eqTrans htbl hC hWp hΓ₃s (by simp) hP.eFvar0 (isSemiterm_binNumeral_succ σ) hbs (isSemiterm_binNumeral_LAct 0 _) hbσ1
    (by rw [hΓ₃, hΓ₂]; exact mem_insert_of_mem' mem_insert_self')
    (by rw [hΓ₃]; exact mem_insert_self')
  set Γ₄ := insert (neg LAct (eqFactB (^&0) (binNumeral (σ + 1)))) Γ₃ with hΓ₄
  have hΓ₄s : IsFormulaSet LAct Γ₄ := by rw [← cx₄]; exact isFormulaSet_ctxAfter 8 htbl ok₄
  obtain ⟨ok₅, _, cx₅⟩ := cok_congLenNum htbl hC hWp hΓ₄s (by simp) hfsv1 (by simp) hP.eFvar0 (isSemiterm_binNumeral_LAct 0 _) hbσ1
    (by rw [hΓ₄]; exact mem_insert_self')
    (by rw [hΓ₄, hΓ₃, hΓ₂]; exact mem_insert_of_mem' (mem_insert_of_mem' (mem_insert_of_mem' hlen₁)))
  refine ⟨?_, ?_⟩
  · rw [lnAtomTail]
    refine listOK_cons ok₀ ?_
    rw [cx₀]
    refine listOK_cons ok₁ ?_
    rw [cx₁]
    refine listOK_cons ok₂ ?_
    rw [cx₂]
    refine listOK_cons ok₃ ?_
    rw [cx₃]
    refine listOK_cons ok₄ ?_
    rw [cx₄]
    exact listOK_single ok₅
  · rw [lnAtomTail, finalCtx_cons, cx₀, finalCtx_cons, cx₁, finalCtx_cons, cx₂, finalCtx_cons, cx₃, finalCtx_cons, cx₄,
      finalCtx_single, cx₅]
    exact mem_insert_self'

/-- The formula-level invariant. -/
def FLenOK (tbl Wd W T n r : V) : Prop :=
  ∀ i y E Γ : V, LenFGraph W T n r i y → LenPre (formulaLen LAct r) n i E Γ → DossF Wd Γ n r i →
    LenPost tbl E Γ y (lenFact (binNumeral (formulaLen LAct r)) (^&(i + shiftsV y)))

set_option maxHeartbeats 4000000 in
/-- **The formula length lists are applicable.** -/
theorem lenFGraph_ok {tbl N N' B' Wd W T : V} (htbl : TableOK tbl N) (hC : CertTable tbl) (htblN : NumTableOK T N' B')
    (hWd : Wd = walkPieces) (hWp : W = certPieces) : ∀ {n r : V}, IsSemiformula LAct n r → FLenOK tbl Wd W T n r := by
  have hW : WalkTable tbl := hC.walkTable
  intro n r
  apply IsSemiformula.pi1_structural_induction (P := fun n r ↦ FLenOK tbl Wd W T n r)
  · unfold FLenOK LenFGraph; definability
  · -- rel
    intro n k R v hkR hv i y E Γ hy hP hD
    rw [LenFGraph.rel_iff.mp hy, (lnAtomSteps_struct hWp (Or.inl rfl) T k R _ i _ _
      (lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)).1).2]
    rw [formulaLen_rel hkR hv.isUTerm] at hP ⊢
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨_, hrest⟩ := lenVGraph_ok_aux htbl hC htblN hWd hWp n (rel_arity_le_two hkR) hv
      (fun a ha ↦ lenTGraph_ok htbl hC htblN hWd hWp n _ (hv.nth ha)) k le_rfl
    rw [htl] at hrest
    obtain ⟨_, _, _, hDv⟩ := dossF_rel htbl hW hWd hkR hv hD
    set σ := listSum (termLenVec LAct k v) with hσ
    have hPv : LenPreV σ n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left le_self_add zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * σ + 3 = i + 5 * σ + 4 by ring))
         (le_trans (add_le_add (le_refl (i + 5 * σ)) (by norm_num : (4 : V) ≤ 7)) (le_of_eq (by ring) |>.trans hP.2.1)),
       hP.fset⟩
    obtain ⟨okV, hM, hSum⟩ := hrest (i + 1) _ E Γ (lenV_graph hv le_rfl) hPv hDv
    obtain ⟨hndV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hsV
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ (lenV W T n k v k (i + 1))) := finalCtx_isFormulaSet 8 htbl hP.fset okV
    have hD₁ : DossF Wd (finalCtx Γ (lenV W T n k v k (i + 1))) n (^rel k R v) (i + shiftsV (lenV W T n k v k (i + 1))) :=
      dossF_transport' hndV hD
    obtain ⟨okTail, hres⟩ := lnAtomTail_ok htbl hC htblN hWd hWp hkR hv rfl hsV (hP.ctx hΓ₁) hM hSum (Or.inl ⟨rfl, hD₁⟩)
    refine ⟨by rw [lnAtomSteps_eq]; exact listOK_appendV okV okTail, ?_⟩
    rw [lnAtomSteps_eq, finalCtx_appendV, ← add_assoc]
    exact hres
  · -- nrel
    intro n k R v hkR hv i y E Γ hy hP hD
    rw [LenFGraph.nrel_iff.mp hy, (lnAtomSteps_struct hWp (Or.inr rfl) T k R _ i _ _
      (lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)).1).2]
    rw [formulaLen_nrel hkR hv.isUTerm] at hP ⊢
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    obtain ⟨_, hrest⟩ := lenVGraph_ok_aux htbl hC htblN hWd hWp n (rel_arity_le_two hkR) hv
      (fun a ha ↦ lenTGraph_ok htbl hC htblN hWd hWp n _ (hv.nth ha)) k le_rfl
    rw [htl] at hrest
    obtain ⟨_, _, _, hDv⟩ := dossF_nrel htbl hW hWd hkR hv hD
    set σ := listSum (termLenVec LAct k v) with hσ
    have hPv : LenPreV σ n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left le_self_add zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * σ + 3 = i + 5 * σ + 4 by ring))
         (le_trans (add_le_add (le_refl (i + 5 * σ)) (by norm_num : (4 : V) ≤ 7)) (le_of_eq (by ring) |>.trans hP.2.1)),
       hP.fset⟩
    obtain ⟨okV, hM, hSum⟩ := hrest (i + 1) _ E Γ (lenV_graph hv le_rfl) hPv hDv
    obtain ⟨hndV, hsV⟩ := lenVGraph_noDrop_shifts hWp T n hv k le_rfl (i + 1) _ (lenV_graph hv le_rfl)
    rw [htl] at hsV
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ (lenV W T n k v k (i + 1))) := finalCtx_isFormulaSet 8 htbl hP.fset okV
    have hD₁ : DossF Wd (finalCtx Γ (lenV W T n k v k (i + 1))) n (^nrel k R v) (i + shiftsV (lenV W T n k v k (i + 1))) :=
      dossF_transport' hndV hD
    obtain ⟨okTail, hres⟩ := lnAtomTail_ok htbl hC htblN hWd hWp hkR hv rfl hsV (hP.ctx hΓ₁) hM hSum (Or.inr ⟨rfl, hD₁⟩)
    refine ⟨by rw [lnAtomSteps_eq]; exact listOK_appendV okV okTail, ?_⟩
    rw [lnAtomSteps_eq, finalCtx_appendV, ← add_assoc]
    exact hres
  · -- verum
    intro n i y E Γ hy hP hD
    rw [LenFGraph.verum_iff.mp hy, (lnConstSteps_struct hWp (Or.inl rfl) i).2]
    rw [formulaLen_verum] at hP ⊢
    obtain ⟨hf, _⟩ := dossF_verum htbl hW hWd hD
    exact lnConstSteps_ok htbl hC hWp hP (Or.inl ⟨rfl, verumFact_setShift hf⟩)
  · -- falsum
    intro n i y E Γ hy hP hD
    rw [LenFGraph.falsum_iff.mp hy, (lnConstSteps_struct hWp (Or.inr rfl) i).2]
    rw [formulaLen_falsum] at hP ⊢
    obtain ⟨hf, _⟩ := dossF_falsum htbl hW hWd hD
    exact lnConstSteps_ok htbl hC hWp hP (Or.inr ⟨rfl, falsumFact_setShift hf⟩)
  · -- and
    intro n p q hp hq ihp ihq i y E Γ hy hP hD
    unfold FLenOK at ihp ihq
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.and_iff.mp hy
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hP ⊢
    set cq := descCountF W n q with hcq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    have hcq : cq = descCountF Wd n q := by rw [hcq', hWp, hWd]; exact descCountF_certPieces hq
    have hcq_le : cq + 1 ≤ 2 * lq := by rw [hcq]; exact descCountF_walk_le htbl hW hWd hq
    obtain ⟨hndq, hsq⟩ := lenFGraph_noDrop_shifts hWp T hq (i + 1) yq hyq
    obtain ⟨hndp, hsp⟩ := lenFGraph_noDrop_shifts hWp T hp _ yp hyp
    obtain ⟨_, _, hDq, hDp⟩ := dossF_and htbl hW hWd hp hq hD
    rw [← hcq] at hDp
    have hlqD : lq ≤ lp + lq + 1 := le_trans le_add_self le_self_add
    have hlpD : lp ≤ lp + lq + 1 := le_trans le_self_add le_self_add
    -- q's list at i + 1
    have h5q : 5 * lq + 1 ≤ 5 * (lp + lq + 1) := by
      rw [show 5 * (lp + lq + 1) = 5 * lq + 1 + (5 * lp + 4) by ring]; exact le_self_add
    have hPq : LenPre lq n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left hlqD zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * lq + 2 = i + (5 * lq + 1) + 2 by ring))
         (le_trans (add_le_add (add_le_add (le_refl i) h5q) (le_refl 2)) hP.2.1),
       hP.fset⟩
    obtain ⟨okq, hfq⟩ := ihq (i + 1) yq E Γ hyq hPq hDq
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yq) := finalCtx_isFormulaSet 8 htbl hP.fset okq
    -- p's list at i + cq + 1 + shiftsV yq
    have hDp₁ : DossF Wd (finalCtx Γ yq) n p (i + cq + 1 + shiftsV yq) := dossF_transport' hndq hDp
    have h4q : cq + 1 + shiftsV yq + 1 ≤ 4 * lq := by
      calc cq + 1 + shiftsV yq + 1 = (cq + 1) + (shiftsV yq + 1) := by ring
        _ ≤ 2 * lq + 2 * lq := add_le_add hcq_le hsq
        _ = 4 * lq := by ring
    have hPp : LenPre lp n (i + cq + 1 + shiftsV yq) E (finalCtx Γ yq) :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left hlpD zero_le)) (le_refl 8)) hP.1,
       (calc i + cq + 1 + shiftsV yq + 5 * lp + 2 = i + (cq + 1 + shiftsV yq) + 5 * lp + 2 := by ring
          _ ≤ i + 4 * lq + 5 * lp + 2 :=
              add_le_add (add_le_add (add_le_add (le_refl i) (le_trans le_self_add h4q)) (le_refl (5 * lp))) (le_refl (2 : V))
          _ ≤ i + 4 * lq + 5 * lp + 2 + (lq + 5) := le_self_add
          _ = i + 5 * (lp + lq + 1) + 2 := by ring
          _ ≤ E := hP.2.1),
       hΓ₁⟩
    obtain ⟨okp, hfp⟩ := ihp _ yp E _ hyp hPp hDp₁
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yq) yp) := finalCtx_isFormulaSet 8 htbl hΓ₁ okp
    have hfq₂ : neg LAct (lenFact (binNumeral lq) (^&(i + 1 + shiftsV yq + shiftsV yp))) ∈ finalCtx (finalCtx Γ yq) yp :=
      lenFact_transport hndp hfq
    have hD₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) n (p ^⋏ q) (i + shiftsV yq + shiftsV yp) :=
      dossF_transport' hndp (dossF_transport' hndq hD)
    obtain ⟨okTail, hres⟩ := lnBinTail_ok htbl hC htblN hWd hWp hp hq hcq hlp hlq hcq_le hsq hsp (hP.ctx hΓ₂) hfq₂ hfp
      (Or.inl ⟨rfl, hD₂⟩)
    obtain ⟨_, hsh⟩ := lnBinSteps_struct hWp (Or.inl rfl) T n cq lp lq i (shiftsV yq) (shiftsV yp) yq yp hndq hndp
    refine ⟨by rw [lnBinSteps_eq]; exact listOK_appendV okq (listOK_appendV okp okTail), ?_⟩
    rw [hsh, lnBinSteps_eq, finalCtx_appendV, finalCtx_appendV,
      show i + (shiftsV yq + (shiftsV yp + 1)) = i + (shiftsV yq + shiftsV yp) + 1 by ring]
    exact hres
  · -- or
    intro n p q hp hq ihp ihq i y E Γ hy hP hD
    unfold FLenOK at ihp ihq
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.or_iff.mp hy
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hP ⊢
    set cq := descCountF W n q with hcq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    have hcq : cq = descCountF Wd n q := by rw [hcq', hWp, hWd]; exact descCountF_certPieces hq
    have hcq_le : cq + 1 ≤ 2 * lq := by rw [hcq]; exact descCountF_walk_le htbl hW hWd hq
    obtain ⟨hndq, hsq⟩ := lenFGraph_noDrop_shifts hWp T hq (i + 1) yq hyq
    obtain ⟨hndp, hsp⟩ := lenFGraph_noDrop_shifts hWp T hp _ yp hyp
    obtain ⟨_, _, hDq, hDp⟩ := dossF_or htbl hW hWd hp hq hD
    rw [← hcq] at hDp
    have hlqD : lq ≤ lp + lq + 1 := le_trans le_add_self le_self_add
    have hlpD : lp ≤ lp + lq + 1 := le_trans le_self_add le_self_add
    have h5q : 5 * lq + 1 ≤ 5 * (lp + lq + 1) := by
      rw [show 5 * (lp + lq + 1) = 5 * lq + 1 + (5 * lp + 4) by ring]; exact le_self_add
    have hPq : LenPre lq n (i + 1) E Γ :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left hlqD zero_le)) (le_refl 8)) hP.1,
       le_trans (le_of_eq (show i + 1 + 5 * lq + 2 = i + (5 * lq + 1) + 2 by ring))
         (le_trans (add_le_add (add_le_add (le_refl i) h5q) (le_refl 2)) hP.2.1),
       hP.fset⟩
    obtain ⟨okq, hfq⟩ := ihq (i + 1) yq E Γ hyq hPq hDq
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yq) := finalCtx_isFormulaSet 8 htbl hP.fset okq
    have hDp₁ : DossF Wd (finalCtx Γ yq) n p (i + cq + 1 + shiftsV yq) := dossF_transport' hndq hDp
    have h4q : cq + 1 + shiftsV yq + 1 ≤ 4 * lq := by
      calc cq + 1 + shiftsV yq + 1 = (cq + 1) + (shiftsV yq + 1) := by ring
        _ ≤ 2 * lq + 2 * lq := add_le_add hcq_le hsq
        _ = 4 * lq := by ring
    have hPp : LenPre lp n (i + cq + 1 + shiftsV yq) E (finalCtx Γ yq) :=
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (mul_le_mul_of_nonneg_left hlpD zero_le)) (le_refl 8)) hP.1,
       (calc i + cq + 1 + shiftsV yq + 5 * lp + 2 = i + (cq + 1 + shiftsV yq) + 5 * lp + 2 := by ring
          _ ≤ i + 4 * lq + 5 * lp + 2 :=
              add_le_add (add_le_add (add_le_add (le_refl i) (le_trans le_self_add h4q)) (le_refl (5 * lp))) (le_refl (2 : V))
          _ ≤ i + 4 * lq + 5 * lp + 2 + (lq + 5) := le_self_add
          _ = i + 5 * (lp + lq + 1) + 2 := by ring
          _ ≤ E := hP.2.1),
       hΓ₁⟩
    obtain ⟨okp, hfp⟩ := ihp _ yp E _ hyp hPp hDp₁
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yq) yp) := finalCtx_isFormulaSet 8 htbl hΓ₁ okp
    have hfq₂ : neg LAct (lenFact (binNumeral lq) (^&(i + 1 + shiftsV yq + shiftsV yp))) ∈ finalCtx (finalCtx Γ yq) yp :=
      lenFact_transport hndp hfq
    have hD₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) n (p ^⋎ q) (i + shiftsV yq + shiftsV yp) :=
      dossF_transport' hndp (dossF_transport' hndq hD)
    obtain ⟨okTail, hres⟩ := lnBinTail_ok htbl hC htblN hWd hWp hp hq hcq hlp hlq hcq_le hsq hsp (hP.ctx hΓ₂) hfq₂ hfp
      (Or.inr ⟨rfl, hD₂⟩)
    obtain ⟨_, hsh⟩ := lnBinSteps_struct hWp (Or.inr rfl) T n cq lp lq i (shiftsV yq) (shiftsV yp) yq yp hndq hndp
    refine ⟨by rw [lnBinSteps_eq]; exact listOK_appendV okq (listOK_appendV okp okTail), ?_⟩
    rw [hsh, lnBinSteps_eq, finalCtx_appendV, finalCtx_appendV,
      show i + (shiftsV yq + (shiftsV yp + 1)) = i + (shiftsV yq + shiftsV yp) + 1 by ring]
    exact hres
  · -- all
    intro n p hp ih i y E Γ hy hP hD
    unfold FLenOK at ih
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.all_iff.mp hy
    rw [formulaLen_all hp.isUFormula] at hP ⊢
    set lp := formulaLen LAct p with hlp
    obtain ⟨hndb, hsb⟩ := lenFGraph_noDrop_shifts hWp T hp (i + 1) yb hyb
    obtain ⟨_, _, hDb⟩ := dossF_all htbl hW hWd hp hD
    have hPb : LenPre lp (n + 1) (i + 1) E Γ :=
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 13 * lp + 8 = 2 * n + (13 * lp + 2) + 8 by ring))
         (le_trans (add_le_add (add_le_add (le_refl (2 * n)) (by rw [show 13 * (lp + 1) = 13 * lp + 2 + 11 by ring]; exact le_self_add))
           (le_refl 8)) hP.1),
       le_trans (le_of_eq (show i + 1 + 5 * lp + 2 = i + (5 * lp + 1) + 2 by ring))
         (le_trans (add_le_add (add_le_add (le_refl i) (by rw [show 5 * (lp + 1) = 5 * lp + 1 + 4 by ring]; exact le_self_add))
           (le_refl 2)) hP.2.1),
       hP.fset⟩
    obtain ⟨okb, hfb⟩ := ih (i + 1) yb E Γ hyb hPb hDb
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yb) := finalCtx_isFormulaSet 8 htbl hP.fset okb
    obtain ⟨okTail, hres⟩ := lnQuantTail_ok htbl hC htblN hWd hWp hp hlp hsb (hP.ctx hΓ₁) hfb
      (Or.inl ⟨rfl, dossF_transport' hndb hD⟩)
    obtain ⟨_, hsh⟩ := lnQuantSteps_struct hWp (Or.inl rfl) T n lp i (shiftsV yb) yb hndb
    refine ⟨by rw [lnQuantSteps_eq]; exact listOK_appendV okb okTail, ?_⟩
    rw [hsh, lnQuantSteps_eq, finalCtx_appendV, ← add_assoc]
    exact hres
  · -- exs
    intro n p hp ih i y E Γ hy hP hD
    unfold FLenOK at ih
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.exs_iff.mp hy
    rw [formulaLen_exs hp.isUFormula] at hP ⊢
    set lp := formulaLen LAct p with hlp
    obtain ⟨hndb, hsb⟩ := lenFGraph_noDrop_shifts hWp T hp (i + 1) yb hyb
    obtain ⟨_, _, hDb⟩ := dossF_exs htbl hW hWd hp hD
    have hPb : LenPre lp (n + 1) (i + 1) E Γ :=
      ⟨le_trans (le_of_eq (show 2 * (n + 1) + 13 * lp + 8 = 2 * n + (13 * lp + 2) + 8 by ring))
         (le_trans (add_le_add (add_le_add (le_refl (2 * n)) (by rw [show 13 * (lp + 1) = 13 * lp + 2 + 11 by ring]; exact le_self_add))
           (le_refl 8)) hP.1),
       le_trans (le_of_eq (show i + 1 + 5 * lp + 2 = i + (5 * lp + 1) + 2 by ring))
         (le_trans (add_le_add (add_le_add (le_refl i) (by rw [show 5 * (lp + 1) = 5 * lp + 1 + 4 by ring]; exact le_self_add))
           (le_refl 2)) hP.2.1),
       hP.fset⟩
    obtain ⟨okb, hfb⟩ := ih (i + 1) yb E Γ hyb hPb hDb
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yb) := finalCtx_isFormulaSet 8 htbl hP.fset okb
    obtain ⟨okTail, hres⟩ := lnQuantTail_ok htbl hC htblN hWd hWp hp hlp hsb (hP.ctx hΓ₁) hfb
      (Or.inr ⟨rfl, dossF_transport' hndb hD⟩)
    obtain ⟨_, hsh⟩ := lnQuantSteps_struct hWp (Or.inr rfl) T n lp i (shiftsV yb) yb hndb
    refine ⟨by rw [lnQuantSteps_eq]; exact listOK_appendV okb okTail, ?_⟩
    rw [hsh, lnQuantSteps_eq, finalCtx_appendV, ← add_assoc]
    exact hres

/-- **`lenSteps` is applicable and leaves the exact length** (§3.6 "lengths"): with `r`'s walk dossier at
offset `i` in a formula-set context whose cap `E` bounds the arity part (`2n + 13|r| + 8`) and the offset part
(`i + 5|r| + 2`), the list is `ListOK` at cap 8, cut-admitting (`NoDrop'`, tags 0/2/7 only), introduces
`shiftsV + 1 ≤ 2|r|` eigenvariables (one per node — NOT shift-free, the offsets move), has at most `14|r|`
steps, and leaves `lenFact (binNumeral |r|) &(i + shifts)` — the numeral length in the graph position — in its
final context. -/
theorem lenSteps_ok {tbl N N' B' Wd W T n r i E Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (htblN : NumTableOK T N' B') (hWd : Wd = walkPieces) (hWp : W = certPieces) (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 13 * formulaLen LAct r + 8 ≤ E) (hEi : i + 5 * formulaLen LAct r + 2 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hD : DossF Wd Γ n r i) :
    ListOK tbl E ((8 : ℕ) : V) Γ (lenSteps W T n r i) ∧ NoDrop' (lenSteps W T n r i) ∧
    shiftsV (lenSteps W T n r i) + 1 ≤ 2 * formulaLen LAct r ∧ len (lenSteps W T n r i) ≤ 14 * formulaLen LAct r ∧
    neg LAct (lenFact (binNumeral (formulaLen LAct r)) (^&(i + shiftsV (lenSteps W T n r i)))) ∈ finalCtx Γ (lenSteps W T n r i) := by
  have h := lenFGraph_ok htbl hC htblN hWd hWp hr
  unfold FLenOK at h
  obtain ⟨hok, hf⟩ := h i _ E Γ (lenSteps_graph hr) ⟨hE, hEi, hΓ⟩ hD
  obtain ⟨hnd, hs, hl⟩ := lenSteps_struct hWp T hr i
  exact ⟨hok, hnd, hs, hl, hf⟩

end lenFOK

/-! ### 5.9 The size discipline and the cost of `lenSteps` -/

section lenCost

/-- `SizeOK` is Δ₁ (needed as a Π₁ induction motive below). -/
instance stepSizeOK_definable : 𝚫₁-Relation₃ (StepSizeOK : V → V → V → Prop) := by
  unfold StepSizeOK sGoalS sGoalU sLemA sLemD sTag; definability
instance sizeOK_definable : 𝚫₁-Relation₃ (SizeOK : V → V → V → Prop) := by
  unfold SizeOK; definability

/-- The uniform size bounds of the closed `sLemma` facts at arguments `≤ L`: `Q = B'·cTE L` on the
formulas, `D = (L + 1)(‖L‖ + 2)·nodeCost N' B' (cTE L)` on the derivations. -/
noncomputable def lenQ (B' L : V) : V := B' * cTE L
noncomputable def lenD (N' B' L : V) : V := (L + 1) * (‖L‖ + 2) * nodeCost N' B' (cTE L)

lemma NumTableOK.peq {tbl N B : V} (h : NumTableOK tbl N B) : formulaLen LAct (Peq : V) ≤ B := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPeq, -, -, -⟩ := h
  exact hPeq

lemma succ_fits {T N' B' L z : V} (htblN : NumTableOK T N' B') (hz : z ≤ L) :
    formulaLen LAct (succFact z) ≤ lenQ B' L ∧ proofLen TAct (succCode T z) ≤ lenD N' B' L := by
  have hz1 : ‖z + 1‖ ≤ ‖L + 1‖ := length_monotone (add_le_add hz (le_refl (1 : V)))
  have hE : 6 * ‖z + 1‖ + 3 ≤ cTE L := by
    unfold cTE
    calc 6 * ‖z + 1‖ + 3 ≤ 12 * ‖L + 1‖ + 5 :=
          add_le_add (le_trans (mul_le_mul_of_nonneg_left hz1 zero_le) (mul_le_mul_of_nonneg_right (by norm_num) zero_le)) (by norm_num)
      _ ≤ 2 * L + 12 * ‖L + 1‖ + 5 := by rw [add_assoc]; exact le_add_self
  refine ⟨formulaLen_succFact_le htblN.peq hE, ?_⟩
  refine le_trans (proofLen_succCode_le htblN z) ?_
  unfold lenD
  calc (‖z‖ + 1) * nodeCost N' B' (6 * ‖z + 1‖ + 3)
      ≤ (L + 1) * nodeCost N' B' (cTE L) :=
        mul_le_mul (add_le_add (le_trans (length_le z) hz) (le_refl 1)) (nodeCost_mono hE) zero_le zero_le
    _ = (L + 1) * 1 * nodeCost N' B' (cTE L) := by ring
    _ ≤ (L + 1) * (‖L‖ + 2) * nodeCost N' B' (cTE L) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_trans (by norm_num) le_add_self) zero_le) zero_le

lemma add_fits {T N' B' L a b : V} (htblN : NumTableOK T N' B') (hab : a + b ≤ L) :
    formulaLen LAct (addFact a b) ≤ lenQ B' L ∧ proofLen TAct (addCode T a b) ≤ lenD N' B' L := by
  have hab' : ‖a + b‖ ≤ ‖L‖ := length_monotone hab
  have hE : 12 * ‖a + b‖ + 3 ≤ cTE L := by
    unfold cTE
    calc 12 * ‖a + b‖ + 3 ≤ 12 * ‖L + 1‖ + 5 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_trans hab' (length_monotone le_self_add)) zero_le) (by norm_num)
      _ ≤ 2 * L + 12 * ‖L + 1‖ + 5 := by rw [add_assoc]; exact le_add_self
  refine ⟨formulaLen_addFact_le htblN.peq hE, ?_⟩
  refine le_trans (proofLen_addCode_le htblN a b) ?_
  unfold lenD
  exact mul_le_mul (mul_le_mul (add_le_add (le_trans (length_le a) (le_trans le_self_add hab)) (le_refl 1))
    (add_le_add hab' (le_refl 2)) zero_le zero_le) (nodeCost_mono hE) zero_le zero_le

lemma cTEq_fits {T N' B' L z : V} (htblN : NumTableOK T N' B') (hz : z ≤ L) :
    formulaLen LAct (cTEqFact z) ≤ lenQ B' L ∧ proofLen TAct (cTEqCode T z) ≤ lenD N' B' L := by
  refine ⟨le_trans (formulaLen_cTEqFact_le htblN.peq) (mul_le_mul_of_nonneg_left (cTE_mono hz) zero_le), ?_⟩
  refine le_trans (proofLen_cTEqCode_le htblN z) ?_
  unfold lenD
  exact mul_le_mul (mul_le_mul (add_le_add hz (le_refl 1)) (add_le_add (length_monotone hz) (le_refl 2)) zero_le zero_le)
    (nodeCost_mono (cTE_mono hz)) zero_le zero_le

/-! The lists are size-disciplined at `(lenQ B' L, lenD N' B' L)` whenever their numeral arguments are `≤ L`. -/

lemma sizeOK_lnLeafSteps {W T N' B' L c z i : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (hc : c = 153 ∨ c = 154)
    (hz : z + 1 ≤ L) : SizeOK (lenQ B' L) (lenD N' B' L) (lnLeafSteps W T c z i) := by
  obtain ⟨hA, hd⟩ := cTEq_fits (B' := B') htblN hz
  exact sizeOK_cons (stepSizeOK_horn2 (ctag_termLenTotal hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_lnLeafRow hWp hc _))
    (sizeOK_cons (stepSizeOK_sLemma hA hd) (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _))
    (sizeOK_single (stepSizeOK_horn0 (ctag_congTLenNum hWp _))))))
lemma sizeOK_lnNilSteps {W N' B' L : V} (hWp : W = certPieces) : SizeOK (lenQ B' L) (lenD N' B' L) (lnNilSteps W) :=
  sizeOK_cons (stepSizeOK_horn0 (ctag_termLenVecNil hWp _)) (sizeOK_single (stepSizeOK_horn0 (ctag_listSumNil hWp _)))
lemma sizeOK_lnAdjTail {W T N' B' L n m ct lt σ' i st sv : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B')
    (hs : lt + σ' ≤ L) : SizeOK (lenQ B' L) (lenD N' B' L) (lnAdjTail W T n m ct lt σ' i st sv) := by
  obtain ⟨hA, hd⟩ := add_fits (B' := B') htblN hs
  exact sizeOK_cons (stepSizeOK_horn2 (ctag_cert17 hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_cert38 hWp _))
    (sizeOK_cons (stepSizeOK_horn0 (ctag_cert39 hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_termLenVecAdj hWp _))
    (sizeOK_cons (stepSizeOK_sLemma hA hd) (sizeOK_single (stepSizeOK_horn0 (ctag_listSumAdjI hWp _)))))))
lemma sizeOK_lnFuncTail {W T N' B' L k f σ i sv : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (hσ : σ ≤ L) :
    SizeOK (lenQ B' L) (lenD N' B' L) (lnFuncTail W T k f σ i sv) := by
  obtain ⟨hA, hd⟩ := succ_fits (B' := B') htblN hσ
  exact sizeOK_cons (stepSizeOK_horn0 (ctag_certFuncRow hWp _ _ _)) (sizeOK_cons (stepSizeOK_horn2 (ctag_termLenTotal hWp _))
    (sizeOK_cons (stepSizeOK_horn0 (ctag_termLenFuncCert hWp _)) (sizeOK_cons (stepSizeOK_sLemma hA hd)
    (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _)) (sizeOK_single (stepSizeOK_horn0 (ctag_congTLenNum hWp _)))))))
lemma sizeOK_lnConstSteps {W N' B' L c i : V} (hWp : W = certPieces) (hc : c = 147 ∨ c = 148) :
    SizeOK (lenQ B' L) (lenD N' B' L) (lnConstSteps W c i) :=
  sizeOK_cons (stepSizeOK_horn2 (ctag_formulaLenTotal hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_lnConstRow hWp hc _))
    (sizeOK_single (stepSizeOK_horn0 (ctag_congLenNum hWp _))))
lemma sizeOK_lnQuantTail {W T N' B' L c n lp i sb : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (hc : c = 151 ∨ c = 152)
    (hlp : lp ≤ L) : SizeOK (lenQ B' L) (lenD N' B' L) (lnQuantTail W T c n lp i sb) := by
  obtain ⟨hA, hd⟩ := succ_fits (B' := B') htblN hlp
  exact sizeOK_cons (stepSizeOK_horn2 (ctag_formulaLenTotal hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_lnQuantRow hWp hc _))
    (sizeOK_cons (stepSizeOK_sLemma hA hd) (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _))
    (sizeOK_single (stepSizeOK_horn0 (ctag_congLenNum hWp _))))))
lemma sizeOK_lnBinTail {W T N' B' L c n cq lp lq i sq sp : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B')
    (hc : c = 149 ∨ c = 150) (hs : lp + lq ≤ L) : SizeOK (lenQ B' L) (lenD N' B' L) (lnBinTail W T c n cq lp lq i sq sp) := by
  obtain ⟨hA₁, hd₁⟩ := add_fits (B' := B') htblN hs
  obtain ⟨hA₂, hd₂⟩ := succ_fits (B' := B') htblN hs
  exact sizeOK_cons (stepSizeOK_horn2 (ctag_formulaLenTotal hWp _)) (sizeOK_cons (stepSizeOK_horn0 (ctag_lnBinRow hWp hc _))
    (sizeOK_cons (stepSizeOK_sLemma hA₁ hd₁) (sizeOK_cons (stepSizeOK_horn0 (ctag_congSucc hWp _))
    (sizeOK_cons (stepSizeOK_sLemma hA₂ hd₂) (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _))
    (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _)) (sizeOK_single (stepSizeOK_horn0 (ctag_congLenNum hWp _)))))))))
lemma sizeOK_lnAtomTail {W T N' B' L c k R σ i sv : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (hc : c = 142 ∨ c = 143)
    (hσ : σ ≤ L) : SizeOK (lenQ B' L) (lenD N' B' L) (lnAtomTail W T c k R σ i sv) := by
  obtain ⟨hA, hd⟩ := succ_fits (B' := B') htblN hσ
  exact sizeOK_cons (stepSizeOK_horn0 (ctag_certRelRow hWp _ _)) (sizeOK_cons (stepSizeOK_horn2 (ctag_formulaLenTotal hWp _))
    (sizeOK_cons (stepSizeOK_horn0 (ctag_lnAtomRow hWp hc _)) (sizeOK_cons (stepSizeOK_sLemma hA hd)
    (sizeOK_cons (stepSizeOK_horn0 (ctag_eqTrans hWp _)) (sizeOK_single (stepSizeOK_horn0 (ctag_congLenNum hWp _)))))))

set_option maxHeartbeats 2000000 in
/-- The term/vector lists are size-disciplined at any `L ≥ |t|` (`≥ Σ` at the vector level). -/
lemma lenTGraph_sizeOK {W T N' B' : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (n L : V) :
    ∀ t, IsSemiterm LAct n t → termLen LAct t ≤ L → ∀ i y : V, LenTGraph W T n t i y → SizeOK (lenQ B' L) (lenD N' B' L) y := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [LenTGraph]; definability
  · intro z _ hL i y hy
    rw [LenTGraph.bvar_iff.mp hy]; rw [termLen_bvar] at hL
    exact sizeOK_lnLeafSteps hWp htblN (Or.inl rfl) hL
  · intro a hL i y hy
    rw [LenTGraph.fvar_iff.mp hy]; rw [termLen_fvar] at hL
    exact sizeOK_lnLeafSteps hWp htblN (Or.inr rfl) hL
  · intro k f v hkf hv ih hL i y hy
    have hvlen : len v = k := hv.lh
    have key : ∀ m ≤ k, IsUTermVec LAct m (takeLast v m) ∧ (listSum (termLenVec LAct m (takeLast v m)) ≤ L →
        ∀ i z : V, LenVGraph W T n k v m i z → SizeOK (lenQ B' L) (lenD N' B' L) z) := by
      intro m
      induction m using ISigma1.pi1_succ_induction with
      | hP => simp only [LenVGraph]; definability
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        intro _ i z hz
        rw [LenVGraph.zero_iff.mp hz]
        exact sizeOK_lnNilSteps hWp
      | succ m ihm =>
        intro hm
        have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
        obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
        have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        intro hL i z hz
        rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hL
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
        have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
          nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt hyv ⊢
        rw [lnAdjSteps_eq]
        exact sizeOK_appendV (ih _ hlt (le_trans le_self_add hL) (i + 1) yt hyt)
          (sizeOK_appendV (hrest (le_trans le_add_self hL) _ yv hyv) (sizeOK_lnAdjTail hWp htblN hL))
    obtain ⟨yv, _, hyv, rfl⟩ := LenTGraph.func_iff.mp hy
    have htl : takeLast v k = v := by rw [← hvlen]; exact takeLast_len_self v
    obtain ⟨_, hrest⟩ := key k le_rfl
    rw [htl] at hrest
    rw [termLen_func hkf hv.isUTerm] at hL
    rw [lnFuncSteps_eq]
    exact sizeOK_appendV (hrest (le_trans le_self_add hL) (i + 1) yv hyv) (sizeOK_lnFuncTail hWp htblN (le_trans le_self_add hL))

lemma lenVGraph_sizeOK {W T N' B' : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (n L : V) {k v : V}
    (hv : IsSemitermVec LAct k n v) : ∀ m ≤ k, listSum (termLenVec LAct m (takeLast v m)) ≤ L →
      ∀ i z : V, LenVGraph W T n k v m i z → SizeOK (lenQ B' L) (lenD N' B' L) z := by
  have hvlen : len v = k := hv.lh
  intro m
  induction m using ISigma1.pi1_succ_induction with
  | hP => simp only [LenVGraph]; definability
  | zero =>
    intro _ _ i z hz
    rw [LenVGraph.zero_iff.mp hz]
    exact sizeOK_lnNilSteps hWp
  | succ m ihm =>
    intro hm hL i z hz
    have hjk : m < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m) hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m + 1)] := hv.nth hlt
    have hU : IsUTermVec LAct m (takeLast v m) := (lenVGraph_len W T n hv m (le_trans le_self_add hm)).1
    have htake : takeLast v (m + 1) = v.[k - (m + 1)] ∷ takeLast v m := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin] at hL
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := LenVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m = v.[k - (m + 1)] :=
      nthFromEnd_eq (a := k - (m + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt hyv ⊢
    rw [lnAdjSteps_eq]
    exact sizeOK_appendV (lenTGraph_sizeOK hWp htblN n L _ ht (le_trans le_self_add hL) (i + 1) yt hyt)
      (sizeOK_appendV (ihm (le_trans le_self_add hm) (le_trans le_add_self hL) _ yv hyv) (sizeOK_lnAdjTail hWp htblN hL))

set_option maxHeartbeats 2000000 in
/-- The formula lists are size-disciplined at any `L ≥ |r|`. -/
lemma lenFGraph_sizeOK {W T N' B' : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (L : V) :
    ∀ {n r : V}, IsSemiformula LAct n r → formulaLen LAct r ≤ L →
      ∀ i y : V, LenFGraph W T n r i y → SizeOK (lenQ B' L) (lenD N' B' L) y := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ formulaLen LAct r ≤ L → ∀ i y : V, LenFGraph W T n r i y → SizeOK (lenQ B' L) (lenD N' B' L) y)
  · simp only [LenFGraph]; definability
  · intro n k R v hkR hv hL i y hy
    rw [LenFGraph.rel_iff.mp hy, lnAtomSteps_eq]
    rw [formulaLen_rel hkR hv.isUTerm] at hL
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := lenVGraph_sizeOK hWp htblN n L hv k le_rfl
    rw [htl] at hV
    exact sizeOK_appendV (hV (le_trans le_self_add hL) (i + 1) _ (lenV_graph hv le_rfl))
      (sizeOK_lnAtomTail hWp htblN (Or.inl rfl) (le_trans le_self_add hL))
  · intro n k R v hkR hv hL i y hy
    rw [LenFGraph.nrel_iff.mp hy, lnAtomSteps_eq]
    rw [formulaLen_nrel hkR hv.isUTerm] at hL
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hV := lenVGraph_sizeOK hWp htblN n L hv k le_rfl
    rw [htl] at hV
    exact sizeOK_appendV (hV (le_trans le_self_add hL) (i + 1) _ (lenV_graph hv le_rfl))
      (sizeOK_lnAtomTail hWp htblN (Or.inr rfl) (le_trans le_self_add hL))
  · intro n _ i y hy
    rw [LenFGraph.verum_iff.mp hy]; exact sizeOK_lnConstSteps hWp (Or.inl rfl)
  · intro n _ i y hy
    rw [LenFGraph.falsum_iff.mp hy]; exact sizeOK_lnConstSteps hWp (Or.inr rfl)
  · intro n p q hp hq ihp ihq hL i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.and_iff.mp hy
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hL
    rw [lnBinSteps_eq]
    exact sizeOK_appendV (ihq (le_trans (le_trans le_add_self le_self_add) hL) _ _ hyq)
      (sizeOK_appendV (ihp (le_trans (le_trans le_self_add le_self_add) hL) _ _ hyp)
        (sizeOK_lnBinTail hWp htblN (Or.inl rfl) (le_trans le_self_add hL)))
  · intro n p q hp hq ihp ihq hL i y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := LenFGraph.or_iff.mp hy
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hL
    rw [lnBinSteps_eq]
    exact sizeOK_appendV (ihq (le_trans (le_trans le_add_self le_self_add) hL) _ _ hyq)
      (sizeOK_appendV (ihp (le_trans (le_trans le_self_add le_self_add) hL) _ _ hyp)
        (sizeOK_lnBinTail hWp htblN (Or.inr rfl) (le_trans le_self_add hL)))
  · intro n p hp ih hL i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.all_iff.mp hy
    rw [formulaLen_all hp.isUFormula] at hL
    rw [lnQuantSteps_eq]
    exact sizeOK_appendV (ih (le_trans le_self_add hL) _ _ hyb) (sizeOK_lnQuantTail hWp htblN (Or.inl rfl) (le_trans le_self_add hL))
  · intro n p hp ih hL i y hy
    obtain ⟨yb, _, hyb, rfl⟩ := LenFGraph.exs_iff.mp hy
    rw [formulaLen_exs hp.isUFormula] at hL
    rw [lnQuantSteps_eq]
    exact sizeOK_appendV (ih (le_trans le_self_add hL) _ _ hyb) (sizeOK_lnQuantTail hWp htblN (Or.inr rfl) (le_trans le_self_add hL))

theorem sizeOK_lenSteps {W T N' B' n r i : V} (hWp : W = certPieces) (htblN : NumTableOK T N' B') (hr : IsSemiformula LAct n r) :
    SizeOK (lenQ B' (formulaLen LAct r)) (lenD N' B' (formulaLen LAct r)) (lenSteps W T n r i) :=
  lenFGraph_sizeOK hWp htblN _ hr le_rfl i _ (lenSteps_graph hr)

lemma ctxBoundG_mono_len {G Γ L L' : V} (h : L ≤ L') : ctxBoundG G Γ L ≤ ctxBoundG G Γ L' := by
  unfold ctxBoundG
  exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right h zero_le))
    (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul h h zero_le zero_le) h) zero_le)

/-- **The cost of `lenSteps`**: `14|r|` size-disciplined steps at cap 8 — `Frag1`'s `costSum_le_of_sizeOK` at
`L = 14|r|`, `Q = B'·cTE |r|` (the closed numeral facts), `D = (|r| + 1)(‖|r|‖ + 2)·nodeCost N' B' (cTE |r|)`
(their derivations, cubic in `‖|r|‖` per `NumSteps`). -/
theorem costSum_lenSteps_le {tbl N N' B' B Wd W T n r i E Γ : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (htblN : NumTableOK T N' B') (hWd : Wd = walkPieces) (hWp : W = certPieces)
    (hBt : ∀ j < len tbl, formulaLen LAct (rowB tbl.[j]) ≤ B) (hr : IsSemiformula LAct n r)
    (hE : 2 * n + 13 * formulaLen LAct r + 8 ≤ E) (hEi : i + 5 * formulaLen LAct r + 2 ≤ E) (hΓ : IsFormulaSet LAct Γ)
    (hD : DossF Wd Γ n r i) :
    costSum N E Γ (lenSteps W T n r i) ≤
      14 * formulaLen LAct r * (costK N E B 8 (lenQ B' (formulaLen LAct r)) (lenD N' B' (formulaLen LAct r)) +
        (3 * ((8 : ℕ) : V) + 11) * (ctxBoundG (growK B E (lenQ B' (formulaLen LAct r))) Γ (14 * formulaLen LAct r) +
          (fvOccS LAct Γ + 14 * formulaLen LAct r * growK B E (lenQ B' (formulaLen LAct r))))) := by
  have hE1 : (1 : V) ≤ E := le_trans (by norm_num) (le_trans le_add_self hE)
  obtain ⟨hok, _, _, hl, _⟩ := lenSteps_ok htbl hC htblN hWd hWp hr hE hEi hΓ hD
  have hsz := sizeOK_lenSteps (B' := B') hWp htblN hr (i := i)
  refine le_trans (costSum_le_of_sizeOK 8 hE1 htbl hBt hok hsz) ?_
  refine mul_le_mul hl ?_ zero_le zero_le
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (ctxBoundG_mono_len hl)
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl zero_le))) zero_le)

end lenCost

/-! ### 4.8 Status of `certSubst` / `certFree` (2026-09-14, after Part 5 — `lenSteps` DONE, see §5.0–5.9)

**`lenSteps` LANDED** (Part 5): the term/vector fixpoint `LenT` (`lenT`/`lenV`) and the formula fixpoint
`LenF` (`lenSteps W T n r i`, `T` the `NumSteps` table), NOT shift-free — one `formulaLenTotal`/`termLenTotal`
eigenvariable per node and one `adjoinTotal` per vector entry, `shiftsV + 1 ≤ 2|r|`, `len ≤ 14|r|` — with
`lenSteps_ok` (`ListOK` at cap 8, `NoDrop'`, `lenFact (binNumeral |r|) &(i + shiftsV (lenSteps …))` in the final
context; the numeral in the GRAPH position, which `sequentLenInsertLe`/`proofLenExs` consume; the offsets move, so
the consumer reads the root at `&(i + shiftsV …)`) and `costSum_lenSteps_le` (`Frag1`'s size discipline at
`Q = B'·cTE |r|`, `D = (|r| + 1)(‖|r|‖ + 2)·nodeCost N' B' (cTE |r|)`, `14|r|` steps — cubic in `‖|r|‖`).
The rows §4.7 asked for were APPENDED (index-stable): `congAdd` (cIdx 183, `x = x' → y = y' → x + y = x' + y'`),
`congSucc` (184, the one the binary node uses — `congAdd` at the closed `𝟏` would need the closed-constant
witness), and `listSumAdjI` (185, `listSumDef s M → adjoinDef M' l M → l + s = s' → listSumDef s' M'`: the
table's `listSumAdj` has all three `listSumDef` facts as ANTECEDENTS, so no `listSumDef s' M'` was derivable
for a non-empty `M'` — the atom case needed the intro form, at NUMERAL sums via `addFact`).

**`certSubst w` / `certFree` — NOT started (budget).** §4.7's three obstacles stand; what Part 5 now
provides towards them: (1) the template for a NON-shift-free pass whose offsets move with `shiftsV`
(`LenT`/`LenF`: sub-call offsets `i + … + shiftsV yq` in the blueprint, existence through `shiftsV_le_len`
+ the `W`-free length bounds, the `_ok` by `dossF_transport'` over `NoDrop'` lists and the per-fact
`*_transport` lemmas of §5.7) — exactly the discipline `certSubst`'s `qVec` totality steps need; (2) the
`congAdj` row (182) for the bvar leaf's parent-vector repair. Still to design: the `w`/`wt` parameter slot in
a sibling fixpoint, the image offset increment `descCountT (termSubst wv t)` per node, and `certFree` as
`substsSubsts1` + `freeCert` on top of `certSubst` at `qVec (fvar 0)` (`DESIGN_fragments` §4.5 item 2).
-/

/-! ### 4.9 Status of `certSubst` / `certFree` (2026-09-15, after Part 6 — BOTH LANDED, see §6.0–6.6)

**`certSubst` LANDED** (Part 6): the `nth` chain `NthC` (`nthChainL W m w s j d off`, §6.0), the two-mode
term/vector pass `SubT` (`subT`/`subV`, §6.1; mode 0 = substitution by the walked vector `w` — the bvar leaf
reads `w.[z]` through the chain (row 168 `termSubstBvarCert`), re-walks it in mode 1 against the image and
identifies by the new row `congTSubstL` (cIdx 186, `e' = e → tsG e w t → tsG e' w t`); mode 1 = the bound
shift), shift-free and Horn-only, `len + 4 ≤ 12|t|(S + 1)`, applicable at cap 9 (`subTGraph_ok`/`subVGraph_ok`,
§6.2); the formula pass `SubF` (§6.3, `certSubst W Wd n m w iw r i j`, `Wd` the walk pieces as a SECOND
parameter): NOT shift-free — at every quantifier the `qVec w` vector is WALKED (`qWalkP`, `π₁` eigenvariables,
`≤ 2·listSum (termLenVec (n+1) (qVec w))`) and the vector pass re-runs in mode 1 for `qVecCert` (176); so
`shiftsV ≤ 2Q·|r|` for `Q` a bound on the sums of the iterated `qVecIterV w e`, `e ≤ |r|`, and
`len ≤ sfK L Q · |r|` for `L` a bound on those walks' lengths (`len_subFGraph_le`; existence along `qVecIterV`
by the budget maximum `exists_qBound`). `subFGraph_ok` (§6.5: cap 9, `NoDrop`, Horn-only, the root fact
`substFact &(j+σ) ⟨w⟩(iw+σ) &(i+σ)` at the moved offsets, `σ = shiftsV`), `certSubst_ok` (the Part-5 shape),
`costSum_certSubst_le` (Frag1's `costSum_le_of_sizeOK 9` at `Q = D = 0` — Horn-only lists are trivially
size-disciplined, `sizeOK_of_hornOnly`).

**`certFree` LANDED** (§6.6): `certFree W Wd p ip isp ifp` = the walk of the singleton vector `fvec = ⟨&0⟩`
(`freeWalk`, `freeCw = π₁` eigenvariables, `≤ 2`) ++ `certSubst` of `shift p` by `fvec` (shifts `freeS`) ++ the
shift-free `certShift W 1 p` ++ rows 166 (`substsSubsts1`) and 165 (`freeCert`); `certFree_ok` reads
`freeFact &(ifp + σ) &(ip + σ)`, `σ = freeCw Wd + freeS … ≤ 2 + 2Q·|shift p|`, `len ≤ 14 + sfK L Q·|shift p| +
12|p| + 2`; `costSum_certFree_le`. Its caps are stated through `SubFPre E Q 1 0 fvec (shift p) (isp+2) (ifp+2) 0 Γ`
(with `|subst fvec (shift p)| = |free p|` DEFINITIONALLY — `free = substs1 &0 ∘ shift`, `substs1 t = subst ?[t]`)
plus the shift pass's caps after the moves.

**Traps recorded.** (1) `definability` cannot compose 9-ary functions: `certSubst_definable` is usable only
through `certSubstDef`; `freeS`/`certFree` have NO `DefinableFunction` instance (∃-wrap `SubFGraph` in a
blueprint instead). (2) A Π₁ motive with SIX hypotheses + `SubFPost` (5 conjuncts) hits an aesop internal error
("goal … was not normalised") — package the hypotheses (`SubFHyp`) to keep the goal count down. (3) The mode-1
vector pass runs on a vector that is NOT `IsSemitermVec n m w` (it is `IsSemitermVec n (m+1)`), so every
`SubT` lemma's vector hypothesis is `μ = 0 → IsSemitermVec LAct n m w`. (4) `formulaLen (shift p) = |p| + fvOccF p`
(`formulaLen_shift_eq`), not `|p|` — `certFree`'s bounds are stated in `|shift p|` and `|p|` separately.
-/

/-! ## Part 6 — `certSubst`: the certified substitution (§3.6 "substs")

### 6.0 The `nth` chain: `nthFact &e ⟨v⟩ (cT d)` for the entry `d` of a walked (sub-)vector

The walk leaves adjoin facts only (`adjF &off &(off+1) ⟨tail⟩`, `dossV_succ`); the substitution rows
need `nthFact e w z` (`termSubstBvarCert`). The chain descends `d` adjoins from the sub-vector at
`&off` (the last `j` entries of `w`, its head `w.[s]`) to the entry, reads `nthAdjoinZero` there and
climbs back with `nthAdjoinSucc`, deriving `nthFact &e &off (cT d)` for `e` the walk offset of the
entry `w.[s + d]`. A fixpoint on `⟪s, j, d, off, e, y⟫` (parameters `W`, the entries' arity `m`, the
vector `w`): the sub-call is the DEEPER level `(s + 1, j − 1, d − 1, off + 1 + descCountT w.[s])`,
the offsets computed by addition only (no subtraction anywhere in the blueprint). -/

section nthChainBuilders

/-- The zero step at the sub-vector `&off` with tail `⟨tail⟩ = vRef (off + 1 + c) j'`:
`nthAdjoinZero [⟨tail⟩, &(off+1), &off]` → `nthFact &(off+1) &off 𝟎`. -/
noncomputable def ncZeroSteps (W c off j' : V) : V :=
  ?[mkStep W 179 ?[vRef (off + 1 + c) j', ^&(off + 1), ^&off]]

noncomputable def ncZeroStepsDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y W c off j'. ∃ r, !vRefDef r (off + 1 + c) j' ∧ ∃ f₁, !qqFvarDef f₁ (off + 1) ∧ ∃ f₀, !qqFvarDef f₀ off ∧
    ∃ e₀, !mkVec₂Def e₀ f₁ f₀ ∧ ∃ e, !adjoinDef e r e₀ ∧ ∃ s, !mkStepDef s W 179 e ∧ !mkVec₁Def y s”

instance ncZeroSteps_defined : 𝚺₁-Function₄ (ncZeroSteps : V → V → V → V → V) via ncZeroStepsDef := .mk
  fun v ↦ by simp [ncZeroStepsDef, ncZeroSteps, numeral_eq_natCast, vRef_defined.iff, mkStep_defined.iff]

/-- The climbing step at the sub-vector `&off` after the deeper chain `y'`:
`nthAdjoinSucc [cT d', ⟨tail⟩, &(off+1), &off, &e]` → `nthFact &e &off (cT d' + 1)`. -/
noncomputable def ncSuccSteps (W c off j' d' e y' : V) : V :=
  appendV y' ?[mkStep W 180 ?[cTV d', vRef (off + 1 + c) j', ^&(off + 1), ^&off, ^&e]]

noncomputable def ncSuccStepsDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W c off j' d' e y'. ∃ cd, !cTVGraph cd d' ∧ ∃ r, !vRefDef r (off + 1 + c) j' ∧ ∃ f₁, !qqFvarDef f₁ (off + 1) ∧
    ∃ f₀, !qqFvarDef f₀ off ∧ ∃ fe, !qqFvarDef fe e ∧
    ∃ e₀, !mkVec₂Def e₀ f₀ fe ∧ ∃ e₁, !adjoinDef e₁ f₁ e₀ ∧ ∃ e₂, !adjoinDef e₂ r e₁ ∧ ∃ ev, !adjoinDef ev cd e₂ ∧
    ∃ s, !mkStepDef s W 180 ev ∧ ∃ l, !mkVec₁Def l s ∧ !appendVDef y y' l”

instance ncSuccSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ ncSuccSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) ncSuccStepsDef := .mk
  fun v ↦ by
    simp [ncSuccStepsDef, ncSuccSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff,
      appendV_defined.iff]

lemma len_ncZeroSteps (W c off j' : V) : len (ncZeroSteps W c off j') = 1 := by simp [ncZeroSteps]
lemma len_ncSuccSteps (W c off j' d' e y' : V) : len (ncSuccSteps W c off j' d' e y') = len y' + 1 := by
  rw [ncSuccSteps, len_appendV, len_adjoin, len_nil, zero_add]

end nthChainBuilders

namespace NthC

/-- The cases on the unpacked tuple. -/
def Cases (W m w : V) (C : Set V) (s j d off e y : V) : Prop :=
  (d = 0 ∧ ∃ j' < j, j = j' + 1 ∧ e = off + 1 ∧ y = ncZeroSteps W (descCountT W m w.[s]) off j') ∨
  (∃ d' < d, d = d' + 1 ∧ ∃ j' < j, j = j' + 1 ∧ ∃ y' ≤ y,
    ⟪s + 1, j', d', off + 1 + descCountT W m w.[s], e, y'⟫ ∈ C ∧
    y = ncSuccSteps W (descCountT W m w.[s]) off j' d' e y')

def Phi (W m w : V) (C : Set V) (pr : V) : Prop :=
  ∃ s ≤ pr, ∃ q₁ ≤ pr, pr = ⟪s, q₁⟫ ∧ ∃ j ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪j, q₂⟫ ∧ ∃ d ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪d, q₃⟫ ∧
  ∃ off ≤ q₃, ∃ q₄ ≤ q₃, q₃ = ⟪off, q₄⟫ ∧ ∃ e ≤ q₄, ∃ y ≤ q₄, q₄ = ⟪e, y⟫ ∧ Cases W m w C s j d off e y

lemma phi_unpack (W m w : V) (C : Set V) (pr : V) :
    Phi W m w C pr ↔ ∃ s j d off e y, pr = ⟪s, j, d, off, e, y⟫ ∧ Cases W m w C s j d off e y := by
  constructor
  · rintro ⟨s, _, q₁, _, rfl, j, _, q₂, _, rfl, d, _, q₃, _, rfl, off, _, q₄, _, rfl, e, _, y, _, rfl, h⟩
    exact ⟨s, j, d, off, e, y, rfl, h⟩
  · rintro ⟨s, j, d, off, e, y, rfl, h⟩
    exact ⟨s, le_pair_left _ _, _, le_pair_right _ _, rfl, j, le_pair_left _ _, _, le_pair_right _ _, rfl,
      d, le_pair_left _ _, _, le_pair_right _ _, rfl, off, le_pair_left _ _, _, le_pair_right _ _, rfl,
      e, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W m w : V} {C : Set V} {s j d off e y : V} (h : Cases W m w C s j d off e y) :
    Phi W m w C ⟪s, j, d, off, e, y⟫ := (phi_unpack W m w C _).mpr ⟨s, j, d, off, e, y, rfl, h⟩

lemma cases_of_phi {W m w : V} {C : Set V} {s j d off e y : V} (h : Phi W m w C ⟪s, j, d, off, e, y⟫) :
    Cases W m w C s j d off e y := by
  obtain ⟨s', j', d', off', e', y', h₁, h⟩ := (phi_unpack W m w C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at h₁
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₁
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 3 := ⟨.mkDelta
  (.mkSigma “pr C W m w.
    ∃ s <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr s q₁ ∧ ∃ j <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ j q₂ ∧ ∃ d <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ d q₃ ∧
    ∃ off <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ off q₄ ∧ ∃ e <⁺ q₄, ∃ y <⁺ q₄, !pairDef q₄ e y ∧
    ∃ t, !nthDef t w s ∧ ∃ c, !descCountTDef c W m t ∧
    ( (d = 0 ∧ ∃ j' < j, j = j' + 1 ∧ e = off + 1 ∧ ∃ z, !ncZeroStepsDef z W c off j' ∧ y = z) ∨
      (∃ d' < d, d = d' + 1 ∧ ∃ j' < j, j = j' + 1 ∧ ∃ y' <⁺ y,
        ∃ p₄, !pairDef p₄ e y' ∧ ∃ p₃, !pairDef p₃ (off + 1 + c) p₄ ∧ ∃ p₂, !pairDef p₂ d' p₃ ∧ ∃ p₁, !pairDef p₁ j' p₂ ∧
        :⟪s + 1, p₁⟫:∈ C ∧ ∃ z, !ncSuccStepsDef z W c off j' d' e y' ∧ y = z) )”)
  (.mkPi “pr C W m w.
    ∃ s <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr s q₁ ∧ ∃ j <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ j q₂ ∧ ∃ d <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ d q₃ ∧
    ∃ off <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ off q₄ ∧ ∃ e <⁺ q₄, ∃ y <⁺ q₄, !pairDef q₄ e y ∧
    ∀ t, !nthDef t w s → ∀ c, !descCountTDef c W m t →
    ( (d = 0 ∧ ∃ j' < j, j = j' + 1 ∧ e = off + 1 ∧ ∀ z, !ncZeroStepsDef z W c off j' → y = z) ∨
      (∃ d' < d, d = d' + 1 ∧ ∃ j' < j, j = j' + 1 ∧ ∃ y' <⁺ y,
        ∀ p₄, !pairDef p₄ e y' → ∀ p₃, !pairDef p₃ (off + 1 + c) p₄ → ∀ p₂, !pairDef p₂ d' p₃ → ∀ p₁, !pairDef p₁ j' p₂ →
        :⟪s + 1, p₁⟫:∈ C ∧ ∀ z, !ncSuccStepsDef z W c off j' d' e y' → y = z) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0) (v 1) (v 2)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, nth_defined.iff, descCountT_defined.iff, ncZeroSteps_defined.iff, ncSuccSteps_defined.iff,
        numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, nth_defined.iff, descCountT_defined.iff, ncZeroSteps_defined.iff,
        ncSuccSteps_defined.iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC v pr h
    change Phi (v 0) (v 1) (v 2) C pr at h
    change Phi (v 0) (v 1) (v 2) C' pr
    rw [phi_unpack] at h ⊢
    obtain ⟨s, j, d, off, e, y, rfl, h⟩ := h
    refine ⟨s, j, d, off, e, y, rfl, ?_⟩
    rcases h with h | ⟨d', hd', rfl, j', hj', rfl, y', hy', h₁, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨d', hd', rfl, j', hj', rfl, y', hy', hC h₁, rfl⟩

instance : construction.Finite V where
  finite := by
    intro C v pr h
    change Phi (v 0) (v 1) (v 2) C pr at h
    change ∃ m, Phi (v 0) (v 1) (v 2) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨s, j, d, off, e, y, rfl, h⟩ := h
    rcases h with h | ⟨d', hd', hd, j', hj', hj, y', hy', h₁, hy⟩
    · exact ⟨0, s, j, d, off, e, y, rfl, Or.inl h⟩
    · exact ⟨⟪s + 1, j', d', off + 1 + descCountT (v 0) (v 1) (v 2).[s], e, y'⟫ + 1, s, j, d, off, e, y, rfl,
        Or.inr ⟨d', hd', hd, j', hj', hj, y', hy', ⟨h₁, lt_add_one _⟩, hy⟩⟩

lemma phi_iff (W m w : V) (C : Set V) (s j d off e y : V) :
    Phi W m w C ⟪s, j, d, off, e, y⟫ ↔
    ( (d = 0 ∧ ∃ j', j = j' + 1 ∧ e = off + 1 ∧ y = ncZeroSteps W (descCountT W m w.[s]) off j') ∨
      (∃ d' j' y', d = d' + 1 ∧ j = j' + 1 ∧ y' ≤ y ∧
        ⟪s + 1, j', d', off + 1 + descCountT W m w.[s], e, y'⟫ ∈ C ∧
        y = ncSuccSteps W (descCountT W m w.[s]) off j' d' e y') ) := by
  rw [show Phi W m w C ⟪s, j, d, off, e, y⟫ ↔ Cases W m w C s j d off e y from ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨rfl, j', _, rfl, rfl, rfl⟩ | ⟨d', _, rfl, j', _, rfl, y', hy', h₁, rfl⟩)
    · exact Or.inl ⟨rfl, j', rfl, rfl, rfl⟩
    · exact Or.inr ⟨d', j', y', rfl, rfl, hy', h₁, rfl⟩
  · rintro (⟨rfl, j', rfl, rfl, rfl⟩ | ⟨d', j', y', rfl, rfl, hy', h₁, rfl⟩)
    · exact Or.inl ⟨rfl, j', lt_add_one _, rfl, rfl, rfl⟩
    · exact Or.inr ⟨d', lt_add_one _, rfl, j', lt_add_one _, rfl, y', hy', h₁, rfl⟩

end NthC

def NthCPacked (W m w pr : V) : Prop := NthC.construction.Fixpoint ![W, m, w] pr
/-- `NthCGraph W m w s j d off e y`: from the sub-vector at `&off` (the last `j` entries of `w`, head `w.[s]`),
the chain `y` derives `nthFact &e &off (cT d)`, `e` the walk offset of the entry `w.[s + d]`. -/
def NthCGraph (W m w s j d off e y : V) : Prop := NthCPacked W m w ⟪s, j, d, off, e, y⟫

noncomputable def nthCPackedDef : 𝚺₁.Semisentence 4 := .mkSigma “W m w pr. !NthC.blueprint.fixpointDef pr W m w”

instance nthCPacked_defined : 𝚺₁-Relation₄ (NthCPacked : V → V → V → V → Prop) via nthCPackedDef := .mk
  fun v ↦ by
    simp only [nthCPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [NthC.construction.eval_fixpointDef]
    rfl
instance nthCPacked_definable : 𝚺₁-Relation₄ (NthCPacked : V → V → V → V → Prop) := nthCPacked_defined.to_definable

noncomputable def nthCGraphDef : 𝚺₁.Semisentence 9 := .mkSigma
  “W m w s j d off e y. ∃ q₄, !pairDef q₄ e y ∧ ∃ q₃, !pairDef q₃ off q₄ ∧ ∃ q₂, !pairDef q₂ d q₃ ∧
    ∃ q₁, !pairDef q₁ j q₂ ∧ ∃ pr, !pairDef pr s q₁ ∧ !nthCPackedDef W m w pr”
instance nthCGraph_defined :
    𝚺₁.Defined (fun v : Fin 9 → V ↦ NthCGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) nthCGraphDef := .mk
  fun v ↦ by simp [nthCGraphDef, nthCPacked_defined.iff, NthCGraph]

lemma NthCGraph.case_iff {W m w s j d off e y : V} :
    NthCGraph W m w s j d off e y ↔
    ( (d = 0 ∧ ∃ j', j = j' + 1 ∧ e = off + 1 ∧ y = ncZeroSteps W (descCountT W m w.[s]) off j') ∨
      (∃ d' j' y', d = d' + 1 ∧ j = j' + 1 ∧ y' ≤ y ∧
        NthCGraph W m w (s + 1) j' d' (off + 1 + descCountT W m w.[s]) e y' ∧
        y = ncSuccSteps W (descCountT W m w.[s]) off j' d' e y') ) := by
  unfold NthCGraph NthCPacked
  rw [NthC.construction.case]
  exact NthC.phi_iff W m w _ s j d off e y

lemma NthCGraph.zero_iff {W m w s j off e y : V} :
    NthCGraph W m w s j 0 off e y ↔ ∃ j', j = j' + 1 ∧ e = off + 1 ∧ y = ncZeroSteps W (descCountT W m w.[s]) off j' := by
  rw [NthCGraph.case_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨d', _, _, h, _⟩)
    · exact h
    · exact absurd h (by simp)
  · intro h; exact Or.inl ⟨rfl, h⟩

lemma NthCGraph.succ_iff {W m w s j d' off e y : V} :
    NthCGraph W m w s j (d' + 1) off e y ↔ ∃ j' y', j = j' + 1 ∧ y' ≤ y ∧
      NthCGraph W m w (s + 1) j' d' (off + 1 + descCountT W m w.[s]) e y' ∧
      y = ncSuccSteps W (descCountT W m w.[s]) off j' d' e y' := by
  rw [NthCGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨d'', j', y', hd, rfl, hy', h₁, rfl⟩)
    · exact absurd h (by simp)
    · obtain rfl : d' = d'' := by simpa using hd
      exact ⟨j', y', rfl, hy', h₁, rfl⟩
  · rintro ⟨j', y', rfl, hy', h₁, rfl⟩
    exact Or.inr ⟨d', j', y', rfl, rfl, hy', h₁, rfl⟩

/-- `IsUTermVec j (takeLast v j)` for every `j ≤ k` of a semiterm vector. -/
lemma isUTermVec_takeLast {k n v : V} (hv : IsSemitermVec LAct k n v) : ∀ j ≤ k, IsUTermVec LAct j (takeLast v j) := by
  intro j
  induction j using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hjk : j < len v := by rw [hv.lh]; exact lt_of_lt_of_le (lt_add_one j) hj
    rw [takeLast_succ_of_lt hjk, hv.lh]
    exact (ih (le_trans le_self_add hj)).adjoin (hv.nth (tsub_lt_self
      (lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hj)
      (lt_of_lt_of_le _root_.zero_lt_one le_add_self))).isUTerm

section nthChainFun

/-- **Existence** (Σ₁ motive, offsets bounded by `B`; the potential `off + π₁ (descriptionsAux … j)` is CONSTANT along
the descent — the offset of the deeper sub-vector plus its count is the offset of this one plus this count). -/
lemma nthCGraph_exists_bounded (W m : V) {n w : V} (hv : IsSemitermVec LAct n m w) {B : V} (hn : n ≤ B) :
    ∀ d, ∀ s ≤ B, ∀ j ≤ B, ∀ off ≤ B, s + j = n → d < j →
      off + π₁ (descriptionsAux W m (descTVec W m n w) j) ≤ B → ∃ e y, NthCGraph W m w s j d off e y := by
  intro d
  induction d using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero =>
    intro s _ j _ off _ _ hd _
    rcases zero_or_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hd (by simp)
    exact ⟨off + 1, _, NthCGraph.zero_iff.mpr ⟨j', rfl, rfl, rfl⟩⟩
  | succ d ih =>
    intro s hs j hj off hoff hsj hd hpot
    rcases zero_or_succ j with rfl | ⟨j', rfl⟩
    · exact absurd hd (by simp)
    have hjk : j' < len w := by rw [hv.lh, ← hsj]; exact lt_of_lt_of_le (lt_add_one j') le_add_self
    have hlt : n - (j' + 1) < n := tsub_lt_self (lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) (hsj ▸ le_add_self))
      (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth : nthFromEnd (descTVec W m n w) j' = descT W m w.[n - (j' + 1)] := by
      rw [nthFromEnd_eq (a := n - (j' + 1)) (by rw [len_descTVec W m hv.isUTerm, tsub_add_cancel_of_le (hsj ▸ le_add_self)]),
        nth_descTVec W m hv.isUTerm hlt]
    have hs' : n - (j' + 1) = s := by rw [← hsj, add_tsub_cancel_right]
    have hpot' : off + 1 + descCountT W m w.[s] + π₁ (descriptionsAux W m (descTVec W m n w) j') ≤ B := by
      have : π₁ (descriptionsAux W m (descTVec W m n w) (j' + 1)) =
          π₁ (descriptionsAux W m (descTVec W m n w) j') + descCountT W m w.[s] + 1 := by
        rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair, hs']; rfl
      rw [this] at hpot
      calc off + 1 + descCountT W m w.[s] + π₁ (descriptionsAux W m (descTVec W m n w) j')
          = off + (π₁ (descriptionsAux W m (descTVec W m n w) j') + descCountT W m w.[s] + 1) := by ring
        _ ≤ B := hpot
    obtain ⟨e, y', hy'⟩ := ih (s + 1) (le_trans (by rw [← hsj]; exact add_le_add (le_refl s) (by simp)) hn)
      j' (le_trans le_self_add hj) (off + 1 + descCountT W m w.[s]) (le_trans le_self_add hpot')
      (by rw [← hsj]; ring) (by simpa using hd) hpot'
    exact ⟨e, _, NthCGraph.succ_iff.mpr ⟨j', y', rfl, le_appendV_left _ _, hy', rfl⟩⟩

lemma nthCGraph_exists (W m : V) {n w : V} (hv : IsSemitermVec LAct n m w) {s j d off : V} (hsj : s + j = n) (hd : d < j) :
    ∃ e y, NthCGraph W m w s j d off e y :=
  nthCGraph_exists_bounded W m hv (B := s + j + off + π₁ (descriptionsAux W m (descTVec W m n w) j))
    (by rw [← hsj]; exact le_trans le_self_add le_self_add) d s
    (le_trans (le_trans le_self_add le_self_add) le_self_add) j (le_trans (le_trans le_add_self le_self_add) le_self_add)
    off (le_trans le_add_self le_self_add) hsj hd (by rw [add_assoc (s + j)]; exact le_add_self)

/-- **Uniqueness** (Π₁ motive). -/
lemma nthCGraph_unique (W m w : V) : ∀ d, ∀ s j off e₁ y₁ e₂ y₂,
    NthCGraph W m w s j d off e₁ y₁ → NthCGraph W m w s j d off e₂ y₂ → e₁ = e₂ ∧ y₁ = y₂ := by
  intro d
  induction d using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro s j off e₁ y₁ e₂ y₂ h₁ h₂
    obtain ⟨j₁, rfl, rfl, rfl⟩ := NthCGraph.zero_iff.mp h₁
    obtain ⟨j₂, hj, rfl, rfl⟩ := NthCGraph.zero_iff.mp h₂
    obtain rfl : j₁ = j₂ := by simpa using hj
    exact ⟨rfl, rfl⟩
  | succ d ih =>
    intro s j off e₁ y₁ e₂ y₂ h₁ h₂
    obtain ⟨j₁, y₁', rfl, _, hg₁, rfl⟩ := NthCGraph.succ_iff.mp h₁
    obtain ⟨j₂, y₂', hj, _, hg₂, rfl⟩ := NthCGraph.succ_iff.mp h₂
    obtain rfl : j₁ = j₂ := by simpa using hj
    obtain ⟨rfl, rfl⟩ := ih _ _ _ _ _ _ _ hg₁ hg₂
    exact ⟨rfl, rfl⟩

lemma nthCGraph_existsUnique_total (W m w s j d off : V) :
    ∃! p, ((IsSemitermVec LAct (len w) m w ∧ s + j = len w ∧ d < j) → NthCGraph W m w s j d off (π₁ p) (π₂ p)) ∧
      (¬(IsSemitermVec LAct (len w) m w ∧ s + j = len w ∧ d < j) → p = 0) := by
  by_cases h : IsSemitermVec LAct (len w) m w ∧ s + j = len w ∧ d < j
  · obtain ⟨e, y, hy⟩ := nthCGraph_exists W m h.1 h.2.1 h.2.2 (off := off)
    refine ExistsUnique.intro ⟪e, y⟫ (by simpa [h] using hy) ?_
    intro p hp
    simp only [h, and_self, true_implies, not_true_eq_false, false_implies, and_true] at hp
    obtain ⟨rfl, rfl⟩ := nthCGraph_unique W m w d s j off _ _ _ _ hp hy
    exact (pair_unpair p).symm
  · simp [h]

/-- **The `nth` chain**: `nthChainP W m w s j d off = ⟪e, y⟫` — the entry offset `e` of `w.[s + d]` and the step list
`y` deriving `nthFact &e &off (cT d)` from the sub-vector at `&off` (the last `j` entries, head `w.[s]`);
`0` off the domain (`s + j = len w`, `d < j`, `w` a semiterm vector of arity `m`). -/
noncomputable def nthChainP (W m w s j d off : V) : V := Classical.choose! (nthCGraph_existsUnique_total W m w s j d off)
/-- The entry offset (`π₁`) and the chain (`π₂`). -/
noncomputable def nthChainE (W m w s j d off : V) : V := π₁ (nthChainP W m w s j d off)
noncomputable def nthChainL (W m w s j d off : V) : V := π₂ (nthChainP W m w s j d off)

theorem nthChain_graph {W m n w s j d off : V} (hv : IsSemitermVec LAct n m w) (hsj : s + j = n) (hd : d < j) :
    NthCGraph W m w s j d off (nthChainE W m w s j d off) (nthChainL W m w s j d off) := by
  have hlen : len w = n := hv.lh
  subst hlen
  exact (Classical.choose!_spec (nthCGraph_existsUnique_total W m w s j d off)).1 ⟨hv, hsj, hd⟩
lemma nthChain_eq_of_graph {W m n w s j d off e y : V} (hv : IsSemitermVec LAct n m w) (hsj : s + j = n) (hd : d < j)
    (hy : NthCGraph W m w s j d off e y) : nthChainE W m w s j d off = e ∧ nthChainL W m w s j d off = y :=
  nthCGraph_unique W m w d s j off _ _ _ _ (nthChain_graph hv hsj hd) hy

noncomputable def nthChainPDef : 𝚺₁.Semisentence 8 := .mkSigma
  “p W m w s j d off. ∃ k, !lenDef k w ∧
    ((!(isSemitermVec LAct).pi k m w ∧ s + j = k ∧ d < j) → ∃ e, !pi₁Def e p ∧ ∃ y, !pi₂Def y p ∧ !nthCGraphDef W m w s j d off e y) ∧
    ((!(isSemitermVec LAct).sigma k m w → s + j = k → j ≤ d) → p = 0)”

instance nthChainP_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ nthChainP (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) nthChainPDef := .mk
  fun v ↦ by
    simp [nthChainPDef, HierarchySymbol.Semiformula.val_sigma, nthCGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df, nthChainP,
      Classical.choose!_eq_iff_right]

noncomputable def nthChainEDef : 𝚺₁.Semisentence 8 := .mkSigma
  “e W m w s j d off. ∃ p, !nthChainPDef p W m w s j d off ∧ !pi₁Def e p”
noncomputable def nthChainLDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W m w s j d off. ∃ p, !nthChainPDef p W m w s j d off ∧ !pi₂Def y p”
instance nthChainE_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ nthChainE (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) nthChainEDef := .mk
  fun v ↦ by simp [nthChainEDef, nthChainP_defined.iff, nthChainE]
instance nthChainL_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ nthChainL (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) nthChainLDef := .mk
  fun v ↦ by simp [nthChainLDef, nthChainP_defined.iff, nthChainL]

end nthChainFun

/-! #### The equations, the structure and the applicability of the chain -/

section nthChainOK

/-- The chain is Horn-only, shift-free, and has `d + 1` steps. -/
lemma nthCGraph_struct {W : V} (hWp : W = certPieces) (m w : V) : ∀ d, ∀ s j off e y : V,
    NthCGraph W m w s j d off e y → NoDrop y ∧ shiftsV y = 0 ∧ HornOnly y ∧ len y = d + 1 := by
  intro d
  induction d using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro s j off e y hy
    obtain ⟨j', rfl, rfl, rfl⟩ := NthCGraph.zero_iff.mp hy
    have ht : sTag (mkStep W (179 : V) ?[vRef (off + 1 + descCountT W m w.[s]) j', ^&(off + 1), ^&off]) = 0 :=
      ctag_nthAdjoinZero hWp _
    exact ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, hornOnly_single (Or.inl ht), by rw [len_ncZeroSteps, zero_add]⟩
  | succ d ih =>
    intro s j off e y hy
    obtain ⟨j', y', rfl, _, hy', rfl⟩ := NthCGraph.succ_iff.mp hy
    obtain ⟨hnd, hsh, hh, hl⟩ := ih _ _ _ _ _ hy'
    have ht : sTag (mkStep W (180 : V) ?[cTV d, vRef (off + 1 + descCountT W m w.[s]) j', ^&(off + 1), ^&off, ^&e]) = 0 :=
      ctag_nthAdjoinSucc hWp _
    refine ⟨noDrop_appendV hnd (noDrop_single (Or.inl ht)), ?_, hornOnly_appendV hh (hornOnly_single (Or.inl ht)), ?_⟩
    · rw [ncSuccSteps, shiftsV_appendV, hsh, shiftsV_single_tag0 ht, add_zero]
    · rw [len_ncSuccSteps, hl]

/-- The result of a chain at `(s, j, d, off)`: the fact `nthFact &e &off (cT d)`, the dossier of the entry
`w.[s + d]` at `e`, and the bound `e + 2|w.[s + d]| + 1 ≤ off + 2Σ|entries| + 2` (so every later witness at
`e` fits the same cap). -/
def NCRes (tbl Wd E Γ m w j s d off e y : V) : Prop :=
  PassPost tbl E Γ y (nthFact (^&e) (^&off) (cTV d)) ∧ DossT Wd Γ m w.[s + d] e ∧
  e + 2 * termLen LAct w.[s + d] + 1 ≤ off + 2 * listSum (termLenVec LAct j (takeLast w j)) + 2

/-- **The chain is applicable** and leaves `nthFact &e ⟨sub-vector⟩ (cT d)` (Π₁ motive on `d`). -/
lemma nthCGraph_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V} (hWd : Wd = walkPieces)
    (hWp : W = certPieces) {m n w : V} (hv : IsSemitermVec LAct n m w) :
    ∀ d, ∀ s j off e y E Γ : V, NthCGraph W m w s j d off e y → s + j = n → d < j →
      2 * m + 2 * n + 8 ≤ E → off + 2 * listSum (termLenVec LAct j (takeLast w j)) + 2 ≤ E → IsFormulaSet LAct Γ →
      DossV Wd Γ m n w j off → NCRes tbl Wd E Γ m w j s d off e y := by
  have hW : WalkTable tbl := hC.walkTable
  intro d
  induction d using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro s j off e y E Γ hy hsj hd hE hEo hΓ hD
    obtain ⟨j', rfl, rfl, rfl⟩ := NthCGraph.zero_iff.mp hy
    have hs_lt : s < n := by rw [← hsj]; exact lt_of_lt_of_le (lt_add_one s) (add_le_add (le_refl s) le_add_self)
    have hjn : j' + 1 ≤ n := by rw [← hsj]; exact le_add_self
    have hjk : j' < len w := by rw [hv.lh]; exact lt_of_lt_of_le (lt_add_one j') hjn
    have hs' : n - (j' + 1) = s := by rw [← hsj, add_tsub_cancel_right]
    obtain ⟨hadj, _, hDt, _⟩ := dossV_succ htbl hW hWd hv hjn hD
    rw [hs'] at hadj hDt
    have hc : descCountT W m w.[s] = descCountT Wd m w.[s] := by
      rw [hWp, hWd]; exact descCountT_certPieces m _ (hv.nth hs_lt)
    have hct : descCountT Wd m w.[s] + 1 ≤ 2 * termLen LAct w.[s] := descCountT_walk_le htbl hW hWd (hv.nth hs_lt)
    have hSum : listSum (termLenVec LAct (j' + 1) (takeLast w (j' + 1))) =
        termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j')) := by
      rw [takeLast_succ_of_lt hjk, hv.lh, hs', termLenVec_cons (hv.nth hs_lt).isUTerm (isUTermVec_takeLast hv j' (le_trans le_self_add hjn)),
        listSum_adjoin]
    unfold NCRes
    rw [hSum] at hEo ⊢
    rw [hc]
    have hE1 : off + 2 * termLen LAct w.[s] + 1 ≤ E :=
      calc off + 2 * termLen LAct w.[s] + 1 ≤ off + 2 * termLen LAct w.[s] + 1 + (2 * listSum (termLenVec LAct j' (takeLast w j')) + 1) :=
            le_self_add
        _ = off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 := by ring
        _ ≤ E := hEo
    have hEoff1 : off + 1 + 1 ≤ E :=
      calc off + 1 + 1 = off + 0 + 2 := by ring
        _ ≤ off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 :=
            add_le_add (add_le_add (le_refl off) zero_le) (le_refl 2)
        _ ≤ E := hEo
    have hEoff : off + 1 ≤ E := le_trans le_self_add hEoff1
    obtain ⟨ok₀, tag₀, ctx₀⟩ := cok_nthAdjoinZero htbl hC hWp hΓ (isSemiterm_vRef _ _) (E_vRef_ct hct hE1)
      (by simp) (termLen_fvar_le hEoff1) (by simp) (termLen_fvar_le hEoff) hadj
    refine ⟨⟨listOK_single ok₀, hornOnly_single (Or.inl tag₀), ?_⟩, by rw [add_zero]; exact hDt, ?_⟩
    · rw [ncZeroSteps, finalCtx_single, ctx₀, cTV_zero]; exact mem_insert_self'
    · rw [add_zero]
      calc off + 1 + 2 * termLen LAct w.[s] + 1 = off + 2 * termLen LAct w.[s] + 0 + 2 := by ring
        _ ≤ off + 2 * termLen LAct w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 :=
            add_le_add (add_le_add (le_refl _) zero_le) (le_refl 2)
        _ = off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 := by ring
  | succ d ih =>
    intro s j off e y E Γ hy hsj hd hE hEo hΓ hD
    obtain ⟨j', y', rfl, _, hy', rfl⟩ := NthCGraph.succ_iff.mp hy
    have hs_lt : s < n := by rw [← hsj]; exact lt_of_lt_of_le (lt_add_one s) (add_le_add (le_refl s) le_add_self)
    have hjn : j' + 1 ≤ n := by rw [← hsj]; exact le_add_self
    have hjk : j' < len w := by rw [hv.lh]; exact lt_of_lt_of_le (lt_add_one j') hjn
    have hs' : n - (j' + 1) = s := by rw [← hsj, add_tsub_cancel_right]
    have hdj : d < j' := by simpa using hd
    have hj0 : j' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hdj)
    obtain ⟨hadj, _, _, hDv⟩ := dossV_succ htbl hW hWd hv hjn hD
    rw [hs'] at hadj hDv
    have hc : descCountT W m w.[s] = descCountT Wd m w.[s] := by
      rw [hWp, hWd]; exact descCountT_certPieces m _ (hv.nth hs_lt)
    have hct : descCountT Wd m w.[s] + 1 ≤ 2 * termLen LAct w.[s] := descCountT_walk_le htbl hW hWd (hv.nth hs_lt)
    have hSum : listSum (termLenVec LAct (j' + 1) (takeLast w (j' + 1))) =
        termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j')) := by
      rw [takeLast_succ_of_lt hjk, hv.lh, hs', termLenVec_cons (hv.nth hs_lt).isUTerm (isUTermVec_takeLast hv j' (le_trans le_self_add hjn)),
        listSum_adjoin]
    unfold NCRes
    rw [hSum] at hEo ⊢
    rw [hc] at hy' ⊢
    -- the deeper chain
    have hEo' : off + 1 + descCountT Wd m w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 ≤ E :=
      calc off + 1 + descCountT Wd m w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2
          = off + (descCountT Wd m w.[s] + 1) + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 := by ring
        _ ≤ off + 2 * termLen LAct w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 :=
            add_le_add (add_le_add (add_le_add (le_refl off) hct) (le_refl _)) (le_refl 2)
        _ = off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 := by ring
        _ ≤ E := hEo
    obtain ⟨⟨hokY, hhY, hfY⟩, hDe, hbe⟩ :=
      ih (s + 1) j' (off + 1 + descCountT Wd m w.[s]) e y' E Γ hy' (by rw [← hsj]; ring) hdj hE hEo' hΓ hDv
    obtain ⟨hndY, hsY, _, _⟩ := nthCGraph_struct hWp m w d (s + 1) j' (off + 1 + descCountT Wd m w.[s]) e y' hy'
    have hsub : Γ ⊆ finalCtx Γ y' := subset_finalCtx_of_shiftsV_zero hndY hsY
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ y') := finalCtx_isFormulaSet 8 htbl hΓ hokY
    -- the witness bounds
    have hE1 : off + 2 * termLen LAct w.[s] + 1 ≤ E :=
      calc off + 2 * termLen LAct w.[s] + 1 ≤ off + 2 * termLen LAct w.[s] + 1 + (2 * listSum (termLenVec LAct j' (takeLast w j')) + 1) :=
            le_self_add
        _ = off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 := by ring
        _ ≤ E := hEo
    have hEoff1 : off + 1 + 1 ≤ E :=
      calc off + 1 + 1 = off + 0 + 2 := by ring
        _ ≤ off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 :=
            add_le_add (add_le_add (le_refl off) zero_le) (le_refl 2)
        _ ≤ E := hEo
    have hEoff : off + 1 ≤ E := le_trans le_self_add hEoff1
    have hEe : e + 1 ≤ E :=
      calc e + 1 ≤ e + 1 + 2 * termLen LAct w.[s + 1 + d] := le_self_add
        _ = e + 2 * termLen LAct w.[s + 1 + d] + 1 := by ring
        _ ≤ E := le_trans hbe hEo'
    have hEd : 2 * d + 1 ≤ E :=
      calc 2 * d + 1 ≤ 2 * d + 2 := add_le_add (le_refl _) (by norm_num)
        _ = 2 * (d + 1) := by ring
        _ ≤ 2 * n := mul_le_mul_of_nonneg_left (le_trans (add_le_add (le_of_lt hdj) (le_refl 1)) hjn) zero_le
        _ ≤ 2 * m + 2 * n + 8 := le_trans le_add_self le_self_add
        _ ≤ E := hE
    -- the climbing step
    have hnth' : neg LAct (nthFact (^&e) (vRef (off + 1 + descCountT Wd m w.[s]) j') (cTV d)) ∈ finalCtx Γ y' := by
      rw [vRef_of_ne hj0]; exact hfY
    obtain ⟨ok₁, tag₁, ctx₁⟩ := cok_nthAdjoinSucc htbl hC hWp hΓ₁ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEd)
      (isSemiterm_vRef _ _) (E_vRef_ct hct hE1) (by simp) (termLen_fvar_le hEoff1) (by simp) (termLen_fvar_le hEoff)
      (by simp) (termLen_fvar_le hEe) (hsub hadj) hnth'
    refine ⟨⟨listOK_appendV hokY (listOK_single ok₁), hornOnly_appendV hhY (hornOnly_single (Or.inl tag₁)), ?_⟩,
      by rw [show s + (d + 1) = s + 1 + d by ring]; exact hDe, ?_⟩
    · rw [ncSuccSteps, finalCtx_appendV, finalCtx_single, ctx₁, cTV_succ]; exact mem_insert_self'
    · rw [show s + (d + 1) = s + 1 + d by ring]
      calc e + 2 * termLen LAct w.[s + 1 + d] + 1
          ≤ off + 1 + descCountT Wd m w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 := hbe
        _ = off + (descCountT Wd m w.[s] + 1) + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 := by ring
        _ ≤ off + 2 * termLen LAct w.[s] + 2 * listSum (termLenVec LAct j' (takeLast w j')) + 2 :=
            add_le_add (add_le_add (add_le_add (le_refl off) hct) (le_refl _)) (le_refl 2)
        _ = off + 2 * (termLen LAct w.[s] + listSum (termLenVec LAct j' (takeLast w j'))) + 2 := by ring

end nthChainOK

/-! ### 6.1 The term/vector pass `SubT` (`μ = 0`: `termSubst w`, the vector `w` walked at `&iw`; `μ = 1`: `termBShift`)

A sibling of `PassT` (§1) with the substitution data as blueprint PARAMETERS `![W, w, iw, m]` (`w` the vector
code, `&iw` its walked dossier, `m` the arity of its entries — the term level never changes the vector; only
the formula level does, under a quantifier). SHIFT-FREE in both modes. The image's offsets do NOT run in
lock-step with the source's: a leaf `#z` becomes `w.[z]` walked afresh, so the image tail of a vector node
sits at `j + 1 + subImgCount` (the image entry's own count) — the analogue of `outCount`. The bound-variable
leaf in mode `0`: the `nth` chain (§6.0) to the ORIGINAL entry `w.[z]` at `&e`, `termSubstBvarCert` there
(`tsFact &e ⟨w⟩ &i`), the identification pass of §4.3 between the image leaf `&j` and `&e` (both are `w.[z]`
walked: `eqFactB &j &e`), and `congTSubstL` (cIdx 186) moving the fact onto the image. -/

section subTermBuilders

/-- The image of a term: `termSubst w t` (`μ = 0`) or `termBShift t`. -/
noncomputable def subImg (w μ t : V) : V := if μ = 0 then termSubst LAct w t else termBShift LAct t
/-- The image's arity: `m` (`μ = 0`) or `n + 1`. -/
noncomputable def subAr (m μ n : V) : V := if μ = 0 then m else n + 1
/-- The image of a vector: `termSubstVec k w v` (`μ = 0`) or `termBShiftVec k v`. -/
noncomputable def subImgVec (w μ k v : V) : V := if μ = 0 then termSubstVec LAct k w v else termBShiftVec LAct k v
/-- The walk count of a term's image (the image tail's offset increment). -/
noncomputable def subImgCount (W w m μ n t : V) : V := descCountT W (subAr m μ n) (subImg w μ t)

noncomputable def subImgDef : 𝚺₁.Semisentence 4 := .mkSigma
  “y w μ t. (μ = 0 → !(termSubstGraph LAct) y w t) ∧ (μ ≠ 0 → !(termBShiftGraph LAct) y t)”
instance subImg_defined : 𝚺₁-Function₃ (subImg : V → V → V → V) via subImgDef := .mk fun v ↦ by
  simp [subImgDef, subImg, termSubst.defined.iff, termBShift.defined.iff]
  by_cases hμ : v 2 = 0 <;> simp [hμ]
instance subImg_definable : 𝚺₁-Function₃ (subImg : V → V → V → V) := subImg_defined.to_definable

def subArDef : 𝚺₀.Semisentence 4 := .mkSigma “y m μ n. (μ = 0 → y = m) ∧ (μ ≠ 0 → y = n + 1)”
instance subAr_defined : 𝚺₀-Function₃ (subAr : V → V → V → V) via subArDef := .mk fun v ↦ by
  simp [subArDef, subAr]
  by_cases hμ : v 2 = 0 <;> simp [hμ]

noncomputable def subImgCountDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y W w m μ n t. ∃ a, !subArDef a m μ n ∧ ∃ e, !subImgDef e w μ t ∧ !descCountTDef y W a e”
instance subImgCount_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ subImgCount (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) subImgCountDef := .mk
  fun v ↦ by simp [subImgCountDef, subImgCount, subAr_defined.iff, subImg_defined.iff, descCountT_defined.iff]

@[simp] lemma subImg_zero (w t : V) : subImg w 0 t = termSubst LAct w t := by simp [subImg]
@[simp] lemma subAr_zero (m n : V) : subAr m 0 n = m := by simp [subAr]
lemma subAr_one (m n : V) : subAr m 1 n = n + 1 := by simp [subAr]
@[simp] lemma subImgVec_zero (w k v : V) : subImgVec w 0 k v = termSubstVec LAct k w v := by simp [subImgVec]
lemma subImgVec_one (w k v : V) : subImgVec w 1 k v = termBShiftVec LAct k v := by simp [subImgVec]

lemma isSemitermVec_subImgVec {n m k v μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hv : IsSemitermVec LAct k n v) :
    IsSemitermVec LAct k (subAr m μ n) (subImgVec w μ k v) := by
  unfold subAr subImgVec
  by_cases hμ : μ = 0
  · simp only [hμ, if_true]; exact (hw hμ).termSubstVec hv
  · simp only [hμ, if_false]; exact hv.termBShiftVec

lemma isSemiterm_subImg {n m t μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (ht : IsSemiterm LAct n t) :
    IsSemiterm LAct (subAr m μ n) (subImg w μ t) := by
  unfold subAr subImg
  by_cases hμ : μ = 0
  · simp only [hμ, if_true]; exact (hw hμ).termSubst ht
  · simp only [hμ, if_false]; exact ht.termBShift

lemma nth_subImgVec {n m k v i μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hv : IsSemitermVec LAct k n v) (hi : i < k) :
    (subImgVec w μ k v).[i] = subImg w μ v.[i] := by
  unfold subImgVec subImg
  by_cases hμ : μ = 0
  · simp only [hμ, if_true]; exact nth_termSubstVec hv.isUTerm hi
  · simp only [hμ, if_false]; exact nth_termBShiftVec hv.isUTerm hi

/-- The bound-variable leaf. Mode `0`: the chain to the original entry, `termSubstBvarCert [&i, cT z, &iw, &e]`,
the identification pass `passT 1 m w.[z] j e` (`eqFactB &j &e`), `congTSubstL [&e, &j, &iw, &i]`.
Mode `1`: `termBShiftBvarCert [cT z, &i, &j]`. -/
noncomputable def sBvarSteps (W w iw m μ n z i j : V) : V :=
  if μ = 0 then
    appendV (nthChainL W m w 0 n z iw)
      (appendV ?[mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)]]
        (appendV (passT W 1 m w.[z] j (nthChainE W m w 0 n z iw))
          ?[mkStep W 186 ?[^&(nthChainE W m w 0 n z iw), ^&j, ^&iw, ^&i]]))
  else ?[mkStep W 173 ?[cTV z, ^&i, ^&j]]

noncomputable def sBvarStepsDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W w iw m μ n z i j. ∃ cz, !cTVGraph cz z ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ fw, !qqFvarDef fw iw ∧
    ∃ L, !nthChainLDef L W m w 0 n z iw ∧ ∃ e, !nthChainEDef e W m w 0 n z iw ∧ ∃ fe, !qqFvarDef fe e ∧
    ∃ a₀, !mkVec₂Def a₀ fw fe ∧ ∃ a₁, !adjoinDef a₁ cz a₀ ∧ ∃ a, !adjoinDef a fi a₁ ∧ ∃ sa, !mkStepDef sa W 168 a ∧
    ∃ la, !mkVec₁Def la sa ∧
    ∃ t, !nthDef t w z ∧ ∃ P, !passTDef P W 1 m t j e ∧
    ∃ b₀, !mkVec₂Def b₀ fw fi ∧ ∃ b₁, !adjoinDef b₁ fj b₀ ∧ ∃ b, !adjoinDef b fe b₁ ∧ ∃ sb, !mkStepDef sb W 186 b ∧
    ∃ lb, !mkVec₁Def lb sb ∧
    ∃ S₃, !appendVDef S₃ P lb ∧ ∃ S₂, !appendVDef S₂ la S₃ ∧ ∃ A, !appendVDef A L S₂ ∧
    ∃ c₀, !mkVec₂Def c₀ fi fj ∧ ∃ c, !adjoinDef c cz c₀ ∧ ∃ sc, !mkStepDef sc W 173 c ∧ ∃ B, !mkVec₁Def B sc ∧
    ((μ = 0 → y = A) ∧ (μ ≠ 0 → y = B))”

instance sBvarSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ sBvarSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) sBvarStepsDef := .mk
  fun v ↦ by
    simp [sBvarStepsDef, sBvarSteps, numeral_eq_natCast, cTV.defined.iff, nthChainL_defined.iff, nthChainE_defined.iff,
      nth_defined.iff, passT_defined.iff, mkStep_defined.iff, appendV_defined.iff]
    by_cases hμ : v 5 = 0 <;> simp [hμ]

/-- The free-variable leaf: `termSubstFvarCert [&i, cT x, ⟨w⟩, &j]` / `termBShiftFvarCert [cT x, &i, &j]`. -/
noncomputable def sFvarSteps (W iw μ n x i j : V) : V :=
  if μ = 0 then ?[mkStep W 169 ?[^&i, cTV x, vRef iw n, ^&j]] else ?[mkStep W 174 ?[cTV x, ^&i, ^&j]]

noncomputable def sFvarStepsDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y W iw μ n x i j. ∃ cx, !cTVGraph cx x ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ r, !vRefDef r iw n ∧
    ∃ a₀, !mkVec₂Def a₀ r fj ∧ ∃ a₁, !adjoinDef a₁ cx a₀ ∧ ∃ a, !adjoinDef a fi a₁ ∧ ∃ sa, !mkStepDef sa W 169 a ∧ ∃ A, !mkVec₁Def A sa ∧
    ∃ b₀, !mkVec₂Def b₀ fi fj ∧ ∃ b, !adjoinDef b cx b₀ ∧ ∃ sb, !mkStepDef sb W 174 b ∧ ∃ B, !mkVec₁Def B sb ∧
    ((μ = 0 → y = A) ∧ (μ ≠ 0 → y = B))”

instance sFvarSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ sFvarSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) sFvarStepsDef := .mk
  fun v ↦ by
    simp [sFvarStepsDef, sFvarSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff]
    by_cases hμ : v 3 = 0 <;> simp [hμ]

/-- The function node after the vector pass `yv`: the closed symbol row, then
`termSubstFuncCert [⟨w⟩, &i, cT k, cT f, ⟨v⟩ᵢ, ⟨v⟩ⱼ, &j]` / `termBShiftFuncCert [&i, cT k, cT f, ⟨v⟩ᵢ, ⟨v⟩ⱼ, &j]`. -/
noncomputable def sFuncRow (μ : V) : V := if μ = 0 then 170 else 175
def sFuncRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y μ. (μ = 0 → y = 170) ∧ (μ ≠ 0 → y = 175)”
instance sFuncRow_defined : 𝚺₀-Function₁ (sFuncRow : V → V) via sFuncRowDef := .mk fun v ↦ by
  simp [sFuncRowDef, sFuncRow, numeral_eq_natCast]
  by_cases hμ : v 1 = 0 <;> simp [hμ]

noncomputable def sFuncWits (iw μ n k f i j : V) : V :=
  if μ = 0 then ?[vRef iw n, ^&i, cTV k, cTV f, vRef (i + 1) k, vRef (j + 1) k, ^&j]
  else ?[^&i, cTV k, cTV f, vRef (i + 1) k, vRef (j + 1) k, ^&j]

noncomputable def sFuncWitsDef : 𝚺₁.Semisentence 8 := .mkSigma
  “y iw μ n k f i j. ∃ r, !vRefDef r iw n ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ ck, !cTVGraph ck k ∧ ∃ cf, !cTVGraph cf f ∧
    ∃ ri, !vRefDef ri (i + 1) k ∧ ∃ rj, !vRefDef rj (j + 1) k ∧
    ∃ e₀, !mkVec₂Def e₀ rj fj ∧ ∃ e₁, !adjoinDef e₁ ri e₀ ∧ ∃ e₂, !adjoinDef e₂ cf e₁ ∧ ∃ e₃, !adjoinDef e₃ ck e₂ ∧
    ∃ B, !adjoinDef B fi e₃ ∧ ∃ A, !adjoinDef A r B ∧ ((μ = 0 → y = A) ∧ (μ ≠ 0 → y = B))”

instance sFuncWits_defined :
    𝚺₁.DefinedFunction (fun v : Fin 7 → V ↦ sFuncWits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) sFuncWitsDef := .mk
  fun v ↦ by
    simp [sFuncWitsDef, sFuncWits, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff]
    by_cases hμ : v 2 = 0 <;> simp [hμ]

noncomputable def sFuncSteps (W iw μ n k f i j yv : V) : V :=
  appendV yv ?[mkStep W (funcRow k f) 0, mkStep W (sFuncRow μ) (sFuncWits iw μ n k f i j)]

noncomputable def sFuncStepsDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W iw μ n k f i j yv. ∃ ρ₁, !funcRowDef ρ₁ k f ∧ ∃ s₁, !mkStepDef s₁ W ρ₁ 0 ∧ ∃ ρ₂, !sFuncRowDef ρ₂ μ ∧
    ∃ e, !sFuncWitsDef e iw μ n k f i j ∧ ∃ s₂, !mkStepDef s₂ W ρ₂ e ∧ ∃ l, !mkVec₂Def l s₁ s₂ ∧ !appendVDef y yv l”

instance sFuncSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ sFuncSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) sFuncStepsDef := .mk
  fun v ↦ by
    simp [sFuncStepsDef, sFuncSteps, numeral_eq_natCast, funcRow_defined.iff, sFuncRow_defined.iff, sFuncWits_defined.iff,
      mkStep_defined.iff, appendV_defined.iff]

/-- The empty vector: `tsvNilCert [⟨w⟩]` / `tbshvNilCert [cT 0]`. -/
noncomputable def sNilSteps (W iw μ n : V) : V :=
  if μ = 0 then ?[mkStep W 167 ?[vRef iw n]] else ?[mkStep W 171 ?[cTV 0]]

noncomputable def sNilStepsDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y W iw μ n. ∃ r, !vRefDef r iw n ∧ ∃ ea, !mkVec₁Def ea r ∧ ∃ sa, !mkStepDef sa W 167 ea ∧ ∃ A, !mkVec₁Def A sa ∧
    ∃ c0, !cTVGraph c0 0 ∧ ∃ eb, !mkVec₁Def eb c0 ∧ ∃ sb, !mkStepDef sb W 171 eb ∧ ∃ B, !mkVec₁Def B sb ∧
    ((μ = 0 → y = A) ∧ (μ ≠ 0 → y = B))”

instance sNilSteps_defined : 𝚺₁-Function₄ (sNilSteps : V → V → V → V → V) via sNilStepsDef := .mk
  fun v ↦ by
    simp [sNilStepsDef, sNilSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff]
    by_cases hμ : v 3 = 0 <;> simp [hμ]

/-- The adjoin certificate's witnesses at a vector node with `m'` tail entries, source entry count `ct`, image
entry count `ct'`: `tsvAdjCert [cT n, cT m', ⟨w⟩, ⟨tail⟩ᵢ, &i, &(i+1), &(j+1), ⟨tail⟩ⱼ, &j]` /
`tbshvAdjCert [cT n, cT m', ⟨tail⟩ᵢ, &i, &(i+1), &(j+1), ⟨tail⟩ⱼ, &j]`, `⟨tail⟩ᵢ = vRef (i + 1 + ct) m'`,
`⟨tail⟩ⱼ = vRef (j + 1 + ct') m'`. -/
noncomputable def sAdjWits (iw μ n m' ct ct' i j : V) : V :=
  if μ = 0 then ?[cTV n, cTV m', vRef iw n, vRef (i + 1 + ct) m', ^&i, ^&(i + 1), ^&(j + 1), vRef (j + 1 + ct') m', ^&j]
  else ?[cTV n, cTV m', vRef (i + 1 + ct) m', ^&i, ^&(i + 1), ^&(j + 1), vRef (j + 1 + ct') m', ^&j]

noncomputable def sAdjWitsDef : 𝚺₁.Semisentence 9 := .mkSigma
  “y iw μ n m' ct ct' i j. ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m' ∧ ∃ r, !vRefDef r iw n ∧
    ∃ ri, !vRefDef ri (i + 1 + ct) m' ∧ ∃ rj, !vRefDef rj (j + 1 + ct') m' ∧
    ∃ fi, !qqFvarDef fi i ∧ ∃ fi', !qqFvarDef fi' (i + 1) ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ fj', !qqFvarDef fj' (j + 1) ∧
    ∃ e₀, !mkVec₂Def e₀ rj fj ∧ ∃ e₁, !adjoinDef e₁ fj' e₀ ∧ ∃ e₂, !adjoinDef e₂ fi' e₁ ∧ ∃ e₃, !adjoinDef e₃ fi e₂ ∧
    ∃ e₄, !adjoinDef e₄ ri e₃ ∧ ∃ a₅, !adjoinDef a₅ r e₄ ∧ ∃ a₆, !adjoinDef a₆ cm a₅ ∧ ∃ A, !adjoinDef A cn a₆ ∧
    ∃ b₅, !adjoinDef b₅ cm e₄ ∧ ∃ B, !adjoinDef B cn b₅ ∧ ((μ = 0 → y = A) ∧ (μ ≠ 0 → y = B))”

instance sAdjWits_defined :
    𝚺₁.DefinedFunction (fun v : Fin 8 → V ↦ sAdjWits (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)) sAdjWitsDef := .mk
  fun v ↦ by
    simp [sAdjWitsDef, sAdjWits, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff]
    by_cases hμ : v 2 = 0 <;> simp [hμ]

noncomputable def sAdjRow (μ : V) : V := if μ = 0 then 181 else 172
def sAdjRowDef : 𝚺₀.Semisentence 2 := .mkSigma “y μ. (μ = 0 → y = 181) ∧ (μ ≠ 0 → y = 172)”
instance sAdjRow_defined : 𝚺₀-Function₁ (sAdjRow : V → V) via sAdjRowDef := .mk fun v ↦ by
  simp [sAdjRowDef, sAdjRow, numeral_eq_natCast]
  by_cases hμ : v 1 = 0 <;> simp [hμ]

/-- The vector node's certificate: the entry's pass `yt`, the tail's pass `yv`, the tail's `utvPi` bridge
(rows 38/39 on the source tail), then the adjoin certificate. -/
noncomputable def sAdjSteps (W iw μ n m' ct ct' i j yt yv : V) : V :=
  appendV yt (appendV yv
    ?[mkStep W 38 ?[cTV m', cTV n, vRef (i + 1 + ct) m'], mkStep W 39 ?[cTV m', vRef (i + 1 + ct) m'],
      mkStep W (sAdjRow μ) (sAdjWits iw μ n m' ct ct' i j)])

noncomputable def sAdjStepsDef : 𝚺₁.Semisentence 12 := .mkSigma
  “y W iw μ n m' ct ct' i j yt yv. ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m' ∧ ∃ ri, !vRefDef ri (i + 1 + ct) m' ∧
    ∃ e₁₀, !mkVec₂Def e₁₀ cn ri ∧ ∃ e₁, !adjoinDef e₁ cm e₁₀ ∧ ∃ s₁, !mkStepDef s₁ W 38 e₁ ∧
    ∃ e₂, !mkVec₂Def e₂ cm ri ∧ ∃ s₂, !mkStepDef s₂ W 39 e₂ ∧
    ∃ ρ, !sAdjRowDef ρ μ ∧ ∃ e₃, !sAdjWitsDef e₃ iw μ n m' ct ct' i j ∧ ∃ s₃, !mkStepDef s₃ W ρ e₃ ∧
    ∃ l₃, !mkVec₁Def l₃ s₃ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ ∃ l, !adjoinDef l s₁ l₂ ∧
    ∃ S, !appendVDef S yv l ∧ !appendVDef y yt S”

instance sAdjSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 11 → V ↦ sAdjSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10)) sAdjStepsDef := .mk
  fun v ↦ by
    simp [sAdjStepsDef, sAdjSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff,
      sAdjRow_defined.iff, sAdjWits_defined.iff, appendV_defined.iff]

end subTermBuilders

/-! #### The fixpoint on `⟪tg, μ, n, x, i, j, y⟫` (`tg = 0`: term `x`; `tg = 1`: `x = ⟪k, v, m'⟫`), parameters `![W, w, iw, m]` -/

namespace SubT

def Cases (W w iw m : V) (C : Set V) (tg μ n x i j y : V) : Prop :=
  (tg = 0 ∧ ∃ z < x, x = ^#z ∧ y = sBvarSteps W w iw m μ n z i j) ∨
  (tg = 0 ∧ ∃ a < x, x = ^&a ∧ y = sFvarSteps W iw μ n a i j) ∨
  (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ v < x, x = ^func k f v ∧ ∃ yv ≤ y,
    ⟪1, μ, n, ⟪k, v, k⟫, i + 1, j + 1, yv⟫ ∈ C ∧ y = sFuncSteps W iw μ n k f i j yv) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m' ≤ q, q = ⟪v, m'⟫ ∧ m' = 0 ∧ y = sNilSteps W iw μ n) ∨
  (tg = 1 ∧ ∃ k ≤ x, ∃ q ≤ x, x = ⟪k, q⟫ ∧ ∃ v ≤ q, ∃ m' ≤ q, q = ⟪v, m'⟫ ∧ ∃ m'' < m', m' = m'' + 1 ∧
    ∃ yt ≤ y, ∃ yv ≤ y, ⟪0, μ, n, nthFromEnd v m'', i + 1, j + 1, yt⟫ ∈ C ∧
    ⟪1, μ, n, ⟪k, v, m''⟫, i + 1 + descCountT W n (nthFromEnd v m''), j + 1 + subImgCount W w m μ n (nthFromEnd v m''), yv⟫ ∈ C ∧
    y = sAdjSteps W iw μ n m'' (descCountT W n (nthFromEnd v m'')) (subImgCount W w m μ n (nthFromEnd v m'')) i j yt yv)

def Phi (W w iw m : V) (C : Set V) (pr : V) : Prop :=
  ∃ tg ≤ pr, ∃ q₁ ≤ pr, pr = ⟪tg, q₁⟫ ∧ ∃ μ ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪μ, q₂⟫ ∧ ∃ n ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪n, q₃⟫ ∧
  ∃ x ≤ q₃, ∃ q₄ ≤ q₃, q₃ = ⟪x, q₄⟫ ∧ ∃ i ≤ q₄, ∃ q₅ ≤ q₄, q₄ = ⟪i, q₅⟫ ∧ ∃ j ≤ q₅, ∃ y ≤ q₅, q₅ = ⟪j, y⟫ ∧
  Cases W w iw m C tg μ n x i j y

lemma phi_unpack (W w iw m : V) (C : Set V) (pr : V) :
    Phi W w iw m C pr ↔ ∃ tg μ n x i j y, pr = ⟪tg, μ, n, x, i, j, y⟫ ∧ Cases W w iw m C tg μ n x i j y := by
  constructor
  · rintro ⟨tg, _, q₁, _, rfl, μ, _, q₂, _, rfl, n, _, q₃, _, rfl, x, _, q₄, _, rfl, i, _, q₅, _, rfl, j, _, y, _, rfl, h⟩
    exact ⟨tg, μ, n, x, i, j, y, rfl, h⟩
  · rintro ⟨tg, μ, n, x, i, j, y, rfl, h⟩
    exact ⟨tg, le_pair_left _ _, _, le_pair_right _ _, rfl, μ, le_pair_left _ _, _, le_pair_right _ _, rfl,
      n, le_pair_left _ _, _, le_pair_right _ _, rfl, x, le_pair_left _ _, _, le_pair_right _ _, rfl,
      i, le_pair_left _ _, _, le_pair_right _ _, rfl, j, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W w iw m : V} {C : Set V} {tg μ n x i j y : V} (h : Cases W w iw m C tg μ n x i j y) :
    Phi W w iw m C ⟪tg, μ, n, x, i, j, y⟫ := (phi_unpack W w iw m C _).mpr ⟨tg, μ, n, x, i, j, y, rfl, h⟩

lemma cases_of_phi {W w iw m : V} {C : Set V} {tg μ n x i j y : V} (h : Phi W w iw m C ⟪tg, μ, n, x, i, j, y⟫) :
    Cases W w iw m C tg μ n x i j y := by
  obtain ⟨tg', μ', n', x', i', j', y', e, h⟩ := (phi_unpack W w iw m C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 4 := ⟨.mkDelta
  (.mkSigma “pr C W w iw m.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ μ <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ μ q₂ ∧ ∃ n <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ n q₃ ∧
    ∃ x <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ x q₄ ∧ ∃ i <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ i q₅ ∧ ∃ j <⁺ q₅, ∃ y <⁺ q₅, !pairDef q₅ j y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∃ s, !sBvarStepsDef s W w iw m μ n z i j ∧ y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∃ s, !sFvarStepsDef s W iw μ n a i j ∧ y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ v < x, !qqFuncDef x k f v ∧ ∃ yv <⁺ y, ∃ x₁, !pairDef x₁ v k ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₅, !pairDef r₅ (j + 1) yv ∧ ∃ r₄, !pairDef r₄ (i + 1) r₅ ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧
        :⟪1, μ, r₂⟫:∈ C ∧ ∃ s, !sFuncStepsDef s W iw μ n k f i j yv ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m' <⁺ q, !pairDef q v m' ∧ m' = 0 ∧ ∃ s, !sNilStepsDef s W iw μ n ∧ y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m' <⁺ q, !pairDef q v m' ∧ ∃ m'' < m', m' = m'' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∃ t, !nthFromEndDef t v m'' ∧ ∃ ct, !descCountTDef ct W n t ∧ ∃ ct', !subImgCountDef ct' W w m μ n t ∧
        ∃ p₅, !pairDef p₅ (j + 1) yt ∧ ∃ p₄, !pairDef p₄ (i + 1) p₅ ∧ ∃ p₃, !pairDef p₃ t p₄ ∧ ∃ p₂, !pairDef p₂ n p₃ ∧
        :⟪0, μ, p₂⟫:∈ C ∧ ∃ x₁, !pairDef x₁ v m'' ∧ ∃ x₂, !pairDef x₂ k x₁ ∧
        ∃ r₅, !pairDef r₅ (j + 1 + ct') yv ∧ ∃ r₄, !pairDef r₄ (i + 1 + ct) r₅ ∧ ∃ r₃, !pairDef r₃ x₂ r₄ ∧ ∃ r₂, !pairDef r₂ n r₃ ∧
        :⟪1, μ, r₂⟫:∈ C ∧ ∃ s, !sAdjStepsDef s W iw μ n m'' ct ct' i j yt yv ∧ y = s) )”)
  (.mkPi “pr C W w iw m.
    ∃ tg <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr tg q₁ ∧ ∃ μ <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ μ q₂ ∧ ∃ n <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ n q₃ ∧
    ∃ x <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ x q₄ ∧ ∃ i <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ i q₅ ∧ ∃ j <⁺ q₅, ∃ y <⁺ q₅, !pairDef q₅ j y ∧
    ( (tg = 0 ∧ ∃ z < x, !qqBvarDef x z ∧ ∀ s, !sBvarStepsDef s W w iw m μ n z i j → y = s) ∨
      (tg = 0 ∧ ∃ a < x, !qqFvarDef x a ∧ ∀ s, !sFvarStepsDef s W iw μ n a i j → y = s) ∨
      (tg = 0 ∧ ∃ k < x, ∃ f < x, ∃ v < x, !qqFuncDef x k f v ∧ ∃ yv <⁺ y, ∀ x₁, !pairDef x₁ v k → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₅, !pairDef r₅ (j + 1) yv → ∀ r₄, !pairDef r₄ (i + 1) r₅ → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ →
        :⟪1, μ, r₂⟫:∈ C ∧ ∀ s, !sFuncStepsDef s W iw μ n k f i j yv → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m' <⁺ q, !pairDef q v m' ∧ m' = 0 ∧ ∀ s, !sNilStepsDef s W iw μ n → y = s) ∨
      (tg = 1 ∧ ∃ k <⁺ x, ∃ q <⁺ x, !pairDef x k q ∧ ∃ v <⁺ q, ∃ m' <⁺ q, !pairDef q v m' ∧ ∃ m'' < m', m' = m'' + 1 ∧
        ∃ yt <⁺ y, ∃ yv <⁺ y, ∀ t, !nthFromEndDef t v m'' → ∀ ct, !descCountTDef ct W n t → ∀ ct', !subImgCountDef ct' W w m μ n t →
        ∀ p₅, !pairDef p₅ (j + 1) yt → ∀ p₄, !pairDef p₄ (i + 1) p₅ → ∀ p₃, !pairDef p₃ t p₄ → ∀ p₂, !pairDef p₂ n p₃ →
        :⟪0, μ, p₂⟫:∈ C ∧ ∀ x₁, !pairDef x₁ v m'' → ∀ x₂, !pairDef x₂ k x₁ →
        ∀ r₅, !pairDef r₅ (j + 1 + ct') yv → ∀ r₄, !pairDef r₄ (i + 1 + ct) r₅ → ∀ r₃, !pairDef r₃ x₂ r₄ → ∀ r₂, !pairDef r₂ n r₃ →
        :⟪1, μ, r₂⟫:∈ C ∧ ∀ s, !sAdjStepsDef s W iw μ n m'' ct ct' i j yt yv → y = s) )”)⟩

set_option maxHeartbeats 4000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0) (v 1) (v 2) (v 3)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, sBvarSteps_defined.iff, sFvarSteps_defined.iff, sFuncSteps_defined.iff, sNilSteps_defined.iff,
        sAdjSteps_defined.iff, nthFromEnd_defined.iff, descCountT_defined.iff, subImgCount_defined.iff, numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, sBvarSteps_defined.iff, sFvarSteps_defined.iff, sFuncSteps_defined.iff, sNilSteps_defined.iff,
        sAdjSteps_defined.iff, nthFromEnd_defined.iff, descCountT_defined.iff, subImgCount_defined.iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC v pr h
    change Phi (v 0) (v 1) (v 2) (v 3) C pr at h
    change Phi (v 0) (v 1) (v 2) (v 3) C' pr
    rw [phi_unpack] at h ⊢
    obtain ⟨tg, μ, n, x, i, j, y, rfl, h⟩ := h
    refine ⟨tg, μ, n, x, i, j, y, rfl, ?_⟩
    rcases h with h | h | ⟨h0, k, hk, f, hf, v', hv, rfl, yv, hyv, h₁, rfl⟩ | h |
      ⟨h1, k, hk, q, hq, rfl, v', hv, m', hm, rfl, m'', hm', rfl, yt, hyt, yv, hyv, h₁, h₂, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl ⟨h0, k, hk, f, hf, v', hv, rfl, yv, hyv, hC h₁, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, k, hk, _, hq, rfl, v', hv, _, hm, rfl, m'', hm', rfl, yt, hyt, yv, hyv,
        hC h₁, hC h₂, rfl⟩)))

instance : construction.Finite V where
  finite := by
    intro C v pr h
    change Phi (v 0) (v 1) (v 2) (v 3) C pr at h
    change ∃ m, Phi (v 0) (v 1) (v 2) (v 3) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨tg, μ, n, x, i, j, y, rfl, h⟩ := h
    rcases h with h | h | ⟨h0, k, hk, f, hf, v', hv, hx', yv, hyv, h₁, hy'⟩ | h |
      ⟨h1, k, hk, q, hq, hx', v', hv, m', hm, hq', m'', hm', hmm, yt, hyt, yv, hyv, h₁, h₂, hy'⟩
    · exact ⟨0, tg, μ, n, x, i, j, y, rfl, Or.inl h⟩
    · exact ⟨0, tg, μ, n, x, i, j, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨⟪1, μ, n, ⟪k, v', k⟫, i + 1, j + 1, yv⟫ + 1, tg, μ, n, x, i, j, y, rfl,
        Or.inr (Or.inr (Or.inl ⟨h0, k, hk, f, hf, v', hv, hx', yv, hyv, ⟨h₁, lt_add_one _⟩, hy'⟩))⟩
    · exact ⟨0, tg, μ, n, x, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪0, μ, n, nthFromEnd v' m'', i + 1, j + 1, yt⟫ +
          ⟪1, μ, n, ⟪k, v', m''⟫, i + 1 + descCountT (v 0) n (nthFromEnd v' m''),
            j + 1 + subImgCount (v 0) (v 1) (v 3) μ n (nthFromEnd v' m''), yv⟫ + 1,
        tg, μ, n, x, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, k, hk, q, hq, hx', v', hv, m', hm, hq', m'', hm', hmm, yt, hyt, yv, hyv,
        ⟨h₁, ?_⟩, ⟨h₂, ?_⟩, hy'⟩)))⟩
      · exact lt_of_le_of_lt le_self_add (lt_add_one _)
      · exact lt_of_le_of_lt le_add_self (lt_add_one _)

lemma phi_term_iff (W w iw m : V) (C : Set V) (μ n t i j y : V) :
    Phi W w iw m C ⟪0, μ, n, t, i, j, y⟫ ↔
    ( (∃ z, t = ^#z ∧ y = sBvarSteps W w iw m μ n z i j) ∨
      (∃ a, t = ^&a ∧ y = sFvarSteps W iw μ n a i j) ∨
      (∃ k f v yv, t = ^func k f v ∧ yv ≤ y ∧ ⟪1, μ, n, ⟪k, v, k⟫, i + 1, j + 1, yv⟫ ∈ C ∧ y = sFuncSteps W iw μ n k f i j yv) ) := by
  constructor
  · intro h
    rcases cases_of_phi h with ⟨_, z, _, rfl, rfl⟩ | ⟨_, a, _, rfl, rfl⟩ | ⟨_, k, _, f, _, v, _, rfl, yv, hyv, hmem, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl ⟨z, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, f, v, yv, rfl, hyv, hmem, rfl⟩)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
  · intro h
    refine phi_of_cases ?_
    rcases h with ⟨z, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨k, f, v, yv, rfl, hyv, hmem, rfl⟩
    · exact Or.inl ⟨rfl, z, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, a, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, k, by simp, f, by simp, v, by simp, rfl, yv, hyv, hmem, rfl⟩))

lemma phi_vec_iff (W w iw m : V) (C : Set V) (μ n k v m' i j y : V) :
    Phi W w iw m C ⟪1, μ, n, ⟪k, v, m'⟫, i, j, y⟫ ↔
    ( (m' = 0 ∧ y = sNilSteps W iw μ n) ∨
      (∃ m'' yt yv, m' = m'' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ ⟪0, μ, n, nthFromEnd v m'', i + 1, j + 1, yt⟫ ∈ C ∧
        ⟪1, μ, n, ⟪k, v, m''⟫, i + 1 + descCountT W n (nthFromEnd v m''), j + 1 + subImgCount W w m μ n (nthFromEnd v m''), yv⟫ ∈ C ∧
        y = sAdjSteps W iw μ n m'' (descCountT W n (nthFromEnd v m'')) (subImgCount W w m μ n (nthFromEnd v m'')) i j yt yv) ) := by
  constructor
  · intro h
    rcases cases_of_phi h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, k', _, q, _, hx, v', _, m₁, _, hq, rfl, rfl⟩ |
      ⟨_, k', _, q, _, hx, v', _, m₁, _, hq, m'', _, rfl, yt, hyt, yv, hyv, hmem₁, hmem₂, rfl⟩
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)
    · obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hx
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hq
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hx
      obtain ⟨rfl, rfl⟩ := pair_ext_iff.mp hq
      exact Or.inr ⟨m'', yt, yv, rfl, hyt, hyv, hmem₁, hmem₂, rfl⟩
  · intro h
    refine phi_of_cases ?_
    rcases h with ⟨rfl, rfl⟩ | ⟨m'', yt, yv, rfl, hyt, hyv, hmem₁, hmem₂, rfl⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, 0, le_pair_right _ _, rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, k, le_pair_left _ _, _, le_pair_right _ _, rfl, v, le_pair_left _ _, m'' + 1, le_pair_right _ _, rfl, m'',
        lt_add_one _, rfl, yt, hyt, yv, hyv, hmem₁, hmem₂, rfl⟩)))

end SubT

/-- **The graph of the substitution/bshift term pass** on packed tuples. -/
def SubPacked (W w iw m pr : V) : Prop := SubT.construction.Fixpoint ![W, w, iw, m] pr
/-- `SubTGraph W w iw m μ n t i j y`: the pass of the term `t` (source at `&i`, image at `&j`) is the list `y`. -/
def SubTGraph (W w iw m μ n t i j y : V) : Prop := SubPacked W w iw m ⟪0, μ, n, t, i, j, y⟫
/-- `SubVGraph W w iw m μ n k v m' i j y`: the pass of the last `m'` entries of the vector `v` (of length `k`). -/
def SubVGraph (W w iw m μ n k v m' i j y : V) : Prop := SubPacked W w iw m ⟪1, μ, n, ⟪k, v, m'⟫, i, j, y⟫

noncomputable def subPackedDef : 𝚺₁.Semisentence 5 := .mkSigma “W w iw m pr. !SubT.blueprint.fixpointDef pr W w iw m”

instance subPacked_defined : 𝚺₁.Defined (fun v : Fin 5 → V ↦ SubPacked (v 0) (v 1) (v 2) (v 3) (v 4)) subPackedDef := .mk
  fun v ↦ by
    simp only [subPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [SubT.construction.eval_fixpointDef]
    rfl
instance subPacked_definable : 𝚺₁.Definable (fun v : Fin 5 → V ↦ SubPacked (v 0) (v 1) (v 2) (v 3) (v 4)) := subPacked_defined.to_definable

noncomputable def subTGraphDef : 𝚺₁.Semisentence 10 := .mkSigma
  “W w iw m μ n t i j y. ∃ q₅, !pairDef q₅ j y ∧ ∃ q₄, !pairDef q₄ i q₅ ∧ ∃ q₃, !pairDef q₃ t q₄ ∧ ∃ q₂, !pairDef q₂ n q₃ ∧
    ∃ q₁, !pairDef q₁ μ q₂ ∧ ∃ pr, !pairDef pr 0 q₁ ∧ !subPackedDef W w iw m pr”
noncomputable def subVGraphDef : 𝚺₁.Semisentence 12 := .mkSigma
  “W w iw m μ n k v m' i j y. ∃ x₁, !pairDef x₁ v m' ∧ ∃ x, !pairDef x k x₁ ∧
    ∃ q₅, !pairDef q₅ j y ∧ ∃ q₄, !pairDef q₄ i q₅ ∧ ∃ q₃, !pairDef q₃ x q₄ ∧ ∃ q₂, !pairDef q₂ n q₃ ∧
    ∃ q₁, !pairDef q₁ μ q₂ ∧ ∃ pr, !pairDef pr 1 q₁ ∧ !subPackedDef W w iw m pr”

instance subTGraph_defined :
    𝚺₁.Defined (fun v : Fin 10 → V ↦ SubTGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) subTGraphDef := .mk
  fun v ↦ by simp [subTGraphDef, subPacked_defined.iff, SubTGraph, numeral_eq_natCast]
instance subVGraph_defined :
    𝚺₁.Defined (fun v : Fin 12 → V ↦ SubVGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11)) subVGraphDef := .mk
  fun v ↦ by simp [subVGraphDef, subPacked_defined.iff, SubVGraph, numeral_eq_natCast]

lemma SubTGraph.case_iff {W w iw m μ n t i j y : V} :
    SubTGraph W w iw m μ n t i j y ↔
    ( (∃ z, t = ^#z ∧ y = sBvarSteps W w iw m μ n z i j) ∨
      (∃ a, t = ^&a ∧ y = sFvarSteps W iw μ n a i j) ∨
      (∃ k f v yv, t = ^func k f v ∧ yv ≤ y ∧ SubVGraph W w iw m μ n k v k (i + 1) (j + 1) yv ∧
        y = sFuncSteps W iw μ n k f i j yv) ) := by
  unfold SubTGraph SubPacked
  rw [SubT.construction.case]
  exact SubT.phi_term_iff W w iw m _ μ n t i j y

lemma SubVGraph.case_iff {W w iw m μ n k v m' i j y : V} :
    SubVGraph W w iw m μ n k v m' i j y ↔
    ( (m' = 0 ∧ y = sNilSteps W iw μ n) ∨
      (∃ m'' yt yv, m' = m'' + 1 ∧ yt ≤ y ∧ yv ≤ y ∧ SubTGraph W w iw m μ n (nthFromEnd v m'') (i + 1) (j + 1) yt ∧
        SubVGraph W w iw m μ n k v m'' (i + 1 + descCountT W n (nthFromEnd v m'')) (j + 1 + subImgCount W w m μ n (nthFromEnd v m'')) yv ∧
        y = sAdjSteps W iw μ n m'' (descCountT W n (nthFromEnd v m'')) (subImgCount W w m μ n (nthFromEnd v m'')) i j yt yv) ) := by
  unfold SubVGraph SubTGraph SubPacked
  rw [SubT.construction.case]
  exact SubT.phi_vec_iff W w iw m _ μ n k v m' i j y

section subInversion

attribute [local simp] qqBvar qqFvar qqFunc

lemma SubTGraph.bvar_iff {W w iw m μ n z i j y : V} : SubTGraph W w iw m μ n (^#z) i j y ↔ y = sBvarSteps W w iw m μ n z i j := by
  rw [SubTGraph.case_iff]; simp
lemma SubTGraph.fvar_iff {W w iw m μ n a i j y : V} : SubTGraph W w iw m μ n (^&a) i j y ↔ y = sFvarSteps W iw μ n a i j := by
  rw [SubTGraph.case_iff]; simp
lemma SubTGraph.func_iff {W w iw m μ n k f v i j y : V} :
    SubTGraph W w iw m μ n (^func k f v) i j y ↔
    ∃ yv, yv ≤ y ∧ SubVGraph W w iw m μ n k v k (i + 1) (j + 1) yv ∧ y = sFuncSteps W iw μ n k f i j yv := by
  rw [SubTGraph.case_iff]; simp
lemma SubVGraph.zero_iff {W w iw m μ n k v i j y : V} : SubVGraph W w iw m μ n k v 0 i j y ↔ y = sNilSteps W iw μ n := by
  rw [SubVGraph.case_iff]
  constructor
  · rintro (⟨_, rfl⟩ | ⟨m', _, _, h, _⟩)
    · rfl
    · exact absurd h.symm (succ_ne_zero' m')
  · intro h; exact Or.inl ⟨rfl, h⟩
lemma SubVGraph.succ_iff {W w iw m μ n k v m' i j y : V} :
    SubVGraph W w iw m μ n k v (m' + 1) i j y ↔
    ∃ yt yv, yt ≤ y ∧ yv ≤ y ∧ SubTGraph W w iw m μ n (nthFromEnd v m') (i + 1) (j + 1) yt ∧
      SubVGraph W w iw m μ n k v m' (i + 1 + descCountT W n (nthFromEnd v m')) (j + 1 + subImgCount W w m μ n (nthFromEnd v m')) yv ∧
      y = sAdjSteps W iw μ n m' (descCountT W n (nthFromEnd v m')) (subImgCount W w m μ n (nthFromEnd v m')) i j yt yv := by
  rw [SubVGraph.case_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨m'', yt, yv, h, hyt, hyv, h₁, h₂, rfl⟩)
    · exact absurd h (succ_ne_zero' m')
    · obtain rfl : m' = m'' := add_right_cancel h
      exact ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
  · rintro ⟨yt, yv, hyt, hyv, h₁, h₂, rfl⟩
    exact Or.inr ⟨m', yt, yv, rfl, hyt, hyv, h₁, h₂, rfl⟩

end subInversion

lemma le_sFuncSteps (W iw μ n k f i j yv : V) : yv ≤ sFuncSteps W iw μ n k f i j yv := le_appendV_left _ _
lemma le_sAdjSteps_left (W iw μ n m' ct ct' i j yt yv : V) : yt ≤ sAdjSteps W iw μ n m' ct ct' i j yt yv := le_appendV_left _ _
lemma le_sAdjSteps_right (W iw μ n m' ct ct' i j yt yv : V) : yv ≤ sAdjSteps W iw μ n m' ct ct' i j yt yv :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)

lemma subImg_func {n m k f v μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hkf : LAct.IsFunc k f) (hv : IsSemitermVec LAct k n v) :
    subImg w μ (^func k f v) = ^func k f (subImgVec w μ k v) := by
  unfold subImg subImgVec
  by_cases hμ : μ = 0
  · simp only [hμ, if_true]; exact termSubst_func hkf hv.isUTerm
  · simp only [hμ, if_false]; exact termBShift_func hkf hv.isUTerm

/-- The image count of a function node: the image vector's count plus one. -/
lemma subImgCount_func {n m k f v μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hkf : LAct.IsFunc k f) (hv : IsSemitermVec LAct k n v)
    (W : V) : subImgCount W w m μ n (^func k f v) =
      π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) k) + 1 := by
  rw [subImgCount, subImg_func hw hkf hv, descCountT_func W _ hkf (isSemitermVec_subImgVec hw hv).isUTerm]

/-- The image vector's count grows by the image entry's count plus one. -/
lemma subImgVec_count_succ {n m k v μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hv : IsSemitermVec LAct k n v) (W : V)
    {m' : V} (hm : m' + 1 ≤ k) :
    π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) (m' + 1)) =
      π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m') +
        subImgCount W w m μ n v.[k - (m' + 1)] + 1 := by
  have hvs := isSemitermVec_subImgVec hw hv
  have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
  have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
  have hnth : nthFromEnd (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m' =
      descT W (subAr m μ n) (subImgVec w μ k v).[k - (m' + 1)] := by
    rw [nthFromEnd_eq (a := k - (m' + 1)) (by rw [len_descTVec W _ hvs.isUTerm, tsub_add_cancel_of_le hm]),
      nth_descTVec W _ hvs.isUTerm hlt]
  rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair, nth_subImgVec hw hv hlt, subImgCount]; rfl

section subTermFun

set_option maxHeartbeats 4000000 in
/-- **Existence**, offsets bounded by `B` (Σ₁ motive): the source potential `i + descCountT t`, the image potential
`j + subImgCount t`. -/
lemma subTGraph_exists_bounded (W iw μ B : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) : ∀ t, IsSemiterm LAct n t →
    ∀ i ≤ B, ∀ j ≤ B, i + descCountT W n t ≤ B → j + subImgCount W w m μ n t ≤ B → ∃ y, SubTGraph W w iw m μ n t i j y := by
  refine IsSemiterm.induction 𝚺 ?_ ?_ ?_ ?_
  · simp only [SubTGraph, SubVGraph, subImgCount]; definability
  · intro z _ i _ j _ _ _; exact ⟨_, SubTGraph.bvar_iff.mpr rfl⟩
  · intro a i _ j _ _ _; exact ⟨_, SubTGraph.fvar_iff.mpr rfl⟩
  · intro k f v hkf hv ih i hi j hj hiB hjB
    rw [descCountT_func W n hkf hv.isUTerm] at hiB
    rw [subImgCount_func hw hkf hv] at hjB
    have key : ∀ m' ≤ k, ∀ i ≤ B, ∀ j ≤ B, i + π₁ (descriptionsAux W n (descTVec W n k v) m') ≤ B →
        j + π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m') ≤ B →
        ∃ yv, SubVGraph W w iw m μ n k v m' i j yv := by
      intro m'
      induction m' using ISigma1.sigma1_succ_induction with
      | hP => simp only [SubTGraph, SubVGraph]; definability
      | zero => intro _ i _ j _ _ _; exact ⟨_, SubVGraph.zero_iff.mpr rfl⟩
      | succ m' ihm =>
        intro hm i hi j hj hiB hjB
        have hvlen : len v = k := hv.lh
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth : nthFromEnd (descTVec W n k v) m' = descT W n v.[k - (m' + 1)] := by
          rw [nthFromEnd_eq (a := k - (m' + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
            nth_descTVec W n hv.isUTerm hlt]
        have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
          nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m' + 1)) =
            π₁ (descriptionsAux W n (descTVec W n k v) m') + descCountT W n v.[k - (m' + 1)] + 1 := by
          rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
        rw [hC] at hiB
        rw [subImgVec_count_succ hw hv W hm] at hjB
        have hiB' : i + 1 + descCountT W n v.[k - (m' + 1)] ≤ B :=
          le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1]))
            (add_le_add (le_refl i) (add_le_add le_add_self (le_refl 1)))) hiB
        have hjB' : j + 1 + subImgCount W w m μ n v.[k - (m' + 1)] ≤ B :=
          le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1]))
            (add_le_add (le_refl j) (add_le_add le_add_self (le_refl 1)))) hjB
        obtain ⟨yt, hyt⟩ := ih _ hlt (i + 1) (le_trans le_self_add hiB') (j + 1) (le_trans le_self_add hjB') hiB' hjB'
        obtain ⟨yv, hyv⟩ := ihm (le_trans le_self_add hm) (i + 1 + descCountT W n v.[k - (m' + 1)]) hiB'
          (j + 1 + subImgCount W w m μ n v.[k - (m' + 1)]) hjB'
          (le_trans (le_of_eq (by ring)) hiB) (le_trans (le_of_eq (by ring)) hjB)
        refine ⟨_, SubVGraph.succ_iff.mpr ⟨yt, yv, le_sAdjSteps_left _ _ _ _ _ _ _ _ _ _ _, le_sAdjSteps_right _ _ _ _ _ _ _ _ _ _ _,
          ?_, ?_, rfl⟩⟩
        · rw [hnth']; exact hyt
        · rw [hnth']; exact hyv
    obtain ⟨yv, hyv⟩ := key k le_rfl (i + 1) (le_trans (add_le_add (le_refl i) le_add_self) hiB) (j + 1)
      (le_trans (add_le_add (le_refl j) le_add_self) hjB)
      (le_trans (le_of_eq (by rw [add_assoc, add_comm 1])) hiB)
      (le_trans (le_of_eq (by rw [add_assoc, add_comm 1])) hjB)
    exact ⟨_, SubTGraph.func_iff.mpr ⟨yv, le_sFuncSteps _ _ _ _ _ _ _ _ _, hyv, rfl⟩⟩

lemma subTGraph_exists (W iw μ : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) {t : V} (ht : IsSemiterm LAct n t) (i j : V) :
    ∃ y, SubTGraph W w iw m μ n t i j y :=
  subTGraph_exists_bounded W iw μ (i + j + descCountT W n t + subImgCount W w m μ n t) hw t ht i
    (le_trans (le_trans le_self_add le_self_add) le_self_add) j (le_trans (le_trans le_add_self le_self_add) le_self_add)
    (le_trans (add_le_add le_self_add (le_refl _)) le_self_add)
    (by rw [show i + j + descCountT W n t + subImgCount W w m μ n t = j + subImgCount W w m μ n t + (i + descCountT W n t) by ring]
        exact le_self_add)

set_option maxHeartbeats 1000000 in
/-- **Uniqueness of the pass** (Π₁ motives, the vector level by an inner induction). -/
lemma subTGraph_unique (W w iw m μ n : V) : ∀ t, IsSemiterm LAct n t →
    ∀ i j y₁ y₂, SubTGraph W w iw m μ n t i j y₁ → SubTGraph W w iw m μ n t i j y₂ → y₁ = y₂ := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [SubTGraph, SubVGraph]; definability
  · intro z _ i j y₁ y₂ h₁ h₂
    rw [SubTGraph.bvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro a i j y₁ y₂ h₁ h₂
    rw [SubTGraph.fvar_iff] at h₁ h₂; rw [h₁, h₂]
  · intro k f v hkf hv ih i j y₁ y₂ h₁ h₂
    have hvlen : len v = k := hv.lh
    have key : ∀ m' ≤ k, ∀ i j z₁ z₂, SubVGraph W w iw m μ n k v m' i j z₁ → SubVGraph W w iw m μ n k v m' i j z₂ → z₁ = z₂ := by
      intro m'
      induction m' using ISigma1.pi1_succ_induction with
      | hP => simp only [SubTGraph, SubVGraph]; definability
      | zero =>
        intro _ i j z₁ z₂ hz₁ hz₂
        rw [SubVGraph.zero_iff] at hz₁ hz₂; rw [hz₁, hz₂]
      | succ m' ihm =>
        intro hm i j z₁ z₂ hz₁ hz₂
        obtain ⟨yt, yv, _, _, ht, hvv, rfl⟩ := SubVGraph.succ_iff.mp hz₁
        obtain ⟨yt', yv', _, _, ht', hvv', rfl⟩ := SubVGraph.succ_iff.mp hz₂
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
          nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at ht ht' hvv hvv'
        rw [ih _ hlt (i + 1) (j + 1) yt yt' ht ht', ihm (le_trans le_self_add hm) _ _ yv yv' hvv hvv']
    obtain ⟨yv, _, hyv, rfl⟩ := SubTGraph.func_iff.mp h₁
    obtain ⟨yv', _, hyv', rfl⟩ := SubTGraph.func_iff.mp h₂
    rw [key k le_rfl (i + 1) (j + 1) yv yv' hyv hyv']

set_option maxHeartbeats 1000000 in
lemma subVGraph_unique {W w iw m μ n k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m' ≤ k, ∀ i j y₁ y₂, SubVGraph W w iw m μ n k v m' i j y₁ → SubVGraph W w iw m μ n k v m' i j y₂ → y₁ = y₂ := by
  have hvlen : len v = k := hv.lh
  intro m'
  induction m' using ISigma1.pi1_succ_induction with
  | hP => simp only [SubTGraph, SubVGraph]; definability
  | zero =>
    intro _ i j z₁ z₂ hz₁ hz₂
    rw [SubVGraph.zero_iff] at hz₁ hz₂; rw [hz₁, hz₂]
  | succ m' ihm =>
    intro hm i j z₁ z₂ hz₁ hz₂
    obtain ⟨yt, yv, _, _, ht, hvv, rfl⟩ := SubVGraph.succ_iff.mp hz₁
    obtain ⟨yt', yv', _, _, ht', hvv', rfl⟩ := SubVGraph.succ_iff.mp hz₂
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
      nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at ht ht' hvv hvv'
    rw [subTGraph_unique W w iw m μ n _ (hv.nth hlt) (i + 1) (j + 1) yt yt' ht ht',
      ihm (le_trans le_self_add hm) _ _ yv yv' hvv hvv']

set_option maxHeartbeats 4000000 in
/-- **Existence at the vector level** (the source and image potentials). -/
lemma subVGraph_exists_bounded (W iw μ B : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m' ≤ k, ∀ i ≤ B, ∀ j ≤ B, i + π₁ (descriptionsAux W n (descTVec W n k v) m') ≤ B →
      j + π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m') ≤ B →
      ∃ y, SubVGraph W w iw m μ n k v m' i j y := by
  have hvlen : len v = k := hv.lh
  intro m'
  induction m' using ISigma1.sigma1_succ_induction with
  | hP => simp only [SubTGraph, SubVGraph]; definability
  | zero => intro _ i _ j _ _ _; exact ⟨_, SubVGraph.zero_iff.mpr rfl⟩
  | succ m' ihm =>
    intro hm i hi j hj hiB hjB
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth : nthFromEnd (descTVec W n k v) m' = descT W n v.[k - (m' + 1)] := by
      rw [nthFromEnd_eq (a := k - (m' + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hm]),
        nth_descTVec W n hv.isUTerm hlt]
    have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
      nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hC : π₁ (descriptionsAux W n (descTVec W n k v) (m' + 1)) =
        π₁ (descriptionsAux W n (descTVec W n k v) m') + descCountT W n v.[k - (m' + 1)] + 1 := by
      rw [descriptionsAux_succ, hnth, adjNode, pi₁_pair]; rfl
    rw [hC] at hiB
    rw [subImgVec_count_succ hw hv W hm] at hjB
    have hiB' : i + 1 + descCountT W n v.[k - (m' + 1)] ≤ B :=
      le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1]))
        (add_le_add (le_refl i) (add_le_add le_add_self (le_refl 1)))) hiB
    have hjB' : j + 1 + subImgCount W w m μ n v.[k - (m' + 1)] ≤ B :=
      le_trans (le_trans (le_of_eq (by rw [add_assoc, add_comm 1]))
        (add_le_add (le_refl j) (add_le_add le_add_self (le_refl 1)))) hjB
    obtain ⟨yt, hyt⟩ := subTGraph_exists_bounded W iw μ B hw _ (hv.nth hlt) (i + 1) (le_trans le_self_add hiB') (j + 1)
      (le_trans le_self_add hjB') hiB' hjB'
    obtain ⟨yv, hyv⟩ := ihm (le_trans le_self_add hm) (i + 1 + descCountT W n v.[k - (m' + 1)]) hiB'
      (j + 1 + subImgCount W w m μ n v.[k - (m' + 1)]) hjB'
      (le_trans (le_of_eq (by ring)) hiB) (le_trans (le_of_eq (by ring)) hjB)
    refine ⟨_, SubVGraph.succ_iff.mpr ⟨yt, yv, le_sAdjSteps_left _ _ _ _ _ _ _ _ _ _ _, le_sAdjSteps_right _ _ _ _ _ _ _ _ _ _ _,
      ?_, ?_, rfl⟩⟩
    · rw [hnth']; exact hyt
    · rw [hnth']; exact hyv

lemma subVGraph_exists (W iw μ : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) {k v : V} (hv : IsSemitermVec LAct k n v)
    {m' : V} (hm : m' ≤ k) (i j : V) : ∃ y, SubVGraph W w iw m μ n k v m' i j y :=
  subVGraph_exists_bounded W iw μ
    (i + j + π₁ (descriptionsAux W n (descTVec W n k v) m') + π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m'))
    hw hv m' hm i (le_trans (le_trans le_self_add le_self_add) le_self_add) j (le_trans (le_trans le_add_self le_self_add) le_self_add)
    (le_trans (add_le_add le_self_add (le_refl _)) le_self_add)
    (by rw [show i + j + π₁ (descriptionsAux W n (descTVec W n k v) m') +
          π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m') =
          j + π₁ (descriptionsAux W (subAr m μ n) (descTVec W (subAr m μ n) k (subImgVec w μ k v)) m') +
          (i + π₁ (descriptionsAux W n (descTVec W n k v) m')) by ring]
        exact le_self_add)

lemma subVGraph_existsUnique_total (W w iw m μ n k v m' i j : V) :
    ∃! y, (((μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemitermVec LAct k n v ∧ m' ≤ k) → SubVGraph W w iw m μ n k v m' i j y) ∧
      (¬((μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemitermVec LAct k n v ∧ m' ≤ k) → y = 0) := by
  by_cases h : (μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemitermVec LAct k n v ∧ m' ≤ k
  · obtain ⟨y, hy⟩ := subVGraph_exists W iw μ h.1 h.2.1 h.2.2 i j
    exact ⟨y, ⟨fun _ ↦ hy, fun hn ↦ absurd h hn⟩, fun y' hy' ↦ subVGraph_unique h.2.1 m' h.2.2 i j y' y (hy'.1 h) hy⟩
  · simp [h]

/-- The vector-level pass as a function (`0` off the domain). -/
noncomputable def subV (W w iw m μ n k v m' i j : V) : V := Classical.choose! (subVGraph_existsUnique_total W w iw m μ n k v m' i j)

theorem subV_graph {W w iw m μ n k v m' i j : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hv : IsSemitermVec LAct k n v) (hm : m' ≤ k) :
    SubVGraph W w iw m μ n k v m' i j (subV W w iw m μ n k v m' i j) :=
  (Classical.choose!_spec (subVGraph_existsUnique_total W w iw m μ n k v m' i j)).1 ⟨hw, hv, hm⟩
lemma subV_eq_of_graph {W w iw m μ n k v m' i j y : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (hv : IsSemitermVec LAct k n v) (hm : m' ≤ k)
    (hy : SubVGraph W w iw m μ n k v m' i j y) : subV W w iw m μ n k v m' i j = y :=
  subVGraph_unique hv m' hm i j _ _ (subV_graph hw hv hm) hy

noncomputable def subVDef : 𝚺₁.Semisentence 12 := .mkSigma
  “y W w iw m μ n k v m' i j.
    (((μ = 0 → !(isSemitermVec LAct).pi n m w) ∧ !(isSemitermVec LAct).pi k n v ∧ m' ≤ k) → !subVGraphDef W w iw m μ n k v m' i j y) ∧
    (((μ = 0 → !(isSemitermVec LAct).sigma n m w) → !(isSemitermVec LAct).sigma k n v → k < m') → y = 0)”

instance subV_defined :
    𝚺₁.DefinedFunction (fun x : Fin 11 → V ↦ subV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) (x 10)) subVDef := .mk
  fun v ↦ by
    simp [subVDef, HierarchySymbol.Semiformula.val_sigma, subVGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df, subV,
      Classical.choose!_eq_iff_right]

lemma subTGraph_existsUnique_total (W w iw m μ n t i j : V) :
    ∃! y, (((μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemiterm LAct n t) → SubTGraph W w iw m μ n t i j y) ∧
      (¬((μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemiterm LAct n t) → y = 0) := by
  by_cases h : (μ = 0 → IsSemitermVec LAct n m w) ∧ IsSemiterm LAct n t
  · obtain ⟨y, hy⟩ := subTGraph_exists W iw μ h.1 h.2 i j
    exact ⟨y, ⟨fun _ ↦ hy, fun hn ↦ absurd h hn⟩, fun y' hy' ↦ subTGraph_unique W w iw m μ n t h.2 i j y' y (hy'.1 h) hy⟩
  · simp [h]

/-- The term-level pass as a function (`0` off the domain). -/
noncomputable def subT (W w iw m μ n t i j : V) : V := Classical.choose! (subTGraph_existsUnique_total W w iw m μ n t i j)

theorem subT_graph {W w iw m μ n t i j : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (ht : IsSemiterm LAct n t) :
    SubTGraph W w iw m μ n t i j (subT W w iw m μ n t i j) :=
  (Classical.choose!_spec (subTGraph_existsUnique_total W w iw m μ n t i j)).1 ⟨hw, ht⟩
lemma subT_eq_of_graph {W w iw m μ n t i j y : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (ht : IsSemiterm LAct n t)
    (hy : SubTGraph W w iw m μ n t i j y) : subT W w iw m μ n t i j = y :=
  subTGraph_unique W w iw m μ n t ht i j _ _ (subT_graph hw ht) hy

noncomputable def subTDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W w iw m μ n t i j.
    (((μ = 0 → !(isSemitermVec LAct).pi n m w) ∧ !(isSemiterm LAct).pi n t) → !subTGraphDef W w iw m μ n t i j y) ∧
    (((μ = 0 → !(isSemitermVec LAct).sigma n m w) → ¬!(isSemiterm LAct).sigma n t) → y = 0)”

instance subT_defined :
    𝚺₁.DefinedFunction (fun x : Fin 9 → V ↦ subT (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8)) subTDef := .mk
  fun v ↦ by
    simp [subTDef, HierarchySymbol.Semiformula.val_sigma, subTGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df,
      (IsSemiterm.defined (L := LAct)).proper.iff', (IsSemiterm.defined (L := LAct)).df, subT,
      Classical.choose!_eq_iff_right]

/-! #### The equations -/

end subTermFun

/-! #### The structure of the lists: tags, `NoDrop`, shift-freeness, lengths -/

section subTStruct

lemma ctag_sFuncRow {W : V} (hWp : W = certPieces) (μ ev : V) : sTag (mkStep W (sFuncRow μ) ev) = 0 := by
  by_cases hμ : μ = 0
  · rw [sFuncRow, if_pos hμ]; exact ctag_termSubstFuncCert hWp ev
  · rw [sFuncRow, if_neg hμ]; exact ctag_termBShiftFuncCert hWp ev
lemma ctag_sAdjRow {W : V} (hWp : W = certPieces) (μ ev : V) : sTag (mkStep W (sAdjRow μ) ev) = 0 := by
  by_cases hμ : μ = 0
  · rw [sAdjRow, if_pos hμ]; exact ctag_tsvAdjCert hWp ev
  · rw [sAdjRow, if_neg hμ]; exact ctag_tbshvAdjCert hWp ev

lemma sNilSteps_struct {W : V} (hWp : W = certPieces) (iw μ n : V) :
    NoDrop (sNilSteps W iw μ n) ∧ shiftsV (sNilSteps W iw μ n) = 0 ∧ len (sNilSteps W iw μ n) = 1 := by
  by_cases hμ : μ = 0
  · rw [sNilSteps, if_pos hμ]
    have ht := ctag_tsvNilCert hWp ?[vRef iw n]
    exact ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, by simp⟩
  · rw [sNilSteps, if_neg hμ]
    have ht := ctag_tbshvNilCert hWp ?[cTV 0]
    exact ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, by simp⟩

lemma sFvarSteps_struct {W : V} (hWp : W = certPieces) (iw μ n x i j : V) :
    NoDrop (sFvarSteps W iw μ n x i j) ∧ shiftsV (sFvarSteps W iw μ n x i j) = 0 ∧ len (sFvarSteps W iw μ n x i j) = 1 := by
  by_cases hμ : μ = 0
  · rw [sFvarSteps, if_pos hμ]
    have ht := ctag_termSubstFvarCert hWp ?[^&i, cTV x, vRef iw n, ^&j]
    exact ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, by simp⟩
  · rw [sFvarSteps, if_neg hμ]
    have ht := ctag_termBShiftFvarCert hWp ?[cTV x, ^&i, ^&j]
    exact ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, by simp⟩

lemma sFuncSteps_struct {W : V} (hWp : W = certPieces) (iw μ n k f i j yv : V) (hv : NoDrop yv) (hs : shiftsV yv = 0) :
    NoDrop (sFuncSteps W iw μ n k f i j yv) ∧ shiftsV (sFuncSteps W iw μ n k f i j yv) = 0 ∧
    len (sFuncSteps W iw μ n k f i j yv) = len yv + 2 := by
  have h₁ := ctag_certFuncRow hWp k f (0 : V)
  have h₂ := ctag_sFuncRow hWp μ (sFuncWits iw μ n k f i j)
  refine ⟨noDrop_appendV hv (noDrop_cons (Or.inl h₁) (noDrop_single (Or.inl h₂))), ?_, ?_⟩
  · rw [sFuncSteps, shiftsV_appendV, hs, shiftsV_cons_tag0 h₁, shiftsV_single_tag0 h₂, add_zero]
  · rw [sFuncSteps, len_appendV, len_adjoin, len_adjoin, len_nil]; ring

lemma sAdjSteps_struct {W : V} (hWp : W = certPieces) (iw μ n m' ct ct' i j yt yv : V)
    (ht : NoDrop yt) (hst : shiftsV yt = 0) (hv : NoDrop yv) (hsv : shiftsV yv = 0) :
    NoDrop (sAdjSteps W iw μ n m' ct ct' i j yt yv) ∧ shiftsV (sAdjSteps W iw μ n m' ct ct' i j yt yv) = 0 ∧
    len (sAdjSteps W iw μ n m' ct ct' i j yt yv) = len yt + (len yv + 3) := by
  have h₁ := ctag_cert38 hWp ?[cTV m', cTV n, vRef (i + 1 + ct) m']
  have h₂ := ctag_cert39 hWp ?[cTV m', vRef (i + 1 + ct) m']
  have h₃ := ctag_sAdjRow hWp μ (sAdjWits iw μ n m' ct ct' i j)
  refine ⟨noDrop_appendV ht (noDrop_appendV hv (noDrop_cons (Or.inl h₁) (noDrop_cons (Or.inl h₂) (noDrop_single (Or.inl h₃))))), ?_, ?_⟩
  · rw [sAdjSteps, shiftsV_appendV, shiftsV_appendV, hst, hsv, shiftsV_cons_tag0 h₁, shiftsV_cons_tag0 h₂, shiftsV_single_tag0 h₃]
    ring
  · rw [sAdjSteps, len_appendV, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

/-- The bound-variable leaf: `NoDrop`, shift-free, and `len ≤ z + 12|w.[z]| + 3` in mode `0` (`= 1` otherwise). -/
lemma sBvarSteps_struct {W : V} (hWp : W = certPieces) {n m w μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (iw : V) {z : V} (hz : z < n)
    (i j : V) :
    NoDrop (sBvarSteps W w iw m μ n z i j) ∧ shiftsV (sBvarSteps W w iw m μ n z i j) = 0 ∧
    len (sBvarSteps W w iw m μ n z i j) + 4 ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 := by
  by_cases hμ : μ = 0
  · rw [sBvarSteps, if_pos hμ]
    have hchain := nthChain_graph (W := W) (s := 0) (j := n) (d := z) (off := iw) (hw hμ) (by simp) hz
    obtain ⟨hnd₁, hs₁, _, hl₁⟩ := nthCGraph_struct hWp m w z 0 n iw _ _ hchain
    have hwz : IsSemiterm LAct m w.[z] := (hw hμ).nth hz
    obtain ⟨hnd₃, hs₃⟩ := passTGraph_noDrop_shifts W 1 m hWp _ hwz j (nthChainE W m w 0 n z iw) _ (passT_graph hwz)
    have hl₃ := len_passTGraph_le W 1 m _ hwz j (nthChainE W m w 0 n z iw) _ (passT_graph hwz)
    have h₂ := ctag_termSubstBvarCert hWp ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)]
    have h₄ := ctag_congTSubstL hWp ?[^&(nthChainE W m w 0 n z iw), ^&j, ^&iw, ^&i]
    refine ⟨noDrop_appendV hnd₁ (noDrop_appendV (noDrop_single (Or.inl h₂)) (noDrop_appendV hnd₃ (noDrop_single (Or.inl h₄)))), ?_, ?_⟩
    · rw [shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, hs₁, shiftsV_single_tag0 h₂, hs₃, shiftsV_single_tag0 h₄]; simp
    · rw [len_appendV, len_appendV, len_appendV, hl₁, len_adjoin, len_nil, len_adjoin, len_nil]
      calc z + 1 + (0 + 1 + (len (passT W 1 m w.[z] j (nthChainE W m w 0 n z iw)) + (0 + 1))) + 4
          = (len (passT W 1 m w.[z] j (nthChainE W m w 0 n z iw)) + 4) + (z + 3) := by ring
        _ ≤ 12 * termLen LAct w.[z] + (z + 3) := add_le_add hl₃ (le_refl _)
        _ ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 := le_self_add
  · rw [sBvarSteps, if_neg hμ]
    have ht := ctag_termBShiftBvarCert hWp ?[cTV z, ^&i, ^&j]
    refine ⟨noDrop_single (Or.inl ht), shiftsV_single_tag0 ht, ?_⟩
    rw [len_adjoin, len_nil]
    calc (0 : V) + 1 + 4 = 5 := by norm_num
      _ ≤ 5 + (12 * termLen LAct w.[z] + (z + 2)) := le_self_add
      _ = 12 * termLen LAct w.[z] + (z + 3) + 4 := by ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
/-- **The pass drops nothing and introduces no eigenvariable** (Π₁ motive over the graph). -/
lemma subTGraph_noDrop_shifts (W iw μ : V) (hWp : W = certPieces) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) :
    ∀ t, IsSemiterm LAct n t → ∀ i j y : V, SubTGraph W w iw m μ n t i j y → NoDrop y ∧ shiftsV y = 0 := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [SubTGraph, SubVGraph]; definability
  · intro z hz i j y hy
    rw [SubTGraph.bvar_iff.mp hy]
    exact ⟨(sBvarSteps_struct hWp hw iw hz i j).1, (sBvarSteps_struct hWp hw iw hz i j).2.1⟩
  · intro a i j y hy
    rw [SubTGraph.fvar_iff.mp hy]
    exact ⟨(sFvarSteps_struct hWp iw μ n a i j).1, (sFvarSteps_struct hWp iw μ n a i j).2.1⟩
  · intro k f v hkf hv ih i j y hy
    have key : ∀ m' ≤ k, ∀ i j z : V, SubVGraph W w iw m μ n k v m' i j z → NoDrop z ∧ shiftsV z = 0 := by
      intro m'
      induction m' using ISigma1.pi1_succ_induction with
      | hP => simp only [SubTGraph, SubVGraph]; definability
      | zero =>
        intro _ i j z hz
        rw [SubVGraph.zero_iff.mp hz]
        exact ⟨(sNilSteps_struct hWp iw μ n).1, (sNilSteps_struct hWp iw μ n).2.1⟩
      | succ m' ihm =>
        intro hm i j z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
        have hvlen : len v = k := hv.lh
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
          nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt
        obtain ⟨ht, hst⟩ := ih _ hlt (i + 1) (j + 1) yt hyt
        obtain ⟨hv', hsv⟩ := ihm (le_trans le_self_add hm) _ _ yv hyv
        exact ⟨(sAdjSteps_struct hWp iw μ n m' _ _ i j yt yv ht hst hv' hsv).1,
          (sAdjSteps_struct hWp iw μ n m' _ _ i j yt yv ht hst hv' hsv).2.1⟩
    obtain ⟨yv, _, hyv, rfl⟩ := SubTGraph.func_iff.mp hy
    obtain ⟨hv', hsv⟩ := key k le_rfl (i + 1) (j + 1) yv hyv
    exact ⟨(sFuncSteps_struct hWp iw μ n k f i j yv hv' hsv).1, (sFuncSteps_struct hWp iw μ n k f i j yv hv' hsv).2.1⟩

lemma subVGraph_noDrop_shifts {W iw μ : V} (hWp : W = certPieces) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w)
    {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m' ≤ k, ∀ i j z : V, SubVGraph W w iw m μ n k v m' i j z → NoDrop z ∧ shiftsV z = 0 := by
  intro m'
  induction m' using ISigma1.pi1_succ_induction with
  | hP => simp only [SubTGraph, SubVGraph]; definability
  | zero =>
    intro _ i j z hz
    rw [SubVGraph.zero_iff.mp hz]
    exact ⟨(sNilSteps_struct hWp iw μ n).1, (sNilSteps_struct hWp iw μ n).2.1⟩
  | succ m' ihm =>
    intro hm i j z hz
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
    have hvlen : len v = k := hv.lh
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
      nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt
    obtain ⟨ht, hst⟩ := subTGraph_noDrop_shifts W iw μ hWp hw _ (hv.nth hlt) (i + 1) (j + 1) yt hyt
    obtain ⟨hv', hsv⟩ := ihm (le_trans le_self_add hm) _ _ yv hyv
    exact ⟨(sAdjSteps_struct hWp iw μ n m' _ _ i j yt yv ht hst hv' hsv).1,
      (sAdjSteps_struct hWp iw μ n m' _ _ i j yt yv ht hst hv' hsv).2.1⟩

/-- `|w.[z]| ≤ Σ|w|`. -/
lemma termLen_nth_le_listSum {n m w z : V} (hw : IsSemitermVec LAct n m w) (hz : z < n) :
    termLen LAct w.[z] ≤ listSum (termLenVec LAct n w) := by
  rw [← nth_termLenVec hw.isUTerm hz]
  exact nth_le_listSum _ _ (by rw [len_termLenVec hw.isUTerm]; exact hz)

/-- `12 a ≤ 12 (z + 1) a` and `z + 7 ≤ 12 (z + 1)`: the leaf arithmetic. -/
lemma twelve_mul_le_succ_mul (z a : V) : 12 * a ≤ 12 * (z + 1) * a := by
  rw [show 12 * a = 12 * 1 * a by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le_add_self zero_le) zero_le
lemma five_le_twelve_mul (a b : V) : (5 : V) ≤ 12 * (a + 1) * (b + 1) := by
  calc (5 : V) ≤ 12 := by norm_num
    _ ≤ 12 * (a + 1) := le_mul_of_one_le_right zero_le le_add_self
    _ ≤ 12 * (a + 1) * (b + 1) := le_mul_of_one_le_right zero_le le_add_self

set_option maxHeartbeats 2000000 in
/-- **The pass has `≤ 12|t|(Σ|w| + 1)` steps** (the bound-variable leaves carry a chain and an identification pass of
the substituted entry; `Σ|w| = listSum (termLenVec n w)`). -/
lemma len_subTGraph_le {W : V} (hWp : W = certPieces) (iw μ : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) :
    ∀ t, IsSemiterm LAct n t →
    ∀ i j y : V, SubTGraph W w iw m μ n t i j y → len y + 4 ≤ 12 * termLen LAct t * (listSum (termLenVec LAct n w) + 1) := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [SubTGraph, SubVGraph]; definability
  · intro z hz i j y hy
    rw [SubTGraph.bvar_iff.mp hy, termLen_bvar]
    by_cases hμ : μ = 0
    swap
    · rw [sBvarSteps, if_neg hμ, len_adjoin, len_nil]
      exact le_trans (le_of_eq (by norm_num)) (five_le_twelve_mul z _)
    have hS := termLen_nth_le_listSum (hw hμ) hz
    calc len (sBvarSteps W w iw m μ n z i j) + 4 ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 :=
          (sBvarSteps_struct hWp hw iw hz i j).2.2
      _ ≤ 12 * listSum (termLenVec LAct n w) + (z + 3) + 4 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS zero_le) (le_refl _)) (le_refl 4)
      _ = 12 * listSum (termLenVec LAct n w) + (z + 7) := by ring
      _ ≤ 12 * (z + 1) * listSum (termLenVec LAct n w) + 12 * (z + 1) :=
          add_le_add (twelve_mul_le_succ_mul z _)
            (calc z + 7 ≤ z + 7 + (11 * z + 5) := le_self_add
              _ = 12 * (z + 1) := by ring)
      _ = 12 * (z + 1) * (listSum (termLenVec LAct n w) + 1) := by ring
  · intro a i j y hy
    rw [SubTGraph.fvar_iff.mp hy, (sFvarSteps_struct hWp iw μ n a i j).2.2, termLen_fvar]
    exact le_trans (le_of_eq (by norm_num)) (five_le_twelve_mul a _)
  · intro k f v hkf hv ih i j y hy
    have key : ∀ m' ≤ k, ∀ i j z : V, SubVGraph W w iw m μ n k v m' i j z →
        IsUTermVec LAct m' (takeLast v m') ∧
        len z + 2 ≤ 12 * listSum (termLenVec LAct m' (takeLast v m')) * (listSum (termLenVec LAct n w) + 1) + 4 := by
      intro m'
      induction m' using ISigma1.pi1_succ_induction with
      | hP => simp only [SubTGraph, SubVGraph]; definability
      | zero =>
        intro _ i j z hz
        refine ⟨by simp, ?_⟩
        rw [SubVGraph.zero_iff.mp hz, (sNilSteps_struct hWp iw μ n).2.2]
        simp; norm_num
      | succ m' ihm =>
        intro hm i j z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
        have hvlen : len v = k := hv.lh
        have hjk : m' < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m') hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m' + 1)] := hv.nth hlt
        have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
          nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt hyv ⊢
        obtain ⟨hU, hl⟩ := ihm (le_trans le_self_add hm) _ _ yv hyv
        have htake : takeLast v (m' + 1) = v.[k - (m' + 1)] ∷ takeLast v m' := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        have h1 := ih _ hlt (i + 1) (j + 1) yt hyt
        obtain ⟨hnt, hst⟩ := subTGraph_noDrop_shifts W iw μ hWp hw _ ht _ _ _ hyt
        obtain ⟨hnv, hsv⟩ := subVGraph_noDrop_shifts hWp hw hv m' (le_trans le_self_add hm) _ _ _ hyv
        rw [(sAdjSteps_struct hWp iw μ n m' (descCountT W n v.[k - (m' + 1)]) (subImgCount W w m μ n v.[k - (m' + 1)]) i j yt yv
            hnt hst hnv hsv).2.2, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin]
        calc len yt + (len yv + 3) + 2
            ≤ (len yv + 2) + (len yt + 4) := by
              rw [show (len yv + 2) + (len yt + 4) = len yt + (len yv + 3) + 2 + 1 by ring]
              exact le_self_add
          _ ≤ (12 * listSum (termLenVec LAct m' (takeLast v m')) * (listSum (termLenVec LAct n w) + 1) + 4) +
                12 * termLen LAct v.[k - (m' + 1)] * (listSum (termLenVec LAct n w) + 1) := add_le_add hl h1
          _ = 12 * (termLen LAct v.[k - (m' + 1)] + listSum (termLenVec LAct m' (takeLast v m'))) *
                (listSum (termLenVec LAct n w) + 1) + 4 := by ring
    obtain ⟨yv, _, hyv, rfl⟩ := SubTGraph.func_iff.mp hy
    obtain ⟨hU, hl⟩ := key k le_rfl (i + 1) (j + 1) yv hyv
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    rw [htl] at hl
    obtain ⟨hnv, hsv⟩ := subVGraph_noDrop_shifts hWp hw hv k le_rfl _ _ _ hyv
    rw [(sFuncSteps_struct hWp iw μ n k f i j yv hnv hsv).2.2, termLen_func hkf hv.isUTerm]
    calc len yv + 2 + 4 = (len yv + 2) + 4 := by ring
      _ ≤ (12 * listSum (termLenVec LAct k v) * (listSum (termLenVec LAct n w) + 1) + 4) + 4 := add_le_add hl (le_refl 4)
      _ ≤ 12 * listSum (termLenVec LAct k v) * (listSum (termLenVec LAct n w) + 1) + 12 * (listSum (termLenVec LAct n w) + 1) := by
          rw [add_assoc]
          refine add_le_add (le_refl _) ?_
          calc (4 : V) + 4 = 8 := by norm_num
            _ ≤ 12 := by norm_num
            _ ≤ 12 * (listSum (termLenVec LAct n w) + 1) := le_mul_of_one_le_right zero_le le_add_self
      _ = 12 * (listSum (termLenVec LAct k v) + 1) * (listSum (termLenVec LAct n w) + 1) := by ring

end subTStruct

/-! ### 6.2 The term/vector pass is applicable: `tsFact &j ⟨w⟩ &i` (`μ = 0`) / `tbshFact &j &i` (`μ = 1`)

The invariant is stated over the GRAPH, parametric in the mode. `SubPre D D' n i j E Γ` packages the cap
conditions with SEPARATE source and image parts (the image is walked afresh: `D' = 2|image|`), `SubW` the
substitution vector's data (its dossier at `&iw`, and the caps its chain and identification passes need), and
`SubPost` is `PassPost` at cap `9` (`tsvAdjCert` has nine witnesses — the `M` convention of `CertRows.lean`;
every other step is lifted with `StepOK.mono`). -/

section subTermOK

/-- The cap conditions of the pass: the arity part, the source offset part (`D`), the image offset part (`D'`). -/
def SubPre (D D' n i j E Γ : V) : Prop :=
  2 * n + D + 8 ≤ E ∧ i + D + 1 ≤ E ∧ j + D' + 1 ≤ E ∧ IsFormulaSet LAct Γ

/-- The substitution vector's data: a semiterm vector of length `n` and arity `m`, walked at `&iw`, with the caps
its `nth` chains (`iw + 2Σ|w| + 2`) and identification passes (`2m + 2n + 2Σ|w| + 8`) need. -/
def SubW (Wd Γ m n w iw E : V) : Prop :=
  IsSemitermVec LAct n m w ∧ DossV Wd Γ m n w n iw ∧ iw + 2 * listSum (termLenVec LAct n w) + 2 ≤ E ∧
  2 * m + 2 * n + 2 * listSum (termLenVec LAct n w) + 8 ≤ E

/-- The conclusion: applicable at cap `9`, Horn-only, `neg F` in the final context. -/
def SubPost (tbl E Γ y F : V) : Prop := ListOK tbl E ((9 : ℕ) : V) Γ y ∧ HornOnly y ∧ neg LAct F ∈ finalCtx Γ y
instance subPost_definable : 𝚫₁-Relation₅ (SubPost : V → V → V → V → V → Prop) := by
  unfold SubPost; definability

lemma SubW.mono {Wd Γ Γ' m n w iw E : V} (h : SubW Wd Γ m n w iw E) (hsub : Γ ⊆ Γ') : SubW Wd Γ' m n w iw E :=
  ⟨h.1, h.2.1.mono hsub, h.2.2.1, h.2.2.2⟩

/-- The term-level invariant (Π₁). -/
def SubTOK (tbl Wd W w iw m μ n t : V) : Prop :=
  ∀ i j y E Γ : V, SubTGraph W w iw m μ n t i j y →
    SubPre (2 * termLen LAct t) (2 * termLen LAct (subImg w μ t)) n i j E Γ → (μ = 0 → SubW Wd Γ m n w iw E) →
    DossT Wd Γ n t i → DossT Wd Γ (subAr m μ n) (subImg w μ t) j →
    (μ = 0 → SubPost tbl E Γ y (tsFact (^&j) (vRef iw n) (^&i))) ∧ (μ ≠ 0 → SubPost tbl E Γ y (tbshFact (^&j) (^&i)))

set_option maxHeartbeats 4000000 in
/-- **The vector-level pass is applicable**, tail first: it certifies `tsvFact ⟨v⟩ⱼ (cT m') ⟨w⟩ ⟨v⟩ᵢ` /
`tbshvFact ⟨v⟩ⱼ (cT m') ⟨v⟩ᵢ` for the last `m'` entries (the entries' invariant as a hypothesis). -/
lemma subVGraph_ok_aux {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) {w iw m μ n : V} {k v : V}
    (hv : IsSemitermVec LAct k n v) (ih : ∀ a < k, SubTOK tbl Wd W w iw m μ n v.[a]) :
    ∀ m' ≤ k, IsUTermVec LAct m' (takeLast v m') ∧ ∀ i j z E Γ : V, SubVGraph W w iw m μ n k v m' i j z →
      2 * k + 1 ≤ E →
      SubPre (2 * listSum (termLenVec LAct m' (takeLast v m')) + 1)
        (2 * listSum (termLenVec LAct m' (takeLast (subImgVec w μ k v) m')) + 1) n i j E Γ →
      (μ = 0 → SubW Wd Γ m n w iw E) → DossV Wd Γ n k v m' i → DossV Wd Γ (subAr m μ n) k (subImgVec w μ k v) m' j →
      (μ = 0 → SubPost tbl E Γ z (tsvFact (vRef j m') (cTV m') (vRef iw n) (vRef i m'))) ∧
      (μ ≠ 0 → SubPost tbl E Γ z (tbshvFact (vRef j m') (cTV m') (vRef i m'))) := by
  have hW : WalkTable tbl := hC.walkTable
  intro m'
  induction m' using ISigma1.pi1_succ_induction with
  | hP => simp only [SubTGraph, SubVGraph]; definability
  | zero =>
    intro _
    refine ⟨by simp, ?_⟩
    intro i j z E Γ hz _ hP hSW _ _
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    have h8 : (8 : V) ≤ E := E_eight hE
    rw [SubVGraph.zero_iff.mp hz]
    constructor
    · intro hμ
      have hEiw : termLen LAct (vRef iw n) ≤ E := by
        by_cases hn : n = 0
        · rw [hn, vRef_zero]; exact E_zero_term h8
        · rw [vRef_of_ne hn]
          refine termLen_fvar_le (le_trans ?_ (hSW hμ).2.2.1)
          rw [show iw + 1 = iw + 0 + 1 by ring]
          exact add_le_add (add_le_add (le_refl iw) zero_le) (by norm_num)
      rw [sNilSteps, if_pos hμ]
      obtain ⟨hok, htag, hctx⟩ := cok_tsvNilCert htbl hC hWp hΓ (isSemiterm_vRef _ _) hEiw
      refine ⟨listOK_single (hok.mono h89), hornOnly_single (Or.inl htag), ?_⟩
      rw [finalCtx_single, hctx, vRef_zero, vRef_zero, cTV_zero]
      exact mem_insert_self'
    · intro hμ
      rw [sNilSteps, if_neg hμ]
      obtain ⟨hok, htag, hctx⟩ := cok_tbshvNilCert htbl hC hWp hΓ (wx := cTV 0) (cTV_semiterm_LAct 0 0)
        (E_cT_le_two (by norm_num) h8)
      refine ⟨listOK_single (hok.mono h89), hornOnly_single (Or.inl htag), ?_⟩
      rw [finalCtx_single, hctx, vRef_zero, vRef_zero, cTV_zero]
      exact mem_insert_self'
  | succ m' ihm =>
    intro hm
    have hvlen : len v = k := hv.lh
    have hjk : m' < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m') hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m' + 1)] := hv.nth hlt
    obtain ⟨hU, hrest⟩ := ihm (le_trans le_self_add hm)
    have htake : takeLast v (m' + 1) = v.[k - (m' + 1)] ∷ takeLast v m' := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
    intro i j z E Γ hz hEk hP hSW hDi hDj
    have hw : μ = 0 → IsSemitermVec LAct n m w := fun hμ ↦ (hSW hμ).1
    have hvs : IsSemitermVec LAct k (subAr m μ n) (subImgVec w μ k v) := isSemitermVec_subImgVec hw hv
    have hts : IsSemiterm LAct (subAr m μ n) (subImg w μ v.[k - (m' + 1)]) := isSemiterm_subImg hw ht
    have hU' : IsUTermVec LAct m' (takeLast (subImgVec w μ k v) m') := isUTermVec_takeLast hvs m' (le_trans le_self_add hm)
    have hjk' : m' < len (subImgVec w μ k v) := by rw [hvs.lh]; exact lt_of_lt_of_le (lt_add_one m') hm
    have htake' : takeLast (subImgVec w μ k v) (m' + 1) = subImg w μ v.[k - (m' + 1)] ∷ takeLast (subImgVec w μ k v) m' := by
      rw [takeLast_succ_of_lt hjk', hvs.lh, nth_subImgVec hw hv hlt]
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
    have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
      nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    have hct : descCountT W n (nthFromEnd v m') = descCountT Wd n v.[k - (m' + 1)] := by
      rw [hnth', hWp, hWd]; exact descCountT_certPieces n _ ht
    have hct' : subImgCount W w m μ n (nthFromEnd v m') = descCountT Wd (subAr m μ n) (subImg w μ v.[k - (m' + 1)]) := by
      rw [hnth', subImgCount, hWp, hWd]; exact descCountT_certPieces _ _ hts
    rw [hnth'] at hyt
    rw [hct, hct'] at hyv ⊢
    rw [htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, htake', termLenVec_cons hts.isUTerm hU', listSum_adjoin] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    have hct_le : descCountT Wd n v.[k - (m' + 1)] + 1 ≤ 2 * termLen LAct v.[k - (m' + 1)] :=
      descCountT_walk_le htbl hW hWd ht
    have hct_le' : descCountT Wd (subAr m μ n) (subImg w μ v.[k - (m' + 1)]) + 1 ≤ 2 * termLen LAct (subImg w μ v.[k - (m' + 1)]) :=
      descCountT_walk_le htbl hW hWd hts
    have h8 : (8 : V) ≤ E := E_eight hE
    have hmk : m' ≤ k := le_trans le_self_add hm
    -- the dossiers' node facts (source and image)
    obtain ⟨hadjI, htvI, hDt, hDv⟩ := dossV_succ htbl hW hWd hv hm hDi
    obtain ⟨hadjJ, _, hDt', hDv'⟩ := dossV_succ htbl hW hWd hvs hm hDj
    rw [nth_subImgVec hw hv hlt] at hadjJ hDt' hDv'
    -- the arithmetic of the bounds
    set S := listSum (termLenVec LAct m' (takeLast v m')) with hS
    set S' := listSum (termLenVec LAct m' (takeLast (subImgVec w μ k v) m')) with hS'
    set lt := termLen LAct v.[k - (m' + 1)] with hlt_def
    set lt' := termLen LAct (subImg w μ v.[k - (m' + 1)]) with hlt'_def
    set ct := descCountT Wd n v.[k - (m' + 1)] with hct_def
    set ct' := descCountT Wd (subAr m μ n) (subImg w μ v.[k - (m' + 1)]) with hct'_def
    have h2t : 2 * lt ≤ 2 * (lt + S) := mul_le_mul_of_nonneg_left le_self_add zero_le
    have h2t' : 2 * lt' ≤ 2 * (lt' + S') := mul_le_mul_of_nonneg_left le_self_add zero_le
    have hD1 : (1 : V) ≤ 2 * (lt + S) + 1 := le_add_self
    have hD1' : (1 : V) ≤ 2 * (lt' + S') + 1 := le_add_self
    have hctD : ct + 1 ≤ 2 * (lt + S) + 1 := le_trans hct_le (le_trans h2t le_self_add)
    have hctD' : ct' + 1 ≤ 2 * (lt' + S') + 1 := le_trans hct_le' (le_trans h2t' le_self_add)
    -- the entry's pass
    have hSWt := hSW
    obtain ⟨hpost0T, hpost1T⟩ := ih _ hlt (i + 1) (j + 1) yt E Γ hyt
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) (le_trans h2t le_self_add)) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + 2 * lt + 1 = i + (2 * lt + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i) (add_le_add h2t (le_refl (1 : V)))) (le_refl (1 : V))) hEi),
       le_trans (le_of_eq (show j + 1 + 2 * lt' + 1 = j + (2 * lt' + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j) (add_le_add h2t' (le_refl (1 : V)))) (le_refl (1 : V))) hEj),
       hΓ⟩ hSWt hDt hDt'
    obtain ⟨hndT, hsT⟩ := subTGraph_noDrop_shifts W iw μ hWp hw _ ht (i + 1) (j + 1) yt hyt
    have hsub₁ : Γ ⊆ finalCtx Γ yt := subset_finalCtx_of_shiftsV_zero hndT hsT
    -- the tail's pass
    have hSig : 2 * S + 1 ≤ 2 * (lt + S) + 1 := add_le_add (mul_le_mul_of_nonneg_left le_add_self zero_le) (le_refl (1 : V))
    have hSig' : 2 * S' + 1 ≤ 2 * (lt' + S') + 1 := add_le_add (mul_le_mul_of_nonneg_left le_add_self zero_le) (le_refl (1 : V))
    have hPtail : ∀ Γ', IsFormulaSet LAct Γ' →
        SubPre (2 * S + 1) (2 * S' + 1) n (i + 1 + ct) (j + 1 + ct') E Γ' := fun Γ' hΓ' ↦
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + ct + (2 * S + 1) + 1 = i + (ct + 1 + 2 * S + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl i)
            (add_le_add (add_le_add hct_le (le_refl (2 * S))) (le_refl (1 : V)))) (le_refl (1 : V)))
          (le_trans (le_of_eq (show i + (2 * lt + 2 * S + 1) + 1 = i + (2 * (lt + S) + 1) + 1 by ring)) hEi)),
       le_trans (le_of_eq (show j + 1 + ct' + (2 * S' + 1) + 1 = j + (ct' + 1 + 2 * S' + 1) + 1 by ring))
        (le_trans (add_le_add (add_le_add (le_refl j)
            (add_le_add (add_le_add hct_le' (le_refl (2 * S'))) (le_refl (1 : V)))) (le_refl (1 : V)))
          (le_trans (le_of_eq (show j + (2 * lt' + 2 * S' + 1) + 1 = j + (2 * (lt' + S') + 1) + 1 by ring)) hEj)),
       hΓ'⟩
    obtain ⟨hndV, hsV⟩ := subVGraph_noDrop_shifts hWp hw hv m' hmk _ _ yv hyv
    -- the witness lengths
    have hcTm : termLen LAct (cTV m') ≤ E := termLen_cTV_le (le_trans (add_le_add (mul_le_mul_of_nonneg_left hmk zero_le) (le_refl 1)) hEk)
    have hcTn : termLen LAct (cTV n) ≤ E := E_cT_n hE
    have hrI : termLen LAct (vRef (i + 1 + ct) m') ≤ E := E_vRef_ct hctD hEi
    have hrJ : termLen LAct (vRef (j + 1 + ct') m') ≤ E := E_vRef_ct hctD' hEj
    have hEiw : μ = 0 → termLen LAct (vRef iw n) ≤ E := fun hμ ↦ by
      by_cases hn : n = 0
      · rw [hn, vRef_zero]; exact E_zero_term h8
      · rw [vRef_of_ne hn]
        refine termLen_fvar_le (le_trans ?_ (hSW hμ).2.2.1)
        rw [show iw + 1 = iw + 0 + 1 by ring]
        exact add_le_add (add_le_add (le_refl iw) zero_le) (by norm_num)
    have hfi : termLen LAct (^&i : V) ≤ E := E_fvar hEi
    have hfi' : termLen LAct (^&(i + 1) : V) ≤ E := E_fvar_succ hD1 hEi
    have hfj : termLen LAct (^&j : V) ≤ E := E_fvar hEj
    have hfj' : termLen LAct (^&(j + 1) : V) ≤ E := E_fvar_succ hD1' hEj
    -- the two modes
    have hsub₂ : finalCtx Γ yt ⊆ finalCtx (finalCtx Γ yt) yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have htv : neg LAct (tvPiFact (cTV m') (cTV n) (vRef (i + 1 + ct) m')) ∈ finalCtx (finalCtx Γ yt) yv :=
      hsub₂ (hsub₁ (dossV_tvPi htbl hW hWd hv hmk hDv))
    have e38 : mkStep W 38 ?[cTV m', cTV n, vRef (i + 1 + ct) m'] = mkStep walkPieces 38 ?[cTV m', cTV n, vRef (i + 1 + ct) m'] := by
      rw [hWp, mkStep_certPieces_38]
    have e39 : mkStep W 39 ?[cTV m', vRef (i + 1 + ct) m'] = mkStep walkPieces 39 ?[cTV m', vRef (i + 1 + ct) m'] := by
      rw [hWp, mkStep_certPieces_39]
    have hm0 : m' + 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    constructor
    · intro hμ
      obtain ⟨hokT, hhT, hfT⟩ := hpost0T hμ
      have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yt) := finalCtx_isFormulaSet 9 htbl hΓ hokT
      obtain ⟨hokV, hhV, hfV⟩ := (hrest (i + 1 + ct) (j + 1 + ct') yv E (finalCtx Γ yt) hyv hEk (hPtail _ hΓ₁)
        (fun hμ' ↦ (hSW hμ').mono hsub₁) (hDv.mono hsub₁) (hDv'.mono hsub₁)).1 hμ
      have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yt) yv) := finalCtx_isFormulaSet 9 htbl hΓ₁ hokV
      obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) hcTm
        (cTV_semiterm_LAct 0 _) hcTn (isSemiterm_vRef _ _) hrI htv
      rw [← e38] at ok38 tag38 ctx38
      have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
      obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) hcTm
        (isSemiterm_vRef _ _) hrI (by rw [ctx38]; exact mem_insert_self')
      rw [← e39] at ok39 tag39 ctx39
      have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
      have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ yt) yv →
          x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ yt) yv) (mkStep W 38 ?[cTV m', cTV n, vRef (i + 1 + ct) m']))
            (mkStep W 39 ?[cTV m', vRef (i + 1 + ct) m']) := by
        intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
      obtain ⟨okA, tagA, ctxA⟩ := cok_tsvAdjCert htbl hC hWp hΓ₄
        (cTV_semiterm_LAct 0 _) hcTn (cTV_semiterm_LAct 0 _) hcTm (isSemiterm_vRef _ _) (hEiw hμ) (isSemiterm_vRef _ _) hrI
        (by simp) hfi (by simp) hfi' (by simp) hfj' (isSemiterm_vRef _ _) hrJ (by simp) hfj
        (hlift _ (hsub₂ (hsub₁ (dossT_tPi htbl hW hWd ht hDt))))
        (by rw [ctx39]; exact mem_insert_self')
        (hlift _ (hsub₂ hfT))
        (hlift _ hfV)
        (hlift _ (hsub₂ (hsub₁ hadjI)))
        (hlift _ (hsub₂ (hsub₁ hadjJ)))
      rw [sAdjSteps, sAdjRow, if_pos hμ, sAdjWits, if_pos hμ]
      refine ⟨listOK_appendV hokT (listOK_appendV hokV (listOK_cons (ok38.mono h89) (listOK_cons (ok39.mono h89) (listOK_single okA)))),
        hornOnly_appendV hhT (hornOnly_appendV hhV (hornOnly_cons (Or.inl tag38)
          (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagA))))), ?_⟩
      rw [finalCtx_appendV, finalCtx_three, ctxA, vRef_of_ne hm0, vRef_of_ne hm0, cTV_succ]
      exact mem_insert_self'
    · intro hμ
      obtain ⟨hokT, hhT, hfT⟩ := hpost1T hμ
      have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yt) := finalCtx_isFormulaSet 9 htbl hΓ hokT
      obtain ⟨hokV, hhV, hfV⟩ := (hrest (i + 1 + ct) (j + 1 + ct') yv E (finalCtx Γ yt) hyv hEk (hPtail _ hΓ₁)
        (fun hμ' ↦ (hSW hμ').mono hsub₁) (hDv.mono hsub₁) (hDv'.mono hsub₁)).2 hμ
      have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yt) yv) := finalCtx_isFormulaSet 9 htbl hΓ₁ hokV
      obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) hcTm
        (cTV_semiterm_LAct 0 _) hcTn (isSemiterm_vRef _ _) hrI htv
      rw [← e38] at ok38 tag38 ctx38
      have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
      obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) hcTm
        (isSemiterm_vRef _ _) hrI (by rw [ctx38]; exact mem_insert_self')
      rw [← e39] at ok39 tag39 ctx39
      have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
      have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ yt) yv →
          x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ yt) yv) (mkStep W 38 ?[cTV m', cTV n, vRef (i + 1 + ct) m']))
            (mkStep W 39 ?[cTV m', vRef (i + 1 + ct) m']) := by
        intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
      obtain ⟨okA, tagA, ctxA⟩ := cok_tbshvAdjCert htbl hC hWp hΓ₄
        (cTV_semiterm_LAct 0 _) hcTn (cTV_semiterm_LAct 0 _) hcTm (isSemiterm_vRef _ _) hrI
        (by simp) hfi (by simp) hfi' (by simp) hfj' (isSemiterm_vRef _ _) hrJ (by simp) hfj
        (hlift _ (hsub₂ (hsub₁ (dossT_tPi htbl hW hWd ht hDt))))
        (by rw [ctx39]; exact mem_insert_self')
        (hlift _ (hsub₂ hfT))
        (hlift _ hfV)
        (hlift _ (hsub₂ (hsub₁ hadjI)))
        (hlift _ (hsub₂ (hsub₁ hadjJ)))
      rw [sAdjSteps, sAdjRow, if_neg hμ, sAdjWits, if_neg hμ]
      refine ⟨listOK_appendV hokT (listOK_appendV hokV (listOK_cons (ok38.mono h89) (listOK_cons (ok39.mono h89) (listOK_single (okA.mono h89))))),
        hornOnly_appendV hhT (hornOnly_appendV hhV (hornOnly_cons (Or.inl tag38)
          (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagA))))), ?_⟩
      rw [finalCtx_appendV, finalCtx_three, ctxA, vRef_of_ne hm0, vRef_of_ne hm0, cTV_succ]
      exact mem_insert_self'

set_option maxHeartbeats 4000000 in
/-- **The term-level pass is applicable and certifies `tsFact &j ⟨w⟩ &i` / `tbshFact &j &i`.** -/
theorem subTGraph_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (w iw m μ n : V) :
    ∀ t, IsSemiterm LAct n t → SubTOK tbl Wd W w iw m μ n t := by
  have hW : WalkTable tbl := hC.walkTable
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · unfold SubTOK; simp only [SubTGraph]; definability
  · -- `#z`
    intro z hz i j y E Γ hy hP hSW hDi hDj
    rw [termLen_bvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    rw [SubTGraph.bvar_iff.mp hy]
    obtain ⟨hbI, _⟩ := dossT_bvar htbl hW hWd hDi
    constructor
    · intro hμ
      subst hμ
      obtain ⟨hw, hDw, hEw, hEm⟩ := hSW rfl
      rw [sBvarSteps, if_pos rfl]
      rw [subImg_zero, termSubst_bvar] at hDj hEj
      rw [subAr_zero] at hDj
      have hn0 : n ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hz)
      have hwz : IsSemiterm LAct m w.[z] := hw.nth hz
      have hSz : termLen LAct w.[z] ≤ listSum (termLenVec LAct n w) := termLen_nth_le_listSum hw hz
      -- the chain to the original entry
      have hchain := nthChain_graph (W := W) (s := 0) (j := n) (d := z) (off := iw) hw (by simp) hz
      have htl : takeLast w n = w := by rw [← hw.lh]; exact takeLast_len_self w
      have hEch : iw + 2 * listSum (termLenVec LAct n (takeLast w n)) + 2 ≤ E := by rw [htl]; exact hEw
      have hEmn : 2 * m + 2 * n + 8 ≤ E := by
        refine le_trans ?_ hEm
        rw [show 2 * m + 2 * n + 8 = 2 * m + 2 * n + 0 + 8 by ring]
        exact add_le_add (add_le_add (le_refl _) zero_le) (le_refl 8)
      obtain ⟨⟨hokC, hhC, hfC⟩, hDe, hbe⟩ :=
        nthCGraph_ok htbl hC hWd hWp hw z 0 n iw _ _ E Γ hchain (by simp) hz hEmn hEch hΓ hDw
      rw [htl] at hbe
      rw [zero_add] at hDe hbe
      obtain ⟨hndC, hsC, _, _⟩ := nthCGraph_struct hWp m w z 0 n iw _ _ hchain
      have hsub₁ : Γ ⊆ finalCtx Γ (nthChainL W m w 0 n z iw) := subset_finalCtx_of_shiftsV_zero hndC hsC
      have hΓ₁ : IsFormulaSet LAct (finalCtx Γ (nthChainL W m w 0 n z iw)) := finalCtx_isFormulaSet 8 htbl hΓ hokC
      -- the witness bounds
      have hEeL : nthChainE W m w 0 n z iw + 2 * termLen LAct w.[z] + 1 ≤ E := le_trans hbe hEw
      have hEe : nthChainE W m w 0 n z iw + 1 ≤ E :=
        le_trans (le_trans (le_of_eq (show nthChainE W m w 0 n z iw + 1 = nthChainE W m w 0 n z iw + 0 + 1 by ring))
          (add_le_add (add_le_add (le_refl _) zero_le) (le_refl 1))) hEeL
      have hEiw : iw + 1 ≤ E :=
        le_trans (le_trans (le_of_eq (show iw + 1 = iw + 0 + 1 by ring))
          (add_le_add (add_le_add (le_refl _) zero_le) (by norm_num : (1 : V) ≤ 2))) hEw
      -- `termSubstBvarCert [&i, cT z, &iw, &e]`
      obtain ⟨okB, tagB, ctxB⟩ := cok_termSubstBvarCert htbl hC hWp hΓ₁ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _)
        (E_cT_leaf hE) (by simp) (termLen_fvar_le hEiw) (by simp) (termLen_fvar_le hEe) (hsub₁ hbI) hfC
      have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okB
      have hc1 : finalCtx (finalCtx Γ (nthChainL W m w 0 n z iw)) ?[mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)]] =
          ctxAfter (finalCtx Γ (nthChainL W m w 0 n z iw)) (mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)]) :=
        finalCtx_single _ _
      -- the identification pass between the image leaf `&j` and the original entry `&e`
      have hsubB : Γ ⊆ ctxAfter (finalCtx Γ (nthChainL W m w 0 n z iw)) (mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)]) :=
        fun x hx ↦ by rw [ctxB]; exact mem_insert_of_mem' (hsub₁ hx)
      have hP' : PassPre (2 * termLen LAct w.[z]) m j (nthChainE W m w 0 n z iw) E
          (ctxAfter (finalCtx Γ (nthChainL W m w 0 n z iw)) (mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)])) :=
        ⟨le_trans (add_le_add (add_le_add (le_refl (2 * m)) (mul_le_mul_of_nonneg_left hSz zero_le)) (le_refl 8))
          (le_trans (le_of_eq (show 2 * m + 2 * listSum (termLenVec LAct n w) + 8 = 2 * m + 0 + 2 * listSum (termLenVec LAct n w) + 8 by ring))
            (le_trans (add_le_add (add_le_add (add_le_add (le_refl _) zero_le) (le_refl _)) (le_refl 8)) hEm)),
         hEj, hEeL, hΓ₂⟩
      obtain ⟨okP, hhP, hfP⟩ := passTGraph_eq_ok htbl hC hWd hWp (by norm_num : (1 : V) ≠ 2) m _ hwz j (nthChainE W m w 0 n z iw) _ E _
        (passT_graph hwz) hP' (hDj.mono hsubB) (hDe.mono hsubB)
      obtain ⟨hndP, hsP⟩ := passTGraph_noDrop_shifts W 1 m hWp _ hwz j (nthChainE W m w 0 n z iw) _ (passT_graph hwz)
      have hsub₂ := subset_finalCtx_of_shiftsV_zero (Γ := ctxAfter (finalCtx Γ (nthChainL W m w 0 n z iw))
        (mkStep W 168 ?[^&i, cTV z, ^&iw, ^&(nthChainE W m w 0 n z iw)])) hndP hsP
      have hΓ₃ := finalCtx_isFormulaSet 8 htbl hΓ₂ okP
      -- `congTSubstL [&e, &j, &iw, &i]`
      obtain ⟨okL, tagL, ctxL⟩ := cok_congTSubstL htbl hC hWp hΓ₃ (by simp) (termLen_fvar_le hEe) (by simp) (E_fvar hEj)
        (by simp) (termLen_fvar_le hEiw) (by simp) (E_fvar hEi) hfP (hsub₂ (by rw [ctxB]; exact mem_insert_self'))
      refine ⟨listOK_appendV (hokC.mono h89) (listOK_appendV (listOK_single (okB.mono h89))
          (by rw [hc1]; exact listOK_appendV (okP.mono h89) (listOK_single (okL.mono h89)))),
        hornOnly_appendV hhC (hornOnly_appendV (hornOnly_single (Or.inl tagB)) (hornOnly_appendV hhP (hornOnly_single (Or.inl tagL)))), ?_⟩
      rw [finalCtx_appendV, finalCtx_appendV, hc1, finalCtx_appendV, finalCtx_single, ctxL, vRef_of_ne hn0]
      exact mem_insert_self'
    · intro hμ
      rw [sBvarSteps, if_neg hμ]
      simp only [subImg, subAr, if_neg hμ, termBShift_bvar] at hDj hEj
      obtain ⟨hbJ, _⟩ := dossT_bvar htbl hW hWd hDj
      rw [cTV_succ] at hbJ
      obtain ⟨hok, htag, hctx⟩ := cok_termBShiftBvarCert htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
        (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hbI hbJ
      refine ⟨listOK_single (hok.mono h89), hornOnly_single (Or.inl htag), ?_⟩
      rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- `&a`
    intro a i j y E Γ hy hP hSW hDi hDj
    rw [termLen_fvar] at hP
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    have h8 : (8 : V) ≤ E := E_eight hE
    rw [SubTGraph.fvar_iff.mp hy]
    obtain ⟨hfI, _⟩ := dossT_fvar htbl hW hWd hDi
    constructor
    · intro hμ
      subst hμ
      have hEiw : termLen LAct (vRef iw n) ≤ E := by
        by_cases hn : n = 0
        · rw [hn, vRef_zero]; exact E_zero_term h8
        · rw [vRef_of_ne hn]
          refine termLen_fvar_le (le_trans ?_ (hSW rfl).2.2.1)
          rw [show iw + 1 = iw + 0 + 1 by ring]
          exact add_le_add (add_le_add (le_refl iw) zero_le) (by norm_num)
      rw [sFvarSteps, if_pos rfl]
      rw [subImg_zero, termSubst_fvar] at hDj hEj
      rw [subAr_zero] at hDj
      obtain ⟨hfJ, _⟩ := dossT_fvar htbl hW hWd hDj
      obtain ⟨hok, htag, hctx⟩ := cok_termSubstFvarCert htbl hC hWp hΓ (by simp) (E_fvar hEi) (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
        (isSemiterm_vRef _ _) hEiw (by simp) (E_fvar hEj) hfI hfJ
      refine ⟨listOK_single (hok.mono h89), hornOnly_single (Or.inl htag), ?_⟩
      rw [finalCtx_single, hctx]; exact mem_insert_self'
    · intro hμ
      rw [sFvarSteps, if_neg hμ]
      simp only [subImg, subAr, if_neg hμ, termBShift_fvar] at hDj hEj
      obtain ⟨hfJ, _⟩ := dossT_fvar htbl hW hWd hDj
      obtain ⟨hok, htag, hctx⟩ := cok_termBShiftFvarCert htbl hC hWp hΓ (cTV_semiterm_LAct 0 _) (E_cT_leaf hE)
        (by simp) (E_fvar hEi) (by simp) (E_fvar hEj) hfI hfJ
      refine ⟨listOK_single (hok.mono h89), hornOnly_single (Or.inl htag), ?_⟩
      rw [finalCtx_single, hctx]; exact mem_insert_self'
  · -- `func k f v`
    intro k f v hkf hv ih i j y E Γ hy hP hSW hDi hDj
    have hw : μ = 0 → IsSemitermVec LAct n m w := fun hμ ↦ (hSW hμ).1
    have hvs : IsSemitermVec LAct k (subAr m μ n) (subImgVec w μ k v) := isSemitermVec_subImgVec hw hv
    rw [termLen_func hkf hv.isUTerm, subImg_func hw hkf hv, termLen_func hkf hvs.isUTerm] at hP
    rw [subImg_func hw hkf hv] at hDj
    obtain ⟨hE, hEi, hEj, hΓ⟩ := hP
    obtain ⟨yv, _, hyv, rfl⟩ := SubTGraph.func_iff.mp hy
    have h8 : (8 : V) ≤ E := E_eight hE
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have htl' : takeLast (subImgVec w μ k v) k = subImgVec w μ k v := by
      have := takeLast_len_self (subImgVec w μ k v); rwa [hvs.lh] at this
    obtain ⟨hfI, _, huI, hDvI⟩ := dossT_func htbl hW hWd hkf hv hDi
    obtain ⟨hfJ, _, _, hDvJ⟩ := dossT_func htbl hW hWd hkf hvs hDj
    obtain ⟨_, hrest⟩ := subVGraph_ok_aux htbl hC hWd hWp hv ih k le_rfl
    rw [htl, htl'] at hrest
    have hSig : 2 * listSum (termLenVec LAct k v) + 1 ≤ 2 * (listSum (termLenVec LAct k v) + 1) := by
      rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num)
    have hEk : 2 * k + 1 ≤ E :=
      le_trans (add_le_add (mul_le_mul_of_nonneg_left (arity_le_two hkf) zero_le) (le_refl 1)) (le_trans (by norm_num) h8)
    have hres := hrest (i + 1) (j + 1) yv E Γ hyv hEk
      ⟨le_trans (add_le_add (add_le_add (le_refl (2 * n)) hSig) (le_refl (8 : V))) hE,
       le_trans (le_of_eq (show i + 1 + (2 * listSum (termLenVec LAct k v) + 1) + 1 = i + 2 * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hEi,
       le_trans (le_of_eq (show j + 1 + (2 * listSum (termLenVec LAct k (subImgVec w μ k v)) + 1) + 1 =
          j + 2 * (listSum (termLenVec LAct k (subImgVec w μ k v)) + 1) + 1 by ring)) hEj,
       hΓ⟩ hSW hDvI hDvJ
    obtain ⟨hndV, hsV⟩ := subVGraph_noDrop_shifts hWp hw hv k le_rfl _ _ yv hyv
    have hsub₁ : Γ ⊆ finalCtx Γ yv := subset_finalCtx_of_shiftsV_zero hndV hsV
    have ef : mkStep W (funcRow k f) 0 = mkStep walkPieces (funcRow k f) 0 := by rw [hWp, mkStep_certPieces_funcRow]
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    have hD1' : (1 : V) ≤ 2 * (listSum (termLenVec LAct k (subImgVec w μ k v)) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2 * 1) (mul_le_mul_of_nonneg_left le_add_self zero_le)
    constructor
    · intro hμ
      have hEiw : termLen LAct (vRef iw n) ≤ E := by
        by_cases hn : n = 0
        · rw [hn, vRef_zero]; exact E_zero_term h8
        · rw [vRef_of_ne hn]
          refine termLen_fvar_le (le_trans ?_ (hSW hμ).2.2.1)
          rw [show iw + 1 = iw + 0 + 1 by ring]
          exact add_le_add (add_le_add (le_refl iw) zero_le) (by norm_num)
      obtain ⟨hokV, hhV, hfV⟩ := hres.1 hμ
      have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yv) := finalCtx_isFormulaSet 9 htbl hΓ hokV
      obtain ⟨okF, tagF, ctxF, hEk', hEf⟩ := funcConst_ok htbl hW rfl hkf h8 hΓ₁
      rw [← ef] at okF tagF ctxF
      have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okF
      obtain ⟨okS, tagS, ctxS⟩ := cok_termSubstFuncCert htbl hC hWp hΓ₂ (isSemiterm_vRef _ _) hEiw (by simp) (E_fvar hEi)
        (cTV_semiterm_LAct 0 _) hEk' (cTV_semiterm_LAct 0 _) hEf (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi)
        (isSemiterm_vRef _ _) (E_vRef_succ hD1' hEj) (by simp) (E_fvar hEj)
        (by rw [ctxF]; exact mem_insert_self')
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ huI))
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfI))
        (by rw [ctxF]; exact mem_insert_of_mem' hfV)
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfJ))
      rw [sFuncSteps, sFuncRow, if_pos hμ, sFuncWits, if_pos hμ]
      refine ⟨listOK_appendV hokV (listOK_cons (okF.mono h89) (listOK_single (okS.mono h89))),
        hornOnly_appendV hhV (hornOnly_cons (Or.inl tagF) (hornOnly_single (Or.inl tagS))), ?_⟩
      rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
      exact mem_insert_self'
    · intro hμ
      obtain ⟨hokV, hhV, hfV⟩ := hres.2 hμ
      have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yv) := finalCtx_isFormulaSet 9 htbl hΓ hokV
      obtain ⟨okF, tagF, ctxF, hEk', hEf⟩ := funcConst_ok htbl hW rfl hkf h8 hΓ₁
      rw [← ef] at okF tagF ctxF
      have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okF
      obtain ⟨okS, tagS, ctxS⟩ := cok_termBShiftFuncCert htbl hC hWp hΓ₂ (by simp) (E_fvar hEi)
        (cTV_semiterm_LAct 0 _) hEk' (cTV_semiterm_LAct 0 _) hEf (isSemiterm_vRef _ _) (E_vRef_succ hD1 hEi)
        (isSemiterm_vRef _ _) (E_vRef_succ hD1' hEj) (by simp) (E_fvar hEj)
        (by rw [ctxF]; exact mem_insert_self')
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ huI))
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfI))
        (by rw [ctxF]; exact mem_insert_of_mem' hfV)
        (by rw [ctxF]; exact mem_insert_of_mem' (hsub₁ hfJ))
      rw [sFuncSteps, sFuncRow, if_neg hμ, sFuncWits, if_neg hμ]
      refine ⟨listOK_appendV hokV (listOK_cons (okF.mono h89) (listOK_single (okS.mono h89))),
        hornOnly_appendV hhV (hornOnly_cons (Or.inl tagF) (hornOnly_single (Or.inl tagS))), ?_⟩
      rw [finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
      exact mem_insert_self'

/-- The vector-level pass, standalone (the entries' invariant supplied by `subTGraph_ok`). -/
theorem subVGraph_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (w iw m μ n : V) {k v : V} (hv : IsSemitermVec LAct k n v)
    {m' : V} (hm : m' ≤ k) :
    ∀ i j z E Γ : V, SubVGraph W w iw m μ n k v m' i j z → 2 * k + 1 ≤ E →
      SubPre (2 * listSum (termLenVec LAct m' (takeLast v m')) + 1)
        (2 * listSum (termLenVec LAct m' (takeLast (subImgVec w μ k v) m')) + 1) n i j E Γ →
      (μ = 0 → SubW Wd Γ m n w iw E) → DossV Wd Γ n k v m' i → DossV Wd Γ (subAr m μ n) k (subImgVec w μ k v) m' j →
      (μ = 0 → SubPost tbl E Γ z (tsvFact (vRef j m') (cTV m') (vRef iw n) (vRef i m'))) ∧
      (μ ≠ 0 → SubPost tbl E Γ z (tbshvFact (vRef j m') (cTV m') (vRef i m'))) :=
  (subVGraph_ok_aux htbl hC hWd hWp hv (fun a ha ↦ subTGraph_ok htbl hC hWd hWp w iw m μ n _ (hv.nth ha)) m' hm).2

end subTermOK

/-! ### 6.3 The formula pass `SubF` on `⟪n, m, w, iw, r, i, j, y⟫` (parameters `W`, `Wd`) — `certSubst`

NOT shift-free: under a quantifier the substitution vector becomes `qVec w`, which the rows need as a walked
OBJECT (`substsAllCert` reads `qVecFact u w`, and the body's bound-variable leaves read `u`'s entries), so the
pass WALKS `qVec w` afresh (`qWalk`, over the walk pieces `Wd`; `qcount` eigenvariables), certifies its tail
against `w` by the mode-`1` vector pass (`tbshvFact`), the two `utvPi` bridge rows and `qVecCert`
(`qVecFact &0 ⟨w⟩`), and recurses on the body with the vector `(qVec w, offset 0)` at arities `(n + 1, m + 1)`;
every offset then moves with `shiftsV` (the `lenSteps` discipline of Part 5). Binary nodes recurse on the
RIGHT child first (the walk's order), the left child's offsets shifted by the right child's count. Atoms run
the mode-`0` vector pass on the symbol's argument vector. -/

section subFormulaBuilders

/-- The walk of `qVec w` (length `n + 1`, arity `m + 1`), as the pair `⟪count, steps⟫`. -/
noncomputable def qWalkP (Wd m n w : V) : V := descriptionsAux Wd (m + 1) (descTVec Wd (m + 1) (n + 1) (qVec LAct w)) (n + 1)
noncomputable def qWalkPDef : 𝚺₁.Semisentence 5 := .mkSigma
  “y Wd m n w. ∃ u, !(qVecGraph LAct) u w ∧ ∃ DT, !descTVecDef DT Wd (m + 1) (n + 1) u ∧ !descriptionsAuxDef y Wd (m + 1) DT (n + 1)”
instance qWalkP_defined : 𝚺₁-Function₄ (qWalkP : V → V → V → V → V) via qWalkPDef := .mk
  fun v ↦ by simp [qWalkPDef, qWalkP, qVec.defined.iff, descTVec_defined.iff, descriptionsAux_defined.iff]
instance qWalkP_definable : 𝚺₁-Function₄ (qWalkP : V → V → V → V → V) := qWalkP_defined.to_definable

/-- A constant node: `substsVerumCert/substsFalsumCert [⟨w⟩, &i, &j]`. -/
noncomputable def sfConstSteps (W c iw n i j : V) : V := ?[mkStep W c ?[vRef iw n, ^&i, ^&j]]
noncomputable def sfConstStepsDef : 𝚺₁.Semisentence 7 := .mkSigma
  “y W c iw n i j. ∃ r, !vRefDef r iw n ∧ ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧
    ∃ e₀, !mkVec₂Def e₀ fi fj ∧ ∃ e, !adjoinDef e r e₀ ∧ ∃ s, !mkStepDef s W c e ∧ !mkVec₁Def y s”
instance sfConstSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 6 → V ↦ sfConstSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) sfConstStepsDef := .mk
  fun v ↦ by simp [sfConstStepsDef, sfConstSteps, numeral_eq_natCast, vRef_defined.iff, mkStep_defined.iff]

/-- An atom after the mode-`0` vector pass `yv` at `(i+1, j+1)`: the closed relation-symbol row, then
`substsRelCert/substsNRelCert [⟨w⟩, &i, cT k, cT R, ⟨v⟩ᵢ, ⟨v⟩ⱼ, &j]`. -/
noncomputable def sfAtomSteps (W c k R iw n i j yv : V) : V :=
  appendV yv ?[mkStep W (relRow R) 0, mkStep W c ?[vRef iw n, ^&i, cTV k, cTV R, vRef (i + 1) k, vRef (j + 1) k, ^&j]]
noncomputable def sfAtomStepsDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W c k R iw n i j yv. ∃ ρr, !relRowDef ρr R ∧ ∃ sr, !mkStepDef sr W ρr 0 ∧ ∃ r, !vRefDef r iw n ∧
    ∃ fi, !qqFvarDef fi i ∧ ∃ fj, !qqFvarDef fj j ∧ ∃ ck, !cTVGraph ck k ∧ ∃ cR, !cTVGraph cR R ∧
    ∃ ri, !vRefDef ri (i + 1) k ∧ ∃ rj, !vRefDef rj (j + 1) k ∧
    ∃ e₀, !mkVec₂Def e₀ rj fj ∧ ∃ e₁, !adjoinDef e₁ ri e₀ ∧ ∃ e₂, !adjoinDef e₂ cR e₁ ∧ ∃ e₃, !adjoinDef e₃ ck e₂ ∧
    ∃ e₄, !adjoinDef e₄ fi e₃ ∧ ∃ e, !adjoinDef e r e₄ ∧ ∃ s, !mkStepDef s W c e ∧
    ∃ l, !mkVec₂Def l sr s ∧ !appendVDef y yv l”
instance sfAtomSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ sfAtomSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) sfAtomStepsDef := .mk
  fun v ↦ by
    simp [sfAtomStepsDef, sfAtomSteps, numeral_eq_natCast, relRow_defined.iff, cTV.defined.iff, vRef_defined.iff,
      mkStep_defined.iff, appendV_defined.iff]

/-- A binary node after the RIGHT child's pass `yq` (shifts `sq`) and the LEFT child's `yp` (shifts `sp`), with the
right child's counts `cq` (source) and `cq'` (image): `substsAndCert/substsOrCert [⟨w⟩', cT n, &p', &q', &r', &sp', &sq', &y']`
at the offsets moved by `sq + sp`. -/
noncomputable def sfBinSteps (W c n cq cq' iw i j sq sp yq yp : V) : V :=
  appendV yq (appendV yp ?[mkStep W c ?[vRef (iw + (sq + sp)) n, cTV n, ^&(i + cq + 1 + (sq + sp)), ^&(i + 1 + (sq + sp)),
    ^&(i + (sq + sp)), ^&(j + cq' + 1 + (sq + sp)), ^&(j + 1 + (sq + sp)), ^&(j + (sq + sp))]])
noncomputable def sfBinStepsDef : 𝚺₁.Semisentence 13 := .mkSigma
  “y W c n cq cq' iw i j sq sp yq yp. ∃ r, !vRefDef r (iw + (sq + sp)) n ∧ ∃ cn, !cTVGraph cn n ∧
    ∃ a₁, !qqFvarDef a₁ (i + cq + 1 + (sq + sp)) ∧ ∃ a₂, !qqFvarDef a₂ (i + 1 + (sq + sp)) ∧ ∃ a₃, !qqFvarDef a₃ (i + (sq + sp)) ∧
    ∃ b₁, !qqFvarDef b₁ (j + cq' + 1 + (sq + sp)) ∧ ∃ b₂, !qqFvarDef b₂ (j + 1 + (sq + sp)) ∧ ∃ b₃, !qqFvarDef b₃ (j + (sq + sp)) ∧
    ∃ e₀, !mkVec₂Def e₀ b₂ b₃ ∧ ∃ e₁, !adjoinDef e₁ b₁ e₀ ∧ ∃ e₂, !adjoinDef e₂ a₃ e₁ ∧ ∃ e₃, !adjoinDef e₃ a₂ e₂ ∧
    ∃ e₄, !adjoinDef e₄ a₁ e₃ ∧ ∃ e₅, !adjoinDef e₅ cn e₄ ∧ ∃ e, !adjoinDef e r e₅ ∧
    ∃ s, !mkStepDef s W c e ∧ ∃ l, !mkVec₁Def l s ∧ ∃ S, !appendVDef S yp l ∧ !appendVDef y yq S”
instance sfBinSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 12 → V ↦ sfBinSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      sfBinStepsDef := .mk
  fun v ↦ by
    simp [sfBinStepsDef, sfBinSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff, appendV_defined.iff]

/-- A quantifier node: the walk `Lu` of `qVec w` (`cu` shifts; `u = qVec w` at `&0`, its head `#0` at `&1`, its tail at
`⟨tail⟩ = vRef 2 n`), the mode-`1` vector pass `Lb` of `w` (now at `&(iw + cu)`) against that tail, the two `utvPi`
bridge rows on `w`, `qVecCert [cT n, ⟨w⟩, &1, ⟨tail⟩, &0]`, the body's pass `yb` (`sb` shifts), then
`substsAllCert/substsExsCert [⟨w⟩', cT n, &p', &r', &u', &sp', &y']` at the offsets moved by `cu + sb`. -/
noncomputable def sfQuantSteps (W c n m iw i j cu Lu Lb sb yb : V) : V :=
  appendV Lu (appendV Lb (appendV
    ?[mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n], mkStep W 39 ?[cTV n, vRef (iw + cu) n],
      mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]]
    (appendV yb ?[mkStep W c ?[vRef (iw + cu + sb) n, cTV n, ^&(i + cu + 1 + sb), ^&(i + cu + sb), ^&sb,
      ^&(j + cu + 1 + sb), ^&(j + cu + sb)]])))
noncomputable def sfQuantStepsDef : 𝚺₁.Semisentence 13 := .mkSigma
  “y W c n m iw i j cu Lu Lb sb yb. ∃ cn, !cTVGraph cn n ∧ ∃ cm, !cTVGraph cm m ∧ ∃ rw, !vRefDef rw (iw + cu) n ∧
    ∃ r2, !vRefDef r2 2 n ∧ ∃ f0, !qqFvarDef f0 0 ∧ ∃ f1, !qqFvarDef f1 1 ∧
    ∃ e₁₀, !mkVec₂Def e₁₀ cm rw ∧ ∃ e₁, !adjoinDef e₁ cn e₁₀ ∧ ∃ s₁, !mkStepDef s₁ W 38 e₁ ∧
    ∃ e₂, !mkVec₂Def e₂ cn rw ∧ ∃ s₂, !mkStepDef s₂ W 39 e₂ ∧
    ∃ e₃₀, !mkVec₂Def e₃₀ r2 f0 ∧ ∃ e₃₁, !adjoinDef e₃₁ f1 e₃₀ ∧ ∃ e₃₂, !adjoinDef e₃₂ rw e₃₁ ∧ ∃ e₃, !adjoinDef e₃ cn e₃₂ ∧
    ∃ s₃, !mkStepDef s₃ W 176 e₃ ∧ ∃ l₃, !mkVec₁Def l₃ s₃ ∧ ∃ l₂, !adjoinDef l₂ s₂ l₃ ∧ ∃ lq, !adjoinDef lq s₁ l₂ ∧
    ∃ rs, !vRefDef rs (iw + cu + sb) n ∧ ∃ a₁, !qqFvarDef a₁ (i + cu + 1 + sb) ∧ ∃ a₂, !qqFvarDef a₂ (i + cu + sb) ∧
    ∃ a₃, !qqFvarDef a₃ sb ∧ ∃ b₁, !qqFvarDef b₁ (j + cu + 1 + sb) ∧ ∃ b₂, !qqFvarDef b₂ (j + cu + sb) ∧
    ∃ g₀, !mkVec₂Def g₀ b₁ b₂ ∧ ∃ g₁, !adjoinDef g₁ a₃ g₀ ∧ ∃ g₂, !adjoinDef g₂ a₂ g₁ ∧ ∃ g₃, !adjoinDef g₃ a₁ g₂ ∧
    ∃ g₄, !adjoinDef g₄ cn g₃ ∧ ∃ g, !adjoinDef g rs g₄ ∧ ∃ sc, !mkStepDef sc W c g ∧ ∃ lc, !mkVec₁Def lc sc ∧
    ∃ S₄, !appendVDef S₄ yb lc ∧ ∃ S₃, !appendVDef S₃ lq S₄ ∧ ∃ S₂, !appendVDef S₂ Lb S₃ ∧ !appendVDef y Lu S₂”
instance sfQuantSteps_defined :
    𝚺₁.DefinedFunction (fun v : Fin 12 → V ↦ sfQuantSteps (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) (v 11))
      sfQuantStepsDef := .mk
  fun v ↦ by
    simp [sfQuantStepsDef, sfQuantSteps, numeral_eq_natCast, cTV.defined.iff, vRef_defined.iff, mkStep_defined.iff, appendV_defined.iff]

lemma len_sfConstSteps (W c iw n i j : V) : len (sfConstSteps W c iw n i j) = 1 := by simp [sfConstSteps]
lemma len_sfAtomSteps (W c k R iw n i j yv : V) : len (sfAtomSteps W c k R iw n i j yv) = len yv + 2 := by
  rw [sfAtomSteps, len_appendV, len_adjoin, len_adjoin, len_nil]; ring
lemma len_sfBinSteps (W c n cq cq' iw i j sq sp yq yp : V) :
    len (sfBinSteps W c n cq cq' iw i j sq sp yq yp) = len yq + (len yp + 1) := by
  rw [sfBinSteps, len_appendV, len_appendV, len_adjoin, len_nil]; ring
lemma len_sfQuantSteps (W c n m iw i j cu Lu Lb sb yb : V) :
    len (sfQuantSteps W c n m iw i j cu Lu Lb sb yb) = len Lu + (len Lb + (3 + (len yb + 1))) := by
  rw [sfQuantSteps, len_appendV, len_appendV, len_appendV, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_nil,
    len_adjoin, len_nil]; ring

lemma le_sfBinSteps_left (W c n cq cq' iw i j sq sp yq yp : V) : yq ≤ sfBinSteps W c n cq cq' iw i j sq sp yq yp := le_appendV_left _ _
lemma le_sfBinSteps_right (W c n cq cq' iw i j sq sp yq yp : V) : yp ≤ sfBinSteps W c n cq cq' iw i j sq sp yq yp :=
  le_trans (le_appendV_left _ _) (le_appendV_right _ _)
lemma le_sfQuantSteps (W c n m iw i j cu Lu Lb sb yb : V) : yb ≤ sfQuantSteps W c n m iw i j cu Lu Lb sb yb :=
  le_trans (le_appendV_left _ _) (le_trans (le_appendV_right _ _) (le_trans (le_appendV_right _ _) (le_appendV_right _ _)))

end subFormulaBuilders

namespace SubF

def Cases (W Wd : V) (C : Set V) (n m w iw r i j y : V) : Prop :=
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^rel k R v ∧ y = sfAtomSteps W 157 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
  (∃ k < r, ∃ R < r, ∃ v < r, r = ^nrel k R v ∧ y = sfAtomSteps W 158 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
  (r = ^⊤ ∧ y = sfConstSteps W 159 iw n i j) ∨
  (r = ^⊥ ∧ y = sfConstSteps W 160 iw n i j) ∨
  (∃ p < r, ∃ q < r, r = p ^⋏ q ∧ ∃ yq ≤ y, ∃ yp ≤ y,
    ⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ ∈ C ∧
    ⟪n, m, w, iw + shiftsV yq, p, i + descCountF Wd n q + 1 + shiftsV yq, j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq, yp⟫ ∈ C ∧
    y = sfBinSteps W 161 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
  (∃ p < r, ∃ q < r, r = p ^⋎ q ∧ ∃ yq ≤ y, ∃ yp ≤ y,
    ⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ ∈ C ∧
    ⟪n, m, w, iw + shiftsV yq, p, i + descCountF Wd n q + 1 + shiftsV yq, j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq, yp⟫ ∈ C ∧
    y = sfBinSteps W 162 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
  (∃ p < r, r = ^∀ p ∧ ∃ yb ≤ y,
    ⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP Wd m n w) + 1, j + π₁ (qWalkP Wd m n w) + 1, yb⟫ ∈ C ∧
    y = sfQuantSteps W 163 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
      (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb) ∨
  (∃ p < r, r = ^∃ p ∧ ∃ yb ≤ y,
    ⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP Wd m n w) + 1, j + π₁ (qWalkP Wd m n w) + 1, yb⟫ ∈ C ∧
    y = sfQuantSteps W 164 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
      (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb)

def Phi (W Wd : V) (C : Set V) (pr : V) : Prop :=
  ∃ n ≤ pr, ∃ q₁ ≤ pr, pr = ⟪n, q₁⟫ ∧ ∃ m ≤ q₁, ∃ q₂ ≤ q₁, q₁ = ⟪m, q₂⟫ ∧ ∃ w ≤ q₂, ∃ q₃ ≤ q₂, q₂ = ⟪w, q₃⟫ ∧
  ∃ iw ≤ q₃, ∃ q₄ ≤ q₃, q₃ = ⟪iw, q₄⟫ ∧ ∃ r ≤ q₄, ∃ q₅ ≤ q₄, q₄ = ⟪r, q₅⟫ ∧ ∃ i ≤ q₅, ∃ q₆ ≤ q₅, q₅ = ⟪i, q₆⟫ ∧
  ∃ j ≤ q₆, ∃ y ≤ q₆, q₆ = ⟪j, y⟫ ∧ Cases W Wd C n m w iw r i j y

lemma phi_unpack (W Wd : V) (C : Set V) (pr : V) :
    Phi W Wd C pr ↔ ∃ n m w iw r i j y, pr = ⟪n, m, w, iw, r, i, j, y⟫ ∧ Cases W Wd C n m w iw r i j y := by
  constructor
  · rintro ⟨n, _, q₁, _, rfl, m, _, q₂, _, rfl, w, _, q₃, _, rfl, iw, _, q₄, _, rfl, r, _, q₅, _, rfl, i, _, q₆, _, rfl,
      j, _, y, _, rfl, h⟩
    exact ⟨n, m, w, iw, r, i, j, y, rfl, h⟩
  · rintro ⟨n, m, w, iw, r, i, j, y, rfl, h⟩
    exact ⟨n, le_pair_left _ _, _, le_pair_right _ _, rfl, m, le_pair_left _ _, _, le_pair_right _ _, rfl,
      w, le_pair_left _ _, _, le_pair_right _ _, rfl, iw, le_pair_left _ _, _, le_pair_right _ _, rfl,
      r, le_pair_left _ _, _, le_pair_right _ _, rfl, i, le_pair_left _ _, _, le_pair_right _ _, rfl,
      j, le_pair_left _ _, y, le_pair_right _ _, rfl, h⟩

lemma phi_of_cases {W Wd : V} {C : Set V} {n m w iw r i j y : V} (h : Cases W Wd C n m w iw r i j y) :
    Phi W Wd C ⟪n, m, w, iw, r, i, j, y⟫ := (phi_unpack W Wd C _).mpr ⟨n, m, w, iw, r, i, j, y, rfl, h⟩

lemma cases_of_phi {W Wd : V} {C : Set V} {n m w iw r i j y : V} (h : Phi W Wd C ⟪n, m, w, iw, r, i, j, y⟫) :
    Cases W Wd C n m w iw r i j y := by
  obtain ⟨n', m', w', iw', r', i', j', y', e, h⟩ := (phi_unpack W Wd C _).mp h
  rw [pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff, pair_ext_iff] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  exact h

noncomputable def blueprint : Fixpoint.Blueprint 2 := ⟨.mkDelta
  (.mkSigma “pr C W Wd.
    ∃ n <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr n q₁ ∧ ∃ m <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ m q₂ ∧ ∃ w <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ w q₃ ∧
    ∃ iw <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ iw q₄ ∧ ∃ r <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ r q₅ ∧ ∃ i <⁺ q₅, ∃ q₆ <⁺ q₅, !pairDef q₅ i q₆ ∧
    ∃ j <⁺ q₆, ∃ y <⁺ q₆, !pairDef q₆ j y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∃ yv, !subVDef yv W w iw m 0 n k v k (i + 1) (j + 1) ∧
        ∃ s, !sfAtomStepsDef s W 157 k R iw n i j yv ∧ y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∃ yv, !subVDef yv W w iw m 0 n k v k (i + 1) (j + 1) ∧
        ∃ s, !sfAtomStepsDef s W 158 k R iw n i j yv ∧ y = s) ∨
      (!qqVerumDef r ∧ ∃ s, !sfConstStepsDef s W 159 iw n i j ∧ y = s) ∨
      (!qqFalsumDef r ∧ ∃ s, !sfConstStepsDef s W 160 iw n i j ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∃ cq, !descCountFDef cq Wd n q ∧
        ∃ sq', !(substsGraph LAct) sq' w q ∧ ∃ cq', !descCountFDef cq' Wd m sq' ∧ ∃ sq, !shiftsVDef sq yq ∧ ∃ sp, !shiftsVDef sp yp ∧
        ∃ b₆, !pairDef b₆ (j + 1) yq ∧ ∃ b₅, !pairDef b₅ (i + 1) b₆ ∧ ∃ b₄, !pairDef b₄ q b₅ ∧ ∃ b₃, !pairDef b₃ iw b₄ ∧
        ∃ b₂, !pairDef b₂ w b₃ ∧ ∃ b₁, !pairDef b₁ m b₂ ∧ :⟪n, b₁⟫:∈ C ∧
        ∃ a₆, !pairDef a₆ (j + cq' + 1 + sq) yp ∧ ∃ a₅, !pairDef a₅ (i + cq + 1 + sq) a₆ ∧ ∃ a₄, !pairDef a₄ p a₅ ∧
        ∃ a₃, !pairDef a₃ (iw + sq) a₄ ∧ ∃ a₂, !pairDef a₂ w a₃ ∧ ∃ a₁, !pairDef a₁ m a₂ ∧ :⟪n, a₁⟫:∈ C ∧
        ∃ s, !sfBinStepsDef s W 161 n cq cq' iw i j sq sp yq yp ∧ y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∃ cq, !descCountFDef cq Wd n q ∧
        ∃ sq', !(substsGraph LAct) sq' w q ∧ ∃ cq', !descCountFDef cq' Wd m sq' ∧ ∃ sq, !shiftsVDef sq yq ∧ ∃ sp, !shiftsVDef sp yp ∧
        ∃ b₆, !pairDef b₆ (j + 1) yq ∧ ∃ b₅, !pairDef b₅ (i + 1) b₆ ∧ ∃ b₄, !pairDef b₄ q b₅ ∧ ∃ b₃, !pairDef b₃ iw b₄ ∧
        ∃ b₂, !pairDef b₂ w b₃ ∧ ∃ b₁, !pairDef b₁ m b₂ ∧ :⟪n, b₁⟫:∈ C ∧
        ∃ a₆, !pairDef a₆ (j + cq' + 1 + sq) yp ∧ ∃ a₅, !pairDef a₅ (i + cq + 1 + sq) a₆ ∧ ∃ a₄, !pairDef a₄ p a₅ ∧
        ∃ a₃, !pairDef a₃ (iw + sq) a₄ ∧ ∃ a₂, !pairDef a₂ w a₃ ∧ ∃ a₁, !pairDef a₁ m a₂ ∧ :⟪n, a₁⟫:∈ C ∧
        ∃ s, !sfBinStepsDef s W 162 n cq cq' iw i j sq sp yq yp ∧ y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∃ dv, !qWalkPDef dv Wd m n w ∧ ∃ cu, !pi₁Def cu dv ∧ ∃ Lu, !pi₂Def Lu dv ∧
        ∃ u, !(qVecGraph LAct) u w ∧ ∃ Lb, !subVDef Lb W w (iw + cu) m 1 m n w n (iw + cu) 2 ∧ ∃ sb, !shiftsVDef sb yb ∧
        ∃ a₆, !pairDef a₆ (j + cu + 1) yb ∧ ∃ a₅, !pairDef a₅ (i + cu + 1) a₆ ∧ ∃ a₄, !pairDef a₄ p a₅ ∧
        ∃ a₃, !pairDef a₃ 0 a₄ ∧ ∃ a₂, !pairDef a₂ u a₃ ∧ ∃ a₁, !pairDef a₁ (m + 1) a₂ ∧ :⟪n + 1, a₁⟫:∈ C ∧
        ∃ s, !sfQuantStepsDef s W 163 n m iw i j cu Lu Lb sb yb ∧ y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∃ dv, !qWalkPDef dv Wd m n w ∧ ∃ cu, !pi₁Def cu dv ∧ ∃ Lu, !pi₂Def Lu dv ∧
        ∃ u, !(qVecGraph LAct) u w ∧ ∃ Lb, !subVDef Lb W w (iw + cu) m 1 m n w n (iw + cu) 2 ∧ ∃ sb, !shiftsVDef sb yb ∧
        ∃ a₆, !pairDef a₆ (j + cu + 1) yb ∧ ∃ a₅, !pairDef a₅ (i + cu + 1) a₆ ∧ ∃ a₄, !pairDef a₄ p a₅ ∧
        ∃ a₃, !pairDef a₃ 0 a₄ ∧ ∃ a₂, !pairDef a₂ u a₃ ∧ ∃ a₁, !pairDef a₁ (m + 1) a₂ ∧ :⟪n + 1, a₁⟫:∈ C ∧
        ∃ s, !sfQuantStepsDef s W 164 n m iw i j cu Lu Lb sb yb ∧ y = s) )”)
  (.mkPi “pr C W Wd.
    ∃ n <⁺ pr, ∃ q₁ <⁺ pr, !pairDef pr n q₁ ∧ ∃ m <⁺ q₁, ∃ q₂ <⁺ q₁, !pairDef q₁ m q₂ ∧ ∃ w <⁺ q₂, ∃ q₃ <⁺ q₂, !pairDef q₂ w q₃ ∧
    ∃ iw <⁺ q₃, ∃ q₄ <⁺ q₃, !pairDef q₃ iw q₄ ∧ ∃ r <⁺ q₄, ∃ q₅ <⁺ q₄, !pairDef q₄ r q₅ ∧ ∃ i <⁺ q₅, ∃ q₆ <⁺ q₅, !pairDef q₅ i q₆ ∧
    ∃ j <⁺ q₆, ∃ y <⁺ q₆, !pairDef q₆ j y ∧
    ( (∃ k < r, ∃ R < r, ∃ v < r, !qqRelDef r k R v ∧ ∀ yv, !subVDef yv W w iw m 0 n k v k (i + 1) (j + 1) →
        ∀ s, !sfAtomStepsDef s W 157 k R iw n i j yv → y = s) ∨
      (∃ k < r, ∃ R < r, ∃ v < r, !qqNRelDef r k R v ∧ ∀ yv, !subVDef yv W w iw m 0 n k v k (i + 1) (j + 1) →
        ∀ s, !sfAtomStepsDef s W 158 k R iw n i j yv → y = s) ∨
      (!qqVerumDef r ∧ ∀ s, !sfConstStepsDef s W 159 iw n i j → y = s) ∨
      (!qqFalsumDef r ∧ ∀ s, !sfConstStepsDef s W 160 iw n i j → y = s) ∨
      (∃ p < r, ∃ q < r, !qqAndDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∀ cq, !descCountFDef cq Wd n q →
        ∀ sq', !(substsGraph LAct) sq' w q → ∀ cq', !descCountFDef cq' Wd m sq' → ∀ sq, !shiftsVDef sq yq → ∀ sp, !shiftsVDef sp yp →
        ∀ b₆, !pairDef b₆ (j + 1) yq → ∀ b₅, !pairDef b₅ (i + 1) b₆ → ∀ b₄, !pairDef b₄ q b₅ → ∀ b₃, !pairDef b₃ iw b₄ →
        ∀ b₂, !pairDef b₂ w b₃ → ∀ b₁, !pairDef b₁ m b₂ → :⟪n, b₁⟫:∈ C ∧
        ∀ a₆, !pairDef a₆ (j + cq' + 1 + sq) yp → ∀ a₅, !pairDef a₅ (i + cq + 1 + sq) a₆ → ∀ a₄, !pairDef a₄ p a₅ →
        ∀ a₃, !pairDef a₃ (iw + sq) a₄ → ∀ a₂, !pairDef a₂ w a₃ → ∀ a₁, !pairDef a₁ m a₂ → :⟪n, a₁⟫:∈ C ∧
        ∀ s, !sfBinStepsDef s W 161 n cq cq' iw i j sq sp yq yp → y = s) ∨
      (∃ p < r, ∃ q < r, !qqOrDef r p q ∧ ∃ yq <⁺ y, ∃ yp <⁺ y, ∀ cq, !descCountFDef cq Wd n q →
        ∀ sq', !(substsGraph LAct) sq' w q → ∀ cq', !descCountFDef cq' Wd m sq' → ∀ sq, !shiftsVDef sq yq → ∀ sp, !shiftsVDef sp yp →
        ∀ b₆, !pairDef b₆ (j + 1) yq → ∀ b₅, !pairDef b₅ (i + 1) b₆ → ∀ b₄, !pairDef b₄ q b₅ → ∀ b₃, !pairDef b₃ iw b₄ →
        ∀ b₂, !pairDef b₂ w b₃ → ∀ b₁, !pairDef b₁ m b₂ → :⟪n, b₁⟫:∈ C ∧
        ∀ a₆, !pairDef a₆ (j + cq' + 1 + sq) yp → ∀ a₅, !pairDef a₅ (i + cq + 1 + sq) a₆ → ∀ a₄, !pairDef a₄ p a₅ →
        ∀ a₃, !pairDef a₃ (iw + sq) a₄ → ∀ a₂, !pairDef a₂ w a₃ → ∀ a₁, !pairDef a₁ m a₂ → :⟪n, a₁⟫:∈ C ∧
        ∀ s, !sfBinStepsDef s W 162 n cq cq' iw i j sq sp yq yp → y = s) ∨
      (∃ p < r, !qqAllDef r p ∧ ∃ yb <⁺ y, ∀ dv, !qWalkPDef dv Wd m n w → ∀ cu, !pi₁Def cu dv → ∀ Lu, !pi₂Def Lu dv →
        ∀ u, !(qVecGraph LAct) u w → ∀ Lb, !subVDef Lb W w (iw + cu) m 1 m n w n (iw + cu) 2 → ∀ sb, !shiftsVDef sb yb →
        ∀ a₆, !pairDef a₆ (j + cu + 1) yb → ∀ a₅, !pairDef a₅ (i + cu + 1) a₆ → ∀ a₄, !pairDef a₄ p a₅ →
        ∀ a₃, !pairDef a₃ 0 a₄ → ∀ a₂, !pairDef a₂ u a₃ → ∀ a₁, !pairDef a₁ (m + 1) a₂ → :⟪n + 1, a₁⟫:∈ C ∧
        ∀ s, !sfQuantStepsDef s W 163 n m iw i j cu Lu Lb sb yb → y = s) ∨
      (∃ p < r, !qqExsDef r p ∧ ∃ yb <⁺ y, ∀ dv, !qWalkPDef dv Wd m n w → ∀ cu, !pi₁Def cu dv → ∀ Lu, !pi₂Def Lu dv →
        ∀ u, !(qVecGraph LAct) u w → ∀ Lb, !subVDef Lb W w (iw + cu) m 1 m n w n (iw + cu) 2 → ∀ sb, !shiftsVDef sb yb →
        ∀ a₆, !pairDef a₆ (j + cu + 1) yb → ∀ a₅, !pairDef a₅ (i + cu + 1) a₆ → ∀ a₄, !pairDef a₄ p a₅ →
        ∀ a₃, !pairDef a₃ 0 a₄ → ∀ a₂, !pairDef a₂ u a₃ → ∀ a₁, !pairDef a₁ (m + 1) a₂ → :⟪n + 1, a₁⟫:∈ C ∧
        ∀ s, !sfQuantStepsDef s W 164 n m iw i j cu Lu Lb sb yb → y = s) )”)⟩

set_option maxHeartbeats 8000000 in
noncomputable def construction : Fixpoint.Construction V blueprint where
  Φ := fun v ↦ Phi (v 0) (v 1)
  defined := .mk <| by
    constructor
    · intro v
      simp [blueprint, subV_defined.iff, sfAtomSteps_defined.iff, sfConstSteps_defined.iff, sfBinSteps_defined.iff,
        sfQuantSteps_defined.iff, descCountF_defined.iff, subst.defined.iff, shiftsV_defined.iff, qWalkP_defined.iff,
        qVec.defined.iff, numeral_eq_natCast]
    · intro v
      simp [blueprint, Phi, Cases, subV_defined.iff, sfAtomSteps_defined.iff, sfConstSteps_defined.iff, sfBinSteps_defined.iff,
        sfQuantSteps_defined.iff, descCountF_defined.iff, subst.defined.iff, shiftsV_defined.iff, qWalkP_defined.iff,
        qVec.defined.iff, numeral_eq_natCast]
  monotone := by
    intro C C' hC v pr h
    change Phi (v 0) (v 1) C pr at h
    rw [phi_unpack] at h ⊢
    obtain ⟨n, m, w, iw, r, i, j, y, rfl, h⟩ := h
    refine ⟨n, m, w, iw, r, i, j, y, rfl, ?_⟩
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ | ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ |
      ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, hp, rfl, yb, hyb, h₁, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, hC h₁, hC h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, rfl, yq, hyq, yp, hyp, hC h₁, hC h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, rfl, yb, hyb, hC h₁, rfl⟩))))))

instance : construction.Finite V where
  finite := by
    intro C v pr h
    change Phi (v 0) (v 1) C pr at h
    change ∃ m, Phi (v 0) (v 1) {y ∈ C | y < m} pr
    rw [phi_unpack] at h
    simp only [phi_unpack]
    obtain ⟨n, m, w, iw, r, i, j, y, rfl, h⟩ := h
    rcases h with h | h | h | h |
      ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp, h₁, h₂, hy⟩ | ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp, h₁, h₂, hy⟩ |
      ⟨p, hp, hr, yb, hyb, h₁, hy⟩ | ⟨p, hp, hr, yb, hyb, h₁, hy⟩
    · exact ⟨0, n, m, w, iw, r, i, j, y, rfl, Or.inl h⟩
    · exact ⟨0, n, m, w, iw, r, i, j, y, rfl, Or.inr (Or.inl h)⟩
    · exact ⟨0, n, m, w, iw, r, i, j, y, rfl, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨0, n, m, w, iw, r, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · refine ⟨⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ +
          ⟪n, m, w, iw + shiftsV yq, p, i + descCountF (v 1) n q + 1 + shiftsV yq, j + descCountF (v 1) m (subst LAct w q) + 1 + shiftsV yq, yp⟫ + 1,
        n, m, w, iw, r, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩))))⟩
    · refine ⟨⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ +
          ⟪n, m, w, iw + shiftsV yq, p, i + descCountF (v 1) n q + 1 + shiftsV yq, j + descCountF (v 1) m (subst LAct w q) + 1 + shiftsV yq, yp⟫ + 1,
        n, m, w, iw, r, i, j, y, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, q, hq, hr, yq, hyq, yp, hyp,
          ⟨h₁, lt_of_le_of_lt le_self_add (lt_add_one _)⟩, ⟨h₂, lt_of_le_of_lt le_add_self (lt_add_one _)⟩, hy⟩)))))⟩
    · exact ⟨⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP (v 1) m n w) + 1, j + π₁ (qWalkP (v 1) m n w) + 1, yb⟫ + 1,
        n, m, w, iw, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩
    · exact ⟨⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP (v 1) m n w) + 1, j + π₁ (qWalkP (v 1) m n w) + 1, yb⟫ + 1,
        n, m, w, iw, r, i, j, y, rfl,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, hr, yb, hyb, ⟨h₁, lt_add_one _⟩, hy⟩))))))⟩

lemma phi_iff (W Wd : V) (C : Set V) (n m w iw r i j y : V) :
    Phi W Wd C ⟪n, m, w, iw, r, i, j, y⟫ ↔
    ( (∃ k R v, r = ^rel k R v ∧ y = sfAtomSteps W 157 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧ y = sfAtomSteps W 158 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
      (r = ^⊤ ∧ y = sfConstSteps W 159 iw n i j) ∨
      (r = ^⊥ ∧ y = sfConstSteps W 160 iw n i j) ∨
      (∃ p q yq yp, r = p ^⋏ q ∧ yq ≤ y ∧ yp ≤ y ∧
        ⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ ∈ C ∧
        ⟪n, m, w, iw + shiftsV yq, p, i + descCountF Wd n q + 1 + shiftsV yq, j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq, yp⟫ ∈ C ∧
        y = sfBinSteps W 161 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p q yq yp, r = p ^⋎ q ∧ yq ≤ y ∧ yp ≤ y ∧
        ⟪n, m, w, iw, q, i + 1, j + 1, yq⟫ ∈ C ∧
        ⟪n, m, w, iw + shiftsV yq, p, i + descCountF Wd n q + 1 + shiftsV yq, j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq, yp⟫ ∈ C ∧
        y = sfBinSteps W 162 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧
        ⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP Wd m n w) + 1, j + π₁ (qWalkP Wd m n w) + 1, yb⟫ ∈ C ∧
        y = sfQuantSteps W 163 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
          (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧
        ⟪n + 1, m + 1, qVec LAct w, 0, p, i + π₁ (qWalkP Wd m n w) + 1, j + π₁ (qWalkP Wd m n w) + 1, yb⟫ ∈ C ∧
        y = sfQuantSteps W 164 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
          (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb) ) := by
  rw [show Phi W Wd C ⟪n, m, w, iw, r, i, j, y⟫ ↔ Cases W Wd C n m w iw r i j y from ⟨cases_of_phi, phi_of_cases⟩]
  unfold Cases
  constructor
  · rintro (⟨k, _, R, _, v, _, rfl, rfl⟩ | ⟨k, _, R, _, v, _, rfl, rfl⟩ | h | h |
      ⟨p, _, q, _, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ | ⟨p, _, q, _, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩ |
      ⟨p, _, rfl, yb, hyb, h₁, rfl⟩ | ⟨p, _, rfl, yb, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, R, v, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, R, v, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, yb, rfl, hyb, h₁, rfl⟩))))))
  · rintro (⟨k, R, v, rfl, rfl⟩ | ⟨k, R, v, rfl, rfl⟩ | h | h |
      ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩ | ⟨p, q, yq, yp, rfl, hyq, hyp, h₁, h₂, rfl⟩ |
      ⟨p, yb, rfl, hyb, h₁, rfl⟩ | ⟨p, yb, rfl, hyb, h₁, rfl⟩)
    · exact Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨k, by simp, R, by simp, v, by simp, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, q, by simp, rfl, yq, hyq, yp, hyp, h₁, h₂, rfl⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, by simp, rfl, yb, hyb, h₁, rfl⟩))))))

end SubF

def SubFPacked (W Wd pr : V) : Prop := SubF.construction.Fixpoint ![W, Wd] pr
/-- `SubFGraph W Wd n m w iw r i j y`: the substitution pass of the `n`-formula `r` (dossier at `&i`) by the vector `w`
(`n` entries of arity `m`, walked at `&iw`), the image `subst w r` walked at `&j`, is the step list `y`. -/
def SubFGraph (W Wd n m w iw r i j y : V) : Prop := SubFPacked W Wd ⟪n, m, w, iw, r, i, j, y⟫

noncomputable def subFPackedDef : 𝚺₁.Semisentence 3 := .mkSigma “W Wd pr. !SubF.blueprint.fixpointDef pr W Wd”

instance subFPacked_defined : 𝚺₁-Relation₃ (SubFPacked : V → V → V → Prop) via subFPackedDef := .mk
  fun v ↦ by
    simp only [subFPackedDef, HierarchySymbol.Semiformula.val_mkSigma, Semiformula.eval_substs,
      Matrix.comp_vecCons', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.constant_eq_singleton]
    rw [SubF.construction.eval_fixpointDef]
    rfl
instance subFPacked_definable : 𝚺₁-Relation₃ (SubFPacked : V → V → V → Prop) := subFPacked_defined.to_definable

noncomputable def subFGraphDef : 𝚺₁.Semisentence 10 := .mkSigma
  “W Wd n m w iw r i j y. ∃ q₆, !pairDef q₆ j y ∧ ∃ q₅, !pairDef q₅ i q₆ ∧ ∃ q₄, !pairDef q₄ r q₅ ∧ ∃ q₃, !pairDef q₃ iw q₄ ∧
    ∃ q₂, !pairDef q₂ w q₃ ∧ ∃ q₁, !pairDef q₁ m q₂ ∧ ∃ pr, !pairDef pr n q₁ ∧ !subFPackedDef W Wd pr”
instance subFGraph_defined :
    𝚺₁.Defined (fun v : Fin 10 → V ↦ SubFGraph (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9)) subFGraphDef := .mk
  fun v ↦ by simp [subFGraphDef, subFPacked_defined.iff, SubFGraph]

lemma SubFGraph.case_iff {W Wd n m w iw r i j y : V} :
    SubFGraph W Wd n m w iw r i j y ↔
    ( (∃ k R v, r = ^rel k R v ∧ y = sfAtomSteps W 157 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
      (∃ k R v, r = ^nrel k R v ∧ y = sfAtomSteps W 158 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) ∨
      (r = ^⊤ ∧ y = sfConstSteps W 159 iw n i j) ∨
      (r = ^⊥ ∧ y = sfConstSteps W 160 iw n i j) ∨
      (∃ p q yq yp, r = p ^⋏ q ∧ yq ≤ y ∧ yp ≤ y ∧
        SubFGraph W Wd n m w iw q (i + 1) (j + 1) yq ∧
        SubFGraph W Wd n m w (iw + shiftsV yq) p (i + descCountF Wd n q + 1 + shiftsV yq) (j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq) yp ∧
        y = sfBinSteps W 161 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p q yq yp, r = p ^⋎ q ∧ yq ≤ y ∧ yp ≤ y ∧
        SubFGraph W Wd n m w iw q (i + 1) (j + 1) yq ∧
        SubFGraph W Wd n m w (iw + shiftsV yq) p (i + descCountF Wd n q + 1 + shiftsV yq) (j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq) yp ∧
        y = sfBinSteps W 162 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp) ∨
      (∃ p yb, r = ^∀ p ∧ yb ≤ y ∧
        SubFGraph W Wd (n + 1) (m + 1) (qVec LAct w) 0 p (i + π₁ (qWalkP Wd m n w) + 1) (j + π₁ (qWalkP Wd m n w) + 1) yb ∧
        y = sfQuantSteps W 163 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
          (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb) ∨
      (∃ p yb, r = ^∃ p ∧ yb ≤ y ∧
        SubFGraph W Wd (n + 1) (m + 1) (qVec LAct w) 0 p (i + π₁ (qWalkP Wd m n w) + 1) (j + π₁ (qWalkP Wd m n w) + 1) yb ∧
        y = sfQuantSteps W 164 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
          (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb) ) := by
  unfold SubFGraph SubFPacked
  rw [SubF.construction.case]
  exact SubF.phi_iff W Wd _ n m w iw r i j y

section subFInversion

attribute [local simp] qqRel qqNRel qqVerum qqFalsum qqAnd qqOr qqAll qqExs

lemma SubFGraph.rel_iff {W Wd n m w iw k R v i j y : V} :
    SubFGraph W Wd n m w iw (^rel k R v) i j y ↔ y = sfAtomSteps W 157 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1)) := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.nrel_iff {W Wd n m w iw k R v i j y : V} :
    SubFGraph W Wd n m w iw (^nrel k R v) i j y ↔ y = sfAtomSteps W 158 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1)) := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.verum_iff {W Wd n m w iw i j y : V} : SubFGraph W Wd n m w iw ^⊤ i j y ↔ y = sfConstSteps W 159 iw n i j := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.falsum_iff {W Wd n m w iw i j y : V} : SubFGraph W Wd n m w iw ^⊥ i j y ↔ y = sfConstSteps W 160 iw n i j := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.and_iff {W Wd n m w iw p q i j y : V} :
    SubFGraph W Wd n m w iw (p ^⋏ q) i j y ↔
    ∃ yq yp, yq ≤ y ∧ yp ≤ y ∧ SubFGraph W Wd n m w iw q (i + 1) (j + 1) yq ∧
      SubFGraph W Wd n m w (iw + shiftsV yq) p (i + descCountF Wd n q + 1 + shiftsV yq) (j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq) yp ∧
      y = sfBinSteps W 161 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.or_iff {W Wd n m w iw p q i j y : V} :
    SubFGraph W Wd n m w iw (p ^⋎ q) i j y ↔
    ∃ yq yp, yq ≤ y ∧ yp ≤ y ∧ SubFGraph W Wd n m w iw q (i + 1) (j + 1) yq ∧
      SubFGraph W Wd n m w (iw + shiftsV yq) p (i + descCountF Wd n q + 1 + shiftsV yq) (j + descCountF Wd m (subst LAct w q) + 1 + shiftsV yq) yp ∧
      y = sfBinSteps W 162 n (descCountF Wd n q) (descCountF Wd m (subst LAct w q)) iw i j (shiftsV yq) (shiftsV yp) yq yp := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.all_iff {W Wd n m w iw p i j y : V} :
    SubFGraph W Wd n m w iw (^∀ p) i j y ↔
    ∃ yb, yb ≤ y ∧ SubFGraph W Wd (n + 1) (m + 1) (qVec LAct w) 0 p (i + π₁ (qWalkP Wd m n w) + 1) (j + π₁ (qWalkP Wd m n w) + 1) yb ∧
      y = sfQuantSteps W 163 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
        (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb := by
  rw [SubFGraph.case_iff]; simp
lemma SubFGraph.exs_iff {W Wd n m w iw p i j y : V} :
    SubFGraph W Wd n m w iw (^∃ p) i j y ↔
    ∃ yb, yb ≤ y ∧ SubFGraph W Wd (n + 1) (m + 1) (qVec LAct w) 0 p (i + π₁ (qWalkP Wd m n w) + 1) (j + π₁ (qWalkP Wd m n w) + 1) yb ∧
      y = sfQuantSteps W 164 n m iw i j (π₁ (qWalkP Wd m n w)) (π₂ (qWalkP Wd m n w))
        (subV W w (iw + π₁ (qWalkP Wd m n w)) m 1 m n w n (iw + π₁ (qWalkP Wd m n w)) 2) (shiftsV yb) yb := by
  rw [SubFGraph.case_iff]; simp

end subFInversion

/-! #### Length bound, existence, uniqueness, and the producer `certSubst` -/

section subLenPure

/-- The chain has `d + 1` steps (pure length, no table). -/
lemma len_nthCGraph (W m w : V) : ∀ d, ∀ s j off e y : V, NthCGraph W m w s j d off e y → len y = d + 1 := by
  intro d
  induction d using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    intro s j off e y hy
    obtain ⟨j', rfl, rfl, rfl⟩ := NthCGraph.zero_iff.mp hy
    rw [len_ncZeroSteps, zero_add]
  | succ d ih =>
    intro s j off e y hy
    obtain ⟨j', y', rfl, _, hy', rfl⟩ := NthCGraph.succ_iff.mp hy
    rw [len_ncSuccSteps, ih _ _ _ _ _ hy']

lemma len_sNilSteps (W iw μ n : V) : len (sNilSteps W iw μ n) = 1 := by
  unfold sNilSteps; split_ifs <;> simp
lemma len_sFvarSteps (W iw μ n x i j : V) : len (sFvarSteps W iw μ n x i j) = 1 := by
  unfold sFvarSteps; split_ifs <;> simp
lemma len_sFuncSteps (W iw μ n k f i j yv : V) : len (sFuncSteps W iw μ n k f i j yv) = len yv + 2 := by
  rw [sFuncSteps, len_appendV, len_adjoin, len_adjoin, len_nil]; ring
lemma len_sAdjSteps (W iw μ n m' ct ct' i j yt yv : V) :
    len (sAdjSteps W iw μ n m' ct ct' i j yt yv) = len yt + (len yv + 3) := by
  rw [sAdjSteps, len_appendV, len_appendV, len_adjoin, len_adjoin, len_adjoin, len_nil]; ring

/-- The bound-variable leaf's length, `W`-free: `≤ 12|w.[z]| + z + 3` in mode `0`, `1` otherwise. -/
lemma len_sBvarSteps_le (W : V) {n m w μ : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (iw : V) {z : V} (hz : z < n) (i j : V) :
    len (sBvarSteps W w iw m μ n z i j) + 4 ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 := by
  by_cases hμ : μ = 0
  · rw [sBvarSteps, if_pos hμ]
    have hchain := nthChain_graph (W := W) (s := 0) (j := n) (d := z) (off := iw) (hw hμ) (by simp) hz
    have hl₁ := len_nthCGraph W m w z 0 n iw _ _ hchain
    have hwz : IsSemiterm LAct m w.[z] := (hw hμ).nth hz
    have hl₃ := len_passTGraph_le W 1 m _ hwz j (nthChainE W m w 0 n z iw) _ (passT_graph hwz)
    rw [len_appendV, len_appendV, len_appendV, hl₁, len_adjoin, len_nil, len_adjoin, len_nil]
    calc z + 1 + (0 + 1 + (len (passT W 1 m w.[z] j (nthChainE W m w 0 n z iw)) + (0 + 1))) + 4
        = (len (passT W 1 m w.[z] j (nthChainE W m w 0 n z iw)) + 4) + (z + 3) := by ring
      _ ≤ 12 * termLen LAct w.[z] + (z + 3) := add_le_add hl₃ (le_refl _)
      _ ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 := le_self_add
  · rw [sBvarSteps, if_neg hμ, len_adjoin, len_nil]
    calc (0 : V) + 1 + 4 = 5 := by norm_num
      _ ≤ 5 + (12 * termLen LAct w.[z] + (z + 2)) := le_self_add
      _ = 12 * termLen LAct w.[z] + (z + 3) + 4 := by ring

set_option maxHeartbeats 2000000 in
/-- The term pass's length bound, `W`-free (for existence over any pieces). -/
lemma len_subTGraph_le' (W iw μ : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (S : V)
    (hS : μ = 0 → ∀ z < n, termLen LAct w.[z] ≤ S) : ∀ t, IsSemiterm LAct n t →
    ∀ i j y : V, SubTGraph W w iw m μ n t i j y → len y + 4 ≤ 12 * termLen LAct t * (S + 1) := by
  refine IsSemiterm.induction 𝚷 ?_ ?_ ?_ ?_
  · simp only [SubTGraph, SubVGraph]; definability
  · intro z hz i j y hy
    rw [SubTGraph.bvar_iff.mp hy, termLen_bvar]
    by_cases hμ : μ = 0
    swap
    · rw [sBvarSteps, if_neg hμ, len_adjoin, len_nil]
      exact le_trans (le_of_eq (by norm_num)) (five_le_twelve_mul z _)
    have hS' := hS hμ z hz
    calc len (sBvarSteps W w iw m μ n z i j) + 4 ≤ 12 * termLen LAct w.[z] + (z + 3) + 4 := len_sBvarSteps_le W hw iw hz i j
      _ ≤ 12 * S + (z + 3) + 4 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hS' zero_le) (le_refl _)) (le_refl 4)
      _ = 12 * S + (z + 7) := by ring
      _ ≤ 12 * (z + 1) * S + 12 * (z + 1) :=
          add_le_add (twelve_mul_le_succ_mul z _)
            (calc z + 7 ≤ z + 7 + (11 * z + 5) := le_self_add
              _ = 12 * (z + 1) := by ring)
      _ = 12 * (z + 1) * (S + 1) := by ring
  · intro a i j y hy
    rw [SubTGraph.fvar_iff.mp hy, len_sFvarSteps, termLen_fvar]
    exact le_trans (le_of_eq (by norm_num)) (five_le_twelve_mul a _)
  · intro k f v hkf hv ih i j y hy
    have key : ∀ m' ≤ k, ∀ i j z : V, SubVGraph W w iw m μ n k v m' i j z →
        IsUTermVec LAct m' (takeLast v m') ∧
        len z + 2 ≤ 12 * listSum (termLenVec LAct m' (takeLast v m')) * (S + 1) + 4 := by
      intro m'
      induction m' using ISigma1.pi1_succ_induction with
      | hP => simp only [SubTGraph, SubVGraph]; definability
      | zero =>
        intro _ i j z hz
        refine ⟨by simp, ?_⟩
        rw [SubVGraph.zero_iff.mp hz, len_sNilSteps]
        simp; norm_num
      | succ m' ihm =>
        intro hm i j z hz
        obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
        have hvlen : len v = k := hv.lh
        have hjk : m' < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m') hm
        have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
        have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
        have ht : IsSemiterm LAct n v.[k - (m' + 1)] := hv.nth hlt
        have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
          nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
        rw [hnth'] at hyt hyv ⊢
        obtain ⟨hU, hl⟩ := ihm (le_trans le_self_add hm) _ _ yv hyv
        have htake : takeLast v (m' + 1) = v.[k - (m' + 1)] ∷ takeLast v m' := by
          rw [takeLast_succ_of_lt hjk, hvlen]
        refine ⟨by rw [htake]; exact hU.adjoin ht.isUTerm, ?_⟩
        have h1 := ih _ hlt (i + 1) (j + 1) yt hyt
        rw [len_sAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin]
        calc len yt + (len yv + 3) + 2
            ≤ (len yv + 2) + (len yt + 4) := by
              rw [show (len yv + 2) + (len yt + 4) = len yt + (len yv + 3) + 2 + 1 by ring]
              exact le_self_add
          _ ≤ (12 * listSum (termLenVec LAct m' (takeLast v m')) * (S + 1) + 4) +
                12 * termLen LAct v.[k - (m' + 1)] * (S + 1) := add_le_add hl h1
          _ = 12 * (termLen LAct v.[k - (m' + 1)] + listSum (termLenVec LAct m' (takeLast v m'))) *
                (S + 1) + 4 := by ring
    obtain ⟨yv, _, hyv, rfl⟩ := SubTGraph.func_iff.mp hy
    obtain ⟨hU, hl⟩ := key k le_rfl (i + 1) (j + 1) yv hyv
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    rw [htl] at hl
    rw [len_sFuncSteps, termLen_func hkf hv.isUTerm]
    calc len yv + 2 + 4 = (len yv + 2) + 4 := by ring
      _ ≤ (12 * listSum (termLenVec LAct k v) * (S + 1) + 4) + 4 := add_le_add hl (le_refl 4)
      _ ≤ 12 * listSum (termLenVec LAct k v) * (S + 1) + 12 * (S + 1) := by
          rw [add_assoc]
          refine add_le_add (le_refl _) ?_
          calc (4 : V) + 4 = 8 := by norm_num
            _ ≤ 12 := by norm_num
            _ ≤ 12 * (S + 1) := le_mul_of_one_le_right zero_le le_add_self
      _ = 12 * (listSum (termLenVec LAct k v) + 1) * (S + 1) := by ring

/-- The vector pass's length bound, `W`-free. -/
lemma len_subVGraph_le' (W iw μ : V) {n m w : V} (hw : μ = 0 → IsSemitermVec LAct n m w) (S : V)
    (hS : μ = 0 → ∀ z < n, termLen LAct w.[z] ≤ S) {k v : V} (hv : IsSemitermVec LAct k n v) :
    ∀ m' ≤ k, ∀ i j z : V, SubVGraph W w iw m μ n k v m' i j z →
      len z + 2 ≤ 12 * listSum (termLenVec LAct m' (takeLast v m')) * (S + 1) + 4 := by
  intro m'
  induction m' using ISigma1.pi1_succ_induction with
  | hP => simp only [SubTGraph, SubVGraph]; definability
  | zero =>
    intro _ i j z hz
    rw [SubVGraph.zero_iff.mp hz, len_sNilSteps]
    simp; norm_num
  | succ m' ihm =>
    intro hm i j z hz
    obtain ⟨yt, yv, _, _, hyt, hyv, rfl⟩ := SubVGraph.succ_iff.mp hz
    have hvlen : len v = k := hv.lh
    have hjk : m' < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one m') hm
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hm
    have hlt : k - (m' + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (m' + 1)] := hv.nth hlt
    have hnth' : nthFromEnd v m' = v.[k - (m' + 1)] :=
      nthFromEnd_eq (a := k - (m' + 1)) (by rw [hvlen, tsub_add_cancel_of_le hm])
    rw [hnth'] at hyt hyv ⊢
    have hU : IsUTermVec LAct m' (takeLast v m') := isUTermVec_takeLast hv m' (le_trans le_self_add hm)
    have hl := ihm (le_trans le_self_add hm) _ _ yv hyv
    have htake : takeLast v (m' + 1) = v.[k - (m' + 1)] ∷ takeLast v m' := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    have h1 := len_subTGraph_le' W iw μ hw S hS _ ht (i + 1) (j + 1) yt hyt
    rw [len_sAdjSteps, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin]
    calc len yt + (len yv + 3) + 2
        ≤ (len yv + 2) + (len yt + 4) := by
          rw [show (len yv + 2) + (len yt + 4) = len yt + (len yv + 3) + 2 + 1 by ring]
          exact le_self_add
      _ ≤ (12 * listSum (termLenVec LAct m' (takeLast v m')) * (S + 1) + 4) +
            12 * termLen LAct v.[k - (m' + 1)] * (S + 1) := add_le_add hl h1
      _ = 12 * (termLen LAct v.[k - (m' + 1)] + listSum (termLenVec LAct m' (takeLast v m'))) *
            (S + 1) + 4 := by ring

end subLenPure

section subFFun

/-- `qVecIterV w e` is a semiterm vector of length `n + e` and arity `m + e`. -/
lemma isSemitermVec_qVecIterV {n m w : V} (hw : IsSemitermVec LAct n m w) :
    ∀ e, IsSemitermVec LAct (n + e) (m + e) (qVecIterV LAct w e) := by
  intro e
  induction e using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero => simpa using hw
  | succ e ih =>
    rw [qVecIterV_succ, ← add_assoc, ← add_assoc]
    exact ih.qVec

/-- The per-node length budget of the formula pass: `L` bounds the walks of the `qVec` vectors, `Q` their sums. -/
noncomputable def sfK (L Q : V) : V := L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10

lemma one_le_sfK (L Q : V) : (1 : V) ≤ sfK L Q := by
  unfold sfK
  calc (1 : V) ≤ 10 := by norm_num
    _ ≤ L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := le_add_self

set_option maxHeartbeats 4000000 in
/-- **Length bound**: `len y ≤ sfK L Q · |r|` for the pass at depth `d` (vector `qVecIterV w₀ d`, arities
`n₀ + d`, `m₀ + d`), whenever `Q` bounds the sums and `L` the `qVec` walks up to depth `D ≥ d + |r|`. -/
lemma len_subFGraph_le (W Wd : V) {n₀ m₀ w₀ : V} (hw₀ : IsSemitermVec LAct n₀ m₀ w₀) (D L Q : V)
    (hQ : ∀ e ≤ D, listSum (termLenVec LAct (n₀ + e) (qVecIterV LAct w₀ e)) ≤ Q)
    (hL : ∀ e ≤ D, len (π₂ (qWalkP Wd (m₀ + e) (n₀ + e) (qVecIterV LAct w₀ e))) ≤ L) :
    ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ d, d + formulaLen LAct r ≤ D → n = n₀ + d → ∀ i j iw y : V,
      SubFGraph W Wd n (m₀ + d) (qVecIterV LAct w₀ d) iw r i j y → len y ≤ sfK L Q * formulaLen LAct r := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ d, d + formulaLen LAct r ≤ D → n = n₀ + d → ∀ i j iw y : V,
      SubFGraph W Wd n (m₀ + d) (qVecIterV LAct w₀ d) iw r i j y → len y ≤ sfK L Q * formulaLen LAct r)
  · simp only [SubFGraph]; definability
  · intro n k R v hkR hv d hD hn i j iw y hy
    subst hn
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [formulaLen_rel hkR hv.isUTerm] at hD
    rw [SubFGraph.rel_iff.mp hy, len_sfAtomSteps, formulaLen_rel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hl := len_subVGraph_le' W iw 0 (fun _ ↦ hwd) (listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)))
      (fun _ z hz ↦ termLen_nth_le_listSum hwd hz) hv k le_rfl (i + 1) (j + 1) _ (subV_graph (fun _ ↦ hwd) hv le_rfl)
    rw [htl] at hl
    have hQd : listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) ≤ Q :=
      hQ d (le_trans le_self_add (le_trans (add_le_add (le_refl d) (le_add_self)) hD))
    calc len (subV W (qVecIterV LAct w₀ d) iw (m₀ + d) 0 (n₀ + d) k v k (i + 1) (j + 1)) + 2
        ≤ 12 * listSum (termLenVec LAct k v) * (listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) + 1) + 4 := hl
      _ ≤ 12 * listSum (termLenVec LAct k v) * (Q + 1) + 4 :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hQd (le_refl 1)) zero_le) (le_refl 4)
      _ ≤ listSum (termLenVec LAct k v) * sfK L Q + sfK L Q := by
          refine add_le_add ?_ ?_
          · rw [mul_comm (12 * listSum (termLenVec LAct k v)), ← mul_assoc, mul_comm (Q + 1) 12, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            unfold sfK
            calc 12 * (Q + 1) ≤ 12 * (Q + 1) + (L + 12 * Q * (Q + 1) + 10) := le_self_add
              _ = L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := by ring
          · unfold sfK
            calc (4 : V) ≤ 10 := by norm_num
              _ ≤ L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := le_add_self
      _ = sfK L Q * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n k R v hkR hv d hD hn i j iw y hy
    subst hn
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [formulaLen_nrel hkR hv.isUTerm] at hD
    rw [SubFGraph.nrel_iff.mp hy, len_sfAtomSteps, formulaLen_nrel hkR hv.isUTerm]
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have hl := len_subVGraph_le' W iw 0 (fun _ ↦ hwd) (listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)))
      (fun _ z hz ↦ termLen_nth_le_listSum hwd hz) hv k le_rfl (i + 1) (j + 1) _ (subV_graph (fun _ ↦ hwd) hv le_rfl)
    rw [htl] at hl
    have hQd : listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) ≤ Q :=
      hQ d (le_trans le_self_add (le_trans (add_le_add (le_refl d) (le_add_self)) hD))
    calc len (subV W (qVecIterV LAct w₀ d) iw (m₀ + d) 0 (n₀ + d) k v k (i + 1) (j + 1)) + 2
        ≤ 12 * listSum (termLenVec LAct k v) * (listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) + 1) + 4 := hl
      _ ≤ 12 * listSum (termLenVec LAct k v) * (Q + 1) + 4 :=
          add_le_add (mul_le_mul_of_nonneg_left (add_le_add hQd (le_refl 1)) zero_le) (le_refl 4)
      _ ≤ listSum (termLenVec LAct k v) * sfK L Q + sfK L Q := by
          refine add_le_add ?_ ?_
          · rw [mul_comm (12 * listSum (termLenVec LAct k v)), ← mul_assoc, mul_comm (Q + 1) 12, mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            unfold sfK
            calc 12 * (Q + 1) ≤ 12 * (Q + 1) + (L + 12 * Q * (Q + 1) + 10) := le_self_add
              _ = L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := by ring
          · unfold sfK
            calc (4 : V) ≤ 10 := by norm_num
              _ ≤ L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := le_add_self
      _ = sfK L Q * (listSum (termLenVec LAct k v) + 1) := by ring
  · intro n d _ _ i j iw y hy
    rw [SubFGraph.verum_iff.mp hy, len_sfConstSteps, formulaLen_verum, mul_one]; exact one_le_sfK L Q
  · intro n d _ _ i j iw y hy
    rw [SubFGraph.falsum_iff.mp hy, len_sfConstSteps, formulaLen_falsum, mul_one]; exact one_le_sfK L Q
  · intro n p q hp hq ihp ihq d hD hn i j iw y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := SubFGraph.and_iff.mp hy
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hD ⊢
    have hDq : d + formulaLen LAct q ≤ D :=
      le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD
    have hDp : d + formulaLen LAct p ≤ D :=
      le_trans (add_le_add (le_refl d) (le_trans le_self_add le_self_add)) hD
    rw [len_sfBinSteps]
    calc len yq + (len yp + 1) ≤ sfK L Q * formulaLen LAct q + (sfK L Q * formulaLen LAct p + sfK L Q) :=
          add_le_add (ihq d hDq hn _ _ _ _ hyq) (add_le_add (ihp d hDp hn _ _ _ _ hyp) (one_le_sfK L Q))
      _ = sfK L Q * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p q hp hq ihp ihq d hD hn i j iw y hy
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := SubFGraph.or_iff.mp hy
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hD ⊢
    have hDq : d + formulaLen LAct q ≤ D :=
      le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD
    have hDp : d + formulaLen LAct p ≤ D :=
      le_trans (add_le_add (le_refl d) (le_trans le_self_add le_self_add)) hD
    rw [len_sfBinSteps]
    calc len yq + (len yp + 1) ≤ sfK L Q * formulaLen LAct q + (sfK L Q * formulaLen LAct p + sfK L Q) :=
          add_le_add (ihq d hDq hn _ _ _ _ hyq) (add_le_add (ihp d hDp hn _ _ _ _ hyp) (one_le_sfK L Q))
      _ = sfK L Q * (formulaLen LAct p + formulaLen LAct q + 1) := by ring
  · intro n p hp ih d hD hn i j iw y hy
    subst hn
    obtain ⟨yb, _, hyb, rfl⟩ := SubFGraph.all_iff.mp hy
    rw [formulaLen_all hp.isUFormula] at hD ⊢
    have hwd := isSemitermVec_qVecIterV hw₀ d
    have hDp : d + 1 + formulaLen LAct p ≤ D := by rw [add_assoc, add_comm 1]; exact hD
    have hLd : len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) ≤ L :=
      hL d (le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD))
    have hQd : listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) ≤ Q :=
      hQ d (le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD))
    have hb : len yb ≤ sfK L Q * formulaLen LAct p := by
      have := ih (d + 1) hDp (by ring) _ _ _ _ (by rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring]; exact hyb)
      exact this
    have htl : takeLast (qVecIterV LAct w₀ d) (n₀ + d) = qVecIterV LAct w₀ d := by
      have := takeLast_len_self (qVecIterV LAct w₀ d); rwa [hwd.lh] at this
    have hLb := len_subVGraph_le' W (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 1 (n := m₀ + d) (m := m₀ + d)
      (w := qVecIterV LAct w₀ d) (fun h ↦ absurd h _root_.one_ne_zero) Q (fun h ↦ absurd h _root_.one_ne_zero) hwd (n₀ + d) le_rfl
      (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2 _
      (subV_graph (W := W) (w := qVecIterV LAct w₀ d) (m := m₀ + d) (fun h ↦ absurd h _root_.one_ne_zero) hwd le_rfl)
    rw [htl] at hLb
    have hLb' : len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
        (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + 2
        ≤ 12 * Q * (Q + 1) + 4 :=
      le_trans hLb (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQd zero_le) zero_le) (le_refl 4))
    rw [len_sfQuantSteps]
    calc len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) +
          (len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
            (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + (3 + (len yb + 1)))
        = (len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) +
            (len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
              (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + 2) + 2) + len yb := by ring
      _ ≤ (L + (12 * Q * (Q + 1) + 4) + 2) + sfK L Q * formulaLen LAct p := add_le_add (add_le_add (add_le_add hLd hLb') (le_refl 2)) hb
      _ ≤ sfK L Q + sfK L Q * formulaLen LAct p := by
          refine add_le_add ?_ (le_refl _)
          unfold sfK
          calc L + (12 * Q * (Q + 1) + 4) + 2 = L + 12 * Q * (Q + 1) + 6 := by ring
            _ ≤ L + 12 * Q * (Q + 1) + 6 + (12 * (Q + 1) + 4) := le_self_add
            _ = L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := by ring
      _ = sfK L Q * (formulaLen LAct p + 1) := by ring
  · intro n p hp ih d hD hn i j iw y hy
    subst hn
    obtain ⟨yb, _, hyb, rfl⟩ := SubFGraph.exs_iff.mp hy
    rw [formulaLen_exs hp.isUFormula] at hD ⊢
    have hwd := isSemitermVec_qVecIterV hw₀ d
    have hDp : d + 1 + formulaLen LAct p ≤ D := by rw [add_assoc, add_comm 1]; exact hD
    have hLd : len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) ≤ L :=
      hL d (le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD))
    have hQd : listSum (termLenVec LAct (n₀ + d) (qVecIterV LAct w₀ d)) ≤ Q :=
      hQ d (le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD))
    have hb : len yb ≤ sfK L Q * formulaLen LAct p := by
      have := ih (d + 1) hDp (by ring) _ _ _ _ (by rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring]; exact hyb)
      exact this
    have htl : takeLast (qVecIterV LAct w₀ d) (n₀ + d) = qVecIterV LAct w₀ d := by
      have := takeLast_len_self (qVecIterV LAct w₀ d); rwa [hwd.lh] at this
    have hLb := len_subVGraph_le' W (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 1 (n := m₀ + d) (m := m₀ + d)
      (w := qVecIterV LAct w₀ d) (fun h ↦ absurd h _root_.one_ne_zero) Q (fun h ↦ absurd h _root_.one_ne_zero) hwd (n₀ + d) le_rfl
      (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2 _
      (subV_graph (W := W) (w := qVecIterV LAct w₀ d) (m := m₀ + d) (fun h ↦ absurd h _root_.one_ne_zero) hwd le_rfl)
    rw [htl] at hLb
    have hLb' : len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
        (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + 2
        ≤ 12 * Q * (Q + 1) + 4 :=
      le_trans hLb (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQd zero_le) zero_le) (le_refl 4))
    rw [len_sfQuantSteps]
    calc len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) +
          (len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
            (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + (3 + (len yb + 1)))
        = (len (π₂ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) +
            (len (subV W (qVecIterV LAct w₀ d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) (m₀ + d) 1 (m₀ + d)
              (n₀ + d) (qVecIterV LAct w₀ d) (n₀ + d) (iw + π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d))) 2) + 2) + 2) + len yb := by ring
      _ ≤ (L + (12 * Q * (Q + 1) + 4) + 2) + sfK L Q * formulaLen LAct p := add_le_add (add_le_add (add_le_add hLd hLb') (le_refl 2)) hb
      _ ≤ sfK L Q + sfK L Q * formulaLen LAct p := by
          refine add_le_add ?_ (le_refl _)
          unfold sfK
          calc L + (12 * Q * (Q + 1) + 4) + 2 = L + 12 * Q * (Q + 1) + 6 := by ring
            _ ≤ L + 12 * Q * (Q + 1) + 6 + (12 * (Q + 1) + 4) := le_self_add
            _ = L + 12 * Q * (Q + 1) + 12 * (Q + 1) + 10 := by ring
      _ = sfK L Q * (formulaLen LAct p + 1) := by ring

end subFFun

section subFExists

/-- The per-depth budget of a substitution vector: the sum of its entries' lengths, the length of the walk of its
`qVec`, and that walk's count — one Σ₁ function of the depth `e`. -/
noncomputable def qBudget (Wd m n w e : V) : V :=
  listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) + len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) +
    π₁ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))
instance qBudget_definable : 𝚺₁.DefinableFunction (fun v : Fin 5 → V ↦ qBudget (v 0) (v 1) (v 2) (v 3) (v 4)) := by
  unfold qBudget; definability

/-- A bound on the budgets up to any depth `D` exists (a bounded maximum, by Σ₁ induction on `D`). -/
lemma exists_qBound (Wd m n w : V) : ∀ D : V, ∃ M, ∀ e ≤ D, qBudget Wd m n w e ≤ M := by
  intro D
  induction D using ISigma1.sigma1_succ_induction with
  | hP => definability
  | zero => exact ⟨qBudget Wd m n w 0, fun e he ↦ by rw [le_antisymm he zero_le]⟩
  | succ D ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max M (qBudget Wd m n w (D + 1)), fun e he ↦ ?_⟩
    rcases le_iff_lt_or_eq.mp he with h | rfl
    · exact le_trans (hM e (lt_succ_iff_le.mp h)) (le_max_left _ _)
    · exact le_max_right _ _

set_option maxHeartbeats 4000000 in
/-- **Existence**, offsets bounded by `B` (Σ₁ motive): at depth `d` (vector `qVecIterV w₀ d`), with `K` a per-node
length budget of the sub-lists (`hK`), `C` a bound on the `qVec` walk counts (`hC`) and `D ≥ d + |r|`. The offset
potentials are `i + descCountF r + (K + C)|r|` (source), the same over the image, and `iw + K|r|`. -/
lemma subFGraph_exists_bounded (W Wd : V) {n₀ m₀ w₀ : V} (D K C B : V) (hDB : D ≤ B)
    (hK : ∀ d, ∀ {n r : V}, IsSemiformula LAct n r → d + formulaLen LAct r ≤ D → n = n₀ + d → ∀ i j iw y : V,
      SubFGraph W Wd n (m₀ + d) (qVecIterV LAct w₀ d) iw r i j y → len y ≤ K * formulaLen LAct r)
    (hC : ∀ e ≤ D, π₁ (qWalkP Wd (m₀ + e) (n₀ + e) (qVecIterV LAct w₀ e)) ≤ C)
    (hw₀ : IsSemitermVec LAct n₀ m₀ w₀) :
    ∀ {n r : V}, IsSemiformula LAct n r → ∀ d ≤ B, n = n₀ + d → d + formulaLen LAct r ≤ D →
      ∀ i ≤ B, ∀ j ≤ B, ∀ iw ≤ B,
      i + descCountF Wd n r + (K + C) * formulaLen LAct r ≤ B →
      j + descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) r) + (K + C) * formulaLen LAct r ≤ B →
      iw + K * formulaLen LAct r ≤ B →
      ∃ y, SubFGraph W Wd n (m₀ + d) (qVecIterV LAct w₀ d) iw r i j y := by
  intro n r
  apply IsSemiformula.sigma1_structural_induction
    (P := fun n r ↦ ∀ d ≤ B, n = n₀ + d → d + formulaLen LAct r ≤ D → ∀ i ≤ B, ∀ j ≤ B, ∀ iw ≤ B,
      i + descCountF Wd n r + (K + C) * formulaLen LAct r ≤ B →
      j + descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) r) + (K + C) * formulaLen LAct r ≤ B →
      iw + K * formulaLen LAct r ≤ B →
      ∃ y, SubFGraph W Wd n (m₀ + d) (qVecIterV LAct w₀ d) iw r i j y)
  · simp only [SubFGraph]; definability
  · intro n k R v _ _ d _ _ _ i _ j _ iw _ _ _ _; exact ⟨_, SubFGraph.rel_iff.mpr rfl⟩
  · intro n k R v _ _ d _ _ _ i _ j _ iw _ _ _ _; exact ⟨_, SubFGraph.nrel_iff.mpr rfl⟩
  · intro n d _ _ _ i _ j _ iw _ _ _ _; exact ⟨_, SubFGraph.verum_iff.mpr rfl⟩
  · intro n d _ _ _ i _ j _ iw _ _ _ _; exact ⟨_, SubFGraph.falsum_iff.mpr rfl⟩
  · intro n p q hp hq ihp ihq d hdB hn hD i hi j hj iw hiw hiB hjB hwB
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [← hn] at hwd
    rw [descCountF_and Wd n hp hq] at hiB
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hiB hD
    rw [substs_and hp.isUFormula hq.isUFormula, descCountF_and Wd _ (hp.subst hwd) (hq.subst hwd),
      formulaLen_and hp.isUFormula hq.isUFormula] at hjB
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hwB
    set cp := descCountF Wd n p with hcp
    set cq := descCountF Wd n q with hcq
    set cp' := descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) p) with hcp'
    set cq' := descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) q) with hcq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    -- the right child at `(i + 1, j + 1, iw)`
    have hiq : i + 1 + cq + (K + C) * lq ≤ B :=
      calc i + 1 + cq + (K + C) * lq ≤ i + 1 + cq + (K + C) * lq + (cp + (K + C) * (lp + 1)) := le_self_add
        _ = i + (cp + cq + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hiB
    have hjq : j + 1 + cq' + (K + C) * lq ≤ B :=
      calc j + 1 + cq' + (K + C) * lq ≤ j + 1 + cq' + (K + C) * lq + (cp' + (K + C) * (lp + 1)) := le_self_add
        _ = j + (cp' + cq' + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hjB
    have hwq : iw + K * lq ≤ B :=
      calc iw + K * lq ≤ iw + K * lq + K * (lp + 1) := le_self_add
        _ = iw + K * (lp + lq + 1) := by ring
        _ ≤ B := hwB
    obtain ⟨yq, hyq⟩ := ihq d hdB hn (le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD)
      (i + 1) (le_trans (le_trans le_self_add le_self_add) hiq) (j + 1) (le_trans (le_trans le_self_add le_self_add) hjq)
      iw hiw hiq hjq hwq
    have hsq : shiftsV yq ≤ K * lq := le_trans (shiftsV_le_len yq)
      (hK d hq (le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD) hn _ _ _ _ hyq)
    -- the left child at `(i + cq + 1 + sq, j + cq' + 1 + sq, iw + sq)`
    have hip : i + cq + 1 + shiftsV yq + cp + (K + C) * lp ≤ B :=
      calc i + cq + 1 + shiftsV yq + cp + (K + C) * lp ≤ i + cq + 1 + K * lq + cp + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (le_refl _) hsq) (le_refl cp)) (le_refl _)
        _ ≤ i + cq + 1 + K * lq + cp + (K + C) * lp + (C * lq + (K + C)) := le_self_add
        _ = i + (cp + cq + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hiB
    have hjp : j + cq' + 1 + shiftsV yq + cp' + (K + C) * lp ≤ B :=
      calc j + cq' + 1 + shiftsV yq + cp' + (K + C) * lp ≤ j + cq' + 1 + K * lq + cp' + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (le_refl _) hsq) (le_refl cp')) (le_refl _)
        _ ≤ j + cq' + 1 + K * lq + cp' + (K + C) * lp + (C * lq + (K + C)) := le_self_add
        _ = j + (cp' + cq' + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hjB
    have hwp : iw + shiftsV yq + K * lp ≤ B :=
      calc iw + shiftsV yq + K * lp ≤ iw + K * lq + K * lp := add_le_add (add_le_add (le_refl iw) hsq) (le_refl _)
        _ ≤ iw + K * lq + K * lp + K := le_self_add
        _ = iw + K * (lp + lq + 1) := by ring
        _ ≤ B := hwB
    obtain ⟨yp, hyp⟩ := ihp d hdB hn (le_trans (add_le_add (le_refl d) (le_trans le_self_add le_self_add)) hD)
      (i + cq + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hip)
      (j + cq' + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hjp)
      (iw + shiftsV yq) (le_trans le_self_add hwp) hip hjp hwp
    exact ⟨_, SubFGraph.and_iff.mpr ⟨yq, yp, le_sfBinSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
      le_sfBinSteps_right _ _ _ _ _ _ _ _ _ _ _ _, hyq, hyp, rfl⟩⟩
  · intro n p q hp hq ihp ihq d hdB hn hD i hi j hj iw hiw hiB hjB hwB
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [← hn] at hwd
    rw [descCountF_or Wd n hp hq] at hiB
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hiB hD
    rw [substs_or hp.isUFormula hq.isUFormula, descCountF_or Wd _ (hp.subst hwd) (hq.subst hwd),
      formulaLen_or hp.isUFormula hq.isUFormula] at hjB
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hwB
    set cp := descCountF Wd n p with hcp
    set cq := descCountF Wd n q with hcq
    set cp' := descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) p) with hcp'
    set cq' := descCountF Wd (m₀ + d) (subst LAct (qVecIterV LAct w₀ d) q) with hcq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    have hiq : i + 1 + cq + (K + C) * lq ≤ B :=
      calc i + 1 + cq + (K + C) * lq ≤ i + 1 + cq + (K + C) * lq + (cp + (K + C) * (lp + 1)) := le_self_add
        _ = i + (cp + cq + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hiB
    have hjq : j + 1 + cq' + (K + C) * lq ≤ B :=
      calc j + 1 + cq' + (K + C) * lq ≤ j + 1 + cq' + (K + C) * lq + (cp' + (K + C) * (lp + 1)) := le_self_add
        _ = j + (cp' + cq' + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hjB
    have hwq : iw + K * lq ≤ B :=
      calc iw + K * lq ≤ iw + K * lq + K * (lp + 1) := le_self_add
        _ = iw + K * (lp + lq + 1) := by ring
        _ ≤ B := hwB
    obtain ⟨yq, hyq⟩ := ihq d hdB hn (le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD)
      (i + 1) (le_trans (le_trans le_self_add le_self_add) hiq) (j + 1) (le_trans (le_trans le_self_add le_self_add) hjq)
      iw hiw hiq hjq hwq
    have hsq : shiftsV yq ≤ K * lq := le_trans (shiftsV_le_len yq)
      (hK d hq (le_trans (add_le_add (le_refl d) (le_trans le_add_self le_self_add)) hD) hn _ _ _ _ hyq)
    have hip : i + cq + 1 + shiftsV yq + cp + (K + C) * lp ≤ B :=
      calc i + cq + 1 + shiftsV yq + cp + (K + C) * lp ≤ i + cq + 1 + K * lq + cp + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (le_refl _) hsq) (le_refl cp)) (le_refl _)
        _ ≤ i + cq + 1 + K * lq + cp + (K + C) * lp + (C * lq + (K + C)) := le_self_add
        _ = i + (cp + cq + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hiB
    have hjp : j + cq' + 1 + shiftsV yq + cp' + (K + C) * lp ≤ B :=
      calc j + cq' + 1 + shiftsV yq + cp' + (K + C) * lp ≤ j + cq' + 1 + K * lq + cp' + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (le_refl _) hsq) (le_refl cp')) (le_refl _)
        _ ≤ j + cq' + 1 + K * lq + cp' + (K + C) * lp + (C * lq + (K + C)) := le_self_add
        _ = j + (cp' + cq' + 1) + (K + C) * (lp + lq + 1) := by ring
        _ ≤ B := hjB
    have hwp : iw + shiftsV yq + K * lp ≤ B :=
      calc iw + shiftsV yq + K * lp ≤ iw + K * lq + K * lp := add_le_add (add_le_add (le_refl iw) hsq) (le_refl _)
        _ ≤ iw + K * lq + K * lp + K := le_self_add
        _ = iw + K * (lp + lq + 1) := by ring
        _ ≤ B := hwB
    obtain ⟨yp, hyp⟩ := ihp d hdB hn (le_trans (add_le_add (le_refl d) (le_trans le_self_add le_self_add)) hD)
      (i + cq + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hip)
      (j + cq' + 1 + shiftsV yq) (le_trans (le_trans le_self_add le_self_add) hjp)
      (iw + shiftsV yq) (le_trans le_self_add hwp) hip hjp hwp
    exact ⟨_, SubFGraph.or_iff.mpr ⟨yq, yp, le_sfBinSteps_left _ _ _ _ _ _ _ _ _ _ _ _,
      le_sfBinSteps_right _ _ _ _ _ _ _ _ _ _ _ _, hyq, hyp, rfl⟩⟩
  · intro n p hp ih d hdB hn hD i hi j hj iw hiw hiB hjB hwB
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [← hn] at hwd
    rw [descCountF_all Wd n hp] at hiB
    rw [formulaLen_all hp.isUFormula] at hiB hD
    rw [substs_all hp.isUFormula, descCountF_all Wd _ (hp.subst hwd.qVec), formulaLen_all hp.isUFormula] at hjB
    rw [formulaLen_all hp.isUFormula] at hwB
    have hdD : d ≤ D := le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD)
    have hcu : π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d)) ≤ C := hC d hdD
    subst hn
    set cu := π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d)) with hcudef
    set cp := descCountF Wd (n₀ + d + 1) p with hcp
    set cp' := descCountF Wd (m₀ + d + 1) (subst LAct (qVec LAct (qVecIterV LAct w₀ d)) p) with hcp'
    set lp := formulaLen LAct p with hlp
    have hip : i + cu + 1 + cp + (K + C) * lp ≤ B :=
      calc i + cu + 1 + cp + (K + C) * lp ≤ i + C + 1 + cp + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcu) (le_refl 1)) (le_refl cp)) (le_refl _)
        _ ≤ i + C + 1 + cp + (K + C) * lp + K := le_self_add
        _ = i + (cp + 1) + (K + C) * (lp + 1) := by ring
        _ ≤ B := hiB
    have hjp : j + cu + 1 + cp' + (K + C) * lp ≤ B :=
      calc j + cu + 1 + cp' + (K + C) * lp ≤ j + C + 1 + cp' + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcu) (le_refl 1)) (le_refl cp')) (le_refl _)
        _ ≤ j + C + 1 + cp' + (K + C) * lp + K := le_self_add
        _ = j + (cp' + 1) + (K + C) * (lp + 1) := by ring
        _ ≤ B := hjB
    have hwp : 0 + K * lp ≤ B :=
      calc 0 + K * lp = K * lp := by ring
        _ ≤ K * lp + (iw + K) := le_self_add
        _ = iw + K * (lp + 1) := by ring
        _ ≤ B := hwB
    have hDp : d + 1 + lp ≤ D := by rw [add_assoc, add_comm 1]; exact hD
    obtain ⟨yb, hyb⟩ := ih (d + 1) (le_trans (add_le_add (le_refl d) (le_refl 1)) (le_trans (le_trans le_self_add hDp) hDB))
      (by ring) hDp (i + cu + 1) (le_trans (le_trans le_self_add le_self_add) hip) (j + cu + 1) (le_trans (le_trans le_self_add le_self_add) hjp)
      0 zero_le hip (by rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring]; exact hjp) hwp
    rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring] at hyb
    exact ⟨_, SubFGraph.all_iff.mpr ⟨yb, le_sfQuantSteps _ _ _ _ _ _ _ _ _ _ _ _, hyb, rfl⟩⟩
  · intro n p hp ih d hdB hn hD i hi j hj iw hiw hiB hjB hwB
    have hwd := isSemitermVec_qVecIterV hw₀ d
    rw [← hn] at hwd
    rw [descCountF_exs Wd n hp] at hiB
    rw [formulaLen_exs hp.isUFormula] at hiB hD
    rw [substs_ex hp.isUFormula, descCountF_exs Wd _ (hp.subst hwd.qVec), formulaLen_exs hp.isUFormula] at hjB
    rw [formulaLen_exs hp.isUFormula] at hwB
    have hdD : d ≤ D := le_trans le_self_add (le_trans (add_le_add (le_refl d) le_add_self) hD)
    have hcu : π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d)) ≤ C := hC d hdD
    subst hn
    set cu := π₁ (qWalkP Wd (m₀ + d) (n₀ + d) (qVecIterV LAct w₀ d)) with hcudef
    set cp := descCountF Wd (n₀ + d + 1) p with hcp
    set cp' := descCountF Wd (m₀ + d + 1) (subst LAct (qVec LAct (qVecIterV LAct w₀ d)) p) with hcp'
    set lp := formulaLen LAct p with hlp
    have hip : i + cu + 1 + cp + (K + C) * lp ≤ B :=
      calc i + cu + 1 + cp + (K + C) * lp ≤ i + C + 1 + cp + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcu) (le_refl 1)) (le_refl cp)) (le_refl _)
        _ ≤ i + C + 1 + cp + (K + C) * lp + K := le_self_add
        _ = i + (cp + 1) + (K + C) * (lp + 1) := by ring
        _ ≤ B := hiB
    have hjp : j + cu + 1 + cp' + (K + C) * lp ≤ B :=
      calc j + cu + 1 + cp' + (K + C) * lp ≤ j + C + 1 + cp' + (K + C) * lp :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcu) (le_refl 1)) (le_refl cp')) (le_refl _)
        _ ≤ j + C + 1 + cp' + (K + C) * lp + K := le_self_add
        _ = j + (cp' + 1) + (K + C) * (lp + 1) := by ring
        _ ≤ B := hjB
    have hwp : 0 + K * lp ≤ B :=
      calc 0 + K * lp = K * lp := by ring
        _ ≤ K * lp + (iw + K) := le_self_add
        _ = iw + K * (lp + 1) := by ring
        _ ≤ B := hwB
    have hDp : d + 1 + lp ≤ D := by rw [add_assoc, add_comm 1]; exact hD
    obtain ⟨yb, hyb⟩ := ih (d + 1) (le_trans (add_le_add (le_refl d) (le_refl 1)) (le_trans (le_trans le_self_add hDp) hDB))
      (by ring) hDp (i + cu + 1) (le_trans (le_trans le_self_add le_self_add) hip) (j + cu + 1) (le_trans (le_trans le_self_add le_self_add) hjp)
      0 zero_le hip (by rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring]; exact hjp) hwp
    rw [qVecIterV_succ, show m₀ + (d + 1) = m₀ + d + 1 by ring] at hyb
    exact ⟨_, SubFGraph.exs_iff.mpr ⟨yb, le_sfQuantSteps _ _ _ _ _ _ _ _ _ _ _ _, hyb, rfl⟩⟩

/-- **Existence** at every offset (the bounds chosen from the budget maximum over the depths `≤ |r|`). -/
lemma subFGraph_exists (W Wd : V) {n m w r : V} (hw : IsSemitermVec LAct n m w)
    (hr : IsSemiformula LAct n r) (i j iw : V) : ∃ y, SubFGraph W Wd n m w iw r i j y := by
  obtain ⟨M, hM⟩ := exists_qBound Wd m n w (formulaLen LAct r)
  have hQ : ∀ e ≤ formulaLen LAct r, listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) ≤ M :=
    fun e he ↦ le_trans (le_trans le_self_add le_self_add) (hM e he)
  have hL : ∀ e ≤ formulaLen LAct r, len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) ≤ M :=
    fun e he ↦ le_trans (le_trans le_add_self le_self_add) (hM e he)
  have hC : ∀ e ≤ formulaLen LAct r, π₁ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e)) ≤ M :=
    fun e he ↦ le_trans le_add_self (hM e he)
  have h := subFGraph_exists_bounded W Wd (n₀ := n) (m₀ := m) (w₀ := w) (formulaLen LAct r) (sfK M M) M
    (formulaLen LAct r + i + j + iw + descCountF Wd n r + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r +
      sfK M M * formulaLen LAct r)
    (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add
      (le_trans le_self_add le_self_add))))))
    (fun d {n' r'} hr' hD hn ↦ len_subFGraph_le W Wd hw (formulaLen LAct r) M M hQ hL hr' d hD hn) hC hw hr 0 zero_le (by simp) (by simpa using le_refl _) i
    (le_trans le_add_self (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add
      (le_trans le_self_add le_self_add))))))
    j (le_trans le_add_self (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add)))))
    iw (le_trans le_add_self (le_trans le_self_add (le_trans le_self_add (le_trans le_self_add le_self_add))))
    (by
      rw [show formulaLen LAct r + i + j + iw + descCountF Wd n r + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r +
          sfK M M * formulaLen LAct r = (i + descCountF Wd n r + (sfK M M + M) * formulaLen LAct r) +
          (formulaLen LAct r + j + iw + descCountF Wd m (subst LAct w r) + sfK M M * formulaLen LAct r) by ring]
      exact le_self_add)
    (by
      rw [add_zero, qVecIterV_zero]
      rw [show formulaLen LAct r + i + j + iw + descCountF Wd n r + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r +
          sfK M M * formulaLen LAct r = (j + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r) +
          (formulaLen LAct r + i + iw + descCountF Wd n r + sfK M M * formulaLen LAct r) by ring]
      exact le_self_add)
    (by
      rw [show formulaLen LAct r + i + j + iw + descCountF Wd n r + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r +
          sfK M M * formulaLen LAct r = (iw + sfK M M * formulaLen LAct r) +
          (formulaLen LAct r + i + j + descCountF Wd n r + descCountF Wd m (subst LAct w r) + (sfK M M + M) * formulaLen LAct r) by ring]
      exact le_self_add)
  rw [add_zero, qVecIterV_zero] at h
  exact h

set_option maxHeartbeats 2000000 in
/-- **Uniqueness** (Π₁ motive). -/
lemma subFGraph_unique (W Wd : V) : ∀ {n r : V}, IsSemiformula LAct n r →
    ∀ m w iw i j y₁ y₂, SubFGraph W Wd n m w iw r i j y₁ → SubFGraph W Wd n m w iw r i j y₂ → y₁ = y₂ := by
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ m w iw i j y₁ y₂, SubFGraph W Wd n m w iw r i j y₁ → SubFGraph W Wd n m w iw r i j y₂ → y₁ = y₂)
  · simp only [SubFGraph]; definability
  · intro n k R v _ _ m w iw i j y₁ y₂ h₁ h₂; rw [SubFGraph.rel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n k R v _ _ m w iw i j y₁ y₂ h₁ h₂; rw [SubFGraph.nrel_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n m w iw i j y₁ y₂ h₁ h₂; rw [SubFGraph.verum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n m w iw i j y₁ y₂ h₁ h₂; rw [SubFGraph.falsum_iff] at h₁ h₂; rw [h₁, h₂]
  · intro n p q _ _ ihp ihq m w iw i j y₁ y₂ h₁ h₂
    obtain ⟨yq, yp, _, _, hq₁, hp₁, rfl⟩ := SubFGraph.and_iff.mp h₁
    obtain ⟨yq', yp', _, _, hq₂, hp₂, rfl⟩ := SubFGraph.and_iff.mp h₂
    obtain rfl := ihq _ _ _ _ _ yq yq' hq₁ hq₂
    obtain rfl := ihp _ _ _ _ _ yp yp' hp₁ hp₂
    rfl
  · intro n p q _ _ ihp ihq m w iw i j y₁ y₂ h₁ h₂
    obtain ⟨yq, yp, _, _, hq₁, hp₁, rfl⟩ := SubFGraph.or_iff.mp h₁
    obtain ⟨yq', yp', _, _, hq₂, hp₂, rfl⟩ := SubFGraph.or_iff.mp h₂
    obtain rfl := ihq _ _ _ _ _ yq yq' hq₁ hq₂
    obtain rfl := ihp _ _ _ _ _ yp yp' hp₁ hp₂
    rfl
  · intro n p _ ih m w iw i j y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := SubFGraph.all_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := SubFGraph.all_iff.mp h₂
    rw [ih _ _ _ _ _ yb yb' hb₁ hb₂]
  · intro n p _ ih m w iw i j y₁ y₂ h₁ h₂
    obtain ⟨yb, _, hb₁, rfl⟩ := SubFGraph.exs_iff.mp h₁
    obtain ⟨yb', _, hb₂, rfl⟩ := SubFGraph.exs_iff.mp h₂
    rw [ih _ _ _ _ _ yb yb' hb₁ hb₂]

lemma subFGraph_existsUnique_total (W Wd n m w iw r i j : V) :
    ∃! y, ((IsSemitermVec LAct n m w ∧ IsSemiformula LAct n r) → SubFGraph W Wd n m w iw r i j y) ∧
      (¬(IsSemitermVec LAct n m w ∧ IsSemiformula LAct n r) → y = 0) := by
  by_cases h : IsSemitermVec LAct n m w ∧ IsSemiformula LAct n r
  · obtain ⟨y, hy⟩ := subFGraph_exists W Wd h.1 h.2 i j iw
    simpa [h] using ExistsUnique.intro y hy (fun y' hy' ↦ subFGraph_unique W Wd h.2 m w iw i j y' y hy' hy)
  · simp [h]

/-- **The certified substitution `certSubst W Wd n m w iw r i j`** (§3.6 "substs"): the step list which, from the
walk dossiers of the `n`-formula `r` at `&i`, of the vector `w` (`n` entries of arity `m`) at `&iw`, and of the image
`subst w r` at `&j`, derives `substFact &j' ⟨w⟩' &i'` — the primed offsets moved by its own `shiftsV` (it walks
`qVec w` at every quantifier). `W` the certification pieces, `Wd` the walk pieces of the embedded walks; `0` off the
domain. -/
noncomputable def certSubst (W Wd n m w iw r i j : V) : V := Classical.choose! (subFGraph_existsUnique_total W Wd n m w iw r i j)

theorem certSubst_graph {W Wd n m w iw r i j : V} (hw : IsSemitermVec LAct n m w) (hr : IsSemiformula LAct n r) :
    SubFGraph W Wd n m w iw r i j (certSubst W Wd n m w iw r i j) :=
  (Classical.choose!_spec (subFGraph_existsUnique_total W Wd n m w iw r i j)).1 ⟨hw, hr⟩
lemma certSubst_eq_of_graph {W Wd n m w iw r i j y : V} (hw : IsSemitermVec LAct n m w) (hr : IsSemiformula LAct n r)
    (hy : SubFGraph W Wd n m w iw r i j y) : certSubst W Wd n m w iw r i j = y :=
  subFGraph_unique W Wd hr m w iw i j _ _ (certSubst_graph hw hr) hy

noncomputable def certSubstDef : 𝚺₁.Semisentence 10 := .mkSigma
  “y W Wd n m w iw r i j. ((!(isSemitermVec LAct).pi n m w ∧ !(isSemiformula LAct).pi n r) → !subFGraphDef W Wd n m w iw r i j y) ∧
    ((!(isSemitermVec LAct).sigma n m w → ¬!(isSemiformula LAct).sigma n r) → y = 0)”

instance certSubst_defined :
    𝚺₁.DefinedFunction (fun v : Fin 9 → V ↦ certSubst (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)) certSubstDef := .mk
  fun v ↦ by
    simp [certSubstDef, HierarchySymbol.Semiformula.val_sigma, subFGraph_defined.iff,
      (IsSemitermVec.defined (L := LAct)).proper.iff', (IsSemitermVec.defined (L := LAct)).df,
      (IsSemiformula.defined (L := LAct)).proper.iff', (IsSemiformula.defined (L := LAct)).df, certSubst,
      Classical.choose!_eq_iff_right]

/-! #### The equations of `certSubst` -/

variable {W Wd n m w : V}

end subFExists

/-! ### 6.4 Applicability of the formula pass: `certSubst_ok`

Helpers: the vector walk is applicable at ANY length (`descriptionsAux_ok'`, the `k ≤ 2` of `descriptionsAux_ok` was only a
cap convenience), a freshly walked vector has its dossier at offset `0`, the walk of the last `n` entries of
`qVec w` IS the walk of `termBShiftVec n w`, `qVecIterV` commutes with `qVec`, and the fact transports. -/

section subFOKHelpers

/-- **The vector walk is applicable at any length** (cap `E ≥ 2n + 2k + 2Σ + 8`). -/
theorem descriptionsAux_ok' {tbl N W n k v : V} (htbl : TableOK tbl N) (hW : WalkTable tbl) (hWp : W = walkPieces)
    (hv : IsSemitermVec LAct k n v) {E : V} (hE : 2 * n + 2 * k + 2 * listSum (termLenVec LAct k v) + 8 ≤ E) :
    ∀ j ≤ k, IsUTermVec LAct j (takeLast v j) ∧
      π₁ (descriptionsAux W n (descTVec W n k v) j) ≤ 2 * listSum (termLenVec LAct j (takeLast v j)) ∧
      ∀ Γ, IsFormulaSet LAct Γ → VecFacts tbl E W n j Γ (descriptionsAux W n (descTVec W n k v) j) := by
  have ih : ∀ i < k, TermOK tbl W n v.[i] := fun i hi ↦ termOK_of_isSemiterm htbl hW hWp n _ (hv.nth hi)
  intro j
  induction j using ISigma1.pi1_succ_induction with
  | hP => unfold VecFacts; definability
  | zero =>
    intro _
    refine ⟨by simp, by simp [nilNode], fun Γ hΓ ↦ ?_⟩
    rw [descriptionsAux_zero]
    have hE1 : 2 * n + 1 ≤ E :=
      calc 2 * n + 1 ≤ 2 * n + 1 + (2 * k + 2 * listSum (termLenVec LAct k v) + 7) := le_self_add
        _ = 2 * n + 2 * k + 2 * listSum (termLenVec LAct k v) + 8 := by ring
        _ ≤ E := hE
    obtain ⟨a, b, c, d⟩ := nilNode_ok htbl hW hWp (E := E) hE1 Γ hΓ
    exact ⟨a, b, by rw [c]; simp [nilNode], d⟩
  | succ j ihj =>
    intro hj
    obtain ⟨hU, hcv, hF⟩ := ihj (le_trans le_self_add hj)
    have hvlen : len v = k := hv.lh
    have hjk : j < len v := by rw [hvlen]; exact lt_of_lt_of_le (lt_add_one j) hj
    have hk0 : (0 : V) < k := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hj
    have hi : k - (j + 1) < k := tsub_lt_self hk0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have ht : IsSemiterm LAct n v.[k - (j + 1)] := hv.nth hi
    have hnth : nthFromEnd (descTVec W n k v) j = descT W n v.[k - (j + 1)] := by
      rw [nthFromEnd_eq (a := k - (j + 1)) (by rw [len_descTVec W n hv.isUTerm, tsub_add_cancel_of_le hj]),
        nth_descTVec W n hv.isUTerm hi]
    have hl : termLen LAct v.[k - (j + 1)] ≤ listSum (termLenVec LAct k v) := by
      rw [← nth_termLenVec hv.isUTerm hi]
      exact nth_le_listSum _ _ (by rw [len_termLenVec hv.isUTerm]; exact hi)
    have hE' : 2 * n + 2 * termLen LAct v.[k - (j + 1)] + 8 ≤ E :=
      le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hl zero_le)) (le_refl 8))
        (le_trans (le_of_eq (show 2 * n + 2 * listSum (termLenVec LAct k v) + 8 = 2 * n + 0 + 2 * listSum (termLenVec LAct k v) + 8 by ring))
          (le_trans (add_le_add (add_le_add (add_le_add (le_refl _) zero_le) (le_refl _)) (le_refl 8)) hE))
    obtain ⟨hTF, hcnt⟩ := ih _ hi E hE'
    have hEadj : 2 * n + 2 * j + π₁ (descT W n v.[k - (j + 1)]) + 4 ≤ E := by
      have hct : π₁ (descT W n v.[k - (j + 1)]) + 1 ≤ 2 * termLen LAct v.[k - (j + 1)] := hcnt
      calc 2 * n + 2 * j + π₁ (descT W n v.[k - (j + 1)]) + 4
          = 2 * n + 2 * j + (π₁ (descT W n v.[k - (j + 1)]) + 1) + 3 := by ring
        _ ≤ 2 * n + 2 * k + 2 * termLen LAct v.[k - (j + 1)] + 3 :=
            add_le_add (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (le_trans le_self_add hj) zero_le)) hct) (le_refl 3)
        _ ≤ 2 * n + 2 * k + 2 * listSum (termLenVec LAct k v) + 8 :=
            add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hl zero_le)) (by norm_num)
        _ ≤ E := hE
    have htake : takeLast v (j + 1) = v.[k - (j + 1)] ∷ takeLast v j := by
      rw [takeLast_succ_of_lt hjk, hvlen]
    refine ⟨?_, ?_, fun Γ hΓ ↦ ?_⟩
    · rw [htake]; exact hU.adjoin ht.isUTerm
    · rw [descriptionsAux_succ, hnth, htake, termLenVec_cons ht.isUTerm hU, listSum_adjoin, mul_add]
      have hC : π₁ (adjNode W n j (descT W n v.[k - (j + 1)]) (descriptionsAux W n (descTVec W n k v) j)) =
          π₁ (descriptionsAux W n (descTVec W n k v) j) + π₁ (descT W n v.[k - (j + 1)]) + 1 := by simp [adjNode]
      rw [hC, add_assoc, add_comm (2 * termLen LAct v.[k - (j + 1)])]
      exact add_le_add hcv hcnt
    · rw [descriptionsAux_succ, hnth]
      exact adjNode_ok htbl hW hWp hEadj hTF hΓ (hF Γ hΓ)

/-- A freshly walked vector has its dossier at offset `0` (for a non-dropping walk). -/
lemma dossV_of_walk {W Γ n k v j : V} (hnd : NoDrop (π₂ (descriptionsAux W n (descTVec W n k v) j))) :
    DossV W (finalCtx Γ (π₂ (descriptionsAux W n (descTVec W n k v) j))) n k v j 0 := by
  intro f hf
  rw [shiftIterV_zero]
  exact finalCtx_mono hnd (fun x hx ↦ by simp at hx) hf

/-- The walk of the last `j ≤ n` entries of `qVec w` is the walk of the last `j` entries of `termBShiftVec n w`. -/
lemma descriptionsAux_qVec_tail (W a : V) {n m w : V} (hw : IsSemitermVec LAct n m w) :
    ∀ j ≤ n, descriptionsAux W a (descTVec W a (n + 1) (qVec LAct w)) j = descriptionsAux W a (descTVec W a n (termBShiftVec LAct n w)) j := by
  have hq : IsUTermVec LAct (n + 1) (qVec LAct w) := hw.qVec.isUTerm
  have hb : IsUTermVec LAct n (termBShiftVec LAct n w) := hw.termBShiftVec.isUTerm
  intro j
  induction j using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero => intro _; rw [descriptionsAux_zero, descriptionsAux_zero]
  | succ j ih =>
    intro hj
    have hn0 : (0 : V) < n := lt_of_lt_of_le (lt_of_lt_of_le _root_.zero_lt_one le_add_self) hj
    have hlt : n - (j + 1) < n := tsub_lt_self hn0 (lt_of_lt_of_le _root_.zero_lt_one le_add_self)
    have hlt' : n + 1 - (j + 1) < n + 1 := by rw [add_tsub_add_eq_tsub_right]; exact lt_of_le_of_lt tsub_le_self (lt_add_one n)
    have h1 : nthFromEnd (descTVec W a (n + 1) (qVec LAct w)) j = descT W a (qVec LAct w).[n + 1 - (j + 1)] := by
      rw [nthFromEnd_eq (a := n + 1 - (j + 1)) (by rw [len_descTVec W a hq, tsub_add_cancel_of_le (le_trans hj le_self_add)]),
        nth_descTVec W a hq hlt']
    have h2 : nthFromEnd (descTVec W a n (termBShiftVec LAct n w)) j = descT W a (termBShiftVec LAct n w).[n - (j + 1)] := by
      rw [nthFromEnd_eq (a := n - (j + 1)) (by rw [len_descTVec W a hb, tsub_add_cancel_of_le hj]),
        nth_descTVec W a hb hlt]
    have h3 : (qVec LAct w).[n + 1 - (j + 1)] = (termBShiftVec LAct n w).[n - (j + 1)] := by
      rw [show n + 1 - (j + 1) = n - (j + 1) + 1 by rw [tsub_add_eq_add_tsub hj], qVec, hw.lh, nth_adjoin_succ]
    rw [descriptionsAux_succ, descriptionsAux_succ, h1, h2, h3, ih (le_trans le_self_add hj)]

/-- `qVecIterV (qVec w) e = qVecIterV w (e + 1)`. -/
lemma qVecIterV_qVec (w : V) : ∀ e, qVecIterV LAct (qVec LAct w) e = qVecIterV LAct w (e + 1) := by
  intro e
  induction e using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero =>
    have := qVecIterV_succ (L := LAct) w 0
    rw [zero_add, qVecIterV_zero] at this
    rw [qVecIterV_zero, zero_add, this]
  | succ e ih => rw [qVecIterV_succ, ih, qVecIterV_succ w (e + 1)]

/-- `Σ|qVec w| = 1 + Σ|termBShiftVec n w|`. -/
lemma listSum_termLenVec_qVec {n m w : V} (hw : IsSemitermVec LAct n m w) :
    listSum (termLenVec LAct (n + 1) (qVec LAct w)) = 1 + listSum (termLenVec LAct n (termBShiftVec LAct n w)) := by
  rw [qVec, hw.lh, termLenVec_cons (by simp) hw.termBShiftVec.isUTerm, listSum_adjoin, termLen_bvar, zero_add]

/-- Transport of the two result facts through a non-dropping list. -/
lemma substFact_transport {Γ S n a c b : V} (hS : NoDrop S) (h : neg LAct (substFact (^&a) (vRef c n) (^&b)) ∈ Γ) :
    neg LAct (substFact (^&(a + shiftsV S)) (vRef (c + shiftsV S) n) (^&(b + shiftsV S))) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem hS h
  rwa [shiftIterV_neg (isFormula_substFact (by simp) (isSemiterm_vRef _ _) (by simp)),
    shiftIterV_substFact (by simp) (isSemiterm_vRef _ _) (by simp), termShiftIterV_fvar, termShiftIterV_fvar,
    termShiftIterV_vRef] at this
lemma qVecFact_transport {Γ S n a c : V} (hS : NoDrop S) (h : neg LAct (qVecFact (^&a) (vRef c n)) ∈ Γ) :
    neg LAct (qVecFact (^&(a + shiftsV S)) (vRef (c + shiftsV S) n)) ∈ finalCtx Γ S := by
  have := mem_finalCtx_of_mem hS h
  rwa [shiftIterV_neg (isFormula_qVecFact (by simp) (isSemiterm_vRef _ _)),
    shiftIterV_qVecFact (by simp) (isSemiterm_vRef _ _), termShiftIterV_fvar, termShiftIterV_vRef] at this

end subFOKHelpers

/-! ## Part 6.5 — the formula pass is applicable: `subFGraph_ok`, `certSubst_ok`, `costSum_certSubst_le` -/

/-! #### The invariant of the formula pass and `certSubst_ok`

`SubFPre E Q n m w r i j iw Γ` packages the caps: at every depth `e ≤ |r|` the arities and the sum of the
vector `qVecIterV w e` fit `E` (`… + 9`, one more than the walks need, for the mode-`1` pass's odd part) and that
sum is `≤ Q`; the arity part `2n + 2|r| + 8`; the three offset parts, each with the shift budget `2Q·|r|` (every
quantifier walks a `qVec` vector of sum `≤ Q`, hence `≤ 2Q` eigenvariables). `SubFPost` is the conclusion:
applicable at cap `9`, `NoDrop`, shifts `≤ 2Q·|r|`, and the root fact at the moved offsets. -/

section subFOK

def SubFPre (E Q n m w r i j iw Γ : V) : Prop :=
  (∀ e ≤ formulaLen LAct r, 2 * (m + e) + 2 * (n + e) + 2 * listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) + 9 ≤ E) ∧
  (∀ e ≤ formulaLen LAct r, listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) ≤ Q) ∧
  2 * n + 2 * formulaLen LAct r + 8 ≤ E ∧
  i + 2 * formulaLen LAct r * (Q + 1) + 1 ≤ E ∧
  j + 2 * formulaLen LAct (subst LAct w r) + 2 * Q * formulaLen LAct r + 1 ≤ E ∧
  iw + 2 * Q * (formulaLen LAct r + 1) + 2 ≤ E ∧ IsFormulaSet LAct Γ

def SubFPost (tbl E Γ y Q n r iw i j : V) : Prop :=
  ListOK tbl E ((9 : ℕ) : V) Γ y ∧ NoDrop y ∧ HornOnly y ∧ shiftsV y ≤ 2 * Q * formulaLen LAct r ∧
  neg LAct (substFact (^&(j + shiftsV y)) (vRef (iw + shiftsV y) n) (^&(i + shiftsV y))) ∈ finalCtx Γ y

/-- The elementary consequences of the cap conditions. -/
lemma SubFPre.h8 {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) : (8 : V) ≤ E :=
  le_trans le_add_self h.2.2.1
lemma SubFPre.hEn {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) : 2 * n + 1 ≤ E :=
  calc 2 * n + 1 ≤ 2 * n + 1 + (2 * formulaLen LAct r + 7) := le_self_add
    _ = 2 * n + 2 * formulaLen LAct r + 8 := by ring
    _ ≤ E := h.2.2.1
lemma SubFPre.hE0 {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) :
    2 * m + 2 * n + 2 * listSum (termLenVec LAct n w) + 9 ≤ E := by
  have := h.1 0 zero_le
  rwa [add_zero, add_zero, qVecIterV_zero] at this
lemma SubFPre.hEm {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) : 2 * m + 1 ≤ E :=
  calc 2 * m + 1 ≤ 2 * m + 1 + (2 * n + 2 * listSum (termLenVec LAct n w) + 8) := le_self_add
    _ = 2 * m + 2 * n + 2 * listSum (termLenVec LAct n w) + 9 := by ring
    _ ≤ E := h.hE0
lemma SubFPre.hS0 {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) : listSum (termLenVec LAct n w) ≤ Q := by
  have := h.2.1 0 zero_le
  rwa [add_zero, qVecIterV_zero] at this
lemma SubFPre.hEvRef {E Q n m w r i j iw Γ : V} (h : SubFPre E Q n m w r i j iw Γ) {c : V}
    (hc : c ≤ iw + 2 * Q * formulaLen LAct r) : termLen LAct (vRef c n) ≤ E := by
  have hc1 : c + 1 ≤ E :=
    calc c + 1 ≤ iw + 2 * Q * formulaLen LAct r + 1 := add_le_add hc (le_refl 1)
      _ ≤ iw + 2 * Q * formulaLen LAct r + 1 + (2 * Q + 1) := le_self_add
      _ = iw + 2 * Q * (formulaLen LAct r + 1) + 2 := by ring
      _ ≤ E := h.2.2.2.2.2.1
  by_cases hn : n = 0
  · rw [hn, vRef_zero]; exact E_zero_term h.h8
  · rw [vRef_of_ne hn]; exact termLen_fvar_le hc1
/-- The substitution vector's package (`SubW`) at any offset `iw' ≤ iw + 2Q·|r|`. -/
lemma SubFPre.subW {E Q n m w r i j iw Γ Wd : V} (h : SubFPre E Q n m w r i j iw Γ) (hw : IsSemitermVec LAct n m w)
    {Γ' iw' : V} (hD : DossV Wd Γ' m n w n iw') (hiw : iw' ≤ iw + 2 * Q * formulaLen LAct r) : SubW Wd Γ' m n w iw' E := by
  refine ⟨hw, hD, ?_, le_trans (add_le_add (le_refl _) (by norm_num : (8 : V) ≤ 9)) h.hE0⟩
  calc iw' + 2 * listSum (termLenVec LAct n w) + 2 ≤ iw + 2 * Q * formulaLen LAct r + 2 * Q + 2 :=
        add_le_add (add_le_add hiw (mul_le_mul_of_nonneg_left h.hS0 zero_le)) (le_refl 2)
    _ = iw + 2 * Q * (formulaLen LAct r + 1) + 2 := by ring
    _ ≤ E := h.2.2.2.2.2.1

/-- `x + 1 + (2a + 1) + 1 ≤ E` from `x + 2(a + 1)(Q + 1) + 1 ≤ E` (the vector pass's offset part at an atom). -/
lemma atom_off_bound {x a Q E : V} (h : x + 2 * (a + 1) * (Q + 1) + 1 ≤ E) : x + 1 + (2 * a + 1) + 1 ≤ E :=
  calc x + 1 + (2 * a + 1) + 1 = x + (2 * (a + 1) + 1) := by ring
    _ ≤ x + (2 * (a + 1) * (Q + 1) + 1) := add_le_add (le_refl x) (add_le_add (le_mul_of_one_le_right zero_le le_add_self) (le_refl 1))
    _ = x + 2 * (a + 1) * (Q + 1) + 1 := by ring
    _ ≤ E := h
/-- The image side of the same. -/
lemma atom_off_bound' {x a b Q E : V} (h : x + 2 * (a + 1) + 2 * Q * (b + 1) + 1 ≤ E) : x + 1 + (2 * a + 1) + 1 ≤ E :=
  calc x + 1 + (2 * a + 1) + 1 = x + 2 * (a + 1) + 1 := by ring
    _ ≤ x + 2 * (a + 1) + 1 + 2 * Q * (b + 1) := le_self_add
    _ = x + 2 * (a + 1) + 2 * Q * (b + 1) + 1 := by ring
    _ ≤ E := h

lemma two_le_two_mul_succ_succ (a Q : V) : (2 : V) ≤ 2 * (a + 1) * (Q + 1) + 1 :=
  le_trans le_self_add (add_le_add (le_trans (le_mul_of_one_le_right zero_le le_add_self) (le_mul_of_one_le_right zero_le le_add_self)) (le_refl 1))
lemma fvar_le_of {x c l Q E : V} (h : x + 2 * l * (Q + 1) + 1 ≤ E) (hc : c ≤ 2 * l * (Q + 1)) : x + c + 1 ≤ E :=
  le_trans (add_le_add (add_le_add (le_refl x) hc) (le_refl 1)) h

/-- The hypotheses of the formula pass, packaged (keeps the motive's goal count within `definability`'s reach). -/
def SubFHyp (Wd E Q n m w r i j iw Γ : V) : Prop :=
  SubFPre E Q n m w r i j iw Γ ∧ IsSemitermVec LAct n m w ∧
  DossF Wd Γ n r i ∧ DossF Wd Γ m (subst LAct w r) j ∧ DossV Wd Γ m n w n iw

set_option maxHeartbeats 16000000 in
/-- **The formula pass is applicable and certifies `substFact &j' ⟨w⟩' &i'` at the moved offsets.** -/
theorem subFGraph_ok {tbl N : V} (htbl : TableOK tbl N) (hC : CertTable tbl) {Wd W : V}
    (hWd : Wd = walkPieces) (hWp : W = certPieces) :
    ∀ {n r : V}, IsSemiformula LAct n r → ∀ m w iw i j y E Γ Q : V,
      SubFGraph W Wd n m w iw r i j y → SubFHyp Wd E Q n m w r i j iw Γ →
      SubFPost tbl E Γ y Q n r iw i j := by
  have hW : WalkTable tbl := hC.walkTable
  intro n r
  apply IsSemiformula.pi1_structural_induction
    (P := fun n r ↦ ∀ m w iw i j y E Γ Q : V,
      SubFGraph W Wd n m w iw r i j y → SubFHyp Wd E Q n m w r i j iw Γ →
      SubFPost tbl E Γ y Q n r iw i j)
  · simp only [SubFGraph]; definability
  · -- rel
    intro n k R v hkR hv m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    rw [SubFGraph.rel_iff.mp hy]
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hvs : IsSemitermVec LAct k m (termSubstVec LAct k w v) := hw.termSubstVec hv
    rw [substs_rel hkR hv.isUTerm] at hDj
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_rel htbl hW hWd hkR hv hDi
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_rel htbl hW hWd hkR hvs hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have htl' : takeLast (termSubstVec LAct k w v) k = termSubstVec LAct k w v := by
      have := takeLast_len_self (termSubstVec LAct k w v); rwa [hvs.lh] at this
    have hlr := hP.2.2.1
    have hli := hP.2.2.2.1
    have hlj := hP.2.2.2.2.1
    rw [formulaLen_rel hkR hv.isUTerm] at hlr hli hlj
    rw [substs_rel hkR hv.isUTerm, formulaLen_rel hkR hvs.isUTerm] at hlj
    have hEk : 2 * k + 1 ≤ E :=
      le_trans (add_le_add (mul_le_mul_of_nonneg_left (rel_arity_le_two hkR) zero_le) (le_refl 1)) (le_trans (by norm_num) h8)
    have hEj1 : j + 1 ≤ E :=
      calc j + 1 ≤ j + 1 + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) := le_self_add
        _ = j + 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) + 1 := by ring
        _ ≤ E := hlj
    have hres := subVGraph_ok htbl hC hWd hWp w iw m 0 n hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (subV_graph (fun _ ↦ hw) hv le_rfl) hEk
      (by
        rw [subImgVec_zero, htl, htl']
        refine ⟨?_, atom_off_bound hli, atom_off_bound' hlj, hΓ⟩
        calc 2 * n + (2 * listSum (termLenVec LAct k v) + 1) + 8 ≤ 2 * n + 2 * (listSum (termLenVec LAct k v) + 1) + 8 :=
              add_le_add (add_le_add (le_refl _) (by rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num))) (le_refl 8)
          _ ≤ E := hlr)
      (fun _ ↦ hP.subW hw hDw (by rw [formulaLen_rel hkR hv.isUTerm]; exact le_self_add))
      hDvI (by rw [subAr_zero, subImgVec_zero]; exact hDvJ)
    obtain ⟨okV, hhV, hfV⟩ := hres.1 rfl
    obtain ⟨ndV, shV⟩ := subVGraph_noDrop_shifts hWp (fun _ ↦ hw) hv k le_rfl _ _ _ (subV_graph (fun _ ↦ hw) hv le_rfl)
    have hsub₁ : Γ ⊆ finalCtx Γ (subV W w iw m 0 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero ndV shV
    have hΓ₁ := finalCtx_isFormulaSet 9 htbl hΓ okV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk', hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) * (Q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2) (le_trans (le_mul_of_one_le_right zero_le le_add_self) (le_mul_of_one_le_right zero_le le_add_self))
    have hD1' : (1 : V) ≤ 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2) (le_trans (le_mul_of_one_le_right zero_le le_add_self) le_self_add)
    have hlj'' : j + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) + 1 ≤ E :=
      le_trans (le_of_eq (show j + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) + 1
        = j + 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hlj
    obtain ⟨okS, tagS, ctxS⟩ := cok_substsRelCert htbl hC hWp hΓ₂ (isSemiterm_vRef _ _)
      (hP.hEvRef le_self_add) (by simp) (E_fvar hli) (cTV_semiterm_LAct 0 _) hEk' (cTV_semiterm_LAct 0 _) hER
      (isSemiterm_vRef _ _) (E_vRef_succ hD1 hli) (isSemiterm_vRef _ _) (E_vRef_succ hD1' hlj'') (by simp) (termLen_fvar_le hEj1)
      (by rw [ctxR]; exact mem_insert_self')
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ huI))
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrI))
      (by rw [ctxR]; exact mem_insert_of_mem' hfV)
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrJ))
    have hsh : shiftsV (sfAtomSteps W 157 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) = 0 := by
      rw [sfAtomSteps, shiftsV_appendV, shV, shiftsV_cons_tag0 tagR, shiftsV_single_tag0 tagS, add_zero]
    refine ⟨listOK_appendV okV (listOK_cons (okR.mono h89) (listOK_single (okS.mono h89))),
      noDrop_appendV ndV (noDrop_cons (Or.inl tagR) (noDrop_single (Or.inl tagS))),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_single (Or.inl tagS))), by rw [hsh]; exact zero_le, ?_⟩
    rw [hsh, add_zero, add_zero, add_zero, sfAtomSteps, finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- nrel
    intro n k R v hkR hv m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    rw [SubFGraph.nrel_iff.mp hy]
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hvs : IsSemitermVec LAct k m (termSubstVec LAct k w v) := hw.termSubstVec hv
    rw [substs_nrel hkR hv.isUTerm] at hDj
    obtain ⟨hrI, _, huI, hDvI⟩ := dossF_nrel htbl hW hWd hkR hv hDi
    obtain ⟨hrJ, _, _, hDvJ⟩ := dossF_nrel htbl hW hWd hkR hvs hDj
    have htl : takeLast v k = v := by rw [← hv.lh]; exact takeLast_len_self v
    have htl' : takeLast (termSubstVec LAct k w v) k = termSubstVec LAct k w v := by
      have := takeLast_len_self (termSubstVec LAct k w v); rwa [hvs.lh] at this
    have hlr := hP.2.2.1
    have hli := hP.2.2.2.1
    have hlj := hP.2.2.2.2.1
    rw [formulaLen_nrel hkR hv.isUTerm] at hlr hli hlj
    rw [substs_nrel hkR hv.isUTerm, formulaLen_nrel hkR hvs.isUTerm] at hlj
    have hEk : 2 * k + 1 ≤ E :=
      le_trans (add_le_add (mul_le_mul_of_nonneg_left (rel_arity_le_two hkR) zero_le) (le_refl 1)) (le_trans (by norm_num) h8)
    have hEj1 : j + 1 ≤ E :=
      calc j + 1 ≤ j + 1 + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) := le_self_add
        _ = j + 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) + 1 := by ring
        _ ≤ E := hlj
    have hres := subVGraph_ok htbl hC hWd hWp w iw m 0 n hv (le_refl k) (i + 1) (j + 1) _ E Γ
      (subV_graph (fun _ ↦ hw) hv le_rfl) hEk
      (by
        rw [subImgVec_zero, htl, htl']
        refine ⟨?_, atom_off_bound hli, atom_off_bound' hlj, hΓ⟩
        calc 2 * n + (2 * listSum (termLenVec LAct k v) + 1) + 8 ≤ 2 * n + 2 * (listSum (termLenVec LAct k v) + 1) + 8 :=
              add_le_add (add_le_add (le_refl _) (by rw [mul_add, mul_one]; exact add_le_add (le_refl _) (by norm_num))) (le_refl 8)
          _ ≤ E := hlr)
      (fun _ ↦ hP.subW hw hDw (by rw [formulaLen_nrel hkR hv.isUTerm]; exact le_self_add))
      hDvI (by rw [subAr_zero, subImgVec_zero]; exact hDvJ)
    obtain ⟨okV, hhV, hfV⟩ := hres.1 rfl
    obtain ⟨ndV, shV⟩ := subVGraph_noDrop_shifts hWp (fun _ ↦ hw) hv k le_rfl _ _ _ (subV_graph (fun _ ↦ hw) hv le_rfl)
    have hsub₁ : Γ ⊆ finalCtx Γ (subV W w iw m 0 n k v k (i + 1) (j + 1)) := subset_finalCtx_of_shiftsV_zero ndV shV
    have hΓ₁ := finalCtx_isFormulaSet 9 htbl hΓ okV
    have er : mkStep W (relRow R) 0 = mkStep walkPieces (relRow R) 0 := by rw [hWp, mkStep_certPieces_relRow]
    obtain ⟨okR, tagR, ctxR, hEk', hER⟩ := relConst_ok htbl hW rfl hkR h8 hΓ₁
    rw [← er] at okR tagR ctxR
    have hΓ₂ := isFormulaSet_ctxAfter 8 htbl okR
    have hD1 : (1 : V) ≤ 2 * (listSum (termLenVec LAct k v) + 1) * (Q + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2) (le_trans (le_mul_of_one_le_right zero_le le_add_self) (le_mul_of_one_le_right zero_le le_add_self))
    have hD1' : (1 : V) ≤ 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) :=
      le_trans (by norm_num : (1 : V) ≤ 2) (le_trans (le_mul_of_one_le_right zero_le le_add_self) le_self_add)
    have hlj'' : j + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) + 1 ≤ E :=
      le_trans (le_of_eq (show j + (2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1)) + 1
        = j + 2 * (listSum (termLenVec LAct k (termSubstVec LAct k w v)) + 1) + 2 * Q * (listSum (termLenVec LAct k v) + 1) + 1 by ring)) hlj
    obtain ⟨okS, tagS, ctxS⟩ := cok_substsNRelCert htbl hC hWp hΓ₂ (isSemiterm_vRef _ _)
      (hP.hEvRef le_self_add) (by simp) (E_fvar hli) (cTV_semiterm_LAct 0 _) hEk' (cTV_semiterm_LAct 0 _) hER
      (isSemiterm_vRef _ _) (E_vRef_succ hD1 hli) (isSemiterm_vRef _ _) (E_vRef_succ hD1' hlj'') (by simp) (termLen_fvar_le hEj1)
      (by rw [ctxR]; exact mem_insert_self')
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ huI))
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrI))
      (by rw [ctxR]; exact mem_insert_of_mem' hfV)
      (by rw [ctxR]; exact mem_insert_of_mem' (hsub₁ hrJ))
    have hsh : shiftsV (sfAtomSteps W 158 k R iw n i j (subV W w iw m 0 n k v k (i + 1) (j + 1))) = 0 := by
      rw [sfAtomSteps, shiftsV_appendV, shV, shiftsV_cons_tag0 tagR, shiftsV_single_tag0 tagS, add_zero]
    refine ⟨listOK_appendV okV (listOK_cons (okR.mono h89) (listOK_single (okS.mono h89))),
      noDrop_appendV ndV (noDrop_cons (Or.inl tagR) (noDrop_single (Or.inl tagS))),
      hornOnly_appendV hhV (hornOnly_cons (Or.inl tagR) (hornOnly_single (Or.inl tagS))), by rw [hsh]; exact zero_le, ?_⟩
    rw [hsh, add_zero, add_zero, add_zero, sfAtomSteps, finalCtx_appendV, finalCtx_cons, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- verum
    intro n m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    rw [SubFGraph.verum_iff.mp hy]
    have hΓ := hP.2.2.2.2.2.2
    rw [substs_verum] at hDj
    obtain ⟨hvI, _⟩ := dossF_verum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_verum htbl hW hWd hDj
    obtain ⟨okS, tagS, ctxS⟩ := cok_substsVerumCert htbl hC hWp hΓ (isSemiterm_vRef _ _) (hP.hEvRef le_self_add)
      (by simp) (termLen_fvar_le (le_trans (le_of_eq (show i + 1 = i + 0 + 1 by ring)) (le_trans (add_le_add (add_le_add (le_refl i) zero_le) (le_refl 1)) hP.2.2.2.1)))
      (by simp) (termLen_fvar_le (le_trans (le_of_eq (show j + 1 = j + 0 + 0 + 1 by ring)) (le_trans (add_le_add (add_le_add (add_le_add (le_refl j) zero_le) zero_le) (le_refl 1)) hP.2.2.2.2.1)))
      hvI hvJ
    have hsh : shiftsV (sfConstSteps W 159 iw n i j) = 0 := by rw [sfConstSteps, shiftsV_single_tag0 tagS]
    refine ⟨listOK_single (okS.mono h89), noDrop_single (Or.inl tagS), hornOnly_single (Or.inl tagS), by rw [hsh]; exact zero_le, ?_⟩
    rw [hsh, add_zero, add_zero, add_zero, sfConstSteps, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- falsum
    intro n m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    rw [SubFGraph.falsum_iff.mp hy]
    have hΓ := hP.2.2.2.2.2.2
    rw [substs_falsum] at hDj
    obtain ⟨hvI, _⟩ := dossF_falsum htbl hW hWd hDi
    obtain ⟨hvJ, _⟩ := dossF_falsum htbl hW hWd hDj
    obtain ⟨okS, tagS, ctxS⟩ := cok_substsFalsumCert htbl hC hWp hΓ (isSemiterm_vRef _ _) (hP.hEvRef le_self_add)
      (by simp) (termLen_fvar_le (le_trans (le_of_eq (show i + 1 = i + 0 + 1 by ring)) (le_trans (add_le_add (add_le_add (le_refl i) zero_le) (le_refl 1)) hP.2.2.2.1)))
      (by simp) (termLen_fvar_le (le_trans (le_of_eq (show j + 1 = j + 0 + 0 + 1 by ring)) (le_trans (add_le_add (add_le_add (add_le_add (le_refl j) zero_le) zero_le) (le_refl 1)) hP.2.2.2.2.1)))
      hvI hvJ
    have hsh : shiftsV (sfConstSteps W 160 iw n i j) = 0 := by rw [sfConstSteps, shiftsV_single_tag0 tagS]
    refine ⟨listOK_single (okS.mono h89), noDrop_single (Or.inl tagS), hornOnly_single (Or.inl tagS), by rw [hsh]; exact zero_le, ?_⟩
    rw [hsh, add_zero, add_zero, add_zero, sfConstSteps, finalCtx_single, ctxS]
    exact mem_insert_self'
  · -- and
    intro n p q hp hq ihp ihq m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := SubFGraph.and_iff.mp hy
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hsp' : IsSemiformula LAct m (subst LAct w p) := hp.subst hw
    have hsq' : IsSemiformula LAct m (subst LAct w q) := hq.subst hw
    rw [substs_and hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨_, _, hDq, hDp⟩ := dossF_and htbl hW hWd hp hq hDi
    obtain ⟨_, _, hDq', hDp'⟩ := dossF_and htbl hW hWd hsp' hsq' hDj
    have ⟨hAr, hQ, hlr, hli, hlj, hliw, _⟩ := hP
    rw [formulaLen_and hp.isUFormula hq.isUFormula] at hAr hQ hlr hli hliw hlj
    rw [substs_and hp.isUFormula hq.isUFormula, formulaLen_and hsp'.isUFormula hsq'.isUFormula] at hlj
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcq'_le : descCountF Wd m (subst LAct w q) + 1 ≤ 2 * formulaLen LAct (subst LAct w q) := descCountF_walk_le htbl hW hWd hsq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    set lp' := formulaLen LAct (subst LAct w p) with hlp'
    set lq' := formulaLen LAct (subst LAct w q) with hlq'
    set cq := descCountF Wd n q with hcq
    set cq' := descCountF Wd m (subst LAct w q) with hcq'
    have hlq_r : lq ≤ lp + lq + 1 := le_trans le_add_self le_self_add
    have hlp_r : lp ≤ lp + lq + 1 := le_trans le_self_add le_self_add
    -- the right child at `(i + 1, j + 1, iw)`
    have hPq : SubFPre E Q n m w q (i + 1) (j + 1) iw Γ :=
      ⟨fun e he ↦ hAr e (le_trans he hlq_r), fun e he ↦ hQ e (le_trans he hlq_r),
       le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlq_r zero_le)) (le_refl 8)) hlr,
       calc i + 1 + 2 * lq * (Q + 1) + 1 = i + 2 * lq * (Q + 1) + 2 := by ring
         _ ≤ i + 2 * lq * (Q + 1) + (2 * (lp + 1) * (Q + 1) + 1) := add_le_add (le_refl _) (two_le_two_mul_succ_succ lp Q)
         _ = i + 2 * (lp + lq + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + 1 + 2 * lq' + 2 * Q * lq + 1 ≤ j + 1 + 2 * lq' + 2 * Q * lq + 1 + (2 * lp' + 1 + 2 * Q * (lp + 1)) := le_self_add
         _ = j + 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) + 1 := by ring
         _ ≤ E := hlj,
       le_trans (add_le_add (add_le_add (le_refl iw) (mul_le_mul_of_nonneg_left (add_le_add hlq_r (le_refl 1)) zero_le)) (le_refl 2)) hliw,
       hΓ⟩
    obtain ⟨okQ, ndQ, hoQ, shQ, fQ⟩ := ihq m w iw (i + 1) (j + 1) yq E Γ Q hyq ⟨hPq, hw, hDq, hDq', hDw⟩
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yq) := finalCtx_isFormulaSet 9 htbl hΓ okQ
    set sq := shiftsV yq with hsq
    -- the left child at `(i + cq + 1 + sq, j + cq' + 1 + sq, iw + sq)`
    have hDp₁ : DossF Wd (finalCtx Γ yq) n p (i + cq + 1 + sq) := dossF_transport ndQ hDp
    have hDp₁' : DossF Wd (finalCtx Γ yq) m (subst LAct w p) (j + cq' + 1 + sq) := dossF_transport ndQ hDp'
    have hDw₁ : DossV Wd (finalCtx Γ yq) m n w n (iw + sq) := dossV_transport ndQ hDw
    have hPp : SubFPre E Q n m w p (i + cq + 1 + sq) (j + cq' + 1 + sq) (iw + sq) (finalCtx Γ yq) :=
      ⟨fun e he ↦ hAr e (le_trans he hlp_r), fun e he ↦ hQ e (le_trans he hlp_r),
       le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlp_r zero_le)) (le_refl 8)) hlr,
       calc i + cq + 1 + sq + 2 * lp * (Q + 1) + 1 = i + (cq + 1) + sq + 2 * lp * (Q + 1) + 1 := by ring
         _ ≤ i + 2 * lq + 2 * Q * lq + 2 * lp * (Q + 1) + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcq_le) shQ) (le_refl _)) (le_refl 1)
         _ ≤ i + 2 * lq + 2 * Q * lq + 2 * lp * (Q + 1) + 1 + 2 * (Q + 1) := le_self_add
         _ = i + 2 * (lp + lq + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + cq' + 1 + sq + 2 * lp' + 2 * Q * lp + 1 = j + (cq' + 1) + sq + 2 * lp' + 2 * Q * lp + 1 := by ring
         _ ≤ j + 2 * lq' + 2 * Q * lq + 2 * lp' + 2 * Q * lp + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcq'_le) shQ) (le_refl _)) (le_refl _)) (le_refl 1)
         _ ≤ j + 2 * lq' + 2 * Q * lq + 2 * lp' + 2 * Q * lp + 1 + (2 + 2 * Q) := le_self_add
         _ = j + 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) + 1 := by ring
         _ ≤ E := hlj,
       calc iw + sq + 2 * Q * (lp + 1) + 2 ≤ iw + 2 * Q * lq + 2 * Q * (lp + 1) + 2 :=
            add_le_add (add_le_add (add_le_add (le_refl iw) shQ) (le_refl _)) (le_refl 2)
         _ ≤ iw + 2 * Q * lq + 2 * Q * (lp + 1) + 2 + 2 * Q := le_self_add
         _ = iw + 2 * Q * (lp + lq + 1 + 1) + 2 := by ring
         _ ≤ E := hliw,
       hΓ₁⟩
    obtain ⟨okP, ndP, hoP, shP, fP⟩ := ihp m w (iw + sq) (i + cq + 1 + sq) (j + cq' + 1 + sq) yp E _ Q hyp ⟨hPp, hw, hDp₁, hDp₁', hDw₁⟩
    set sp := shiftsV yp with hsp
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yq) yp) := finalCtx_isFormulaSet 9 htbl hΓ₁ okP
    -- the facts at the final offsets
    have hDi₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) n (p ^⋏ q) (i + sq + sp) := dossF_transport ndP (dossF_transport ndQ hDi)
    have hDj₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) m (subst LAct w p ^⋏ subst LAct w q) (j + sq + sp) :=
      dossF_transport ndP (dossF_transport ndQ hDj)
    obtain ⟨hAnd₂, _, hDq₂, hDp₂⟩ := dossF_and htbl hW hWd hp hq hDi₂
    obtain ⟨hAnd₂', _, _, _⟩ := dossF_and htbl hW hWd hsp' hsq' hDj₂
    have fQ₂ := substFact_transport ndP fQ
    have hpiP := dossF_pi htbl hW hWd hp hDp₂
    have hpiQ := dossF_pi htbl hW hWd hq hDq₂
    -- the witness lengths
    have hs_le : sq + sp ≤ 2 * Q * (lp + lq) := le_trans (add_le_add shQ shP) (le_of_eq (by ring))
    have hs_le' : sq + sp ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      le_trans hs_le (calc 2 * Q * (lp + lq) ≤ 2 * Q * (lp + lq) + (2 * (lp + lq + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring)
    have hcs : cq + 1 + (sq + sp) ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      calc cq + 1 + (sq + sp) ≤ 2 * lq + 2 * Q * (lp + lq) := add_le_add hcq_le hs_le
        _ ≤ 2 * lq + 2 * Q * (lp + lq) + (2 * (lp + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring
    have hcs' : cq' + 1 + (sq + sp) ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      calc cq' + 1 + (sq + sp) ≤ 2 * lq' + 2 * Q * (lp + lq) := add_le_add hcq'_le hs_le
        _ ≤ 2 * lq' + 2 * Q * (lp + lq) + (2 * (lp' + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring
    have h1s : 1 + (sq + sp) ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      calc 1 + (sq + sp) ≤ 1 + 2 * Q * (lp + lq) := add_le_add (le_refl 1) hs_le
        _ ≤ 1 + 2 * Q * (lp + lq) + (2 * (lp + lq) + 1 + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring
    have h1s' : 1 + (sq + sp) ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      calc 1 + (sq + sp) ≤ 1 + 2 * Q * (lp + lq) := add_le_add (le_refl 1) hs_le
        _ ≤ 1 + 2 * Q * (lp + lq) + (2 * (lp' + lq') + 1 + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring
    have hlj' : j + (2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1)) + 1 ≤ E := le_trans (le_of_eq (by ring)) hlj
    have hs_le'' : sq + sp ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      le_trans hs_le (calc 2 * Q * (lp + lq) ≤ 2 * Q * (lp + lq) + (2 * (lp' + lq' + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring)
    obtain ⟨okA, tagA, ctxA⟩ := cok_substsAndCert htbl hC hWp hΓ₂ (isSemiterm_vRef _ _)
      (hP.hEvRef (c := iw + (sq + sp)) (by rw [formulaLen_and hp.isUFormula hq.isUFormula]; exact add_le_add (le_refl iw) (le_trans hs_le (mul_le_mul_of_nonneg_left le_self_add zero_le))))
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hP.hEn)
      (by simp) (termLen_fvar_le (by rw [show i + cq + 1 + (sq + sp) + 1 = i + (cq + 1 + (sq + sp)) + 1 by ring]; exact fvar_le_of hli hcs))
      (by simp) (termLen_fvar_le (by rw [show i + 1 + (sq + sp) + 1 = i + (1 + (sq + sp)) + 1 by ring]; exact fvar_le_of hli h1s))
      (by simp) (termLen_fvar_le (fvar_le_of hli hs_le'))
      (by simp) (termLen_fvar_le (by rw [show j + cq' + 1 + (sq + sp) + 1 = j + (cq' + 1 + (sq + sp)) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) hcs') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (by rw [show j + 1 + (sq + sp) + 1 = j + (1 + (sq + sp)) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) h1s') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (le_trans (add_le_add (add_le_add (le_refl j) hs_le'') (le_refl 1)) hlj'))
      (by rw [show i + cq + 1 + (sq + sp) = i + sq + sp + cq + 1 by ring]; exact hpiP)
      (by rw [show i + 1 + (sq + sp) = i + sq + sp + 1 by ring]; exact hpiQ)
      (by rw [show i + (sq + sp) = i + sq + sp by ring, show i + cq + 1 + (sq + sp) = i + sq + sp + cq + 1 by ring,
            show i + 1 + (sq + sp) = i + sq + sp + 1 by ring]; exact hAnd₂)
      (by rw [show j + cq' + 1 + (sq + sp) = j + cq' + 1 + sq + sp by ring, show iw + (sq + sp) = iw + sq + sp by ring,
            show i + cq + 1 + (sq + sp) = i + cq + 1 + sq + sp by ring]; exact fP)
      (by rw [show j + 1 + (sq + sp) = j + 1 + sq + sp by ring, show iw + (sq + sp) = iw + sq + sp by ring,
            show i + 1 + (sq + sp) = i + 1 + sq + sp by ring]; exact fQ₂)
      (by rw [show j + (sq + sp) = j + sq + sp by ring, show j + cq' + 1 + (sq + sp) = j + sq + sp + cq' + 1 by ring,
            show j + 1 + (sq + sp) = j + sq + sp + 1 by ring]; exact hAnd₂')
    have hsh : shiftsV (sfBinSteps W 161 n cq cq' iw i j sq sp yq yp) = sq + sp := by
      rw [sfBinSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_single_tag0 tagA, add_zero]
    refine ⟨listOK_appendV okQ (listOK_appendV okP (listOK_single (okA.mono h89))),
      noDrop_appendV ndQ (noDrop_appendV ndP (noDrop_single (Or.inl tagA))),
      hornOnly_appendV hoQ (hornOnly_appendV hoP (hornOnly_single (Or.inl tagA))), ?_, ?_⟩
    · rw [hsh, formulaLen_and hp.isUFormula hq.isUFormula]
      exact le_trans hs_le (mul_le_mul_of_nonneg_left le_self_add zero_le)
    · rw [hsh, sfBinSteps, finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxA]
      exact mem_insert_self'
  · -- or
    intro n p q hp hq ihp ihq m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    obtain ⟨yq, yp, _, _, hyq, hyp, rfl⟩ := SubFGraph.or_iff.mp hy
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hsp' : IsSemiformula LAct m (subst LAct w p) := hp.subst hw
    have hsq' : IsSemiformula LAct m (subst LAct w q) := hq.subst hw
    rw [substs_or hp.isUFormula hq.isUFormula] at hDj
    obtain ⟨_, _, hDq, hDp⟩ := dossF_or htbl hW hWd hp hq hDi
    obtain ⟨_, _, hDq', hDp'⟩ := dossF_or htbl hW hWd hsp' hsq' hDj
    have ⟨hAr, hQ, hlr, hli, hlj, hliw, _⟩ := hP
    rw [formulaLen_or hp.isUFormula hq.isUFormula] at hAr hQ hlr hli hliw hlj
    rw [substs_or hp.isUFormula hq.isUFormula, formulaLen_or hsp'.isUFormula hsq'.isUFormula] at hlj
    have hcq_le : descCountF Wd n q + 1 ≤ 2 * formulaLen LAct q := descCountF_walk_le htbl hW hWd hq
    have hcq'_le : descCountF Wd m (subst LAct w q) + 1 ≤ 2 * formulaLen LAct (subst LAct w q) := descCountF_walk_le htbl hW hWd hsq'
    set lp := formulaLen LAct p with hlp
    set lq := formulaLen LAct q with hlq
    set lp' := formulaLen LAct (subst LAct w p) with hlp'
    set lq' := formulaLen LAct (subst LAct w q) with hlq'
    set cq := descCountF Wd n q with hcq
    set cq' := descCountF Wd m (subst LAct w q) with hcq'
    have hlq_r : lq ≤ lp + lq + 1 := le_trans le_add_self le_self_add
    have hlp_r : lp ≤ lp + lq + 1 := le_trans le_self_add le_self_add
    -- the right child at `(i + 1, j + 1, iw)`
    have hPq : SubFPre E Q n m w q (i + 1) (j + 1) iw Γ :=
      ⟨fun e he ↦ hAr e (le_trans he hlq_r), fun e he ↦ hQ e (le_trans he hlq_r),
       le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlq_r zero_le)) (le_refl 8)) hlr,
       calc i + 1 + 2 * lq * (Q + 1) + 1 = i + 2 * lq * (Q + 1) + 2 := by ring
         _ ≤ i + 2 * lq * (Q + 1) + (2 * (lp + 1) * (Q + 1) + 1) := add_le_add (le_refl _) (two_le_two_mul_succ_succ lp Q)
         _ = i + 2 * (lp + lq + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + 1 + 2 * lq' + 2 * Q * lq + 1 ≤ j + 1 + 2 * lq' + 2 * Q * lq + 1 + (2 * lp' + 1 + 2 * Q * (lp + 1)) := le_self_add
         _ = j + 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) + 1 := by ring
         _ ≤ E := hlj,
       le_trans (add_le_add (add_le_add (le_refl iw) (mul_le_mul_of_nonneg_left (add_le_add hlq_r (le_refl 1)) zero_le)) (le_refl 2)) hliw,
       hΓ⟩
    obtain ⟨okQ, ndQ, hoQ, shQ, fQ⟩ := ihq m w iw (i + 1) (j + 1) yq E Γ Q hyq ⟨hPq, hw, hDq, hDq', hDw⟩
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ yq) := finalCtx_isFormulaSet 9 htbl hΓ okQ
    set sq := shiftsV yq with hsq
    -- the left child at `(i + cq + 1 + sq, j + cq' + 1 + sq, iw + sq)`
    have hDp₁ : DossF Wd (finalCtx Γ yq) n p (i + cq + 1 + sq) := dossF_transport ndQ hDp
    have hDp₁' : DossF Wd (finalCtx Γ yq) m (subst LAct w p) (j + cq' + 1 + sq) := dossF_transport ndQ hDp'
    have hDw₁ : DossV Wd (finalCtx Γ yq) m n w n (iw + sq) := dossV_transport ndQ hDw
    have hPp : SubFPre E Q n m w p (i + cq + 1 + sq) (j + cq' + 1 + sq) (iw + sq) (finalCtx Γ yq) :=
      ⟨fun e he ↦ hAr e (le_trans he hlp_r), fun e he ↦ hQ e (le_trans he hlp_r),
       le_trans (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hlp_r zero_le)) (le_refl 8)) hlr,
       calc i + cq + 1 + sq + 2 * lp * (Q + 1) + 1 = i + (cq + 1) + sq + 2 * lp * (Q + 1) + 1 := by ring
         _ ≤ i + 2 * lq + 2 * Q * lq + 2 * lp * (Q + 1) + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcq_le) shQ) (le_refl _)) (le_refl 1)
         _ ≤ i + 2 * lq + 2 * Q * lq + 2 * lp * (Q + 1) + 1 + 2 * (Q + 1) := le_self_add
         _ = i + 2 * (lp + lq + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + cq' + 1 + sq + 2 * lp' + 2 * Q * lp + 1 = j + (cq' + 1) + sq + 2 * lp' + 2 * Q * lp + 1 := by ring
         _ ≤ j + 2 * lq' + 2 * Q * lq + 2 * lp' + 2 * Q * lp + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcq'_le) shQ) (le_refl _)) (le_refl _)) (le_refl 1)
         _ ≤ j + 2 * lq' + 2 * Q * lq + 2 * lp' + 2 * Q * lp + 1 + (2 + 2 * Q) := le_self_add
         _ = j + 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) + 1 := by ring
         _ ≤ E := hlj,
       calc iw + sq + 2 * Q * (lp + 1) + 2 ≤ iw + 2 * Q * lq + 2 * Q * (lp + 1) + 2 :=
            add_le_add (add_le_add (add_le_add (le_refl iw) shQ) (le_refl _)) (le_refl 2)
         _ ≤ iw + 2 * Q * lq + 2 * Q * (lp + 1) + 2 + 2 * Q := le_self_add
         _ = iw + 2 * Q * (lp + lq + 1 + 1) + 2 := by ring
         _ ≤ E := hliw,
       hΓ₁⟩
    obtain ⟨okP, ndP, hoP, shP, fP⟩ := ihp m w (iw + sq) (i + cq + 1 + sq) (j + cq' + 1 + sq) yp E _ Q hyp ⟨hPp, hw, hDp₁, hDp₁', hDw₁⟩
    set sp := shiftsV yp with hsp
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ yq) yp) := finalCtx_isFormulaSet 9 htbl hΓ₁ okP
    -- the facts at the final offsets
    have hDi₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) n (p ^⋎ q) (i + sq + sp) := dossF_transport ndP (dossF_transport ndQ hDi)
    have hDj₂ : DossF Wd (finalCtx (finalCtx Γ yq) yp) m (subst LAct w p ^⋎ subst LAct w q) (j + sq + sp) :=
      dossF_transport ndP (dossF_transport ndQ hDj)
    obtain ⟨hOr₂, _, hDq₂, hDp₂⟩ := dossF_or htbl hW hWd hp hq hDi₂
    obtain ⟨hOr₂', _, _, _⟩ := dossF_or htbl hW hWd hsp' hsq' hDj₂
    have fQ₂ := substFact_transport ndP fQ
    have hpiP := dossF_pi htbl hW hWd hp hDp₂
    have hpiQ := dossF_pi htbl hW hWd hq hDq₂
    -- the witness lengths
    have hs_le : sq + sp ≤ 2 * Q * (lp + lq) := le_trans (add_le_add shQ shP) (le_of_eq (by ring))
    have hs_le' : sq + sp ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      le_trans hs_le (calc 2 * Q * (lp + lq) ≤ 2 * Q * (lp + lq) + (2 * (lp + lq + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring)
    have hcs : cq + 1 + (sq + sp) ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      calc cq + 1 + (sq + sp) ≤ 2 * lq + 2 * Q * (lp + lq) := add_le_add hcq_le hs_le
        _ ≤ 2 * lq + 2 * Q * (lp + lq) + (2 * (lp + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring
    have hcs' : cq' + 1 + (sq + sp) ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      calc cq' + 1 + (sq + sp) ≤ 2 * lq' + 2 * Q * (lp + lq) := add_le_add hcq'_le hs_le
        _ ≤ 2 * lq' + 2 * Q * (lp + lq) + (2 * (lp' + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring
    have h1s : 1 + (sq + sp) ≤ 2 * (lp + lq + 1) * (Q + 1) :=
      calc 1 + (sq + sp) ≤ 1 + 2 * Q * (lp + lq) := add_le_add (le_refl 1) hs_le
        _ ≤ 1 + 2 * Q * (lp + lq) + (2 * (lp + lq) + 1 + 2 * Q) := le_self_add
        _ = 2 * (lp + lq + 1) * (Q + 1) := by ring
    have h1s' : 1 + (sq + sp) ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      calc 1 + (sq + sp) ≤ 1 + 2 * Q * (lp + lq) := add_le_add (le_refl 1) hs_le
        _ ≤ 1 + 2 * Q * (lp + lq) + (2 * (lp' + lq') + 1 + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring
    have hlj' : j + (2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1)) + 1 ≤ E := le_trans (le_of_eq (by ring)) hlj
    have hs_le'' : sq + sp ≤ 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) :=
      le_trans hs_le (calc 2 * Q * (lp + lq) ≤ 2 * Q * (lp + lq) + (2 * (lp' + lq' + 1) + 2 * Q) := le_self_add
        _ = 2 * (lp' + lq' + 1) + 2 * Q * (lp + lq + 1) := by ring)
    obtain ⟨okA, tagA, ctxA⟩ := cok_substsOrCert htbl hC hWp hΓ₂ (isSemiterm_vRef _ _)
      (hP.hEvRef (c := iw + (sq + sp)) (by rw [formulaLen_or hp.isUFormula hq.isUFormula]; exact add_le_add (le_refl iw) (le_trans hs_le (mul_le_mul_of_nonneg_left le_self_add zero_le))))
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hP.hEn)
      (by simp) (termLen_fvar_le (by rw [show i + cq + 1 + (sq + sp) + 1 = i + (cq + 1 + (sq + sp)) + 1 by ring]; exact fvar_le_of hli hcs))
      (by simp) (termLen_fvar_le (by rw [show i + 1 + (sq + sp) + 1 = i + (1 + (sq + sp)) + 1 by ring]; exact fvar_le_of hli h1s))
      (by simp) (termLen_fvar_le (fvar_le_of hli hs_le'))
      (by simp) (termLen_fvar_le (by rw [show j + cq' + 1 + (sq + sp) + 1 = j + (cq' + 1 + (sq + sp)) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) hcs') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (by rw [show j + 1 + (sq + sp) + 1 = j + (1 + (sq + sp)) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) h1s') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (le_trans (add_le_add (add_le_add (le_refl j) hs_le'') (le_refl 1)) hlj'))
      (by rw [show i + cq + 1 + (sq + sp) = i + sq + sp + cq + 1 by ring]; exact hpiP)
      (by rw [show i + 1 + (sq + sp) = i + sq + sp + 1 by ring]; exact hpiQ)
      (by rw [show i + (sq + sp) = i + sq + sp by ring, show i + cq + 1 + (sq + sp) = i + sq + sp + cq + 1 by ring,
            show i + 1 + (sq + sp) = i + sq + sp + 1 by ring]; exact hOr₂)
      (by rw [show j + cq' + 1 + (sq + sp) = j + cq' + 1 + sq + sp by ring, show iw + (sq + sp) = iw + sq + sp by ring,
            show i + cq + 1 + (sq + sp) = i + cq + 1 + sq + sp by ring]; exact fP)
      (by rw [show j + 1 + (sq + sp) = j + 1 + sq + sp by ring, show iw + (sq + sp) = iw + sq + sp by ring,
            show i + 1 + (sq + sp) = i + 1 + sq + sp by ring]; exact fQ₂)
      (by rw [show j + (sq + sp) = j + sq + sp by ring, show j + cq' + 1 + (sq + sp) = j + sq + sp + cq' + 1 by ring,
            show j + 1 + (sq + sp) = j + sq + sp + 1 by ring]; exact hOr₂')
    have hsh : shiftsV (sfBinSteps W 162 n cq cq' iw i j sq sp yq yp) = sq + sp := by
      rw [sfBinSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_single_tag0 tagA, add_zero]
    refine ⟨listOK_appendV okQ (listOK_appendV okP (listOK_single (okA.mono h89))),
      noDrop_appendV ndQ (noDrop_appendV ndP (noDrop_single (Or.inl tagA))),
      hornOnly_appendV hoQ (hornOnly_appendV hoP (hornOnly_single (Or.inl tagA))), ?_, ?_⟩
    · rw [hsh, formulaLen_or hp.isUFormula hq.isUFormula]
      exact le_trans hs_le (mul_le_mul_of_nonneg_left le_self_add zero_le)
    · rw [hsh, sfBinSteps, finalCtx_appendV, finalCtx_appendV, finalCtx_single, ctxA]
      exact mem_insert_self'
  · -- all
    intro n p hp ih m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    obtain ⟨yb, _, hyb, rfl⟩ := SubFGraph.all_iff.mp hy
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hq : IsSemitermVec LAct (n + 1) (m + 1) (qVec LAct w) := hw.qVec
    have hsp' : IsSemiformula LAct (m + 1) (subst LAct (qVec LAct w) p) := hp.subst hq
    rw [substs_all hp.isUFormula] at hDj
    obtain ⟨_, _, hDp⟩ := dossF_all htbl hW hWd hp hDi
    obtain ⟨_, _, hDp'⟩ := dossF_all htbl hW hWd hsp' hDj
    have ⟨hAr, hQ, hlr, hli, hlj, hliw, _⟩ := hP
    rw [formulaLen_all hp.isUFormula] at hAr hQ hlr hli hliw hlj
    rw [substs_all hp.isUFormula, formulaLen_all hsp'.isUFormula] at hlj
    set lp := formulaLen LAct p with hlp
    set lp' := formulaLen LAct (subst LAct (qVec LAct w) p) with hlp'
    have hAr1 := hAr 1 le_add_self
    have hQ1 := hQ 1 le_add_self
    have hq1 : qVecIterV LAct w 1 = qVec LAct w := by
      have := qVecIterV_succ (L := LAct) w 0; rwa [zero_add, qVecIterV_zero] at this
    rw [hq1] at hAr1 hQ1
    set S1 := listSum (termLenVec LAct (n + 1) (qVec LAct w)) with hS1
    have hS0 := hP.hS0
    have hE0 := hP.hE0
    have hEn := hP.hEn
    have hEm := hP.hEm
    -- the walk of `qVec w`
    have hEw : 2 * (m + 1) + 2 * (n + 1) + 2 * S1 + 8 ≤ E := le_trans (add_le_add (le_refl _) (by norm_num : (8 : V) ≤ 9)) hAr1
    obtain ⟨_, hcu, hVF⟩ := descriptionsAux_ok' htbl hW hWd hq hEw (n + 1) le_rfl
    have htlq : takeLast (qVec LAct w) (n + 1) = qVec LAct w := by
      have := takeLast_len_self (qVec LAct w); rwa [hq.lh] at this
    rw [htlq] at hcu
    obtain ⟨okU, ndU, shU, _⟩ := hVF Γ hΓ
    have hcu' : π₁ (qWalkP Wd m n w) ≤ 2 * S1 := hcu
    have okU' : ListOK tbl E ((8 : ℕ) : V) Γ (π₂ (qWalkP Wd m n w)) := okU
    have ndU' : NoDrop (π₂ (qWalkP Wd m n w)) := ndU
    have hoU' : HornOnly (π₂ (qWalkP Wd m n w)) :=
      hornOnly_descriptionsAux hWd hq (fun i hi ↦ by have := hornOnly_describeT hWd (m + 1) _ (hq.nth hi); rwa [describeT] at this) (n + 1) le_rfl
    have hshU : shiftsV (π₂ (qWalkP Wd m n w)) = π₁ (qWalkP Wd m n w) := shU
    have hDu : DossV Wd (finalCtx Γ (π₂ (qWalkP Wd m n w))) (m + 1) (n + 1) (qVec LAct w) (n + 1) 0 := dossV_of_walk ndU
    set cu := π₁ (qWalkP Wd m n w) with hcu_def
    set Lu := π₂ (qWalkP Wd m n w) with hLu_def
    have hcuQ : cu ≤ 2 * Q := le_trans hcu' (mul_le_mul_of_nonneg_left hQ1 zero_le)
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ Lu) := finalCtx_isFormulaSet 8 htbl hΓ okU'
    -- transports through the walk
    have hDp₁ : DossF Wd (finalCtx Γ Lu) (n + 1) p (i + cu + 1) := by
      have := dossF_transport ndU' hDp; rwa [hshU, show i + 1 + cu = i + cu + 1 by ring] at this
    have hDp₁' : DossF Wd (finalCtx Γ Lu) (m + 1) (subst LAct (qVec LAct w) p) (j + cu + 1) := by
      have := dossF_transport ndU' hDp'; rwa [hshU, show j + 1 + cu = j + cu + 1 by ring] at this
    have hDw₁ : DossV Wd (finalCtx Γ Lu) m n w n (iw + cu) := by have := dossV_transport ndU' hDw; rwa [hshU] at this
    have hDi₁ : DossF Wd (finalCtx Γ Lu) n (^∀ p) (i + cu) := by have := dossF_transport ndU' hDi; rwa [hshU] at this
    have hDj₁ : DossF Wd (finalCtx Γ Lu) m (^∀ (subst LAct (qVec LAct w) p)) (j + cu) := by
      have := dossF_transport ndU' hDj; rwa [hshU] at this
    obtain ⟨hadjU, _, hDz, hDtail⟩ := dossV_succ htbl hW hWd hq le_rfl hDu
    have h0 : (qVec LAct w).[(n + 1) - (n + 1)] = ^#0 := by rw [tsub_self, qVec, nth_adjoin_zero]
    rw [h0, descCountT_bvar, zero_add, show (1 : V) + 1 = 2 by norm_num] at hadjU
    rw [h0, descCountT_bvar, zero_add, show (1 : V) + 1 = 2 by norm_num] at hDtail
    rw [h0, zero_add] at hDz
    obtain ⟨hbz, _⟩ := dossT_bvar htbl hW hWd hDz
    rw [cTV_zero] at hbz
    have hDtail' : DossV Wd (finalCtx Γ Lu) (m + 1) n (termBShiftVec LAct n w) n 2 := by
      unfold DossV at hDtail ⊢
      rwa [← descriptionsAux_qVec_tail Wd (m + 1) hw n le_rfl]
    -- the mode-`1` pass of `w` against the tail of `qVec w`
    have hPreB : SubPre (2 * listSum (termLenVec LAct n (takeLast w n)) + 1)
        (2 * listSum (termLenVec LAct n (takeLast (subImgVec w 1 n w) n)) + 1) m (iw + cu) 2 E (finalCtx Γ Lu) := by
      have htlw : takeLast w n = w := by have := takeLast_len_self w; rwa [hw.lh] at this
      have htlb : takeLast (termBShiftVec LAct n w) n = termBShiftVec LAct n w := by
        have := takeLast_len_self (termBShiftVec LAct n w); rwa [hw.termBShiftVec.lh] at this
      rw [subImgVec_one, htlw, htlb]
      have hSb : listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1 = S1 := by rw [hS1, listSum_termLenVec_qVec hw]; ring
      refine ⟨?_, ?_, ?_, hΓ₁⟩
      · calc 2 * m + (2 * listSum (termLenVec LAct n w) + 1) + 8 ≤ 2 * m + (2 * listSum (termLenVec LAct n w) + 1) + 8 + 2 * n := le_self_add
          _ = 2 * m + 2 * n + 2 * listSum (termLenVec LAct n w) + 9 := by ring
          _ ≤ E := hE0
      · calc iw + cu + (2 * listSum (termLenVec LAct n w) + 1) + 1 ≤ iw + 2 * Q + (2 * Q + 1) + 1 :=
              add_le_add (add_le_add (add_le_add (le_refl iw) hcuQ) (add_le_add (mul_le_mul_of_nonneg_left hS0 zero_le) (le_refl 1))) (le_refl 1)
          _ ≤ iw + 2 * Q + (2 * Q + 1) + 1 + 2 * Q * lp := le_self_add
          _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
          _ ≤ E := hliw
      · calc 2 + (2 * listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1) + 1
            = 2 * (listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1) + 2 := by ring
          _ = 2 * S1 + 2 := by rw [hSb]
          _ ≤ 2 * S1 + 2 + (2 * (m + 1) + 2 * (n + 1) + 7) := le_self_add
          _ = 2 * (m + 1) + 2 * (n + 1) + 2 * S1 + 9 := by ring
          _ ≤ E := hAr1
    have hDtail'' : DossV Wd (finalCtx Γ Lu) (subAr m 1 m) n (subImgVec w 1 n w) n 2 := by
      rw [subAr_one, subImgVec_one]; exact hDtail'
    have hresB := subVGraph_ok htbl hC hWd hWp w (iw + cu) m 1 m (k := n) (v := w) hw le_rfl (iw + cu) 2 _ E (finalCtx Γ Lu)
      (subV_graph (W := W) (w := w) (iw := iw + cu) (m := m) (fun h ↦ absurd h _root_.one_ne_zero) hw le_rfl) hEn hPreB
      (fun h ↦ absurd h _root_.one_ne_zero) hDw₁ hDtail''
    obtain ⟨okB, hoB, hfB⟩ := hresB.2 (by norm_num)
    obtain ⟨ndB, shB⟩ := subVGraph_noDrop_shifts hWp (n := m) (m := m) (w := w) (fun h ↦ absurd h _root_.one_ne_zero) hw n le_rfl _ _ _
      (subV_graph (W := W) (w := w) (iw := iw + cu) (m := m) (fun h ↦ absurd h _root_.one_ne_zero) hw le_rfl)
    set Lb := subV W w (iw + cu) m 1 m n w n (iw + cu) 2 with hLb_def
    have hsub₂ : finalCtx Γ Lu ⊆ finalCtx (finalCtx Γ Lu) Lb := subset_finalCtx_of_shiftsV_zero ndB shB
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ Lu) Lb) := finalCtx_isFormulaSet 9 htbl hΓ₁ okB
    have hEiwcu : termLen LAct (vRef (iw + cu) n) ≤ E :=
      hP.hEvRef (c := iw + cu) (by rw [formulaLen_all hp.isUFormula]; exact add_le_add (le_refl iw) (le_trans hcuQ (le_mul_of_one_le_right zero_le le_add_self)))
    -- rows 38/39 on `w`, then `qVecCert`
    have htv : neg LAct (tvPiFact (cTV n) (cTV m) (vRef (iw + cu) n)) ∈ finalCtx (finalCtx Γ Lu) Lb :=
      hsub₂ (dossV_tvPi htbl hW hWd hw le_rfl hDw₁)
    have e38 : mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n] = mkStep walkPieces 38 ?[cTV n, cTV m, vRef (iw + cu) n] := by
      rw [hWp, mkStep_certPieces_38]
    have e39 : mkStep W 39 ?[cTV n, vRef (iw + cu) n] = mkStep walkPieces 39 ?[cTV n, vRef (iw + cu) n] := by
      rw [hWp, mkStep_certPieces_39]
    obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEm) (isSemiterm_vRef _ _) hEiwcu htv
    rw [← e38] at ok38 tag38 ctx38
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
    obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (isSemiterm_vRef _ _) hEiwcu (by rw [ctx38]; exact mem_insert_self')
    rw [← e39] at ok39 tag39 ctx39
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
    have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ Lu) Lb →
        x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
          (mkStep W 39 ?[cTV n, vRef (iw + cu) n]) := by
      intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
    have hE3 : (3 : V) ≤ E := le_trans (by norm_num) h8
    have hE2 : termLen LAct (vRef 2 n) ≤ E := by
      by_cases hn : n = 0
      · rw [hn, vRef_zero]; exact E_zero_term h8
      · rw [vRef_of_ne hn]; exact termLen_fvar_le hE3
    obtain ⟨okQv, tagQv, ctxQv⟩ := cok_qVecCert htbl hC hWp hΓ₄ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn) (isSemiterm_vRef _ _) hEiwcu
      (by simp) (termLen_fvar_le (le_trans (by norm_num) hE3)) (isSemiterm_vRef _ _) hE2 (by simp) (termLen_fvar_le (le_trans (by norm_num) hE3))
      (by rw [ctx39]; exact mem_insert_self') (hlift _ hfB) (hlift _ (hsub₂ hbz)) (hlift _ (hsub₂ hadjU))
    have hΓ₅ := isFormulaSet_ctxAfter 8 htbl okQv
    have hlift5 : ∀ x, x ∈ finalCtx (finalCtx Γ Lu) Lb →
        x ∈ ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
          (mkStep W 39 ?[cTV n, vRef (iw + cu) n])) (mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]) :=
      fun x hx ↦ by rw [ctxQv]; exact mem_insert_of_mem' (hlift x hx)
    set Γ₅ := ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
      (mkStep W 39 ?[cTV n, vRef (iw + cu) n])) (mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]) with hΓ₅def
    have hqv₅ : neg LAct (qVecFact (^&0) (vRef (iw + cu) n)) ∈ Γ₅ := by rw [ctxQv]; exact mem_insert_self'
    -- the body at `(n + 1, m + 1, qVec w, 0, i + cu + 1, j + cu + 1)`
    have hDp₅ : DossF Wd Γ₅ (n + 1) p (i + cu + 1) := (hDp₁.mono hsub₂).mono hlift5
    have hDp₅' : DossF Wd Γ₅ (m + 1) (subst LAct (qVec LAct w) p) (j + cu + 1) := (hDp₁'.mono hsub₂).mono hlift5
    have hDu₅ : DossV Wd Γ₅ (m + 1) (n + 1) (qVec LAct w) (n + 1) 0 := (hDu.mono hsub₂).mono hlift5
    have hPreBody : SubFPre E Q (n + 1) (m + 1) (qVec LAct w) p (i + cu + 1) (j + cu + 1) 0 Γ₅ :=
      ⟨fun e he ↦ by
          rw [qVecIterV_qVec, show m + 1 + e = m + (e + 1) by ring, show n + 1 + e = n + (e + 1) by ring]; exact hAr (e + 1) (add_le_add he (le_refl 1)),
       fun e he ↦ by
          rw [qVecIterV_qVec, show n + 1 + e = n + (e + 1) by ring]; exact hQ (e + 1) (add_le_add he (le_refl 1)),
       le_trans (le_of_eq (by ring)) hlr,
       calc i + cu + 1 + 2 * lp * (Q + 1) + 1 ≤ i + 2 * Q + 1 + 2 * lp * (Q + 1) + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcuQ) (le_refl 1)) (le_refl _)) (le_refl 1)
         _ ≤ i + 2 * Q + 1 + 2 * lp * (Q + 1) + 1 + 1 := le_self_add
         _ = i + 2 * (lp + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + cu + 1 + 2 * lp' + 2 * Q * lp + 1 ≤ j + 2 * Q + 1 + 2 * lp' + 2 * Q * lp + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcuQ) (le_refl 1)) (le_refl _)) (le_refl _)) (le_refl 1)
         _ ≤ j + 2 * Q + 1 + 2 * lp' + 2 * Q * lp + 1 + 1 := le_self_add
         _ = j + 2 * (lp' + 1) + 2 * Q * (lp + 1) + 1 := by ring
         _ ≤ E := hlj,
       calc 0 + 2 * Q * (lp + 1) + 2 = 2 * Q * (lp + 1) + 2 := by ring
         _ ≤ 2 * Q * (lp + 1) + 2 + (iw + 2 * Q) := le_self_add
         _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
         _ ≤ E := hliw,
       hΓ₅⟩
    obtain ⟨okY, ndY, hoY, shY, fY⟩ := ih (m + 1) (qVec LAct w) 0 (i + cu + 1) (j + cu + 1) yb E Γ₅ Q hyb ⟨hPreBody, hq, hDp₅, hDp₅', hDu₅⟩
    set sb := shiftsV yb with hsb
    rw [zero_add, vRef_of_ne (succ_ne_zero' n)] at fY
    have hΓ₆ : IsFormulaSet LAct (finalCtx Γ₅ yb) := finalCtx_isFormulaSet 9 htbl hΓ₅ okY
    -- the facts at the final offsets
    have hDi₆ : DossF Wd (finalCtx Γ₅ yb) n (^∀ p) (i + cu + sb) := dossF_transport ndY ((hDi₁.mono hsub₂).mono hlift5)
    have hDj₆ : DossF Wd (finalCtx Γ₅ yb) m (^∀ (subst LAct (qVec LAct w) p)) (j + cu + sb) :=
      dossF_transport ndY ((hDj₁.mono hsub₂).mono hlift5)
    obtain ⟨hAll₆, _, hDp₆⟩ := dossF_all htbl hW hWd hp hDi₆
    obtain ⟨hAll₆', _, _⟩ := dossF_all htbl hW hWd hsp' hDj₆
    have hpi₆ := dossF_pi htbl hW hWd hp hDp₆
    have hqv₆ := qVecFact_transport ndY hqv₅
    rw [zero_add] at hqv₆
    -- the witness lengths
    have hcs : cu + sb ≤ 2 * Q * (lp + 1) := le_trans (add_le_add hcuQ shY) (le_of_eq (by ring))
    have hcs1 : cu + 1 + sb ≤ 2 * (lp + 1) * (Q + 1) :=
      calc cu + 1 + sb ≤ 2 * Q + 1 + 2 * Q * lp := add_le_add (add_le_add hcuQ (le_refl 1)) shY
        _ ≤ 2 * Q + 1 + 2 * Q * lp + (2 * lp + 1) := le_self_add
        _ = 2 * (lp + 1) * (Q + 1) := by ring
    have hcs1' : cu + 1 + sb ≤ 2 * (lp' + 1) + 2 * Q * (lp + 1) :=
      calc cu + 1 + sb ≤ 2 * Q + 1 + 2 * Q * lp := add_le_add (add_le_add hcuQ (le_refl 1)) shY
        _ ≤ 2 * Q + 1 + 2 * Q * lp + (2 * lp' + 1) := le_self_add
        _ = 2 * (lp' + 1) + 2 * Q * (lp + 1) := by ring
    have hcs' : cu + sb ≤ 2 * (lp + 1) * (Q + 1) :=
      le_trans hcs (le_trans (le_of_eq (show 2 * Q * (lp + 1) = 2 * (lp + 1) * Q by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))
    have hlj' : j + (2 * (lp' + 1) + 2 * Q * (lp + 1)) + 1 ≤ E := le_trans (le_of_eq (by ring)) hlj
    have hsbE : sb + 1 ≤ E :=
      calc sb + 1 ≤ 2 * Q * lp + 1 := add_le_add shY (le_refl 1)
        _ ≤ 2 * Q * lp + 1 + (2 * Q + 1 + iw + 2 * Q) := le_self_add
        _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
        _ ≤ E := hliw
    have hpi₆' : neg LAct (piFact (cTV n ^+ 𝟏) (^&(i + cu + 1 + sb))) ∈ finalCtx Γ₅ yb := by
      rw [show i + cu + 1 + sb = i + cu + sb + 1 by ring, ← cTV_succ]; exact hpi₆
    obtain ⟨okA, tagA, ctxA⟩ := cok_substsAllCert htbl hC hWp hΓ₆ (isSemiterm_vRef _ _)
      (hP.hEvRef (c := iw + cu + sb) (by rw [formulaLen_all hp.isUFormula, add_assoc]; exact add_le_add (le_refl iw) hcs))
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (by simp) (termLen_fvar_le (by rw [show i + cu + 1 + sb + 1 = i + (cu + 1 + sb) + 1 by ring]; exact fvar_le_of hli hcs1))
      (by simp) (termLen_fvar_le (by rw [show i + cu + sb + 1 = i + (cu + sb) + 1 by ring]; exact fvar_le_of hli hcs'))
      (by simp) (termLen_fvar_le hsbE)
      (by simp) (termLen_fvar_le (by
        rw [show j + cu + 1 + sb + 1 = j + (cu + 1 + sb) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) hcs1') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (by
        rw [show j + cu + sb + 1 = j + (cu + sb) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) (le_trans hcs (le_trans (le_of_eq (by ring)) le_add_self))) (le_refl 1)) hlj'))
      hpi₆'
      (by rw [show i + cu + 1 + sb = i + cu + sb + 1 by ring]; exact hAll₆)
      hqv₆
      fY
      (by rw [show j + cu + 1 + sb = j + cu + sb + 1 by ring]; exact hAll₆')
    have hsh : shiftsV (sfQuantSteps W 163 n m iw i j cu Lu Lb sb yb) = cu + sb := by
      rw [sfQuantSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, hshU, shB,
        shiftsV_cons_tag0 tag38, shiftsV_cons_tag0 tag39, shiftsV_single_tag0 tagQv, shiftsV_single_tag0 tagA]
      ring
    have hΓ₅eq : finalCtx (finalCtx (finalCtx Γ Lu) Lb)
        ?[mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n], mkStep W 39 ?[cTV n, vRef (iw + cu) n],
          mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]] = Γ₅ := by
      rw [finalCtx_cons, finalCtx_cons, finalCtx_single]
    refine ⟨listOK_appendV (okU'.mono h89) (listOK_appendV okB (listOK_appendV
        (listOK_cons (ok38.mono h89) (listOK_cons (ok39.mono h89) (listOK_single (okQv.mono h89))))
        (by rw [hΓ₅eq]; exact listOK_appendV okY (listOK_single (okA.mono h89))))),
      noDrop_appendV ndU' (noDrop_appendV ndB (noDrop_appendV
        (noDrop_cons (Or.inl tag38) (noDrop_cons (Or.inl tag39) (noDrop_single (Or.inl tagQv))))
        (noDrop_appendV ndY (noDrop_single (Or.inl tagA))))),
      hornOnly_appendV hoU' (hornOnly_appendV hoB (hornOnly_appendV
        (hornOnly_cons (Or.inl tag38) (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagQv))))
        (hornOnly_appendV hoY (hornOnly_single (Or.inl tagA))))), ?_, ?_⟩
    · rw [hsh, formulaLen_all hp.isUFormula]; exact hcs
    · rw [hsh, sfQuantSteps, finalCtx_appendV, finalCtx_appendV, finalCtx_appendV, hΓ₅eq, finalCtx_appendV, finalCtx_single, ctxA]
      simp only [← add_assoc]
      exact mem_insert_self'
  · -- exs
    intro n p hp ih m w iw i j y E Γ Q hy ⟨hP, hw, hDi, hDj, hDw⟩
    obtain ⟨yb, _, hyb, rfl⟩ := SubFGraph.exs_iff.mp hy
    have hΓ := hP.2.2.2.2.2.2
    have h8 := hP.h8
    have hq : IsSemitermVec LAct (n + 1) (m + 1) (qVec LAct w) := hw.qVec
    have hsp' : IsSemiformula LAct (m + 1) (subst LAct (qVec LAct w) p) := hp.subst hq
    rw [substs_ex hp.isUFormula] at hDj
    obtain ⟨_, _, hDp⟩ := dossF_exs htbl hW hWd hp hDi
    obtain ⟨_, _, hDp'⟩ := dossF_exs htbl hW hWd hsp' hDj
    have ⟨hAr, hQ, hlr, hli, hlj, hliw, _⟩ := hP
    rw [formulaLen_exs hp.isUFormula] at hAr hQ hlr hli hliw hlj
    rw [substs_ex hp.isUFormula, formulaLen_exs hsp'.isUFormula] at hlj
    set lp := formulaLen LAct p with hlp
    set lp' := formulaLen LAct (subst LAct (qVec LAct w) p) with hlp'
    have hAr1 := hAr 1 le_add_self
    have hQ1 := hQ 1 le_add_self
    have hq1 : qVecIterV LAct w 1 = qVec LAct w := by
      have := qVecIterV_succ (L := LAct) w 0; rwa [zero_add, qVecIterV_zero] at this
    rw [hq1] at hAr1 hQ1
    set S1 := listSum (termLenVec LAct (n + 1) (qVec LAct w)) with hS1
    have hS0 := hP.hS0
    have hE0 := hP.hE0
    have hEn := hP.hEn
    have hEm := hP.hEm
    -- the walk of `qVec w`
    have hEw : 2 * (m + 1) + 2 * (n + 1) + 2 * S1 + 8 ≤ E := le_trans (add_le_add (le_refl _) (by norm_num : (8 : V) ≤ 9)) hAr1
    obtain ⟨_, hcu, hVF⟩ := descriptionsAux_ok' htbl hW hWd hq hEw (n + 1) le_rfl
    have htlq : takeLast (qVec LAct w) (n + 1) = qVec LAct w := by
      have := takeLast_len_self (qVec LAct w); rwa [hq.lh] at this
    rw [htlq] at hcu
    obtain ⟨okU, ndU, shU, _⟩ := hVF Γ hΓ
    have hcu' : π₁ (qWalkP Wd m n w) ≤ 2 * S1 := hcu
    have okU' : ListOK tbl E ((8 : ℕ) : V) Γ (π₂ (qWalkP Wd m n w)) := okU
    have ndU' : NoDrop (π₂ (qWalkP Wd m n w)) := ndU
    have hoU' : HornOnly (π₂ (qWalkP Wd m n w)) :=
      hornOnly_descriptionsAux hWd hq (fun i hi ↦ by have := hornOnly_describeT hWd (m + 1) _ (hq.nth hi); rwa [describeT] at this) (n + 1) le_rfl
    have hshU : shiftsV (π₂ (qWalkP Wd m n w)) = π₁ (qWalkP Wd m n w) := shU
    have hDu : DossV Wd (finalCtx Γ (π₂ (qWalkP Wd m n w))) (m + 1) (n + 1) (qVec LAct w) (n + 1) 0 := dossV_of_walk ndU
    set cu := π₁ (qWalkP Wd m n w) with hcu_def
    set Lu := π₂ (qWalkP Wd m n w) with hLu_def
    have hcuQ : cu ≤ 2 * Q := le_trans hcu' (mul_le_mul_of_nonneg_left hQ1 zero_le)
    have hΓ₁ : IsFormulaSet LAct (finalCtx Γ Lu) := finalCtx_isFormulaSet 8 htbl hΓ okU'
    -- transports through the walk
    have hDp₁ : DossF Wd (finalCtx Γ Lu) (n + 1) p (i + cu + 1) := by
      have := dossF_transport ndU' hDp; rwa [hshU, show i + 1 + cu = i + cu + 1 by ring] at this
    have hDp₁' : DossF Wd (finalCtx Γ Lu) (m + 1) (subst LAct (qVec LAct w) p) (j + cu + 1) := by
      have := dossF_transport ndU' hDp'; rwa [hshU, show j + 1 + cu = j + cu + 1 by ring] at this
    have hDw₁ : DossV Wd (finalCtx Γ Lu) m n w n (iw + cu) := by have := dossV_transport ndU' hDw; rwa [hshU] at this
    have hDi₁ : DossF Wd (finalCtx Γ Lu) n (^∃ p) (i + cu) := by have := dossF_transport ndU' hDi; rwa [hshU] at this
    have hDj₁ : DossF Wd (finalCtx Γ Lu) m (^∃ (subst LAct (qVec LAct w) p)) (j + cu) := by
      have := dossF_transport ndU' hDj; rwa [hshU] at this
    obtain ⟨hadjU, _, hDz, hDtail⟩ := dossV_succ htbl hW hWd hq le_rfl hDu
    have h0 : (qVec LAct w).[(n + 1) - (n + 1)] = ^#0 := by rw [tsub_self, qVec, nth_adjoin_zero]
    rw [h0, descCountT_bvar, zero_add, show (1 : V) + 1 = 2 by norm_num] at hadjU
    rw [h0, descCountT_bvar, zero_add, show (1 : V) + 1 = 2 by norm_num] at hDtail
    rw [h0, zero_add] at hDz
    obtain ⟨hbz, _⟩ := dossT_bvar htbl hW hWd hDz
    rw [cTV_zero] at hbz
    have hDtail' : DossV Wd (finalCtx Γ Lu) (m + 1) n (termBShiftVec LAct n w) n 2 := by
      unfold DossV at hDtail ⊢
      rwa [← descriptionsAux_qVec_tail Wd (m + 1) hw n le_rfl]
    -- the mode-`1` pass of `w` against the tail of `qVec w`
    have hPreB : SubPre (2 * listSum (termLenVec LAct n (takeLast w n)) + 1)
        (2 * listSum (termLenVec LAct n (takeLast (subImgVec w 1 n w) n)) + 1) m (iw + cu) 2 E (finalCtx Γ Lu) := by
      have htlw : takeLast w n = w := by have := takeLast_len_self w; rwa [hw.lh] at this
      have htlb : takeLast (termBShiftVec LAct n w) n = termBShiftVec LAct n w := by
        have := takeLast_len_self (termBShiftVec LAct n w); rwa [hw.termBShiftVec.lh] at this
      rw [subImgVec_one, htlw, htlb]
      have hSb : listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1 = S1 := by rw [hS1, listSum_termLenVec_qVec hw]; ring
      refine ⟨?_, ?_, ?_, hΓ₁⟩
      · calc 2 * m + (2 * listSum (termLenVec LAct n w) + 1) + 8 ≤ 2 * m + (2 * listSum (termLenVec LAct n w) + 1) + 8 + 2 * n := le_self_add
          _ = 2 * m + 2 * n + 2 * listSum (termLenVec LAct n w) + 9 := by ring
          _ ≤ E := hE0
      · calc iw + cu + (2 * listSum (termLenVec LAct n w) + 1) + 1 ≤ iw + 2 * Q + (2 * Q + 1) + 1 :=
              add_le_add (add_le_add (add_le_add (le_refl iw) hcuQ) (add_le_add (mul_le_mul_of_nonneg_left hS0 zero_le) (le_refl 1))) (le_refl 1)
          _ ≤ iw + 2 * Q + (2 * Q + 1) + 1 + 2 * Q * lp := le_self_add
          _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
          _ ≤ E := hliw
      · calc 2 + (2 * listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1) + 1
            = 2 * (listSum (termLenVec LAct n (termBShiftVec LAct n w)) + 1) + 2 := by ring
          _ = 2 * S1 + 2 := by rw [hSb]
          _ ≤ 2 * S1 + 2 + (2 * (m + 1) + 2 * (n + 1) + 7) := le_self_add
          _ = 2 * (m + 1) + 2 * (n + 1) + 2 * S1 + 9 := by ring
          _ ≤ E := hAr1
    have hDtail'' : DossV Wd (finalCtx Γ Lu) (subAr m 1 m) n (subImgVec w 1 n w) n 2 := by
      rw [subAr_one, subImgVec_one]; exact hDtail'
    have hresB := subVGraph_ok htbl hC hWd hWp w (iw + cu) m 1 m (k := n) (v := w) hw le_rfl (iw + cu) 2 _ E (finalCtx Γ Lu)
      (subV_graph (W := W) (w := w) (iw := iw + cu) (m := m) (fun h ↦ absurd h _root_.one_ne_zero) hw le_rfl) hEn hPreB
      (fun h ↦ absurd h _root_.one_ne_zero) hDw₁ hDtail''
    obtain ⟨okB, hoB, hfB⟩ := hresB.2 (by norm_num)
    obtain ⟨ndB, shB⟩ := subVGraph_noDrop_shifts hWp (n := m) (m := m) (w := w) (fun h ↦ absurd h _root_.one_ne_zero) hw n le_rfl _ _ _
      (subV_graph (W := W) (w := w) (iw := iw + cu) (m := m) (fun h ↦ absurd h _root_.one_ne_zero) hw le_rfl)
    set Lb := subV W w (iw + cu) m 1 m n w n (iw + cu) 2 with hLb_def
    have hsub₂ : finalCtx Γ Lu ⊆ finalCtx (finalCtx Γ Lu) Lb := subset_finalCtx_of_shiftsV_zero ndB shB
    have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ Lu) Lb) := finalCtx_isFormulaSet 9 htbl hΓ₁ okB
    have hEiwcu : termLen LAct (vRef (iw + cu) n) ≤ E :=
      hP.hEvRef (c := iw + cu) (by rw [formulaLen_exs hp.isUFormula]; exact add_le_add (le_refl iw) (le_trans hcuQ (le_mul_of_one_le_right zero_le le_add_self)))
    -- rows 38/39 on `w`, then `qVecCert`
    have htv : neg LAct (tvPiFact (cTV n) (cTV m) (vRef (iw + cu) n)) ∈ finalCtx (finalCtx Γ Lu) Lb :=
      hsub₂ (dossV_tvPi htbl hW hWd hw le_rfl hDw₁)
    have e38 : mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n] = mkStep walkPieces 38 ?[cTV n, cTV m, vRef (iw + cu) n] := by
      rw [hWp, mkStep_certPieces_38]
    have e39 : mkStep W 39 ?[cTV n, vRef (iw + cu) n] = mkStep walkPieces 39 ?[cTV n, vRef (iw + cu) n] := by
      rw [hWp, mkStep_certPieces_39]
    obtain ⟨ok38, tag38, ctx38⟩ := ok_isUTermVecOfSemitermVecLAct htbl hW rfl hΓ₂ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEm) (isSemiterm_vRef _ _) hEiwcu htv
    rw [← e38] at ok38 tag38 ctx38
    have hΓ₃ := isFormulaSet_ctxAfter 8 htbl ok38
    obtain ⟨ok39, tag39, ctx39⟩ := ok_isUTermVecSigmaPiLAct htbl hW rfl hΓ₃ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (isSemiterm_vRef _ _) hEiwcu (by rw [ctx38]; exact mem_insert_self')
    rw [← e39] at ok39 tag39 ctx39
    have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok39
    have hlift : ∀ x, x ∈ finalCtx (finalCtx Γ Lu) Lb →
        x ∈ ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
          (mkStep W 39 ?[cTV n, vRef (iw + cu) n]) := by
      intro x hx; rw [ctx39, ctx38]; exact mem_insert_of_mem' (mem_insert_of_mem' hx)
    have hE3 : (3 : V) ≤ E := le_trans (by norm_num) h8
    have hE2 : termLen LAct (vRef 2 n) ≤ E := by
      by_cases hn : n = 0
      · rw [hn, vRef_zero]; exact E_zero_term h8
      · rw [vRef_of_ne hn]; exact termLen_fvar_le hE3
    obtain ⟨okQv, tagQv, ctxQv⟩ := cok_qVecCert htbl hC hWp hΓ₄ (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn) (isSemiterm_vRef _ _) hEiwcu
      (by simp) (termLen_fvar_le (le_trans (by norm_num) hE3)) (isSemiterm_vRef _ _) hE2 (by simp) (termLen_fvar_le (le_trans (by norm_num) hE3))
      (by rw [ctx39]; exact mem_insert_self') (hlift _ hfB) (hlift _ (hsub₂ hbz)) (hlift _ (hsub₂ hadjU))
    have hΓ₅ := isFormulaSet_ctxAfter 8 htbl okQv
    have hlift5 : ∀ x, x ∈ finalCtx (finalCtx Γ Lu) Lb →
        x ∈ ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
          (mkStep W 39 ?[cTV n, vRef (iw + cu) n])) (mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]) :=
      fun x hx ↦ by rw [ctxQv]; exact mem_insert_of_mem' (hlift x hx)
    set Γ₅ := ctxAfter (ctxAfter (ctxAfter (finalCtx (finalCtx Γ Lu) Lb) (mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n]))
      (mkStep W 39 ?[cTV n, vRef (iw + cu) n])) (mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]) with hΓ₅def
    have hqv₅ : neg LAct (qVecFact (^&0) (vRef (iw + cu) n)) ∈ Γ₅ := by rw [ctxQv]; exact mem_insert_self'
    -- the body at `(n + 1, m + 1, qVec w, 0, i + cu + 1, j + cu + 1)`
    have hDp₅ : DossF Wd Γ₅ (n + 1) p (i + cu + 1) := (hDp₁.mono hsub₂).mono hlift5
    have hDp₅' : DossF Wd Γ₅ (m + 1) (subst LAct (qVec LAct w) p) (j + cu + 1) := (hDp₁'.mono hsub₂).mono hlift5
    have hDu₅ : DossV Wd Γ₅ (m + 1) (n + 1) (qVec LAct w) (n + 1) 0 := (hDu.mono hsub₂).mono hlift5
    have hPreBody : SubFPre E Q (n + 1) (m + 1) (qVec LAct w) p (i + cu + 1) (j + cu + 1) 0 Γ₅ :=
      ⟨fun e he ↦ by
          rw [qVecIterV_qVec, show m + 1 + e = m + (e + 1) by ring, show n + 1 + e = n + (e + 1) by ring]; exact hAr (e + 1) (add_le_add he (le_refl 1)),
       fun e he ↦ by
          rw [qVecIterV_qVec, show n + 1 + e = n + (e + 1) by ring]; exact hQ (e + 1) (add_le_add he (le_refl 1)),
       le_trans (le_of_eq (by ring)) hlr,
       calc i + cu + 1 + 2 * lp * (Q + 1) + 1 ≤ i + 2 * Q + 1 + 2 * lp * (Q + 1) + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (le_refl i) hcuQ) (le_refl 1)) (le_refl _)) (le_refl 1)
         _ ≤ i + 2 * Q + 1 + 2 * lp * (Q + 1) + 1 + 1 := le_self_add
         _ = i + 2 * (lp + 1) * (Q + 1) + 1 := by ring
         _ ≤ E := hli,
       calc j + cu + 1 + 2 * lp' + 2 * Q * lp + 1 ≤ j + 2 * Q + 1 + 2 * lp' + 2 * Q * lp + 1 :=
            add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (le_refl j) hcuQ) (le_refl 1)) (le_refl _)) (le_refl _)) (le_refl 1)
         _ ≤ j + 2 * Q + 1 + 2 * lp' + 2 * Q * lp + 1 + 1 := le_self_add
         _ = j + 2 * (lp' + 1) + 2 * Q * (lp + 1) + 1 := by ring
         _ ≤ E := hlj,
       calc 0 + 2 * Q * (lp + 1) + 2 = 2 * Q * (lp + 1) + 2 := by ring
         _ ≤ 2 * Q * (lp + 1) + 2 + (iw + 2 * Q) := le_self_add
         _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
         _ ≤ E := hliw,
       hΓ₅⟩
    obtain ⟨okY, ndY, hoY, shY, fY⟩ := ih (m + 1) (qVec LAct w) 0 (i + cu + 1) (j + cu + 1) yb E Γ₅ Q hyb ⟨hPreBody, hq, hDp₅, hDp₅', hDu₅⟩
    set sb := shiftsV yb with hsb
    rw [zero_add, vRef_of_ne (succ_ne_zero' n)] at fY
    have hΓ₆ : IsFormulaSet LAct (finalCtx Γ₅ yb) := finalCtx_isFormulaSet 9 htbl hΓ₅ okY
    -- the facts at the final offsets
    have hDi₆ : DossF Wd (finalCtx Γ₅ yb) n (^∃ p) (i + cu + sb) := dossF_transport ndY ((hDi₁.mono hsub₂).mono hlift5)
    have hDj₆ : DossF Wd (finalCtx Γ₅ yb) m (^∃ (subst LAct (qVec LAct w) p)) (j + cu + sb) :=
      dossF_transport ndY ((hDj₁.mono hsub₂).mono hlift5)
    obtain ⟨hExs₆, _, hDp₆⟩ := dossF_exs htbl hW hWd hp hDi₆
    obtain ⟨hExs₆', _, _⟩ := dossF_exs htbl hW hWd hsp' hDj₆
    have hpi₆ := dossF_pi htbl hW hWd hp hDp₆
    have hqv₆ := qVecFact_transport ndY hqv₅
    rw [zero_add] at hqv₆
    -- the witness lengths
    have hcs : cu + sb ≤ 2 * Q * (lp + 1) := le_trans (add_le_add hcuQ shY) (le_of_eq (by ring))
    have hcs1 : cu + 1 + sb ≤ 2 * (lp + 1) * (Q + 1) :=
      calc cu + 1 + sb ≤ 2 * Q + 1 + 2 * Q * lp := add_le_add (add_le_add hcuQ (le_refl 1)) shY
        _ ≤ 2 * Q + 1 + 2 * Q * lp + (2 * lp + 1) := le_self_add
        _ = 2 * (lp + 1) * (Q + 1) := by ring
    have hcs1' : cu + 1 + sb ≤ 2 * (lp' + 1) + 2 * Q * (lp + 1) :=
      calc cu + 1 + sb ≤ 2 * Q + 1 + 2 * Q * lp := add_le_add (add_le_add hcuQ (le_refl 1)) shY
        _ ≤ 2 * Q + 1 + 2 * Q * lp + (2 * lp' + 1) := le_self_add
        _ = 2 * (lp' + 1) + 2 * Q * (lp + 1) := by ring
    have hcs' : cu + sb ≤ 2 * (lp + 1) * (Q + 1) :=
      le_trans hcs (le_trans (le_of_eq (show 2 * Q * (lp + 1) = 2 * (lp + 1) * Q by ring)) (mul_le_mul_of_nonneg_left le_self_add zero_le))
    have hlj' : j + (2 * (lp' + 1) + 2 * Q * (lp + 1)) + 1 ≤ E := le_trans (le_of_eq (by ring)) hlj
    have hsbE : sb + 1 ≤ E :=
      calc sb + 1 ≤ 2 * Q * lp + 1 := add_le_add shY (le_refl 1)
        _ ≤ 2 * Q * lp + 1 + (2 * Q + 1 + iw + 2 * Q) := le_self_add
        _ = iw + 2 * Q * (lp + 1 + 1) + 2 := by ring
        _ ≤ E := hliw
    have hpi₆' : neg LAct (piFact (cTV n ^+ 𝟏) (^&(i + cu + 1 + sb))) ∈ finalCtx Γ₅ yb := by
      rw [show i + cu + 1 + sb = i + cu + sb + 1 by ring, ← cTV_succ]; exact hpi₆
    obtain ⟨okA, tagA, ctxA⟩ := cok_substsExsCert htbl hC hWp hΓ₆ (isSemiterm_vRef _ _)
      (hP.hEvRef (c := iw + cu + sb) (by rw [formulaLen_exs hp.isUFormula, add_assoc]; exact add_le_add (le_refl iw) hcs))
      (cTV_semiterm_LAct 0 _) (termLen_cTV_le hEn)
      (by simp) (termLen_fvar_le (by rw [show i + cu + 1 + sb + 1 = i + (cu + 1 + sb) + 1 by ring]; exact fvar_le_of hli hcs1))
      (by simp) (termLen_fvar_le (by rw [show i + cu + sb + 1 = i + (cu + sb) + 1 by ring]; exact fvar_le_of hli hcs'))
      (by simp) (termLen_fvar_le hsbE)
      (by simp) (termLen_fvar_le (by
        rw [show j + cu + 1 + sb + 1 = j + (cu + 1 + sb) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) hcs1') (le_refl 1)) hlj'))
      (by simp) (termLen_fvar_le (by
        rw [show j + cu + sb + 1 = j + (cu + sb) + 1 by ring]; exact le_trans (add_le_add (add_le_add (le_refl j) (le_trans hcs (le_trans (le_of_eq (by ring)) le_add_self))) (le_refl 1)) hlj'))
      hpi₆'
      (by rw [show i + cu + 1 + sb = i + cu + sb + 1 by ring]; exact hExs₆)
      hqv₆
      fY
      (by rw [show j + cu + 1 + sb = j + cu + sb + 1 by ring]; exact hExs₆')
    have hsh : shiftsV (sfQuantSteps W 164 n m iw i j cu Lu Lb sb yb) = cu + sb := by
      rw [sfQuantSteps, shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, hshU, shB,
        shiftsV_cons_tag0 tag38, shiftsV_cons_tag0 tag39, shiftsV_single_tag0 tagQv, shiftsV_single_tag0 tagA]
      ring
    have hΓ₅eq : finalCtx (finalCtx (finalCtx Γ Lu) Lb)
        ?[mkStep W 38 ?[cTV n, cTV m, vRef (iw + cu) n], mkStep W 39 ?[cTV n, vRef (iw + cu) n],
          mkStep W 176 ?[cTV n, vRef (iw + cu) n, ^&1, vRef 2 n, ^&0]] = Γ₅ := by
      rw [finalCtx_cons, finalCtx_cons, finalCtx_single]
    refine ⟨listOK_appendV (okU'.mono h89) (listOK_appendV okB (listOK_appendV
        (listOK_cons (ok38.mono h89) (listOK_cons (ok39.mono h89) (listOK_single (okQv.mono h89))))
        (by rw [hΓ₅eq]; exact listOK_appendV okY (listOK_single (okA.mono h89))))),
      noDrop_appendV ndU' (noDrop_appendV ndB (noDrop_appendV
        (noDrop_cons (Or.inl tag38) (noDrop_cons (Or.inl tag39) (noDrop_single (Or.inl tagQv))))
        (noDrop_appendV ndY (noDrop_single (Or.inl tagA))))),
      hornOnly_appendV hoU' (hornOnly_appendV hoB (hornOnly_appendV
        (hornOnly_cons (Or.inl tag38) (hornOnly_cons (Or.inl tag39) (hornOnly_single (Or.inl tagQv))))
        (hornOnly_appendV hoY (hornOnly_single (Or.inl tagA))))), ?_, ?_⟩
    · rw [hsh, formulaLen_exs hp.isUFormula]; exact hcs
    · rw [hsh, sfQuantSteps, finalCtx_appendV, finalCtx_appendV, finalCtx_appendV, hΓ₅eq, finalCtx_appendV, finalCtx_single, ctxA]
      simp only [← add_assoc]
      exact mem_insert_self'

/-- `HornOnly` lists are size-disciplined at any `Q D` (no elimination, split or cut steps). -/
lemma sizeOK_of_hornOnly {Q D S : V} (h : HornOnly S) : SizeOK Q D S := fun i hi ↦ by
  rcases h i hi with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- **`certSubst` is applicable and certifies `substFact &j' ⟨w⟩' &i'`** (the Part-5 shape): at cap `9`, `NoDrop'`
(indeed `NoDrop` and Horn-only), `shiftsV ≤ 2Q·|r|` (one `qVec` walk of sum `≤ Q` per quantifier), `len ≤ sfK L Q · |r|`
(`L` a bound on the walks of the iterated `qVec` vectors), and the root fact at the moved offsets. -/
theorem certSubst_ok {tbl N Wd W n m w iw r i j E Γ Q L : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hw : IsSemitermVec LAct n m w) (hr : IsSemiformula LAct n r)
    (hP : SubFPre E Q n m w r i j iw Γ)
    (hL : ∀ e ≤ formulaLen LAct r, len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) ≤ L)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ m (subst LAct w r) j) (hDw : DossV Wd Γ m n w n iw) :
    ListOK tbl E ((9 : ℕ) : V) Γ (certSubst W Wd n m w iw r i j) ∧ NoDrop' (certSubst W Wd n m w iw r i j) ∧
    HornOnly (certSubst W Wd n m w iw r i j) ∧
    shiftsV (certSubst W Wd n m w iw r i j) ≤ 2 * Q * formulaLen LAct r ∧
    len (certSubst W Wd n m w iw r i j) ≤ sfK L Q * formulaLen LAct r ∧
    neg LAct (substFact (^&(j + shiftsV (certSubst W Wd n m w iw r i j)))
      (vRef (iw + shiftsV (certSubst W Wd n m w iw r i j)) n)
      (^&(i + shiftsV (certSubst W Wd n m w iw r i j)))) ∈ finalCtx Γ (certSubst W Wd n m w iw r i j) := by
  obtain ⟨hok, hnd, hho, hsh, hf⟩ :=
    subFGraph_ok htbl hC hWd hWp hr m w iw i j _ E Γ Q (certSubst_graph hw hr) ⟨hP, hw, hDi, hDj, hDw⟩
  have hlen := len_subFGraph_le W Wd hw (formulaLen LAct r) L Q hP.2.1 hL hr 0 (by rw [zero_add])
    (by rw [add_zero]) i j iw (certSubst W Wd n m w iw r i j) (by rw [add_zero, qVecIterV_zero]; exact certSubst_graph hw hr)
  exact ⟨hok, hnd.noDrop', hho, hsh, hlen, hf⟩

/-- **The cost of `certSubst`**: `sfK L Q · |r|` Horn-only steps at cap `9` — `Frag1`'s `costSum_le_of_sizeOK`
at `Q = D = 0` (no size-carrying step). -/
theorem costSum_certSubst_le {tbl N B Wd W n m w iw r i j E Γ Q L : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hBt : ∀ a < len tbl, formulaLen LAct (rowB tbl.[a]) ≤ B)
    (hw : IsSemitermVec LAct n m w) (hr : IsSemiformula LAct n r)
    (hP : SubFPre E Q n m w r i j iw Γ)
    (hL : ∀ e ≤ formulaLen LAct r, len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) ≤ L)
    (hDi : DossF Wd Γ n r i) (hDj : DossF Wd Γ m (subst LAct w r) j) (hDw : DossV Wd Γ m n w n iw) :
    costSum N E Γ (certSubst W Wd n m w iw r i j) ≤
      sfK L Q * formulaLen LAct r * (costK N E B 9 0 0 +
        (3 * ((9 : ℕ) : V) + 11) * (ctxBoundG (growK B E 0) Γ (sfK L Q * formulaLen LAct r) +
          (fvOccS LAct Γ + sfK L Q * formulaLen LAct r * growK B E 0))) := by
  have hE1 : (1 : V) ≤ E := le_trans (by norm_num) hP.h8
  obtain ⟨hok, _, hho, _, hl, _⟩ := certSubst_ok htbl hC hWd hWp hw hr hP hL hDi hDj hDw
  refine le_trans (costSum_le_of_sizeOK 9 hE1 htbl hBt hok (sizeOK_of_hornOnly (Q := 0) (D := 0) hho)) ?_
  refine mul_le_mul hl ?_ zero_le zero_le
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (ctxBoundG_mono_len hl)
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl zero_le))) zero_le)

end subFOK

/-! ## Part 6.6 — `certFree`: the free instance `free p = substs1 &0 (shift p)` as `certSubst` at `⟨&0⟩`

`certFree W Wd p ip isp ifp` (`p` with one bound variable at `&ip`, `shift p` at `&isp`, `free p` at `&ifp`):
the walk of the singleton vector `fvec = ⟨&0⟩` (two eigenvariables: the term `&0` at `&1`, the vector at `&0`),
then `certSubst` of `shift p` by `fvec` (shifts `s`), then the shift-free `certShift` of `p`, then the rows
`substsSubsts1 [sp, t, w, fp]` (`adjFact w t 𝟎 → substFact fp w sp → substs1Fact fp t sp`) and
`freeCert [p, t, sp, fp]` (`fvarFact t 𝟎 → shiftFact sp p → substs1Fact fp t sp → freeFact fp p`). -/

section certFree

/-- The singleton substitution vector `⟨&0⟩`. -/
noncomputable def fvec : V := ?[^&0]

lemma isSemitermVec_fvec : IsSemitermVec LAct 1 0 (fvec : V) := by
  unfold fvec
  have := IsSemitermVec.adjoin (L := LAct) (IsSemitermVec.nil (L := LAct) (V := V) 0) (t := ^&0) (by simp)
  rwa [zero_add] at this

lemma listSum_termLenVec_fvec : listSum (termLenVec LAct 1 (fvec : V)) = 1 := by
  unfold fvec
  have := termLenVec_cons (L := LAct) (k := (0 : V)) (t := ^&0) (ts := 0) (by simp) (by simp)
  rw [zero_add] at this
  rw [this, listSum_adjoin, termLen_fvar, termLenVec_nil, listSum_nil]; simp

/-- The walk of `fvec` at arity `0`. -/
noncomputable def freeWalk (Wd : V) : V := descriptionsAux Wd 0 (descTVec Wd 0 1 fvec) 1
/-- Its eigenvariable count (`= 2`). -/
noncomputable def freeCw (Wd : V) : V := π₁ (freeWalk Wd)
/-- The shift count of the substitution pass. -/
noncomputable def freeS (W Wd p isp ifp : V) : V :=
  shiftsV (certSubst W Wd 1 0 fvec 0 (shift LAct p) (isp + freeCw Wd) (ifp + freeCw Wd))

noncomputable def certFree (W Wd p ip isp ifp : V) : V :=
  appendV (π₂ (freeWalk Wd))
    (appendV (certSubst W Wd 1 0 fvec 0 (shift LAct p) (isp + freeCw Wd) (ifp + freeCw Wd))
      (appendV (certShift W 1 p (ip + freeCw Wd + freeS W Wd p isp ifp) (isp + freeCw Wd + freeS W Wd p isp ifp))
        ?[mkStep W 166 ?[^&(isp + freeCw Wd + freeS W Wd p isp ifp), ^&(freeS W Wd p isp ifp + 1),
            ^&(freeS W Wd p isp ifp), ^&(ifp + freeCw Wd + freeS W Wd p isp ifp)],
          mkStep W 165 ?[^&(ip + freeCw Wd + freeS W Wd p isp ifp), ^&(freeS W Wd p isp ifp + 1),
            ^&(isp + freeCw Wd + freeS W Wd p isp ifp), ^&(ifp + freeCw Wd + freeS W Wd p isp ifp)]]))

/- NOTE: no `DefinableFunction` instance for `freeS`/`certFree` — `certSubst` is 9-ary and the `definability`
composition rules stop below that arity (the 6-ary-wrapper trap); a consumer that needs `certFree` inside a
blueprint ∃-wraps `SubFGraph` (as `certSubstDef` does) instead of composing the function. -/

lemma noDrop_of_hornOnly {S : V} (h : HornOnly S) : NoDrop S := fun i hi ↦ by
  rcases h i hi with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

set_option maxHeartbeats 4000000 in
/-- **`certFree` is applicable and certifies `freeFact &fp' &p'`** at the moved offsets (`shiftsV = freeCw + freeS
≤ 2 + 2Q·|shift p|`): cap `9`, Horn-only, `len ≤ 14 + sfK L Q·|shift p| + 12|p| + 2`. The caps are those of
`certSubst` on `shift p` by `fvec` at the offsets `isp + 2`, `ifp + 2` (`SubFPre`, with `|subst fvec (shift p)| =
|free p|` by definition), the walks' bound `L`, and the shift pass's caps after the moves. -/
theorem certFree_ok {tbl N Wd W p ip isp ifp E Γ Q L : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hp : IsSemiformula LAct 1 p)
    (hP : SubFPre E Q 1 0 fvec (shift LAct p) (isp + 2) (ifp + 2) 0 Γ)
    (hL : ∀ e ≤ formulaLen LAct (shift LAct p), len (π₂ (qWalkP Wd (0 + e) (1 + e) (qVecIterV LAct fvec e))) ≤ L)
    (hEp : 2 * 1 + 2 * formulaLen LAct p + 8 ≤ E)
    (hEip : ip + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 2 * formulaLen LAct p + 1 ≤ E)
    (hEisp : isp + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 2 * formulaLen LAct p + 1 ≤ E)
    (hDp : DossF Wd Γ 1 p ip) (hDsp : DossF Wd Γ 1 (shift LAct p) isp) (hDfp : DossF Wd Γ 0 (free LAct p) ifp) :
    ListOK tbl E ((9 : ℕ) : V) Γ (certFree W Wd p ip isp ifp) ∧ NoDrop' (certFree W Wd p ip isp ifp) ∧
    HornOnly (certFree W Wd p ip isp ifp) ∧
    shiftsV (certFree W Wd p ip isp ifp) = freeCw Wd + freeS W Wd p isp ifp ∧
    freeCw Wd + freeS W Wd p isp ifp ≤ 2 + 2 * Q * formulaLen LAct (shift LAct p) ∧
    len (certFree W Wd p ip isp ifp) ≤ 14 + sfK L Q * formulaLen LAct (shift LAct p) + 12 * formulaLen LAct p + 2 ∧
    neg LAct (freeFact (^&(ifp + shiftsV (certFree W Wd p ip isp ifp))) (^&(ip + shiftsV (certFree W Wd p ip isp ifp)))) ∈
      finalCtx Γ (certFree W Wd p ip isp ifp) := by
  have hW : WalkTable tbl := hC.walkTable
  have hΓ : IsFormulaSet LAct Γ := hP.2.2.2.2.2.2
  have hw : IsSemitermVec LAct 1 0 (fvec : V) := isSemitermVec_fvec
  have hsp : IsSemiformula LAct 1 (shift LAct p) := hp.shift
  have hS1 : listSum (termLenVec LAct 1 (fvec : V)) = 1 := listSum_termLenVec_fvec
  have htl : takeLast (fvec : V) 1 = fvec := by have := takeLast_len_self (fvec : V); rwa [hw.lh] at this
  -- the walk of `fvec`
  have hEw : 2 * 0 + 2 * 1 + 2 * listSum (termLenVec LAct 1 (fvec : V)) + 8 ≤ E :=
    le_trans (add_le_add (le_refl _) (by norm_num : (8 : V) ≤ 9)) hP.hE0
  obtain ⟨_, hcu, hVF⟩ := descriptionsAux_ok' htbl hW hWd hw hEw 1 le_rfl
  rw [htl, hS1] at hcu
  obtain ⟨okU, ndU, shU, _⟩ := hVF Γ hΓ
  have hDu : DossV Wd (finalCtx Γ (π₂ (freeWalk Wd))) 0 1 fvec 1 0 := dossV_of_walk ndU
  have hoU : HornOnly (π₂ (freeWalk Wd)) :=
    hornOnly_descriptionsAux hWd hw (fun i hi ↦ by have := hornOnly_describeT hWd 0 _ (hw.nth hi); rwa [describeT] at this) 1 le_rfl
  obtain ⟨_, hlU⟩ := len_descriptionsAux_le hw (fun i hi ↦ len_describeT_le Wd 0 _ (hw.nth hi)) 1 le_rfl
  rw [htl, hS1] at hlU
  set cw := freeCw Wd with hcw_def
  set Lu := π₂ (freeWalk Wd) with hLu_def
  have hcu' : cw ≤ 2 := by rw [hcw_def, freeCw]; exact le_trans hcu (le_of_eq (mul_one 2))
  have okU' : ListOK tbl E ((8 : ℕ) : V) Γ Lu := okU
  have ndU' : NoDrop Lu := ndU
  have hshU : shiftsV Lu = cw := shU
  have hlU' : len Lu ≤ 14 := by
    have : len Lu + 2 ≤ 14 + 2 := le_trans hlU (le_of_eq (by norm_num))
    exact le_of_add_le_add_right this
  have hΓ₁ : IsFormulaSet LAct (finalCtx Γ Lu) := finalCtx_isFormulaSet 8 htbl hΓ okU'
  have hDp₁ : DossF Wd (finalCtx Γ Lu) 1 p (ip + cw) := by have := dossF_transport ndU' hDp; rwa [hshU] at this
  have hDsp₁ : DossF Wd (finalCtx Γ Lu) 1 (shift LAct p) (isp + cw) := by
    have := dossF_transport ndU' hDsp; rwa [hshU] at this
  have hDfp₁ : DossF Wd (finalCtx Γ Lu) 0 (subst LAct fvec (shift LAct p)) (ifp + cw) := by
    have := dossF_transport ndU' hDfp; rw [hshU] at this; exact this
  -- the substitution pass of `shift p` by `fvec`
  have hP₁ : SubFPre E Q 1 0 fvec (shift LAct p) (isp + cw) (ifp + cw) 0 (finalCtx Γ Lu) :=
    ⟨hP.1, hP.2.1, hP.2.2.1,
      le_trans (add_le_add (add_le_add (add_le_add (le_refl isp) hcu') (le_refl _)) (le_refl 1)) hP.2.2.2.1,
      le_trans (add_le_add (add_le_add (add_le_add (add_le_add (le_refl ifp) hcu') (le_refl _)) (le_refl _)) (le_refl 1)) hP.2.2.2.2.1,
      hP.2.2.2.2.2.1, hΓ₁⟩
  obtain ⟨okS, _, hoS, hshS, hlenS, hfS⟩ := certSubst_ok htbl hC hWd hWp hw hsp hP₁ hL hDsp₁ hDfp₁ hDu
  set Ls := certSubst W Wd 1 0 fvec 0 (shift LAct p) (isp + cw) (ifp + cw) with hLs_def
  set s := freeS W Wd p isp ifp with hs_def
  have hs : shiftsV Ls = s := by rw [hs_def, freeS]
  rw [hs] at hshS hfS
  have ndS : NoDrop Ls := noDrop_of_hornOnly hoS
  have hΓ₂ : IsFormulaSet LAct (finalCtx (finalCtx Γ Lu) Ls) := finalCtx_isFormulaSet 9 htbl hΓ₁ okS
  have hDp₂ : DossF Wd (finalCtx (finalCtx Γ Lu) Ls) 1 p (ip + cw + s) := by
    have := dossF_transport ndS hDp₁; rwa [hs] at this
  have hDsp₂ : DossF Wd (finalCtx (finalCtx Γ Lu) Ls) 1 (shift LAct p) (isp + cw + s) := by
    have := dossF_transport ndS hDsp₁; rwa [hs] at this
  have hDu₂ : DossV Wd (finalCtx (finalCtx Γ Lu) Ls) 0 1 fvec (0 + 1) s := by
    have := dossV_transport ndS hDu; rw [hs, zero_add] at this; rw [zero_add]; exact this
  -- the shift pass of `p`
  have hEi : ip + cw + s + 2 * formulaLen LAct p + 1 ≤ E :=
    le_trans (add_le_add (add_le_add (add_le_add (add_le_add (le_refl ip) hcu') hshS) (le_refl _)) (le_refl 1)) hEip
  have hEj : isp + cw + s + 2 * formulaLen LAct p + 1 ≤ E :=
    le_trans (add_le_add (add_le_add (add_le_add (add_le_add (le_refl isp) hcu') hshS) (le_refl _)) (le_refl 1)) hEisp
  obtain ⟨okSh, ndSh, hoSh, shSh, hfSh⟩ := certShift_ok htbl hC hWd hWp hp hEp hEi hEj hΓ₂ hDp₂ hDsp₂
  set Lsh := certShift W 1 p (ip + cw + s) (isp + cw + s) with hLsh_def
  have hsub₃ : finalCtx (finalCtx Γ Lu) Ls ⊆ finalCtx (finalCtx (finalCtx Γ Lu) Ls) Lsh :=
    subset_finalCtx_of_shiftsV_zero ndSh shSh
  have hΓ₃ : IsFormulaSet LAct (finalCtx (finalCtx (finalCtx Γ Lu) Ls) Lsh) := finalCtx_isFormulaSet 8 htbl hΓ₂ okSh
  have hlSh : len Lsh ≤ 12 * formulaLen LAct p := le_trans le_self_add (len_certShift_le hp)
  -- the facts the two rows read
  have hsubF : neg LAct (substFact (^&(ifp + cw + s)) (^&s) (^&(isp + cw + s))) ∈
      finalCtx (finalCtx (finalCtx Γ Lu) Ls) Lsh := by
    have := hfS; rw [zero_add, vRef_of_ne _root_.one_ne_zero] at this; exact hsub₃ this
  obtain ⟨hadj, _, hDz, _⟩ := dossV_succ htbl hW hWd hw (j := 0) (by rw [zero_add]) hDu₂
  have h0 : (fvec : V).[1 - (0 + 1)] = ^&0 := by rw [zero_add, tsub_self, fvec]; simp
  rw [vRef_zero] at hadj
  rw [h0] at hDz
  obtain ⟨hfz, _⟩ := dossT_fvar htbl hW hWd hDz
  rw [cTV_zero] at hfz
  -- the witness caps
  have hEs1 : s + 1 + 1 ≤ E :=
    calc s + 1 + 1 ≤ 2 * Q * formulaLen LAct (shift LAct p) + 1 + 1 := add_le_add (add_le_add hshS (le_refl 1)) (le_refl 1)
      _ ≤ 2 * Q * formulaLen LAct (shift LAct p) + 1 + 1 + 2 * Q := le_self_add
      _ = 0 + 2 * Q * (formulaLen LAct (shift LAct p) + 1) + 2 := by ring
      _ ≤ E := hP.2.2.2.2.2.1
  have hEs : s + 1 ≤ E := le_trans le_self_add hEs1
  have hEfp : ifp + cw + s + 1 ≤ E :=
    calc ifp + cw + s + 1 ≤ ifp + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 1 :=
          add_le_add (add_le_add (add_le_add (le_refl ifp) hcu') hshS) (le_refl 1)
      _ ≤ ifp + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 1 + 2 * formulaLen LAct (subst LAct fvec (shift LAct p)) := le_self_add
      _ = ifp + 2 + 2 * formulaLen LAct (subst LAct fvec (shift LAct p)) + 2 * Q * formulaLen LAct (shift LAct p) + 1 := by ring
      _ ≤ E := hP.2.2.2.2.1
  have hEsp' : isp + cw + s + 1 ≤ E := le_trans (add_le_add (le_self_add) (le_refl 1)) hEj
  have hEp' : ip + cw + s + 1 ≤ E := le_trans (add_le_add (le_self_add) (le_refl 1)) hEi
  -- row 166
  obtain ⟨ok166, tag166, ctx166⟩ := cok_substsSubsts1 htbl hC hWp hΓ₃ (by simp) (termLen_fvar_le hEsp')
    (by simp) (termLen_fvar_le hEs1) (by simp) (termLen_fvar_le hEs) (by simp) (termLen_fvar_le hEfp)
    (hsub₃ hadj) hsubF
  have hΓ₄ := isFormulaSet_ctxAfter 8 htbl ok166
  -- row 165
  obtain ⟨ok165, tag165, ctx165⟩ := cok_freeCert htbl hC hWp hΓ₄ (by simp) (termLen_fvar_le hEp')
    (by simp) (termLen_fvar_le hEs1) (by simp) (termLen_fvar_le hEsp') (by simp) (termLen_fvar_le hEfp)
    (by rw [ctx166]; exact mem_insert_of_mem' (hsub₃ hfz))
    (by rw [ctx166]; exact mem_insert_of_mem' hfSh)
    (by rw [ctx166]; exact mem_insert_self')
  -- assembly
  have hcf : certFree W Wd p ip isp ifp = appendV Lu (appendV Ls (appendV Lsh
      ?[mkStep W 166 ?[^&(isp + cw + s), ^&(s + 1), ^&s, ^&(ifp + cw + s)],
        mkStep W 165 ?[^&(ip + cw + s), ^&(s + 1), ^&(isp + cw + s), ^&(ifp + cw + s)]])) := by
    rw [certFree]
  have hsh : shiftsV (certFree W Wd p ip isp ifp) = cw + s := by
    rw [hcf, shiftsV_appendV, shiftsV_appendV, shiftsV_appendV, hshU, hs, shSh, shiftsV_cons_tag0 tag166,
      shiftsV_single_tag0 tag165]
    ring
  have hcs : cw + s ≤ 2 + 2 * Q * formulaLen LAct (shift LAct p) := add_le_add hcu' hshS
  refine ⟨?_, ?_, ?_, hsh, hcs, ?_, ?_⟩
  · rw [hcf]
    exact listOK_appendV (okU'.mono h89) (listOK_appendV okS (listOK_appendV (okSh.mono h89)
      (listOK_cons (ok166.mono h89) (listOK_single (ok165.mono h89)))))
  · rw [hcf]
    exact (noDrop_appendV ndU' (noDrop_appendV ndS (noDrop_appendV ndSh
      (noDrop_cons (Or.inl tag166) (noDrop_single (Or.inl tag165)))))).noDrop'
  · rw [hcf]
    exact hornOnly_appendV hoU (hornOnly_appendV hoS (hornOnly_appendV hoSh
      (hornOnly_cons (Or.inl tag166) (hornOnly_single (Or.inl tag165)))))
  · rw [hcf, len_appendV, len_appendV, len_appendV]
    have h2 : len (?[mkStep W 166 ?[^&(isp + cw + s), ^&(s + 1), ^&s, ^&(ifp + cw + s)],
        mkStep W 165 ?[^&(ip + cw + s), ^&(s + 1), ^&(isp + cw + s), ^&(ifp + cw + s)]] : V) = 2 := by
      simp; norm_num
    rw [h2]
    exact le_trans (add_le_add hlU' (add_le_add hlenS (add_le_add hlSh (le_refl 2)))) (le_of_eq (by ring))
  · rw [hsh, hcf, finalCtx_appendV, finalCtx_appendV, finalCtx_appendV, finalCtx_cons, finalCtx_single, ctx165,
      ← add_assoc, ← add_assoc]
    exact mem_insert_self'

/-- **The cost of `certFree`**: `14 + sfK L Q·|shift p| + 12|p| + 2` Horn-only steps at cap `9`
(`Frag1`'s `costSum_le_of_sizeOK` at `Q = D = 0`). -/
theorem costSum_certFree_le {tbl N B Wd W p ip isp ifp E Γ Q L : V} (htbl : TableOK tbl N) (hC : CertTable tbl)
    (hWd : Wd = walkPieces) (hWp : W = certPieces) (hBt : ∀ a < len tbl, formulaLen LAct (rowB tbl.[a]) ≤ B)
    (hp : IsSemiformula LAct 1 p)
    (hP : SubFPre E Q 1 0 fvec (shift LAct p) (isp + 2) (ifp + 2) 0 Γ)
    (hL : ∀ e ≤ formulaLen LAct (shift LAct p), len (π₂ (qWalkP Wd (0 + e) (1 + e) (qVecIterV LAct fvec e))) ≤ L)
    (hEp : 2 * 1 + 2 * formulaLen LAct p + 8 ≤ E)
    (hEip : ip + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 2 * formulaLen LAct p + 1 ≤ E)
    (hEisp : isp + 2 + 2 * Q * formulaLen LAct (shift LAct p) + 2 * formulaLen LAct p + 1 ≤ E)
    (hDp : DossF Wd Γ 1 p ip) (hDsp : DossF Wd Γ 1 (shift LAct p) isp) (hDfp : DossF Wd Γ 0 (free LAct p) ifp) :
    costSum N E Γ (certFree W Wd p ip isp ifp) ≤
      (14 + sfK L Q * formulaLen LAct (shift LAct p) + 12 * formulaLen LAct p + 2) * (costK N E B 9 0 0 +
        (3 * ((9 : ℕ) : V) + 11) *
          (ctxBoundG (growK B E 0) Γ (14 + sfK L Q * formulaLen LAct (shift LAct p) + 12 * formulaLen LAct p + 2) +
            (fvOccS LAct Γ + (14 + sfK L Q * formulaLen LAct (shift LAct p) + 12 * formulaLen LAct p + 2) * growK B E 0))) := by
  have hE1 : (1 : V) ≤ E := le_trans (by norm_num) hP.h8
  obtain ⟨hok, _, hho, _, _, hl, _⟩ := certFree_ok htbl hC hWd hWp hp hP hL hEp hEip hEisp hDp hDsp hDfp
  refine le_trans (costSum_le_of_sizeOK 9 hE1 htbl hBt hok (sizeOK_of_hornOnly (Q := 0) (D := 0) hho)) ?_
  refine mul_le_mul hl ?_ zero_le zero_le
  refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (add_le_add (ctxBoundG_mono_len hl)
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hl zero_le))) zero_le)

end certFree

/-! ## Part 6.7 — The `qVec` iterates of a singleton vector: the caps `certSubst_ok`/`certFree_ok` ask for

`SubFPre` and `hL` bound, for every `e ≤ |r|`, the sum `listSum (termLenVec (n + e) (qVecIterV w e))` and the
length of the walk `qWalkP` of the next iterate. For a vector whose entries are identity bound variables or
CLOSED terms of length `≤ B` (`SubstInv B`, `InstV.lean`) — every singleton `t ∷ 0`, in particular `fvec` at
`B = 1` — the invariant passes through every iterate (`substInv_qVecIterV`), so entry `i` of the iterate of
length `k` has length `≤ k + B` (a bound variable `#i` counts `i + 1`: the sum is QUADRATIC in `e`, not linear —
`Σ_{i<e} (i + 1)` — hence the caps `(n + e)(n + e + B)` and `12(n + e + 1)(n + e + 1 + B) + 2`). The packaged
`subFPre_single`/`qWalkP_single_cap` discharge `certSubst_ok`'s `hP`/`hL` for a singleton vector from `|r|`,
`B` and the offset caps alone. -/

section qVecBounds

/-- Entry-wise `a.[i] ≤ M` gives `Σ a ≤ len a · M`. -/
lemma listSum_le_len_mul {M : V} : ∀ a : V, (∀ i < len a, a.[i] ≤ M) → listSum a ≤ len a * M := by
  intro a
  induction a using adjoin_ISigma1.pi1_succ_induction with
  | hP => definability
  | nil => intro _; simp
  | adjoin x a ih =>
    intro h
    have h0 : x ≤ M := by simpa using h 0 (by simp)
    have hrest : ∀ i < len a, a.[i] ≤ M := fun i hi ↦ by
      simpa using h (i + 1) (by rw [len_adjoin]; simpa using hi)
    rw [listSum_adjoin, len_adjoin, add_mul, one_mul, add_comm (len a * M) M]
    exact add_le_add h0 (ih hrest)

/-- The `SubstInv` invariant passes through every `qVec` iterate. -/
lemma substInv_qVecIterV {B n m w : V} (hw : IsSemitermVec LAct n m w) (h : SubstInv LAct B w) :
    ∀ e, SubstInv LAct B (qVecIterV LAct w e) := by
  intro e
  induction e using ISigma1.pi1_succ_induction with
  | hP => definability
  | zero => simpa using h
  | succ e ih => rw [qVecIterV_succ]; exact substInv_qVec (isSemitermVec_qVecIterV hw e) ih

/-- Under `SubstInv B`, every entry of a vector of length `k` has term length `≤ k + B`, so the sum is
`≤ k · (k + B)`. -/
lemma listSum_termLenVec_le_of_substInv {B k n v : V} (hv : IsSemitermVec LAct k n v) (h : SubstInv LAct B v) :
    listSum (termLenVec LAct k v) ≤ k * (k + B) := by
  have hl : len (termLenVec LAct k v) = k := len_termLenVec hv.isUTerm
  have key : ∀ i < len (termLenVec LAct k v), (termLenVec LAct k v).[i] ≤ k + B := by
    intro i hi
    rw [hl] at hi
    rw [nth_termLenVec hv.isUTerm hi]
    rcases h i (by rw [hv.lh]; exact hi) with hb | ⟨_, hB⟩
    · rw [hb, termLen_bvar]
      exact le_trans (lt_iff_succ_le.mp hi) le_self_add
    · exact le_trans hB le_add_self
  have := listSum_le_len_mul (M := k + B) (termLenVec LAct k v) key
  rwa [hl] at this

/-- **Bound 1**: the sum of the term lengths of the `e`-th `qVec` iterate of a `SubstInv B` vector. -/
lemma listSum_termLenVec_qVecIterV_le {B n m w : V} (hw : IsSemitermVec LAct n m w) (h : SubstInv LAct B w) (e : V) :
    listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) ≤ (n + e) * (n + e + B) :=
  listSum_termLenVec_le_of_substInv (isSemitermVec_qVecIterV hw e) (substInv_qVecIterV hw h e)

/-- **Bound 2**: the length of the walk `qWalkP` of the `(e+1)`-st iterate (what `certSubst` walks under the
`e`-th quantifier): `+ 2 ≤ 12 · (n + e + 1)(n + e + 1 + B) + 4`. -/
lemma len_qWalkP_le {B n m w Wd : V} (hw : IsSemitermVec LAct n m w) (h : SubstInv LAct B w) (e : V) :
    len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) + 2 ≤ 12 * ((n + e + 1) * (n + e + 1 + B)) + 4 := by
  have hv : IsSemitermVec LAct (n + e + 1) (m + e + 1) (qVecIterV LAct w (e + 1)) := by
    have := isSemitermVec_qVecIterV hw (e + 1); rwa [← add_assoc, ← add_assoc] at this
  have hinv : SubstInv LAct B (qVecIterV LAct w (e + 1)) := substInv_qVecIterV hw h (e + 1)
  have htl : takeLast (qVecIterV LAct w (e + 1)) (n + e + 1) = qVecIterV LAct w (e + 1) := by
    rw [← hv.lh]; exact takeLast_len_self _
  obtain ⟨_, hl⟩ := len_descriptionsAux_le hv (fun i hi ↦ len_describeT_le Wd _ _ (hv.nth hi)) (n + e + 1) le_rfl
  rw [htl] at hl
  unfold qWalkP
  rw [← qVecIterV_succ]
  refine le_trans hl ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (listSum_termLenVec_le_of_substInv hv hinv) zero_le) (le_refl _)

/-- The caps for all `e ≤ D`, monotone in `e`: the sum bound. -/
lemma listSum_termLenVec_qVecIterV_cap {B n m w D : V} (hw : IsSemitermVec LAct n m w) (h : SubstInv LAct B w) :
    ∀ e ≤ D, listSum (termLenVec LAct (n + e) (qVecIterV LAct w e)) ≤ (n + D) * (n + D + B) := fun e he ↦
  le_trans (listSum_termLenVec_qVecIterV_le hw h e)
    (mul_le_mul (add_le_add (le_refl n) he) (add_le_add (add_le_add (le_refl n) he) (le_refl B)) zero_le zero_le)

/-- The caps for all `e ≤ D`, monotone in `e`: the walk-length bound. -/
lemma len_qWalkP_cap {B n m w D Wd : V} (hw : IsSemitermVec LAct n m w) (h : SubstInv LAct B w) :
    ∀ e ≤ D, len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) ≤ 12 * ((n + D + 1) * (n + D + 1 + B)) + 2 := by
  intro e he
  have h1 := len_qWalkP_le (Wd := Wd) hw h e
  have h2 : 12 * ((n + e + 1) * (n + e + 1 + B)) + 4 ≤ 12 * ((n + D + 1) * (n + D + 1 + B)) + 4 :=
    add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul (add_le_add (add_le_add (le_refl n) he) (le_refl 1))
      (add_le_add (add_le_add (add_le_add (le_refl n) he) (le_refl 1)) (le_refl B)) zero_le zero_le) zero_le) (le_refl _)
  have : len (π₂ (qWalkP Wd (m + e) (n + e) (qVecIterV LAct w e))) + 2 ≤ (12 * ((n + D + 1) * (n + D + 1 + B)) + 2) + 2 :=
    le_trans h1 (le_trans h2 (le_of_eq (by ring)))
  exact le_of_add_le_add_right this

/-- The singleton vector of a closed term is `SubstInv` at its length. -/
lemma substInv_single' {t : V} (ht : IsSemiterm LAct 0 t) : SubstInv LAct (termLen LAct t) (t ∷ 0) :=
  substInv_single ht (le_refl _)

lemma substInv_fvec : SubstInv LAct 1 (fvec : V) := by
  unfold fvec
  have := substInv_single' (V := V) (t := ^&0) (by simp)
  rwa [termLen_fvar, zero_add] at this

/-- **`SubFPre` for a singleton vector `t ∷ 0`** (closed `t` of length `≤ B`) at
`Q := (1 + |r|) · (1 + |r| + B)`, from the four offset caps and `4|r| + 2Q + 11 ≤ E`. -/
lemma subFPre_single {E B t r i j iw Γ : V} (ht : IsSemiterm LAct 0 t) (hB : termLen LAct t ≤ B)
    (hE : 4 * formulaLen LAct r + 2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) + 11 ≤ E)
    (hi : i + 2 * formulaLen LAct r * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B) + 1) + 1 ≤ E)
    (hj : j + 2 * formulaLen LAct (subst LAct (t ∷ 0) r) +
      2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) * formulaLen LAct r + 1 ≤ E)
    (hiw : iw + 2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) * (formulaLen LAct r + 1) + 2 ≤ E)
    (hΓ : IsFormulaSet LAct Γ) :
    SubFPre E ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) 1 0 (t ∷ 0) r i j iw Γ := by
  have hw : IsSemitermVec LAct 1 0 (t ∷ (0 : V)) := by simp [ht]
  have hinv : SubstInv LAct B (t ∷ (0 : V)) := substInv_single ht hB
  have hcap := listSum_termLenVec_qVecIterV_cap (D := formulaLen LAct r) hw hinv
  refine ⟨fun e he ↦ ?_, hcap, ?_, hi, hj, hiw, hΓ⟩
  · have h1 := hcap e he
    calc 2 * (0 + e) + 2 * (1 + e) + 2 * listSum (termLenVec LAct (1 + e) (qVecIterV LAct (t ∷ 0) e)) + 9
        ≤ 2 * (0 + formulaLen LAct r) + 2 * (1 + formulaLen LAct r) +
            2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) + 9 :=
          add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (le_refl 0) he) zero_le)
            (mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) he) zero_le)) (mul_le_mul_of_nonneg_left h1 zero_le)) (le_refl 9)
      _ = 4 * formulaLen LAct r + 2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) + 11 := by ring
      _ ≤ E := hE
  · calc 2 * 1 + 2 * formulaLen LAct r + 8
        ≤ 2 * 1 + 2 * formulaLen LAct r + 8 + (2 * formulaLen LAct r + 2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) + 1) := le_self_add
      _ = 4 * formulaLen LAct r + 2 * ((1 + formulaLen LAct r) * (1 + formulaLen LAct r + B)) + 11 := by ring
      _ ≤ E := hE

/-- The walk cap `hL` of `certSubst_ok`/`certFree_ok` for a singleton vector, at
`L := 12 · (|r| + 2)(|r| + 2 + B) + 2`. -/
lemma qWalkP_single_cap {B t r Wd : V} (ht : IsSemiterm LAct 0 t) (hB : termLen LAct t ≤ B) :
    ∀ e ≤ formulaLen LAct r, len (π₂ (qWalkP Wd (0 + e) (1 + e) (qVecIterV LAct (t ∷ 0) e))) ≤
      12 * ((1 + formulaLen LAct r + 1) * (1 + formulaLen LAct r + 1 + B)) + 2 := by
  have hw : IsSemitermVec LAct 1 0 (t ∷ (0 : V)) := by simp [ht]
  exact len_qWalkP_cap (Wd := Wd) hw (substInv_single ht hB)

/-- `fvec = ^&0 ∷ 0`, as a rewrite. -/
lemma fvec_eq : (fvec : V) = ^&0 ∷ 0 := rfl

end qVecBounds

end ArithS
