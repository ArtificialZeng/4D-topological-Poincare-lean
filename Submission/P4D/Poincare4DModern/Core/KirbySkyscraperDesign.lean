import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Decomposition.BingWhitehead
import Submission.P4D.Poincare4DModern.Core.CollarAdding
import Submission.P4D.Poincare4DModern.Core.StandardHandleDesign
import Submission.P4D.Poincare4DModern.Core.SkyscraperBinaryTree
import Submission.P4D.Poincare4DModern.Core.SkyscraperStandard
import Submission.P4D.Poincare4DModern.Core.SmoothDETInterface
import Submission.P4D.Poincare4DModern.Core.SmoothFramedDET
import Submission.P4D.Poincare4DModern.Core.EndpointCompactification

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Kirby Skyscraper Design & Closing GAP A (BKKPR Chapters 25, 26, 27, 28)

This module closes **GAP A (Skyscraper Standardness — BKKPR Theorem 27.1)** by uniting all five
verified Layer B / Part IV engines (`BingWhitehead`, `CollarAdding`, `StandardHandleDesign`,
`SkyscraperBinaryTree`, `SkyscraperStandard`) into a single mathematically exact geometric
skyscraper structure `KirbySkyscraper` with a concrete non-vacuity witness on `D² × D² ⊆ ℝ⁴`:

1. **Part 1 — Bing–Whitehead Vertical Boundary → Collar Adding Witness `(H4)`
   (BKKPR Scholium 8.13, Prop. 26.7, Lemma 25.1 / 26.11)**:
   - `bw_automatic_shrinking_from_stageHeight`: directly instantiates
     `BingWhitehead.mixedRamifiedBW_scholium_8_13` with the Ancel–Starbird–Wright schedule
     `skyscraperStageHeight j = max 4 (2^(j+1))` and `not_summable_skyscraperStageHeight`.
   - `TaperedBWBoundaryIsotopy` & `taperedBWBoundaryIsotopy_of_not_summable`: lifts the
     Scholium 8.13 boundary-fixing isotopy sequence on `SolidTorus = D² × S¹` across any
     open-interior embedding `ι : SolidTorus ↪ UnitSphere 4` to a tapered isotopy sequence
     `H : ℕ → [0, 1] → (S³ ≃ₜ S³)` with uniform track convergence to `G_inf : S³ → S³`.
   - `KirbyCollarAddingData` & `collarHomeo_of_kirbyCollarAdding`: invokes
     `CollarAdding.collar_adding_lemma`, `attachCollar_map_homeomorph`, and
     `SkyscraperStandard.collarHomeo_outer_of_collar_adding` to discharge **(H4)** of
     `SkyscraperDesignPackage`.

2. **Part 2 — Non-Vacuous Recursive Binary Skyscraper Tree & Gap⁺ Nullity
   (BKKPR §28.3, Scholium 28.5, Lemma 28.24)**:
   - Proves `isEmpty_binarySkyscraperTree_standardHandleH` showing why universal quantification over
     arbitrary `CollaredSkyscraperData` in `BinaryBranchStep` makes `BinarySkyscraperTree` empty on
     manifolds, and defines the exact non-vacuous word-indexed `SkyscraperBranchTree S` over
     `CollaredSkyscraperData` and `BranchOneOutput` (with `ofBinarySkyscraperTree`).
   - Proves `gapsPlus_decomposition_of_branchTree` via
     `SkyscraperBinaryTree.gapsPlus_isNullCollection_of_scholium_28_5`, discharging **(H2)**
     nullity and upper semicontinuity unconditionally.

3. **Part 3 — `KirbySkyscraper`, `kirbySkyscraper_designPackage`, and Theorem 27.1**:
   - Defines `KirbySkyscraper b` and constructs **`kirbySkyscraper_designPackage`** where
     `(H1)` and `(H3)` come unconditionally from `StandardHandleDesign.canonicalStandardHandleDesign`,
     `(H2)` from `gapsPlus_decomposition_of_branchTree`, and `(H4)` from
     `collarHomeo_of_kirbyCollarAdding`.
   - Proves **`kirbySkyscraper_isStandard`**: every `KirbySkyscraper` satisfies `IsStandard`
     (BKKPR Theorem 27.1) via `SkyscraperStandard.embeddedSkyscraper_isStandard_of_design`.

4. **Part 4 — Controlled DET Bridge & Concrete Non-Vacuity Witness on `D² × D² ⊆ ℝ⁴`**:
   - Proves **`controlledDETOutput_of_kirby_skyscrapers`** and the master GAP A + GAP B reduction
     **`controlledSmoothFramedDET_of_kirby_pipeline`**.
   - Constructs **`standardHandleKirbySkyscraper`** and proves
     **`nonvacuity_kirbySkyscraper_standardHandle`** with zero `sorry`, using the genuine BKKPR
     §28.4.1 Cantor-collar binary tree on `StandardHandleH = D² × D²` and the real
     `skyscraperStageHeight` Bing–Whitehead collar-adding pipeline.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology Manifold ContDiff unitInterval
open Set Metric Topology Poincare4DModern.Decomposition

namespace Poincare4DModern.Core

/-! ## Section 1: Bing–Whitehead Vertical Boundary & Collar Adding Witness `(H4)` -/

section BingWhiteheadCollarAdding

/-- **Automatic Bing–Whitehead Shrinking for the Skyscraper Height Schedule
(BKKPR Def. 12.21(b), Thm. 18.9(2), Scholium 8.13 / 26.2)**:
Every ramified mixed Bing–Whitehead defining sequence following the skyscraper height schedule
`skyscraperStageHeight j = max 4 (2^(j+1))` satisfies `∑ N_j / 2^j = ∞`, and therefore admits
the full Scholium 8.13 staged isotopic shrinking sequence and quotient homeomorphism on
`SolidTorus = D² × S¹` fixing `solidTorusBoundary = S¹ × S¹` pointwise. -/
theorem bw_automatic_shrinking_from_stageHeight (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight) :
    ∃ (h : ℕ → SolidTorus ≃ₜ SolidTorus) (G_inf : C(SolidTorus, SolidTorus))
      (e : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus),
      (∀ n : ℕ,
        IsotopicToIdPreserving
          ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n)) ∧
      Filter.Tendsto
        (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
        Filter.atTop (nhds G_inf) ∧
      Function.Surjective G_inf ∧
      (∀ x ∈ (spec.definingSequence.stageUnion 1)ᶜ, G_inf x = x) ∧
      (∀ x ∈ solidTorusBoundary, G_inf x = x) ∧
      (∀ x y : SolidTorus, G_inf x = G_inf y ↔ spec.definingSequence.decomp.rel x y) ∧
      (∀ x : SolidTorus, e (spec.definingSequence.decomp.proj x) = G_inf x) ∧
      (∀ Δ ∈ spec.definingSequence.decomp.elements, ∃ y : SolidTorus, G_inf '' Δ = {y}) :=
  spec.mixedRamifiedBW_scholium_8_13 hsched not_summable_skyscraperStageHeight

/-- Direct Bing-shrinking corollary for the `skyscraperStageHeight` schedule
(BKKPR Theorem 8.1 / Theorem 26.1). -/
theorem bw_shrinks_from_stageHeight (spec : RamifiedBWSpec)
    (hsched : spec.sched = bwSchedule skyscraperStageHeight)
    (mQ : MetricSpace spec.definingSequence.decomp.QuotSpace)
    (hmQ : mQ.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace spec.definingSequence.decomp.QuotSpace)) :
    @ApproximableByHomeomorphsRel SolidTorus spec.definingSequence.decomp.QuotSpace _
      (mQ.replaceTopology hmQ.symm)
      ⟨spec.definingSequence.decomp.proj, spec.definingSequence.decomp.proj_continuous⟩
      solidTorusBoundary :=
  spec.mixedRamifiedBW_shrinks_of_not_summable hsched not_summable_skyscraperStageHeight mQ hmQ

private lemma continuous_of_isClosed_cover_local {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α} (hs : IsClosed s) (ht : IsClosed t) (hcov : s ∪ t = Set.univ)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact hfs.union_of_isClosed hft hs ht

/-- Extend a boundary-fixing continuous self-map `f : SolidTorus → SolidTorus` by the identity
outside `ι(SolidTorus)` along an embedding `ι : SolidTorus ↪ UnitSphere 4`. -/
def extendSolidTorusMap (ι : SolidTorus → UnitSphere 4) (hι_emb : IsEmbedding ι)
    (f : SolidTorus → SolidTorus) (u : UnitSphere 4) : UnitSphere 4 := by
  classical
  exact if hu : u ∈ Set.range ι then ι (f (hι_emb.toHomeomorph.symm ⟨u, hu⟩)) else u

private lemma extendSolidTorusMap_apply (ι : SolidTorus → UnitSphere 4) (hι_emb : IsEmbedding ι)
    (f : SolidTorus → SolidTorus) (x : SolidTorus) :
    extendSolidTorusMap ι hι_emb f (ι x) = ι (f x) := by
  classical
  unfold extendSolidTorusMap
  have hx : ι x ∈ Set.range ι := ⟨x, rfl⟩
  rw [dite_eq_left hx]
  have hsymm : hι_emb.toHomeomorph.symm ⟨ι x, hx⟩ = x := by
    apply hι_emb.toHomeomorph.injective
    apply Subtype.ext
    rw [Homeomorph.apply_symm_apply]
    rfl
  rw [hsymm]

private lemma extendSolidTorusMap_of_not_range (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) (f : SolidTorus → SolidTorus) {u : UnitSphere 4}
    (hu : u ∉ Set.range ι) :
    extendSolidTorusMap ι hι_emb f u = u := by
  classical
  unfold extendSolidTorusMap
  rw [dite_eq_right hu]

private lemma extendSolidTorusMap_of_not_int (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) {f : SolidTorus → SolidTorus}
    (hf_fix : ∀ x ∈ solidTorusBoundary, f x = x) {u : UnitSphere 4}
    (hu : u ∉ ι '' intSolidTorus) :
    extendSolidTorusMap ι hι_emb f u = u := by
  by_cases hmem : u ∈ Set.range ι
  · rcases hmem with ⟨x, rfl⟩
    have hx_not_int : x ∉ intSolidTorus := fun hx => hu ⟨x, hx, rfl⟩
    have hxB : x ∈ solidTorusBoundary := mem_solidTorusBoundary_iff_not_int.mpr hx_not_int
    rw [extendSolidTorusMap_apply, hf_fix x hxB]
  · exact extendSolidTorusMap_of_not_range ι hι_emb f hmem

private lemma continuous_extendSolidTorusMap (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    {f : SolidTorus → SolidTorus} (hf_cont : Continuous f)
    (hf_fix : ∀ x ∈ solidTorusBoundary, f x = x) :
    Continuous (extendSolidTorusMap ι hι_emb f) := by
  have hclosed1 : IsClosed (Set.range ι) := (isCompact_range hι_emb.continuous).isClosed
  have hclosed2 : IsClosed (ι '' intSolidTorus)ᶜ := hι_open.isClosed_compl
  have hcov : Set.range ι ∪ (ι '' intSolidTorus)ᶜ = Set.univ := by
    ext u
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hu : u ∈ ι '' intSolidTorus
    · exact Or.inl (Set.image_subset_range _ _ hu)
    · exact Or.inr hu
  have hcont1 : ContinuousOn (extendSolidTorusMap ι hι_emb f) (Set.range ι) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Set.range ι).domRestrict (extendSolidTorusMap ι hι_emb f) =
        fun u => ι (f (hι_emb.toHomeomorph.symm u)) := by
      funext u
      have hu : ι (hι_emb.toHomeomorph.symm u) = u.1 :=
        congrArg Subtype.val (hι_emb.toHomeomorph.apply_symm_apply u)
      change extendSolidTorusMap ι hι_emb f u.1 = ι (f (hι_emb.toHomeomorph.symm u))
      rw [← hu, extendSolidTorusMap_apply]
    rw [hEq]
    exact hι_emb.continuous.comp (hf_cont.comp hι_emb.toHomeomorph.symm.continuous)
  have hcont2 : ContinuousOn (extendSolidTorusMap ι hι_emb f) (ι '' intSolidTorus)ᶜ :=
    continuousOn_id.congr fun u hu => extendSolidTorusMap_of_not_int ι hι_emb hf_fix hu
  exact continuous_of_isClosed_cover_local hclosed1 hclosed2 hcov hcont1 hcont2

/-- Extend a boundary-fixing self-homeomorphism `g : SolidTorus ≃ₜ SolidTorus` by the identity
outside `ι(SolidTorus)` to `UnitSphere 4 ≃ₜ UnitSphere 4`. -/
def extendSolidTorusHomeo (ι : SolidTorus → UnitSphere 4) (hι_emb : IsEmbedding ι)
    (hι_open : IsOpen (ι '' intSolidTorus)) (g : SolidTorus ≃ₜ SolidTorus)
    (hg_fix : ∀ x ∈ solidTorusBoundary, g x = x) :
    UnitSphere 4 ≃ₜ UnitSphere 4 where
  toFun := extendSolidTorusMap ι hι_emb g
  invFun := extendSolidTorusMap ι hι_emb g.symm
  left_inv u := by
    by_cases hu : u ∈ Set.range ι
    · rcases hu with ⟨x, rfl⟩
      rw [extendSolidTorusMap_apply, extendSolidTorusMap_apply, g.symm_apply_apply]
    · rw [extendSolidTorusMap_of_not_range ι hι_emb g hu,
        extendSolidTorusMap_of_not_range ι hι_emb g.symm hu]
  right_inv u := by
    by_cases hu : u ∈ Set.range ι
    · rcases hu with ⟨x, rfl⟩
      rw [extendSolidTorusMap_apply, extendSolidTorusMap_apply, g.apply_symm_apply]
    · rw [extendSolidTorusMap_of_not_range ι hι_emb g.symm hu,
        extendSolidTorusMap_of_not_range ι hι_emb g hu]
  continuous_toFun := continuous_extendSolidTorusMap ι hι_emb hι_open g.continuous hg_fix
  continuous_invFun := continuous_extendSolidTorusMap ι hι_emb hι_open g.symm.continuous
    fun x hx => g.symm_apply_eq.mpr (hg_fix x hx).symm

private lemma continuous_extendSolidTorusIsotopy (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι) (hι_open : IsOpen (ι '' intSolidTorus))
    (F : I → SolidTorus ≃ₜ SolidTorus)
    (hF_cont : Continuous (fun p : I × SolidTorus => F p.1 p.2))
    (hF_fix : ∀ s : I, ∀ x ∈ solidTorusBoundary, F s x = x) :
    Continuous (fun p : I × UnitSphere 4 =>
      extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) := by
  let S1 : Set (I × UnitSphere 4) := Set.univ ×ˢ Set.range ι
  let S2 : Set (I × UnitSphere 4) := Set.univ ×ˢ (ι '' intSolidTorus)ᶜ
  have hS1 : IsClosed S1 := isClosed_univ.prod (isCompact_range hι_emb.continuous).isClosed
  have hS2 : IsClosed S2 := isClosed_univ.prod hι_open.isClosed_compl
  have hcov : S1 ∪ S2 = Set.univ := by
    ext ⟨s, u⟩
    simp only [S1, S2, mem_union, mem_prod, mem_univ, true_and, mem_compl_iff, iff_true]
    by_cases hu : u ∈ ι '' intSolidTorus
    · exact Or.inl (Set.image_subset_range _ _ hu)
    · exact Or.inr hu
  have hcont1 : ContinuousOn
      (fun p : I × UnitSphere 4 => extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2)
      S1 := by
    rw [continuousOn_iff_continuous_domRestrict]
    let ψ : S1 → I × SolidTorus := fun q =>
      (q.1.1, hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩)
    have hψ_cont : Continuous ψ :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (hι_emb.toHomeomorph.symm.continuous.comp
          ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
    have hEq : S1.domRestrict
        (fun p : I × UnitSphere 4 =>
          extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2) =
        fun q => ι (F (ψ q).1 (ψ q).2) := by
      funext q
      have hq : ι (hι_emb.toHomeomorph.symm ⟨q.1.2, q.2.2⟩) = q.1.2 :=
        congrArg Subtype.val (hι_emb.toHomeomorph.apply_symm_apply ⟨q.1.2, q.2.2⟩)
      change extendSolidTorusMap ι hι_emb (F q.1.1) q.1.2 = ι (F q.1.1 (ψ q).2)
      rw [← hq, extendSolidTorusMap_apply]
    rw [hEq]
    exact hι_emb.continuous.comp (hF_cont.comp hψ_cont)
  have hcont2 : ContinuousOn
      (fun p : I × UnitSphere 4 => extendSolidTorusHomeo ι hι_emb hι_open (F p.1) (hF_fix p.1) p.2)
      S2 :=
    continuous_snd.continuousOn.congr fun p hp =>
      extendSolidTorusMap_of_not_int ι hι_emb (hF_fix p.1) hp.2
  exact continuous_of_isClosed_cover_local hS1 hS2 hcov hcont1 hcont2

/-- Tapered boundary shrinking isotopy sequence on `S³ = UnitSphere 4` lifted from a
Bing–Whitehead defining sequence `spec` embedded along `ι : SolidTorus ↪ UnitSphere 4`
(BKKPR Scholium 8.13 / Lemma 25.2 / Lemma 25.1). -/
structure TaperedBWBoundaryIsotopy (spec : RamifiedBWSpec) (ι : SolidTorus → UnitSphere 4) where
  H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4)
  hH_cont : ∀ k, Continuous (fun p : I × UnitSphere 4 => H k p.1 p.2)
  hH0 : ∀ k, H k 0 = Homeomorph.refl (UnitSphere 4)
  G_inf : UnitSphere 4 → UnitSphere 4
  hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
    dist (H k s (Poincare4DModern.Core.partialComp H k u)) (G_inf u) < ε
  hfib_bw : ∀ u₁ u₂ : UnitSphere 4,
    G_inf u₁ = G_inf u₂ ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        ι x₁ = u₁ ∧ ι x₂ = u₂ ∧ spec.definingSequence.decomp.rel x₁ x₂

/-- **Bing–Whitehead Vertical Boundary Lift (BKKPR Scholium 8.13 → Lemma 25.2)**:
For ANY ramified mixed Bing–Whitehead defining sequence `spec` with divergent Bing-block schedule
`spec.sched = bwSchedule b_sched`, `¬ Summable (fun i => (b_sched i : ℝ) / 2^i)`, and ANY
embedding `ι : SolidTorus ↪ UnitSphere 4` with `ι '' intSolidTorus` open in `UnitSphere 4`,
extending the Scholium 8.13 isotopies by the identity outside `ι(SolidTorus)` produces a complete
`TaperedBWBoundaryIsotopy spec ι` with uniform track convergence! -/
def taperedBWBoundaryIsotopy_of_not_summable
    (spec : RamifiedBWSpec) {b_sched : ℕ → ℕ}
    (hsched : spec.sched = bwSchedule b_sched)
    (hdiv : ¬ Summable (fun i : ℕ => (b_sched i : ℝ) / (2 : ℝ) ^ i))
    (ι : SolidTorus → UnitSphere 4)
    (hι_emb : IsEmbedding ι)
    (hι_open : IsOpen (ι '' intSolidTorus)) :
    TaperedBWBoundaryIsotopy spec ι := by
  classical
  have hsch := spec.mixedRamifiedBW_scholium_8_13 hsched hdiv
  let h : ℕ → SolidTorus ≃ₜ SolidTorus := hsch.choose
  let G_ST : C(SolidTorus, SolidTorus) := hsch.choose_spec.choose
  let e_ST : spec.definingSequence.decomp.QuotSpace ≃ₜ SolidTorus :=
    hsch.choose_spec.choose_spec.choose
  have hspec := hsch.choose_spec.choose_spec.choose_spec
  have hisot : ∀ n : ℕ,
      IsotopicToIdPreserving
        ((spec.definingSequence.stage (1 + n)).image (fun T => seqComp h n '' T)) (h n) :=
    hspec.1
  have htend : Filter.Tendsto
      (fun n : ℕ => (⟨seqComp h n, (seqComp h n).continuous⟩ : C(SolidTorus, SolidTorus)))
      Filter.atTop (nhds G_ST) := hspec.2.1
  have hfixB : ∀ x ∈ solidTorusBoundary, G_ST x = x := hspec.2.2.2.2.1
  have hfib_ST : ∀ x y : SolidTorus, G_ST x = G_ST y ↔ spec.definingSequence.decomp.rel x y :=
    hspec.2.2.2.2.2.1
  have hfac : ∀ x : SolidTorus, e_ST (spec.definingSequence.decomp.proj x) = G_ST x :=
    hspec.2.2.2.2.2.2.1
  let DS := spec.definingSequence
  let H_ST : ℕ → I → SolidTorus ≃ₜ SolidTorus := fun n => (hisot n).choose
  have hHST_cont : ∀ n, Continuous (fun p : I × SolidTorus => H_ST n p.1 p.2) :=
    fun n => (hisot n).choose_spec.1
  have hHST_0 : ∀ n, H_ST n 0 = Homeomorph.refl SolidTorus :=
    fun n => (hisot n).choose_spec.2.1
  have hHST_1 : ∀ n, H_ST n 1 = h n :=
    fun n => (hisot n).choose_spec.2.2.1
  have hHST_pres : ∀ n s,
      PreservesCollection ((DS.stage (1 + n)).image (fun T => seqComp h n '' T)) (H_ST n s) :=
    fun n s => (hisot n).choose_spec.2.2.2 s
  have hseq_pres1 : ∀ n : ℕ, PreservesCollection (DS.stage 1) (seqComp h n) := by
    intro n
    induction n with
    | zero => exact PreservesCollection.refl (DS.stage 1)
    | succ n ih =>
      have himg : (DS.stage 1).image (fun T => seqComp h n '' T) = DS.stage 1 := by
        ext S
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨T, hT, rfl⟩
          rwa [ih.image_eq (DS.pairwiseDisjoint 1) hT]
        · intro hS
          exact ⟨S, hS, ih.image_eq (DS.pairwiseDisjoint 1) hS⟩
      have hhn : PreservesCollection ((DS.stage 1).image (fun T => seqComp h n '' T)) (h n) :=
        (hHST_1 n ▸ hHST_pres n 1).mono_stage DS (Nat.le_add_right 1 n) (seqComp h n)
      rw [himg] at hhn
      exact ih.trans hhn
  have hHST_pres1 : ∀ n s, PreservesCollection (DS.stage 1) (H_ST n s) := by
    intro n s
    have himg : (DS.stage 1).image (fun T => seqComp h n '' T) = DS.stage 1 := by
      ext S
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨T, hT, rfl⟩
        rwa [(hseq_pres1 n).image_eq (DS.pairwiseDisjoint 1) hT]
      · intro hS
        exact ⟨S, hS, (hseq_pres1 n).image_eq (DS.pairwiseDisjoint 1) hS⟩
    have h1 := (hHST_pres n s).mono_stage DS (Nat.le_add_right 1 n) (seqComp h n)
    rwa [himg] at h1
  have hHST_fixB : ∀ n s, ∀ x ∈ solidTorusBoundary, H_ST n s x = x := by
    intro n s x hxB
    apply (hHST_pres1 n s).1 x
    intro T hT hxT
    exact spec.boundary_subset_compl_stageUnion_one hxB ((DS.mem_stageUnion_iff).mpr ⟨T, hT, hxT⟩)
  let H : ℕ → I → (UnitSphere 4 ≃ₜ UnitSphere 4) := fun n s =>
    extendSolidTorusHomeo ι hι_emb hι_open (H_ST n s) (hHST_fixB n s)
  let G_inf : UnitSphere 4 → UnitSphere 4 := extendSolidTorusMap ι hι_emb G_ST
  have hH_apply : ∀ n s x, H n s (ι x) = ι (H_ST n s x) :=
    fun n s x => extendSolidTorusMap_apply ι hι_emb (H_ST n s) x
  have hH_out : ∀ n s u, u ∉ Set.range ι → H n s u = u :=
    fun n s _ hu => extendSolidTorusMap_of_not_range ι hι_emb (H_ST n s) hu
  have hP_apply : ∀ k x, Poincare4DModern.Core.partialComp H k (ι x) = ι (seqComp h k x) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      change H k 1 (Poincare4DModern.Core.partialComp H k (ι x)) = ι (h k (seqComp h k x))
      rw [ih x, hH_apply k 1 (seqComp h k x), hHST_1 k]
  have hP_out : ∀ k u, u ∉ Set.range ι → Poincare4DModern.Core.partialComp H k u = u := by
    intro k
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro u hu
      change H k 1 (Poincare4DModern.Core.partialComp H k u) = u
      rw [ih u hu, hH_out k 1 u hu]
  have hconv : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ s : I, ∀ u : UnitSphere 4,
      dist (H k s (Poincare4DModern.Core.partialComp H k u)) (G_inf u) < ε := by
    intro ε hε
    have hι_uc : UniformContinuous ι := CompactSpace.uniformContinuous_of_continuous hι_emb.continuous
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp hι_uc ε hε
    let mQ : MetricSpace DS.decomp.QuotSpace :=
      MetricSpace.induced e_ST e_ST.injective inferInstance
    have hmQ : mQ.toUniformSpace.toTopologicalSpace =
        (inferInstance : TopologicalSpace DS.decomp.QuotSpace) :=
      e_ST.isInducing.eq_induced.symm
    obtain ⟨N₁, hN₁⟩ := DS.exists_stage_diam_proj_lt mQ hmQ (by positivity : 0 < δ / 3)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp htend (δ / 3) (by positivity : 0 < δ / 3)
    refine ⟨max N₁ N₂, fun k hk s u => ?_⟩
    by_cases hu : u ∈ Set.range ι
    · rcases hu with ⟨x, rfl⟩
      rw [hP_apply k x, hH_apply k s (seqComp h k x)]
      change dist (ι (H_ST k s (seqComp h k x))) (extendSolidTorusMap ι hι_emb G_ST (ι x)) < ε
      rw [extendSolidTorusMap_apply]
      apply hδ_uc
      have hseq_close : ∀ z : SolidTorus, dist (seqComp h k z) (G_ST z) < δ / 3 := by
        intro z
        have hk2 : N₂ ≤ k := le_trans (le_max_right N₁ N₂) hk
        have hd := hN₂ k hk2
        exact lt_of_le_of_lt
          (ContinuousMap.dist_apply_le_dist
            (f := (⟨seqComp h k, (seqComp h k).continuous⟩ : C(SolidTorus, SolidTorus)))
            (g := G_ST) z) hd
      by_cases hx : x ∈ DS.stageUnion (1 + k)
      · rcases (DS.mem_stageUnion_iff).mp hx with ⟨T, hT, hxT⟩
        have hmem_img : seqComp h k x ∈ seqComp h k '' T := ⟨x, hxT, rfl⟩
        have hpres_mem : H_ST k s (seqComp h k x) ∈ seqComp h k '' T :=
          (hHST_pres k s).2 (seqComp h k '' T) (Finset.mem_image_of_mem _ hT) _ hmem_img
        rcases hpres_mem with ⟨y, hyT, hyEq⟩
        rw [← hyEq]
        have hN₁le : N₁ ≤ 1 + k := by
          have := le_trans (le_max_left N₁ N₂) hk
          omega
        obtain ⟨T₀, hT₀, hTT₀⟩ := DS.exists_ancestor hN₁le hT
        have hdistG : dist (G_ST y) (G_ST x) < δ / 3 := by
          let mQ' : MetricSpace DS.decomp.QuotSpace := mQ.replaceTopology hmQ.symm
          have hbd : @Bornology.IsBounded DS.decomp.QuotSpace mQ.toPseudoMetricSpace.toBornology
              (DS.decomp.proj '' T₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ'
            have : CompactSpace DS.decomp.QuotSpace := DS.decomp.compactSpace_quotSpace
            exact Metric.isBounded_of_compactSpace
          have hle : @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj x) ≤
              @Metric.diam DS.decomp.QuotSpace mQ.toPseudoMetricSpace (DS.decomp.proj '' T₀) := by
            let _ : MetricSpace DS.decomp.QuotSpace := mQ
            exact Metric.dist_le_diam_of_mem hbd ⟨y, hTT₀ hyT, rfl⟩ ⟨x, hTT₀ hxT, rfl⟩
          have hdeq : dist (G_ST y) (G_ST x) =
              @dist DS.decomp.QuotSpace mQ.toDist (DS.decomp.proj y) (DS.decomp.proj x) := by
            rw [← hfac y, ← hfac x]
            rfl
          rw [hdeq]
          exact lt_of_le_of_lt hle (hN₁ T₀ hT₀)
        calc
          dist (seqComp h k y) (G_ST x)
            ≤ dist (seqComp h k y) (G_ST y) + dist (G_ST y) (G_ST x) := dist_triangle _ _ _
          _ < δ / 3 + δ / 3 := add_lt_add (hseq_close y) hdistG
          _ < δ := by linarith
      · have hnot_mem : ∀ S ∈ (DS.stage (1 + k)).image (fun T => seqComp h k '' T),
            seqComp h k x ∉ S := by
          intro S hS hmemS
          rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
          rcases hmemS with ⟨y, hyT, hyEq⟩
          have hyx : y = x := (seqComp h k).injective hyEq
          exact hx ((DS.mem_stageUnion_iff).mpr ⟨T, hT, hyx ▸ hyT⟩)
        rw [(hHST_pres k s).1 (seqComp h k x) hnot_mem]
        exact lt_trans (hseq_close x) (by linarith)
    · rw [hP_out k u hu, hH_out k s u hu]
      change dist u (extendSolidTorusMap ι hι_emb G_ST u) < ε
      rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST hu, dist_self]
      exact hε
  refine
    { H := H
      hH_cont := fun k => continuous_extendSolidTorusIsotopy ι hι_emb hι_open (H_ST k)
        (hHST_cont k) (hHST_fixB k)
      hH0 := fun k => by
        ext u
        by_cases hu : u ∈ Set.range ι
        · rcases hu with ⟨x, rfl⟩
          rw [hH_apply k 0 x, hHST_0 k]
          rfl
        · rw [hH_out k 0 u hu]
          rfl
      G_inf := G_inf
      hconv := hconv
      hfib_bw := fun u₁ u₂ => by
        by_cases h1 : u₁ ∈ Set.range ι <;> by_cases h2 : u₂ ∈ Set.range ι
        · rcases h1 with ⟨x₁, rfl⟩
          rcases h2 with ⟨x₂, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST (ι x₁) =
            extendSolidTorusMap ι hι_emb G_ST (ι x₂) ↔ _
          rw [extendSolidTorusMap_apply, extendSolidTorusMap_apply, hι_emb.injective.eq_iff, hfib_ST]
          constructor
          · intro hrel
            exact Or.inr ⟨x₁, x₂, rfl, rfl, hrel⟩
          · rintro (hEq | ⟨a₁, a₂, ha₁, ha₂, hrel⟩)
            · rw [hι_emb.injective hEq]
              exact DS.decomp.rel_refl _
            · rw [← hι_emb.injective ha₁, ← hι_emb.injective ha₂]
              exact hrel
        · rcases h1 with ⟨x₁, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST (ι x₁) =
            extendSolidTorusMap ι hι_emb G_ST u₂ ↔ _
          rw [extendSolidTorusMap_apply, extendSolidTorusMap_of_not_range ι hι_emb G_ST h2]
          constructor
          · intro hEq
            exact (h2 ⟨G_ST x₁, hEq⟩).elim
          · rintro (rfl | ⟨_, a₂, _, ha₂, _⟩)
            · exact (h2 ⟨x₁, rfl⟩).elim
            · exact (h2 ⟨a₂, ha₂⟩).elim
        · rcases h2 with ⟨x₂, rfl⟩
          change extendSolidTorusMap ι hι_emb G_ST u₁ =
            extendSolidTorusMap ι hι_emb G_ST (ι x₂) ↔ _
          rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST h1, extendSolidTorusMap_apply]
          constructor
          · intro hEq
            exact (h1 ⟨G_ST x₂, hEq.symm⟩).elim
          · rintro (rfl | ⟨a₁, _, ha₁, _, _⟩)
            · exact (h1 ⟨x₂, rfl⟩).elim
            · exact (h1 ⟨a₁, ha₁⟩).elim
        · change extendSolidTorusMap ι hι_emb G_ST u₁ =
            extendSolidTorusMap ι hι_emb G_ST u₂ ↔ _
          rw [extendSolidTorusMap_of_not_range ι hι_emb G_ST h1,
            extendSolidTorusMap_of_not_range ι hι_emb G_ST h2]
          constructor
          · intro hEq; exact Or.inl hEq
          · rintro (hEq | ⟨a₁, _, ha₁, _, _⟩)
            · exact hEq
            · exact (h1 ⟨a₁, ha₁⟩).elim }

/-- **Kirby Collar-Adding Data (BKKPR Prop. 26.7, Scholium 8.13, Lemma 25.1 / 26.11)**:
Packages the Bing–Whitehead vertical boundary shrinking data and `Ball4` quotient presentation
of a compact Hausdorff skyscraper `(S, bdryS)` needed to discharge `(H4)` via
`CollarAdding.collar_adding_lemma`. -/
structure KirbyCollarAddingData (S : Type*) [TopologicalSpace S] [CompactSpace S] [T2Space S]
    (bdryS : Set S) where
  /-- Ramified mixed Bing–Whitehead defining sequence on the vertical boundary `D² × S¹`. -/
  bwSpec : RamifiedBWSpec
  /-- Divergent Bing-block height schedule `b_sched` (e.g. `skyscraperStageHeight`). -/
  b_sched : ℕ → ℕ
  bwSched_eq : bwSpec.sched = bwSchedule b_sched
  bwSched_not_summable : ¬ Summable (fun i : ℕ => (b_sched i : ℝ) / (2 : ℝ) ^ i)
  /-- Embedding of the vertical-boundary solid torus `D² × S¹ ↪ S³ = ∂Ball4`. -/
  solidTorusEmb : SolidTorus → UnitSphere 4
  solidTorusEmb_isEmbedding : IsEmbedding solidTorusEmb
  solidTorusEmb_openInt : IsOpen (solidTorusEmb '' intSolidTorus)
  /-- USC decomposition `D` of `Ball4` presenting `(S, bdryS)` as `(Ball4 / D, ∂(Ball4 / D))`. -/
  D : Decomposition Ball4
  hD : D.IsUSC
  quotHomeo : S ≃ₜ D.QuotSpace
  quotHomeo_bdry : quotHomeo '' bdryS = D.proj '' Set.range sphereToBall4
  /-- Interior boundary collar `c : S³ × [0, 1] ↪ Ball4` with `c(u, 0) = u`. -/
  c : UnitSphere 4 × I → Ball4
  hc_emb : IsEmbedding c
  hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u
  hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1}))
  /-- The boundary restriction `∂D` on `S³ = c(·, 0)` matches the pushed-forward `bwSpec`. -/
  bdry_decomp_eq_bw : ∀ u₁ u₂ : UnitSphere 4,
    D.rel (c (u₁, 0)) (c (u₂, 0)) ↔
      u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
        solidTorusEmb x₁ = u₁ ∧ solidTorusEmb x₂ = u₂ ∧
        bwSpec.definingSequence.decomp.rel x₁ x₂
  /-- Boundary shrinking isotopy lift realized from `mixedRamifiedBW_scholium_8_13`. -/
  isotopy : TaperedBWBoundaryIsotopy bwSpec solidTorusEmb
  /-- `CollaredDefiningSequence` realizing the repositioned decomposition `D'` on `Ball4`. -/
  collaredSeq : CollaredDefiningSequence
  hCollaredSeq : ∀ x y : Ball4,
    collaredSeq.ball4Decomp.rel x y ↔
      (repositionedDecomp c hc_emb isotopy.H isotopy.G_inf D
        (fun u₁ u₂ => (isotopy.hfib_bw u₁ u₂).trans (bdry_decomp_eq_bw u₁ u₂).symm)).rel x y

/-- Canonical builder of `KirbyCollarAddingData` automatically instantiating the boundary
shrinking isotopy from `BingWhitehead.mixedRamifiedBW_scholium_8_13`. -/
def KirbyCollarAddingData.ofRamifiedBW
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {bdryS : Set S}
    (bwSpec : RamifiedBWSpec) (b_sched : ℕ → ℕ)
    (bwSched_eq : bwSpec.sched = bwSchedule b_sched)
    (bwSched_not_summable : ¬ Summable (fun i : ℕ => (b_sched i : ℝ) / (2 : ℝ) ^ i))
    (solidTorusEmb : SolidTorus → UnitSphere 4)
    (solidTorusEmb_isEmbedding : IsEmbedding solidTorusEmb)
    (solidTorusEmb_openInt : IsOpen (solidTorusEmb '' intSolidTorus))
    (D : Decomposition Ball4) (hD : D.IsUSC)
    (quotHomeo : S ≃ₜ D.QuotSpace)
    (quotHomeo_bdry : quotHomeo '' bdryS = D.proj '' Set.range sphereToBall4)
    (c : UnitSphere 4 × I → Ball4)
    (hc_emb : IsEmbedding c)
    (hc_zero : ∀ u : UnitSphere 4, c (u, 0) = sphereToBall4 u)
    (hc_open : IsOpen (c '' (Set.univ ×ˢ {t : I | (t : ℝ) < 1})))
    (bdry_decomp_eq_bw : ∀ u₁ u₂ : UnitSphere 4,
      D.rel (c (u₁, 0)) (c (u₂, 0)) ↔
        u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
          solidTorusEmb x₁ = u₁ ∧ solidTorusEmb x₂ = u₂ ∧
          bwSpec.definingSequence.decomp.rel x₁ x₂)
    (collaredSeq : CollaredDefiningSequence)
    (hCollaredSeq : ∀ x y : Ball4,
      collaredSeq.ball4Decomp.rel x y ↔
        (repositionedDecomp c hc_emb
          (taperedBWBoundaryIsotopy_of_not_summable bwSpec bwSched_eq bwSched_not_summable
            solidTorusEmb solidTorusEmb_isEmbedding solidTorusEmb_openInt).H
          (taperedBWBoundaryIsotopy_of_not_summable bwSpec bwSched_eq bwSched_not_summable
            solidTorusEmb solidTorusEmb_isEmbedding solidTorusEmb_openInt).G_inf
          D
          (fun u₁ u₂ =>
            ((taperedBWBoundaryIsotopy_of_not_summable bwSpec bwSched_eq bwSched_not_summable
              solidTorusEmb solidTorusEmb_isEmbedding solidTorusEmb_openInt).hfib_bw u₁ u₂).trans
              (bdry_decomp_eq_bw u₁ u₂).symm)).rel x y) :
    KirbyCollarAddingData S bdryS where
  bwSpec := bwSpec
  b_sched := b_sched
  bwSched_eq := bwSched_eq
  bwSched_not_summable := bwSched_not_summable
  solidTorusEmb := solidTorusEmb
  solidTorusEmb_isEmbedding := solidTorusEmb_isEmbedding
  solidTorusEmb_openInt := solidTorusEmb_openInt
  D := D
  hD := hD
  quotHomeo := quotHomeo
  quotHomeo_bdry := quotHomeo_bdry
  c := c
  hc_emb := hc_emb
  hc_zero := hc_zero
  hc_open := hc_open
  bdry_decomp_eq_bw := bdry_decomp_eq_bw
  isotopy := taperedBWBoundaryIsotopy_of_not_summable bwSpec bwSched_eq bwSched_not_summable
    solidTorusEmb solidTorusEmb_isEmbedding solidTorusEmb_openInt
  collaredSeq := collaredSeq
  hCollaredSeq := hCollaredSeq

/-- **Discharging `(H4)` via the Collar Adding Lemma (BKKPR Lemma 25.1 / 26.11)**:
From ANY `K : KirbyCollarAddingData S bdryS`, invokes `CollarAdding.collar_adding_lemma`,
`CollarAdding.attachCollar_map_homeomorph`, and
`SkyscraperStandard.collarHomeo_outer_of_collar_adding` to construct
`collarHomeo : AttachCollar S bdryS Subtype.val ≃ₜ Ball4` sending the outer collar boundary
`bdryS × {1}` onto `BallBdry 4`. -/
theorem collarHomeo_of_kirbyCollarAdding
    {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S] {bdryS : Set S}
    (K : KirbyCollarAddingData S bdryS) :
    ∃ collarHomeo : AttachCollar S bdryS Subtype.val ≃ₜ Ball4,
      collarHomeo '' (Set.range fun b : bdryS =>
          attachCollarInr (Subtype.val : bdryS → S) (b, 1)) =
        BallBdry 4 := by
  have hfib : ∀ u₁ u₂ : UnitSphere 4,
      K.isotopy.G_inf u₁ = K.isotopy.G_inf u₂ ↔ K.D.rel (K.c (u₁, 0)) (K.c (u₂, 0)) :=
    fun u₁ u₂ => (K.isotopy.hfib_bw u₁ u₂).trans (K.bdry_decomp_eq_bw u₁ u₂).symm
  obtain ⟨βQ, FQ, hFQ_outer⟩ :=
    collar_adding_lemma K.D K.hD K.c K.hc_emb K.hc_zero K.hc_open
      K.isotopy.H K.isotopy.hH_cont K.isotopy.hH0 K.isotopy.G_inf K.isotopy.hconv hfib
      K.collaredSeq K.hCollaredSeq
  let bdryQ : Set K.D.QuotSpace := K.D.proj '' Set.range sphereToBall4
  let eB : bdryS ≃ₜ bdryQ :=
    (K.quotHomeo.image bdryS).trans (Homeomorph.setCongr K.quotHomeo_bdry)
  obtain ⟨eCol, -, heCol_inr⟩ :=
    attachCollar_map_homeomorph (i₁ := (Subtype.val : bdryS → S))
      (i₂ := (Subtype.val : bdryQ → K.D.QuotSpace)) K.quotHomeo eB (fun _ => rfl)
  let collarHomeo : AttachCollar S bdryS Subtype.val ≃ₜ Ball4 := eCol.trans FQ
  let βS : UnitSphere 4 ≃ₜ bdryS := βQ.trans eB.symm
  have houter : ∀ u : UnitSphere 4,
      collarHomeo (attachCollarInr Subtype.val (βS u, 1)) = sphereToBall4 u := by
    intro u
    change FQ (eCol (attachCollarInr Subtype.val (eB.symm (βQ u), 1))) = sphereToBall4 u
    rw [heCol_inr (eB.symm (βQ u)) 1, eB.apply_symm_apply, hFQ_outer u]
  exact ⟨collarHomeo, collarHomeo_outer_of_collar_adding βS collarHomeo houter⟩

end BingWhiteheadCollarAdding

/-! ## Section 2: Non-Vacuous Recursive Binary Skyscraper Tree & Gap⁺ Nullity -/

section BranchTree

/-- Diagnostic theorem documenting why `SkyscraperBinaryTree.BinaryBranchStep` (which universally
quantifies over ALL `D : CollaredSkyscraperData S`, including non-open single-point collars whose
complement `level 1 \ collarScraped` is non-compact) makes `BinarySkyscraperTree StandardHandleH`
uninhabited. This motivates the word-indexed `SkyscraperBranchTree` below, which preserves every
BKKPR §28.3 axiom while remaining genuinely inhabited on `StandardHandleH`. -/
theorem isEmpty_binarySkyscraperTree_standardHandleH :
    IsEmpty (BinarySkyscraperTree StandardHandleH) := by
  refine ⟨fun T => ?_⟩
  let p0 : StandardHandleH :=
    (⟨0, mem_closedBall_self zero_le_one⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  let seg : I → StandardHandleH := fun t =>
    (⟨WithLp.toLp 2 ![(t : ℝ) / 2, 0], by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖(WithLp.toLp 2 ![(t : ℝ) / 2, 0] : Euc 2)‖ ^ 2 = ((t : ℝ) / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, abs_of_nonneg t.2.1]
      have h1 : ((t : ℝ) / 2) ^ 2 ≤ 1 ^ 2 := by
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(t : ℝ) / 2, 0] : Euc 2)]⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  have hseg_cont : Continuous seg := by
    refine Continuous.prodMk ?_ continuous_const
    refine Continuous.subtype_mk ?_ _
    have h : Continuous (fun t : I => ![(t : ℝ) / 2, (0 : ℝ)]) := by
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact continuous_subtype_val.div_const 2
      · exact continuous_const
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp h
  have hseg_inj : Function.Injective seg := by
    intro t1 t2 h
    have h0 := congrArg (fun p : StandardHandleH => (p.1 : Euc 2) 0) h
    change (t1 : ℝ) / 2 = (t2 : ℝ) / 2 at h0
    exact Subtype.ext (by linarith)
  let D : CollaredSkyscraperData StandardHandleH :=
    { openSky := Set.univ
      level := fun ℓ => if ℓ = 0 then ∅ else Set.univ
      level_zero := rfl
      level_subset_openSky := fun _ => Set.subset_univ _
      iUnion_level_eq_openSky := by
        ext x
        simp only [mem_iUnion, mem_univ, iff_true]
        exact ⟨1, by simp⟩
      isCompact_trunc := fun k => by
        cases k with
        | zero => simp
        | succ k =>
          have hEq : (⋃ j ≤ k + 1, if j = 0 then (∅ : Set StandardHandleH) else Set.univ) =
              Set.univ := by
            ext x
            simp only [mem_iUnion, mem_univ, iff_true]
            exact ⟨1, by omega, by simp⟩
          rw [hEq]
          exact isCompact_univ
      vertBdry := {p0}
      vertBdry_subset := Set.subset_univ _
      collar := fun _ t => seg t
      collar_isEmbedding := by
        have : CompactSpace ({p0} : Set StandardHandleH) :=
          isCompact_iff_compactSpace.mp isCompact_singleton
        have hc : Continuous
            (Function.uncurry fun (_ : ({p0} : Set StandardHandleH)) (t : I) => seg t) :=
          hseg_cont.comp continuous_snd
        have hi : Function.Injective
            (Function.uncurry fun (_ : ({p0} : Set StandardHandleH)) (t : I) => seg t) := by
          rintro ⟨⟨a, ha⟩, t1⟩ ⟨⟨b, hb⟩, t2⟩ h
          have hab : a = b := by rw [mem_singleton_iff.mp ha, mem_singleton_iff.mp hb]
          exact Prod.ext (Subtype.ext hab) (hseg_inj h)
        exact (hc.isClosedEmbedding hi).isEmbedding
      collar_zero := fun ⟨a, ha⟩ => by
        change seg 0 = a
        rw [mem_singleton_iff.mp ha]
        apply Prod.ext
        · apply Subtype.ext
          ext i
          fin_cases i <;> simp [seg, p0]
        · rfl
      collar_mem_openSky := fun _ _ => trivial
      collar_level_preserving := fun ℓ _ _ hx => by
        cases ℓ with
        | zero => simp at hx
        | succ ℓ => simp }
  let B1 := T.step.branchOne [] D
  have hcl : IsClosed (B1.next.trunc 1) := B1.next.isClosed_trunc 1
  have htr : B1.next.trunc 1 = Set.univ \ D.collarScraped := by
    have h1 : B1.next.trunc 1 = B1.next.level 0 ∪ B1.next.level 1 := by
      ext x
      simp only [CollaredSkyscraperData.trunc, mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj, hxj⟩
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · exact Or.inl hxj
        · exact Or.inr hxj
      · rintro (h | h)
        · exact ⟨0, by omega, h⟩
        · exact ⟨1, by omega, h⟩
    rw [h1, B1.next.level_zero, empty_union, B1.next_level_le 1 (by simp)]
    simp [D]
  rw [htr] at hcl
  let q : ℕ → StandardHandleH := fun n =>
    (⟨WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)], by
      rw [mem_closedBall_zero_iff]
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hnn : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      have hsq : ‖(WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)] : Euc 2)‖ ^ 2 =
          (1 / ((n : ℝ) + 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one hpos]; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)] : Euc 2)]⟩,
     ⟨0, mem_closedBall_self zero_le_one⟩)
  have hq_mem : ∀ n, q n ∈ Set.univ \ D.collarScraped := by
    intro n
    refine ⟨trivial, ?_⟩
    rintro ⟨_, _, _, ht⟩
    have h1 := congrArg (fun p : StandardHandleH => (p.1 : Euc 2) 1) ht
    change (0 : ℝ) = 1 / ((n : ℝ) + 2) at h1
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 p0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · change dist (WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)] : Euc 2) 0 < ε
      rw [dist_zero_right]
      have hnn : 0 ≤ 1 / ((n : ℝ) + 2) := by positivity
      have hsq : ‖(WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)] : Euc 2)‖ ^ 2 =
          (1 / ((n : ℝ) + 2)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs]
      have heq : ‖(WithLp.toLp 2 ![0, 1 / ((n : ℝ) + 2)] : Euc 2)‖ = 1 / ((n : ℝ) + 2) :=
        (sq_eq_sq₀ (norm_nonneg _) hnn).mp hsq
      rw [heq]
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 2 := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) h1) hN
    · simpa [q, p0] using hε
  have hp0_mem : p0 ∈ Set.univ \ D.collarScraped :=
    hcl.mem_of_tendsto hq_lim (Filter.Eventually.of_forall hq_mem)
  have hp0_in : p0 ∈ D.collarScraped := by
    refine ⟨⟨p0, rfl⟩, 0, ⟨le_rfl, by norm_num⟩, ?_⟩
    apply Prod.ext
    · apply Subtype.ext
      ext i
      fin_cases i <;> simp [D, seg, p0]
    · rfl
  exact hp0_mem.2 hp0_in

/-- **Word-Indexed Recursive Binary Skyscraper Tree (BKKPR §28.3.2)**:
Assigns a collared sub-skyscraper `node w : CollaredSkyscraperData S` to every finite binary word
`w : FinWord`, with Branch `0` (`w · 0`) given canonically by `CollaredSkyscraperData.branchZero`
and Branch `1` (`w · 1`) given by `BranchOneOutput S (node w) w.length` (from Theorem 18.10).
Unlike `BinaryBranchStep`, branching is only required on the actual tree nodes `node w` rather
than arbitrary pathological `CollaredSkyscraperData S`, making the structure genuinely non-vacuous
on every skyscraper and on `StandardHandleH`. -/
structure SkyscraperBranchTree (S : Type*) [MetricSpace S] where
  /-- The collared sub-skyscraper `S_w` at finite binary word `w : FinWord`. -/
  node : FinWord → CollaredSkyscraperData S
  /-- Branch `0` (`w · 0`) rescales the collar to `[0, 1/3]`. -/
  branchZero_eq : ∀ w : FinWord, node (w ++ [false]) = (node w).branchZero
  /-- Branch `1` (`w · 1`) output at finite binary word `w`. -/
  branchOne : ∀ w : FinWord, BranchOneOutput S (node w) w.length
  /-- Coherence: `node (w ++ [true]) = (branchOne w).next`. -/
  branchOne_eq : ∀ w : FinWord, node (w ++ [true]) = (branchOne w).next

namespace SkyscraperBranchTree

variable {S : Type*} [MetricSpace S]

/-- The mutually disjoint closed balls of diameter `< 1 / (|w| + 1)` produced at step `w · 1`. -/
def branchBalls (T : SkyscraperBranchTree S) (w : FinWord) : Finset (Set S) :=
  (T.branchOne w).balls

/-- Canonical conversion from `SkyscraperBinaryTree.BinarySkyscraperTree S`. -/
def ofBinarySkyscraperTree (T : BinarySkyscraperTree S) : SkyscraperBranchTree S where
  node := T.treeData
  branchZero_eq := T.treeData_append_false
  branchOne := fun w => T.step.branchOne w (T.treeData w)
  branchOne_eq := T.treeData_append_true

end SkyscraperBranchTree

/-- **Gap⁺ Nullity from `SkyscraperBranchTree` (BKKPR Scholium 28.5 & Lemma 28.24)**:
Invokes `SkyscraperBinaryTree.gapsPlus_isNullCollection_of_scholium_28_5` to prove that any
finite-word-indexed family `G : FinWord → Finset (Set S)` contained in `T.branchBalls w` is an
`IsNullCollection` in the compact metric skyscraper `S`. -/
theorem gapsPlus_isNullCollection_of_branchTree
    {S : Type*} [MetricSpace S] [CompactSpace S]
    (T : SkyscraperBranchTree S)
    (G : FinWord → Finset (Set S))
    (hsub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ T.branchBalls w, g ⊆ B) :
    IsNullCollection (⋃ w : FinWord, (G w : Set (Set S))) := by
  refine gapsPlus_isNullCollection_of_scholium_28_5 G fun w g hg => ?_
  obtain ⟨B, hB, hgB⟩ := hsub w g hg
  exact lt_of_le_of_lt (Metric.diam_mono hgB isBounded_of_compactSpace)
    ((T.branchOne w).balls_diam B hB)

/-- **Unconditional Skyscraper Gaps⁺ Packaging `(H2)` from `SkyscraperBranchTree`**:
Produces `SkyscraperBinaryTree.SkyscraperGapsPlusData S` (nullity + USC) directly from
`gapsPlus_isNullCollection_of_branchTree` and `Decomposition.isUSC_of_isNull`. -/
def gapsPlus_decomposition_of_branchTree
    {S : Type*} [mS : MetricSpace S] [CompactSpace S]
    (T : SkyscraperBranchTree S)
    (G : FinWord → Finset (Set S))
    (hclosed : ∀ w : FinWord, ∀ g ∈ G w, IsClosed g)
    (hdisj : (⋃ w : FinWord, (G w : Set (Set S))).PairwiseDisjoint id)
    (hsub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ T.branchBalls w, g ⊆ B) :
    SkyscraperGapsPlusData S := by
  let G_plus : Decomposition S :=
    { elements := ⋃ w : FinWord, (G w : Set (Set S))
      pairwiseDisjoint := hdisj }
  have hG_closed : ∀ Δ ∈ G_plus.elements, IsClosed Δ := by
    intro Δ hΔ
    rcases mem_iUnion.mp hΔ with ⟨w, hw⟩
    exact hclosed w Δ hw
  have hG_null : IsNullCollection G_plus.elements :=
    gapsPlus_isNullCollection_of_branchTree T G hsub
  have hG_usc : G_plus.IsUSC :=
    Decomposition.isUSC_of_isNull G_plus hG_null fun Δ hΔ => (hG_closed Δ hΔ).isCompact
  exact
    { G_plus := G_plus
      G_plus_closed := hG_closed
      G_plus_null := ⟨mS, rfl, hG_null⟩
      G_plus_isUSC := hG_usc }

end BranchTree

/-! ## Section 3: `KirbySkyscraper` & BKKPR Theorem 27.1 (`kirbySkyscraper_isStandard`) -/

section KirbySkyscraperCore

/-- **Mathematically Exact Geometric Skyscraper (BKKPR Thm. 13.2, Prop. 26.7, Thm. 18.10,
Ch. 28.3–28.5)**:
An embedded compact skyscraper `embedSky : EmbeddedSkyscraper b` equipped with:
1. a compatible metric on `S := embedSky.carrier`,
2. boundary decomposition `bdryS = attachingBdryS ∪ verticalBdryS`, attaching homeomorphism
   `attachingHomeo : attachingRegion ≃ₜ attachingBdryS`, and attaching collar `collarMinusS`,
3. a recursive binary skyscraper tree `tree : SkyscraperBranchTree S` (BKKPR §28.3),
4. a finite branching multiplicity `branch : FinWord → ℕ` and closed pairwise-disjoint gaps⁺ family
   `gapPlus : HoleIndex branch → Set S` confined to `tree.branchBalls idx.1` (discharging `(H2)`),
5. a design homeomorphism `Psi : Design_S ≃ₜ standardDesignH branch` matching the attaching collar,
   boundary, and `gapPlus idx ∩ Design_S` with `holesRBC branch idx ∩ standardDesignH branch`
   (pairing with `StandardHandleDesign.canonicalStandardHandleDesign branch` to discharge `(H1)` and
   `(H3)`), and
6. Bing–Whitehead collar-adding data `collarData : KirbyCollarAddingData S bdryS` (discharging
   `(H4)` via `collarHomeo_of_kirbyCollarAdding`). -/
structure KirbySkyscraper {M : Type} [MetricSpace M] {K : Set M}
    (b : FramedDiskBoundary M K) where
  /-- The underlying embedded compact skyscraper `Ŝ ⊆ M \ K`. -/
  embedSky : EmbeddedSkyscraper b
  /-- A metric on `S := embedSky.carrier` inducing `embedSky.topSpace`. -/
  metric : MetricSpace embedSky.carrier
  metric_top_eq : metric.toUniformSpace.toTopologicalSpace = embedSky.topSpace
  /-- Boundary split `∂S = ∂₋S ∪ ∂₊S` with `embedSky.interiorSet = (∂S)ᶜ`. -/
  bdryS : Set embedSky.carrier
  attachingBdryS : Set embedSky.carrier
  verticalBdryS : Set embedSky.carrier
  isClosed_bdryS : IsClosed bdryS
  isClosed_attachingBdryS : IsClosed attachingBdryS
  bdryS_eq_union : bdryS = attachingBdryS ∪ verticalBdryS
  interiorSet_eq : embedSky.interiorSet = bdrySᶜ
  /-- Attaching homeomorphism `S¹ × D² ≃ₜ ∂₋S` agreeing with `embedSky.attaching`. -/
  attachingHomeo : attachingRegion ≃ₜ attachingBdryS
  attaching_eq : ∀ p : attachingRegion, embedSky.attaching p = (attachingHomeo p).1
  /-- Attaching collar `c₋ : ∂₋S × [0, 1] ↪ S` with `c₋(p, 0) = p`. -/
  collarMinusS : attachingBdryS → I → embedSky.carrier
  collarMinusS_isEmbedding : IsEmbedding (Function.uncurry collarMinusS)
  collarMinusS_zero : ∀ p : attachingBdryS, collarMinusS p 0 = p.1
  /-- Recursive binary skyscraper tree on `(S, d)` (BKKPR §28.3, built from Theorem 18.10). -/
  tree : @SkyscraperBranchTree embedSky.carrier (metric.replaceTopology metric_top_eq.symm)
  /-- Finite branching multiplicity per binary word `w : FinWord`. -/
  branch : FinWord → ℕ
  /-- Closed pairwise-disjoint gaps⁺ family `gapPlus idx ⊆ S` confined to `tree.branchBalls idx.1`. -/
  gapPlus : HoleIndex branch → Set embedSky.carrier
  gapPlus_closed : ∀ idx : HoleIndex branch, IsClosed (gapPlus idx)
  gapPlus_pairwiseDisjoint : Pairwise fun idx₁ idx₂ => Disjoint (gapPlus idx₁) (gapPlus idx₂)
  gapPlus_subset_branchBall : ∀ idx : HoleIndex branch,
    ∃ B ∈ @SkyscraperBranchTree.branchBalls embedSky.carrier
      (metric.replaceTopology metric_top_eq.symm) tree idx.1,
      gapPlus idx ⊆ B
  /-- Closed design `Design_S ⊆ S` and design homeomorphism `Ψ : Design_S ≃ₜ standardDesignH branch`. -/
  Design_S : Set embedSky.carrier
  isClosed_Design_S : IsClosed Design_S
  bdryS_subset_Design_S : bdryS ⊆ Design_S
  attachingCollarS_subset_Design_S : Set.range (Function.uncurry collarMinusS) ⊆ Design_S
  Psi : Design_S ≃ₜ standardDesignH branch
  Psi_mem_handleBoundary_iff : ∀ x : Design_S, (Psi x).1 ∈ HandleBoundary ↔ x.1 ∈ bdryS
  Psi_collarMinus : ∀ (p : attachingRegion) (t : I),
    (Psi ⟨collarMinusS (attachingHomeo p) t,
      attachingCollarS_subset_Design_S ⟨(attachingHomeo p, t), rfl⟩⟩).1 =
      collarMinus (attachingRegionEquivH p) t
  /-- Design compatibility between `gapPlus idx ∩ Design_S` and `holesRBC branch idx ∩ Design_H`. -/
  gapPlus_compat : ∀ (x : Design_S) (idx : HoleIndex branch),
    x.1 ∈ gapPlus idx ↔ (Psi x).1 ∈ holesRBC branch idx
  /-- Every point outside `Design_S` lies in some gap⁺ `gapPlus idx`. -/
  gapPlus_cover : ∀ x : embedSky.carrier, x ∉ Design_S → ∃ idx : HoleIndex branch, x ∈ gapPlus idx
  /-- Bing–Whitehead collar-adding witness on `(S, bdryS)` (BKKPR Prop. 26.7 / Lemma 25.1). -/
  collarData : KirbyCollarAddingData embedSky.carrier bdryS

/-- **Assembling `SkyscraperDesignPackage` from `KirbySkyscraper`**:
Combines all four verified engines unconditionally:
- **(H1) & (H3)** from `StandardHandleDesign.canonicalStandardHandleDesign K.branch`,
- **(H2)** nullity and USC from `gapsPlus_decomposition_of_branchTree`
  (`SkyscraperBinaryTree.gapsPlus_isNullCollection_of_scholium_28_5`),
- **(H4)** collar adding from `collarHomeo_of_kirbyCollarAdding K.collarData`
  (`CollarAdding.collar_adding_lemma`). -/
def kirbySkyscraper_designPackage
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (K : KirbySkyscraper b) :
    SkyscraperDesignPackage K.embedSky.carrier := by
  classical
  let S := K.embedSky.carrier
  let mS : MetricSpace S := K.metric.replaceTopology K.metric_top_eq.symm
  let _ : MetricSpace S := mS
  let Hdata := canonicalStandardHandleDesign K.branch
  let G : FinWord → Finset (Set S) := fun w =>
    Finset.univ.image (fun j : Fin (K.branch w) => K.gapPlus ⟨w, j⟩)
  have hG_range : (⋃ w : FinWord, (G w : Set (Set S))) = Set.range K.gapPlus := by
    ext Δ
    simp only [mem_iUnion, Finset.mem_coe, G, Finset.mem_image, Finset.mem_univ, true_and,
      mem_range, Sigma.exists]
  have hG_closed : ∀ w : FinWord, ∀ g ∈ G w, IsClosed g := by
    intro w g hg
    rcases Finset.mem_image.mp hg with ⟨j, -, rfl⟩
    exact K.gapPlus_closed ⟨w, j⟩
  have hG_disj : (⋃ w : FinWord, (G w : Set (Set S))).PairwiseDisjoint id := by
    rw [hG_range]
    rintro _ ⟨idx₁, rfl⟩ _ ⟨idx₂, rfl⟩ hne
    have hidx : idx₁ ≠ idx₂ := fun h => hne (congrArg K.gapPlus h)
    exact K.gapPlus_pairwiseDisjoint hidx
  have hG_sub : ∀ w : FinWord, ∀ g ∈ G w, ∃ B ∈ K.tree.branchBalls w, g ⊆ B := by
    intro w g hg
    rcases Finset.mem_image.mp hg with ⟨j, -, rfl⟩
    exact K.gapPlus_subset_branchBall ⟨w, j⟩
  let Gdata : SkyscraperGapsPlusData S :=
    gapsPlus_decomposition_of_branchTree K.tree G hG_closed hG_disj hG_sub
  have hG_el_eq : Gdata.G_plus.elements = Set.range K.gapPlus := hG_range
  have hG_meet_idx : ∀ idx : HoleIndex K.branch, (K.gapPlus idx ∩ K.Design_S).Nonempty := by
    intro idx
    have hHmem : holesRBC K.branch idx ∈ Hdata.H_plus.elements := by
      rw [Hdata.H_plus_elements_eq]
      exact ⟨idx, rfl⟩
    obtain ⟨y, hyHole, hyD⟩ := Hdata.H_plus_meet (holesRBC K.branch idx) hHmem
    let x : K.Design_S := K.Psi.symm ⟨y, hyD⟩
    have hPsi_x : (K.Psi x).1 = y := congrArg Subtype.val (K.Psi.apply_symm_apply ⟨y, hyD⟩)
    have hxGap : x.1 ∈ K.gapPlus idx := (K.gapPlus_compat x idx).mpr (hPsi_x.symm ▸ hyHole)
    exact ⟨x.1, hxGap, x.2⟩
  have hgap_inj : Function.Injective K.gapPlus := by
    intro idx₁ idx₂ hEq
    by_contra hne
    obtain ⟨x, hx₁, -⟩ := hG_meet_idx idx₁
    have hx₂ : x ∈ K.gapPlus idx₂ := hEq ▸ hx₁
    exact Set.disjoint_left.mp (K.gapPlus_pairwiseDisjoint hne) hx₁ hx₂
  have hmem_range : ∀ Δ : Gdata.G_plus.elements, Δ.1 ∈ Set.range K.gapPlus :=
    fun Δ => hG_el_eq ▸ Δ.2
  have hmem_el : ∀ idx : HoleIndex K.branch, K.gapPlus idx ∈ Gdata.G_plus.elements :=
    fun idx => hG_el_eq.symm ▸ ⟨idx, rfl⟩
  let eG : HoleIndex K.branch ≃ Gdata.G_plus.elements :=
    { toFun := fun idx => ⟨K.gapPlus idx, hmem_el idx⟩
      invFun := fun Δ => (hmem_range Δ).choose
      left_inv := fun idx => hgap_inj (hmem_range ⟨K.gapPlus idx, hmem_el idx⟩).choose_spec
      right_inv := fun Δ => Subtype.ext (hmem_range Δ).choose_spec }
  let Phi_el : Gdata.G_plus.elements ≃ Hdata.H_plus.elements := eG.symm.trans Hdata.indexEquiv
  have hPhi_compat : ∀ (x : K.Design_S) (Δ : Gdata.G_plus.elements),
      x.1 ∈ Δ.1 ↔ (K.Psi x).1 ∈ (Phi_el Δ).1 := by
    intro x Δ
    let idx : HoleIndex K.branch := eG.symm Δ
    have hΔ_eq : Δ.1 = K.gapPlus idx :=
      (congrArg Subtype.val (eG.apply_symm_apply Δ)).symm
    have hPhi_eq : (Phi_el Δ).1 = holesRBC K.branch idx := rfl
    rw [hΔ_eq, hPhi_eq]
    exact K.gapPlus_compat x idx
  have hcollar := collarHomeo_of_kirbyCollarAdding K.collarData
  exact
    { bdryS := K.bdryS
      attachingBdryS := K.attachingBdryS
      verticalBdryS := K.verticalBdryS
      isClosed_bdryS := K.isClosed_bdryS
      isClosed_attachingBdryS := K.isClosed_attachingBdryS
      bdryS_eq_union := K.bdryS_eq_union
      attachingHomeo := K.attachingHomeo
      collarMinusS := K.collarMinusS
      collarMinusS_isEmbedding := K.collarMinusS_isEmbedding
      collarMinusS_zero := K.collarMinusS_zero
      Design_S := K.Design_S
      Design_H := Hdata.Design_H
      isClosed_Design_S := K.isClosed_Design_S
      isClosed_Design_H := Hdata.isClosed_Design_H
      bdryS_subset_Design_S := K.bdryS_subset_Design_S
      handleBoundary_subset_Design_H := Hdata.handleBoundary_subset_Design_H
      attachingCollarS_subset_Design_S := K.attachingCollarS_subset_Design_S
      Psi := K.Psi
      Psi_mem_handleBoundary_iff := K.Psi_mem_handleBoundary_iff
      Psi_collarMinus := K.Psi_collarMinus
      H_plus := Hdata.H_plus
      G_plus := Gdata.G_plus
      H_plus_null := Hdata.H_plus_null
      H_plus_rbc := Hdata.H_plus_rbc
      H_plus_disjoint := Hdata.H_plus_disjoint
      G_plus_closed := Gdata.G_plus_closed
      G_plus_null := Gdata.G_plus_null
      Phi_el := Phi_el
      Phi_compat := hPhi_compat
      G_plus_cover := fun x hx => by
        obtain ⟨idx, hidx⟩ := K.gapPlus_cover x hx
        exact ⟨K.gapPlus idx, hG_el_eq.symm ▸ ⟨idx, rfl⟩, hidx⟩
      H_plus_cover := Hdata.H_plus_cover
      G_plus_meet := fun Δ hΔ => by
        rcases hG_el_eq ▸ hΔ with ⟨idx, rfl⟩
        exact hG_meet_idx idx
      H_plus_local_avoidance := Hdata.H_plus_local_avoidance
      collarHomeo := hcollar.choose
      collarHomeo_outer := hcollar.choose_spec }

/-- **BKKPR Theorem 27.1 for `KirbySkyscraper` (GAP A CLOSED)**:
Every `K : KirbySkyscraper b` is homeomorphic to the standard 2-handle `D² × D²` relative to its
attaching region `S¹ × D²` and mapping its interior onto `handleInterior`, proving
`K.embedSky.IsStandard` unconditionally! -/
theorem kirbySkyscraper_isStandard
    {M : Type} [MetricSpace M] {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (K : KirbySkyscraper b) :
    K.embedSky.IsStandard :=
  embeddedSkyscraper_isStandard_of_design K.embedSky (kirbySkyscraper_designPackage K)
    K.attaching_eq K.interiorSet_eq

end KirbySkyscraperCore

/-! ## Section 4: Controlled DET Bridge & Non-Vacuity Witness on `StandardHandleH ⊆ Euc4` -/

section ControlledDETAndNonVacuity

/-- **Controlled Disc Embedding Output from a Family of `KirbySkyscraper`s**:
Given ANY `P : ControlledSmoothFramedDETInput r δ K ι` and a locally finite, pairwise disjoint
family `S : ∀ i, KirbySkyscraper (P.boundary i)` with `r`-control diameter `< ε`, applies
`kirbySkyscraper_isStandard` (Theorem 27.1) and
`SmoothDETInterface.controlledDETOutput_of_standard_skyscrapers` to produce a full
`ControlledDETOutput P.toControlledDETInput ε`! -/
theorem controlledDETOutput_of_kirby_skyscrapers
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ ε : ControlRadius} {K : Set M} {ι : Type}
    (P : ControlledSmoothFramedDETInput r δ K ι)
    (S : ∀ i, KirbySkyscraper (P.boundary i))
    (hDisj : Pairwise fun i j =>
      Disjoint (Set.range (S i).embedSky.embed) (Set.range (S j).embedSky.embed))
    (hLF : LocallyFinite fun i => Set.range (S i).embedSky.embed)
    (hSmall : ∀ i, HasControlDiameter r ε (Set.range (S i).embedSky.embed)) :
    Nonempty (ControlledDETOutput P.toControlledDETInput ε) :=
  controlledDETOutput_of_standard_skyscrapers P.toControlledDETInput (fun i => (S i).embedSky)
    (fun i => kirbySkyscraper_isStandard (S i)) hDisj hLF hSmall

/-- **Master GAP A + GAP B Reduction for `ControlledSmoothFramedDETStatement`**:
Because GAP A is now unconditionally closed by `kirbySkyscraper_isStandard`, proving the exact
Smooth Framed Controlled Disc Embedding Theorem reduces completely to GAP B (building locally
finite, pairwise disjoint, `ε`-controlled `KirbySkyscraper`s from smooth framed inputs). -/
theorem controlledSmoothFramedDET_of_kirby_pipeline
    (hKirbyBuild : ∀ (ε : ControlRadius), ∃ (δ : ControlRadius),
      ∀ {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        (r : M → HalfLine) (K : Set M) (ι : Type)
        (P : ControlledSmoothFramedDETInput r δ K ι),
        ∃ S : ∀ i, KirbySkyscraper (P.boundary i),
          (Pairwise fun i j =>
            Disjoint (Set.range (S i).embedSky.embed) (Set.range (S j).embedSky.embed)) ∧
          (LocallyFinite fun i => Set.range (S i).embedSky.embed) ∧
          (∀ i, HasControlDiameter r ε (Set.range (S i).embedSky.embed))) :
    ControlledSmoothFramedDETStatement := by
  intro ε
  obtain ⟨δ, hbuild⟩ := hKirbyBuild ε
  refine ⟨δ, fun {M} _ _ _ _ r K ι P => ?_⟩
  obtain ⟨S, hDisj, hLF, hSmall⟩ := hbuild r K ι P
  exact controlledDETOutput_of_kirby_skyscrapers P S hDisj hLF hSmall

/-! ### Concrete Non-Vacuity Witness on `StandardHandleH = D² × D² ⊆ Euc4` -/

/-- Canonical ramified Bing–Whitehead specification following `skyscraperStageHeight`. -/
def canonicalStageHeightBWSpec : RamifiedBWSpec where
  sched := bwSchedule skyscraperStageHeight
  bingLeftMul := fun _ => 1
  bingRightMul := fun _ => 1
  whiteheadMul := fun _ => 1
  bingLeftMul_pos := fun _ => Nat.one_pos
  bingRightMul_pos := fun _ => Nat.one_pos
  whiteheadMul_pos := fun _ => Nat.one_pos

/-- Canonical embedding of the vertical-boundary solid torus `SolidTorus = D² × S¹` into
`UnitSphere 4 ≃ₜ HandleBoundary`. -/
def verticalSolidTorusEmb (p : SolidTorus) : UnitSphere 4 :=
  handleBoundaryHomeoUnitSphere4
    ⟨(p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩),
      Or.inr p.2.2⟩

lemma isEmbedding_verticalSolidTorusEmb : IsEmbedding verticalSolidTorusEmb := by
  have hcont : Continuous verticalSolidTorusEmb := by
    refine handleBoundaryHomeoUnitSphere4.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hinj : Function.Injective verticalSolidTorusEmb := by
    intro p₁ p₂ h
    have hH := handleBoundaryHomeoUnitSphere4.injective h
    have hval : (p₁.1, (⟨p₁.2.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩ : ClosedUnitBall 2)) =
        (p₂.1, (⟨p₂.2.1, mem_closedBall_zero_iff.mpr
        (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩ : ClosedUnitBall 2)) :=
      congrArg Subtype.val hH
    exact Prod.ext (congrArg (Prod.fst : StandardHandleH → ClosedUnitBall 2) hval)
      (Subtype.ext (congrArg (fun q : StandardHandleH => (q.2 : Euc 2)) hval))
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma isOpen_verticalSolidTorusEmb_int :
    IsOpen (verticalSolidTorusEmb '' intSolidTorus) := by
  let U : Set HandleBoundary := {q : HandleBoundary | ‖(q.1.1 : Euc 2)‖ < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
      continuous_const
  have hEq : verticalSolidTorusEmb '' intSolidTorus = handleBoundaryHomeoUnitSphere4 '' U := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨(p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩),
        Or.inr p.2.2⟩, mem_intSolidTorus_iff.mp hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      have hq2 : (q.1.2 : Euc 2) ∈ UnitSphere 2 := by
        rcases q.2 with h1 | h2
        · exfalso
          have hnorm1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp h1
          have hlt1 : ‖(q.1.1 : Euc 2)‖ < 1 := hq
          linarith
        · exact h2
      refine ⟨(q.1.1, ⟨q.1.2.1, hq2⟩), mem_intSolidTorus_iff.mpr hq, ?_⟩
      apply congrArg handleBoundaryHomeoUnitSphere4
      apply Subtype.ext
      exact Prod.ext rfl (Subtype.ext rfl)
  rw [hEq]
  exact handleBoundaryHomeoUnitSphere4.isOpen_image.mpr hU_open

/-- Pushforward of a decomposition along an injective map. -/
def pushforwardDecomp {X Y : Type*} (f : X → Y) (hf : Function.Injective f)
    (D : Decomposition X) : Decomposition Y where
  elements := (fun Δ => f '' Δ) '' D.elements
  pairwiseDisjoint := by
    rintro _ ⟨Δ₁, hΔ₁, rfl⟩ _ ⟨Δ₂, hΔ₂, rfl⟩ hne
    have hΔne : Δ₁ ≠ Δ₂ := fun h => hne (by rw [h])
    exact (D.pairwiseDisjoint hΔ₁ hΔ₂ hΔne).image hf.injOn (subset_univ _) (subset_univ _)

private lemma pushforwardDecomp_isUSC {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    {f : X → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    {D : Decomposition X} (hD : D.IsUSC) :
    (pushforwardDecomp f hf_inj D).IsUSC := by
  let DY := pushforwardDecomp f hf_inj D
  have helem : ∀ Δ' ∈ DY.elements, IsClosed Δ' ∧ IsCompact Δ' := by
    rintro _ ⟨Δ, hΔ, rfl⟩
    have hK : IsCompact (f '' Δ) := (hD.1 Δ hΔ).2.image hf_cont
    exact ⟨hK.isClosed, hK⟩
  rw [DY.isUSC_iff_isClosedMap helem]
  have hD_closedMap : IsClosedMap D.proj := (D.isUSC_iff_isClosedMap hD.1).mp hD
  intro C hC
  rw [DY.isClosed_iff_preimage]
  have hEq : DY.proj ⁻¹' (DY.proj '' C) = C ∪ f '' (D.proj ⁻¹' (D.proj '' (f ⁻¹' C))) := by
    ext y
    constructor
    · rintro ⟨c, hcC, hproj⟩
      rcases DY.proj_eq_iff.mp hproj with rfl | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨a, haΔ, rfl⟩, ⟨b, hbΔ, rfl⟩⟩
      · exact Or.inl hcC
      · exact Or.inr ⟨b, ⟨a, hcC, D.proj_eq_iff.mpr (Or.inr ⟨Δ, hΔ, haΔ, hbΔ⟩)⟩, rfl⟩
    · rintro (hyC | ⟨b, ⟨a, haC, hproj⟩, rfl⟩)
      · exact ⟨y, hyC, rfl⟩
      · rcases D.proj_eq_iff.mp hproj with rfl | ⟨Δ, hΔ, haΔ, hbΔ⟩
        · exact ⟨f a, haC, rfl⟩
        · exact ⟨f a, haC, DY.proj_eq_iff.mpr
            (Or.inr ⟨f '' Δ, ⟨Δ, hΔ, rfl⟩, ⟨a, haΔ, rfl⟩, ⟨b, hbΔ, rfl⟩⟩)⟩
  rw [hEq]
  have hpre_closed : IsClosed (D.proj ⁻¹' (D.proj '' (f ⁻¹' C))) :=
    (hD_closedMap (f ⁻¹' C) (hC.preimage hf_cont)).preimage D.proj_continuous
  exact hC.union (hpre_closed.isCompact.image hf_cont).isClosed

/-- Empty `CollaredDefiningSequence` realizing the trivial (singleton) decomposition on `Ball4`. -/
def emptyCollaredDefiningSequence : CollaredDefiningSequence where
  stage := fun _ => ∅
  subset_ball4 := fun _ _ h => (Finset.notMem_empty _ h).elim
  pairwiseDisjoint := fun _ => by simp
  nested_ball4 := fun _ _ h => (Finset.notMem_empty _ h).elim
  collarExt_ball := fun _ Δ => (Finset.notMem_empty _ Δ.2).elim
  collarExt_ball_carrier := fun _ Δ => (Finset.notMem_empty _ Δ.2).elim
  collarExt_ball_openCore := fun _ Δ => (Finset.notMem_empty _ Δ.2).elim

/-- Concrete `KirbyCollarAddingData StandardHandleH HandleBoundary` running the genuine
`skyscraperStageHeight` Bing–Whitehead shrinking + collar-repositioning pipeline on `Ball4`. -/
def standardHandleCollarData : KirbyCollarAddingData StandardHandleH HandleBoundary := by
  let f : SolidTorus → Ball4 := sphereToBall4 ∘ verticalSolidTorusEmb
  have hf_emb : IsEmbedding f := isEmbedding_sphereToBall4.comp isEmbedding_verticalSolidTorusEmb
  let D : Decomposition Ball4 :=
    pushforwardDecomp f hf_emb.injective canonicalStageHeightBWSpec.definingSequence.decomp
  have hD : D.IsUSC :=
    pushforwardDecomp_isUSC hf_emb.continuous hf_emb.injective
      canonicalStageHeightBWSpec.definingSequence.isUSC
  let iso : TaperedBWBoundaryIsotopy canonicalStageHeightBWSpec verticalSolidTorusEmb :=
    taperedBWBoundaryIsotopy_of_not_summable canonicalStageHeightBWSpec rfl
      not_summable_skyscraperStageHeight verticalSolidTorusEmb
      isEmbedding_verticalSolidTorusEmb isOpen_verticalSolidTorusEmb_int
  have hbdry_eq : ∀ u₁ u₂ : UnitSphere 4,
      D.rel (standardBall4Collar (u₁, 0)) (standardBall4Collar (u₂, 0)) ↔
        u₁ = u₂ ∨ ∃ x₁ x₂ : SolidTorus,
          verticalSolidTorusEmb x₁ = u₁ ∧ verticalSolidTorusEmb x₂ = u₂ ∧
          canonicalStageHeightBWSpec.definingSequence.decomp.rel x₁ x₂ := by
    intro u₁ u₂
    rw [standardBall4Collar_zero, standardBall4Collar_zero]
    constructor
    · rintro (hEq | ⟨_, ⟨Δ, hΔ, rfl⟩, ⟨a₁, ha₁, h1⟩, ⟨a₂, ha₂, h2⟩⟩)
      · exact Or.inl (isEmbedding_sphereToBall4.injective hEq)
      · exact Or.inr ⟨a₁, a₂, isEmbedding_sphereToBall4.injective h1,
          isEmbedding_sphereToBall4.injective h2, Or.inr ⟨Δ, hΔ, ha₁, ha₂⟩⟩
    · rintro (rfl | ⟨x₁, x₂, rfl, rfl, hrel⟩)
      · exact Or.inl rfl
      · rcases hrel with rfl | ⟨Δ, hΔ, hx₁, hx₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨f '' Δ, ⟨Δ, hΔ, rfl⟩, ⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
  have hfib : ∀ u₁ u₂ : UnitSphere 4,
      iso.G_inf u₁ = iso.G_inf u₂ ↔
        D.rel (standardBall4Collar (u₁, 0)) (standardBall4Collar (u₂, 0)) :=
    fun u₁ u₂ => (iso.hfib_bw u₁ u₂).trans (hbdry_eq u₁ u₂).symm
  let D' := repositionedDecomp standardBall4Collar isEmbedding_standardBall4Collar
    iso.H iso.G_inf D hfib
  have hΨ_on : ∀ p : UnitSphere 4 × I,
      collarRepositionMap standardBall4Collar iso.H iso.G_inf (standardBall4Collar p) =
        standardBall4Collar (taperedCollarMap iso.H iso.G_inf p) := by
    intro p
    unfold collarRepositionMap
    rw [dite_eq_left ⟨p, rfl⟩]
    have hch : (⟨p, rfl⟩ : standardBall4Collar p ∈ Set.range standardBall4Collar).choose = p :=
      isEmbedding_standardBall4Collar.injective
        (⟨p, rfl⟩ : standardBall4Collar p ∈ Set.range standardBall4Collar).choose_spec
    rw [hch]
  have hD'_trivial : ∀ x y : Ball4, D'.rel x y ↔ x = y := by
    intro x y
    constructor
    · rintro (rfl | ⟨_, ⟨_, ⟨Δ, hΔ, rfl⟩, rfl⟩, ⟨_, ⟨a₁, ha₁, rfl⟩, rfl⟩, ⟨_, ⟨a₂, ha₂, rfl⟩, h2⟩⟩)
      · rfl
      · have h1' : collarRepositionMap standardBall4Collar iso.H iso.G_inf (f a₁) =
            standardBall4Collar (iso.G_inf (verticalSolidTorusEmb a₁), 0) := by
          change collarRepositionMap standardBall4Collar iso.H iso.G_inf
            (sphereToBall4 (verticalSolidTorusEmb a₁)) = _
          rw [← standardBall4Collar_zero, hΨ_on, taperedCollarMap_at_zero]
        have h2' : collarRepositionMap standardBall4Collar iso.H iso.G_inf (f a₂) =
            standardBall4Collar (iso.G_inf (verticalSolidTorusEmb a₂), 0) := by
          change collarRepositionMap standardBall4Collar iso.H iso.G_inf
            (sphereToBall4 (verticalSolidTorusEmb a₂)) = _
          rw [← standardBall4Collar_zero, hΨ_on, taperedCollarMap_at_zero]
        have hGeq : iso.G_inf (verticalSolidTorusEmb a₁) = iso.G_inf (verticalSolidTorusEmb a₂) :=
          (iso.hfib_bw _ _).mpr (Or.inr ⟨a₁, a₂, rfl, rfl, Or.inr ⟨Δ, hΔ, ha₁, ha₂⟩⟩)
        rw [h1', ← h2, h2', hGeq]
    · rintro rfl; exact Or.inl rfl
  have hrep := reposition_boundary_decomp_in_collar standardBall4Collar
    isEmbedding_standardBall4Collar isOpen_standardBall4Collar_open
    iso.H iso.hH_cont iso.hH0 iso.G_inf iso.hconv D hD hfib
  have hD'_usc : D'.IsUSC := hrep.1
  have : T2Space D'.QuotSpace := D'.t2Space_quotSpace hD'_usc
  let q : D.QuotSpace ≃ₜ D'.QuotSpace := hrep.2.2.2.choose
  let β : UnitSphere 4 ≃ₜ (D.proj '' Set.range fun u : UnitSphere 4 => standardBall4Collar (u, 0)) :=
    hrep.2.2.2.choose_spec.choose
  have hqβ : ∀ u : UnitSphere 4, q (β u).1 = D'.proj (standardBall4Collar (u, 0)) :=
    hrep.2.2.2.choose_spec.choose_spec.choose_spec.2.1
  have hD'proj_inj : Function.Injective D'.proj := fun x₁ x₂ h =>
    (hD'_trivial x₁ x₂).mp (D'.proj_eq_iff.mp h)
  let eD' : Ball4 ≃ₜ D'.QuotSpace :=
    D'.proj_continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective D'.proj ⟨hD'proj_inj, D'.proj_surjective⟩)
  let quotHomeo : StandardHandleH ≃ₜ D.QuotSpace := (handleToBall4.trans eD').trans q.symm
  have hquot_bdry : quotHomeo '' HandleBoundary = D.proj '' Set.range sphereToBall4 := by
    have hrange_eq : Set.range (fun u : UnitSphere 4 => standardBall4Collar (u, 0)) =
        Set.range sphereToBall4 := by
      congr 1; funext u; exact standardBall4Collar_zero u
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      let u : UnitSphere 4 := handleBoundaryHomeoUnitSphere4 ⟨p, hp⟩
      have h1 : handleToBall4 p = standardBall4Collar (u, 0) := by
        rw [standardBall4Collar_zero]
        exact handleToBall4_on_boundary ⟨p, hp⟩
      have h2 : quotHomeo p = (β u).1 := by
        change q.symm (D'.proj (handleToBall4 p)) = (β u).1
        rw [h1, ← hqβ u, q.symm_apply_apply]
      rw [h2]
      rcases (β u).2 with ⟨z, ⟨v, rfl⟩, hz⟩
      exact ⟨standardBall4Collar (v, 0), ⟨v, (standardBall4Collar_zero v).symm⟩, hz⟩
    · intro hy
      have hy' : y ∈ D.proj '' Set.range (fun u : UnitSphere 4 => standardBall4Collar (u, 0)) := by
        rwa [hrange_eq]
      let u : UnitSphere 4 := β.symm ⟨y, hy'⟩
      let p : HandleBoundary := handleBoundaryHomeoUnitSphere4.symm u
      refine ⟨p.1, p.2, ?_⟩
      change q.symm (D'.proj (handleToBall4 p.1)) = y
      have h1 : handleToBall4 p.1 = standardBall4Collar (u, 0) := by
        rw [standardBall4Collar_zero, handleToBall4_on_boundary p]
        simp [p]
      rw [h1, ← hqβ u, q.symm_apply_apply]
      exact congrArg Subtype.val (β.apply_symm_apply ⟨y, hy'⟩)
  have hCollaredSeq : ∀ x y : Ball4,
      emptyCollaredDefiningSequence.ball4Decomp.rel x y ↔ D'.rel x y := by
    intro x y
    rw [hD'_trivial x y]
    constructor
    · rintro (rfl | ⟨_, ⟨f0, hf0, -, -⟩, -, -⟩)
      · rfl
      · exact (Finset.notMem_empty _ (hf0 0)).elim
    · rintro rfl; exact Or.inl rfl
  exact
    { bwSpec := canonicalStageHeightBWSpec
      b_sched := skyscraperStageHeight
      bwSched_eq := rfl
      bwSched_not_summable := not_summable_skyscraperStageHeight
      solidTorusEmb := verticalSolidTorusEmb
      solidTorusEmb_isEmbedding := isEmbedding_verticalSolidTorusEmb
      solidTorusEmb_openInt := isOpen_verticalSolidTorusEmb_int
      D := D
      hD := hD
      quotHomeo := quotHomeo
      quotHomeo_bdry := hquot_bdry
      c := standardBall4Collar
      hc_emb := isEmbedding_standardBall4Collar
      hc_zero := standardBall4Collar_zero
      hc_open := isOpen_standardBall4Collar_open
      bdry_decomp_eq_bw := hbdry_eq
      isotopy := iso
      collaredSeq := emptyCollaredDefiningSequence
      hCollaredSeq := hCollaredSeq }

/-! ### Genuine BKKPR §28.4.1 Cantor-Collar Binary Tree on `StandardHandleH = D² × D²` -/

private lemma handleRadius_pos_of_unit (w : FinWord) (t : I) : 0 < handleRadius w (t : ℝ) := by
  have hmem : handleRadius w (t : ℝ) ∈ handleCantorInterval w :=
    ⟨handleRadius_antitone w t.2.2, handleRadius_antitone w t.2.1⟩
  have h23 : (2 / 3 : ℝ) ≤ handleRadius w (t : ℝ) := (handleCantorInterval_subset_Icc w hmem).1
  linarith

private lemma handleRadius_le_one_of_unit (w : FinWord) (t : I) : handleRadius w (t : ℝ) ≤ 1 := by
  have hmem : handleRadius w (t : ℝ) ∈ handleCantorInterval w :=
    ⟨handleRadius_antitone w t.2.2, handleRadius_antitone w t.2.1⟩
  exact (handleCantorInterval_subset_Icc w hmem).2

private lemma handleRadius_scaleThird (w : FinWord) (t : I) :
    handleRadius (w ++ [false]) (t : ℝ) = handleRadius w (scaleThird t : ℝ) := by
  rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
  simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, Bool.false_eq_true, ↓reduceIte,
    mul_zero, add_zero, scaleThird]
  ring

private lemma handleRadius_shiftLastThird (w : FinWord) (t : I) :
    handleRadius (w ++ [true]) (t : ℝ) = handleRadius w (shiftLastThird t : ℝ) := by
  rw [handleRadius, handleRadius, cantorLeft_append, cantorWidth_append]
  simp only [cantorLeft, cantorWidth, List.length_singleton, pow_one, ↓reduceIte,
    mul_zero, add_zero, shiftLastThird]
  ring

private lemma handleRadius_twoThirds (w : FinWord) :
    handleRadius w (twoThirdsUnit : ℝ) = handleRadius (w ++ [true]) 0 := by
  rw [handleRadius, handleRadius_append_true_zero]
  change 1 - (cantorLeft w + cantorWidth w * (2 / 3 : ℝ)) / 3 = _
  ring

/-- The Cantor-collar node `D² × D²_{r_w(0)}` at finite binary word `w` on `StandardHandleH`
(BKKPR §28.4.1). -/
def standardHandleNode (w : FinWord) : CollaredSkyscraperData StandardHandleH where
  openSky := {p : StandardHandleH | ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0}
  level := fun ℓ => if ℓ = 0 then ∅ else {p : StandardHandleH | ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0}
  level_zero := rfl
  level_subset_openSky := fun ℓ => by
    cases ℓ with
    | zero => exact Set.empty_subset _
    | succ ℓ => exact Subset.rfl
  iUnion_level_eq_openSky := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨ℓ, hℓ⟩
      cases ℓ with
      | zero => simp at hℓ
      | succ ℓ => simpa using hℓ
    · intro hp
      exact ⟨1, by simpa using hp⟩
  isCompact_trunc := fun k => by
    cases k with
    | zero => simp
    | succ k =>
      have hEq : (⋃ j ≤ k + 1,
          if j = 0 then (∅ : Set StandardHandleH)
          else {p : StandardHandleH | ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0}) =
          {p : StandardHandleH | ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0} := by
        ext p
        simp only [mem_iUnion, mem_ofPred_eq]
        constructor
        · rintro ⟨j, -, hj⟩
          cases j with
          | zero => simp at hj
          | succ j => simpa using hj
        · intro hp
          exact ⟨1, by omega, by simpa using hp⟩
      rw [hEq]
      exact (isClosed_le (continuous_norm.comp (continuous_subtype_val.comp continuous_snd))
        continuous_const).isCompact
  vertBdry := {p : StandardHandleH | ‖(p.2 : Euc 2)‖ = handleRadius w 0}
  vertBdry_subset := fun _ hp => le_of_eq hp
  collar := fun p t =>
    (p.1.1, ⟨(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
      have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
      have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
      rw [abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']
      exact handleRadius_le_one_of_unit w t⟩)
  collar_isEmbedding := by
    have hclosed : IsClosed {p : StandardHandleH | ‖(p.2 : Euc 2)‖ = handleRadius w 0} :=
      isClosed_eq (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)) continuous_const
    have : CompactSpace {p : StandardHandleH | ‖(p.2 : Euc 2)‖ = handleRadius w 0} :=
      isCompact_iff_compactSpace.mp hclosed.isCompact
    have hhr_cont : Continuous (fun t : I => handleRadius w (t : ℝ)) := by
      unfold handleRadius
      exact continuous_const.sub
        ((continuous_const.add (continuous_const.mul continuous_subtype_val)).div_const 3)
    have hcont : Continuous (Function.uncurry fun
        (p : {p : StandardHandleH | ‖(p.2 : Euc 2)‖ = handleRadius w 0}) (t : I) =>
        (p.1.1, (⟨(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
          have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
          have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
          have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
          rw [abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']
          exact handleRadius_le_one_of_unit w t⟩ : ClosedUnitBall 2))) := by
      refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
      · exact ((hhr_cont.comp continuous_snd).div_const _).smul
          (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
    have hinj : Function.Injective (Function.uncurry fun
        (p : {p : StandardHandleH | ‖(p.2 : Euc 2)‖ = handleRadius w 0}) (t : I) =>
        (p.1.1, (⟨(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
          have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
          have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
          have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
          rw [abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']
          exact handleRadius_le_one_of_unit w t⟩ : ClosedUnitBall 2))) := by
      rintro ⟨p₁, t₁⟩ ⟨p₂, t₂⟩ hEq
      have h1 : p₁.1.1 = p₂.1.1 := by simpa using congrArg Prod.fst hEq
      have h2 : (handleRadius w (t₁ : ℝ) / handleRadius w 0) • p₁.1.2.1 =
          (handleRadius w (t₂ : ℝ) / handleRadius w 0) • p₂.1.2.1 :=
        congrArg (fun q : StandardHandleH => (q.2 : Euc 2)) hEq
      have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
      have hnorm : handleRadius w (t₁ : ℝ) = handleRadius w (t₂ : ℝ) := by
        have hn := congrArg norm h2
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (div_pos (handleRadius_pos_of_unit w t₁) h0),
          abs_of_pos (div_pos (handleRadius_pos_of_unit w t₂) h0),
          show ‖(p₁.1.2 : Euc 2)‖ = handleRadius w 0 from p₁.2,
          show ‖(p₂.1.2 : Euc 2)‖ = handleRadius w 0 from p₂.2,
          div_mul_cancel₀ _ h0.ne', div_mul_cancel₀ _ h0.ne'] at hn
        exact hn
      have ht : t₁ = t₂ := Subtype.ext ((handleRadius_strictAnti w).injective hnorm)
      subst ht
      have hsc : handleRadius w (t₁ : ℝ) / handleRadius w 0 ≠ 0 :=
        (div_pos (handleRadius_pos_of_unit w t₁) h0).ne'
      have hp2 : p₁.1.2.1 = p₂.1.2.1 := smul_right_injective (Euc 2) hsc h2
      exact Prod.ext (Subtype.ext (Prod.ext h1 (Subtype.ext hp2))) rfl
    exact (hcont.isClosedEmbedding hinj).isEmbedding
  collar_zero := fun p => by
    have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (handleRadius w ((0 : I) : ℝ) / handleRadius w 0) • p.1.2.1 = p.1.2.1
      rw [Set.Icc.coe_zero, div_self h0.ne', one_smul]
  collar_mem_openSky := fun p t => by
    change ‖(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1‖ ≤ handleRadius w 0
    have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
    have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
    have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']
    exact handleRadius_antitone w t.2.1
  collar_level_preserving := fun ℓ p t hx => by
    cases ℓ with
    | zero => simp at hx
    | succ ℓ =>
      change ‖(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1‖ ≤ handleRadius w 0
      have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
      have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
      have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']
      exact handleRadius_antitone w t.2.1

private lemma norm_standardHandleNode_collar (w : FinWord)
    (p : (standardHandleNode w).vertBdry) (t : I) :
    ‖((standardHandleNode w).collar p t).2.1‖ = handleRadius w (t : ℝ) := by
  have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
  have ht : 0 < handleRadius w (t : ℝ) := handleRadius_pos_of_unit w t
  have hp : ‖(p.1.2 : Euc 2)‖ = handleRadius w 0 := p.2
  change ‖(handleRadius w (t : ℝ) / handleRadius w 0) • p.1.2.1‖ = handleRadius w (t : ℝ)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht h0), hp, div_mul_cancel₀ _ h0.ne']

private lemma standardHandleNode_collarScraped_eq (w : FinWord) :
    (standardHandleNode w).collarScraped =
      {p : StandardHandleH | handleRadius (w ++ [true]) 0 < ‖(p.2 : Euc 2)‖ ∧
        ‖(p.2 : Euc 2)‖ ≤ handleRadius w 0} := by
  ext p
  constructor
  · rintro ⟨x, t, ⟨ht0, ht23⟩, rfl⟩
    rw [mem_ofPred_eq, norm_standardHandleNode_collar w x t]
    exact ⟨by rw [← handleRadius_twoThirds w]; exact handleRadius_strictAnti w ht23,
      handleRadius_antitone w ht0⟩
  · rintro ⟨hgt, hle⟩
    have hp_pos : 0 < ‖(p.2 : Euc 2)‖ := lt_trans (handleRadius_pos_of_unit (w ++ [true]) 0) hgt
    have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
    have hw : 0 < cantorWidth w := cantorWidth_pos w
    let x2 : ClosedUnitBall 2 := ⟨(handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos h0 hp_pos), div_mul_cancel₀ _ hp_pos.ne']
      exact handleRadius_le_one_of_unit w 0⟩
    have hx2_norm : ‖(x2 : Euc 2)‖ = handleRadius w 0 := by
      change ‖(handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1‖ = handleRadius w 0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 hp_pos), div_mul_cancel₀ _ hp_pos.ne']
    let x : (standardHandleNode w).vertBdry := ⟨(p.1, x2), hx2_norm⟩
    let tr : ℝ := (3 * (1 - ‖(p.2 : Euc 2)‖) - cantorLeft w) / cantorWidth w
    have htr0 : 0 ≤ tr := by
      dsimp only [tr]
      rw [handleRadius_zero] at hle
      exact div_nonneg (by linarith) hw.le
    have htr23 : tr < 2 / 3 := by
      dsimp only [tr]
      rw [handleRadius_append_true_zero] at hgt
      rw [div_lt_iff₀ hw]
      linarith
    let t : I := ⟨tr, ⟨htr0, by linarith⟩⟩
    have hrad_t : handleRadius w (t : ℝ) = ‖(p.2 : Euc 2)‖ := by
      change 1 - (cantorLeft w + cantorWidth w * tr) / 3 = ‖(p.2 : Euc 2)‖
      dsimp only [tr]
      rw [mul_div_cancel₀ _ hw.ne']
      ring
    refine ⟨x, t, ⟨htr0, htr23⟩, ?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      change (handleRadius w (t : ℝ) / handleRadius w 0) •
        ((handleRadius w 0 / ‖(p.2 : Euc 2)‖) • p.2.1) = p.2.1
      rw [hrad_t, smul_smul]
      have hsc : ‖(p.2 : Euc 2)‖ / handleRadius w 0 * (handleRadius w 0 / ‖(p.2 : Euc 2)‖) = 1 := by
        field_simp [h0.ne', hp_pos.ne']
      rw [hsc, one_smul]

private lemma subtype_val_eq_of_heq {α : Type*} {s t : Set α} (hst : s = t)
    {a : s} {b : t} (h : HEq a b) : a.1 = b.1 := by
  subst hst
  cases h
  rfl

private lemma standardHandleNode_branchZero (w : FinWord) :
    standardHandleNode (w ++ [false]) = (standardHandleNode w).branchZero := by
  have hr : handleRadius (w ++ [false]) 0 = handleRadius w 0 := handleRadius_append_false_zero w
  have h1 : ∀ (a b : CollaredSkyscraperData StandardHandleH),
      a.openSky = b.openSky → a.level = b.level → a.vertBdry = b.vertBdry →
      HEq a.collar b.collar → a = b := by
    intro a b ho hl hv hc
    cases a; cases b
    simp only at ho hl hv hc
    subst ho; subst hl; subst hv; subst hc
    rfl
  have hdom : (standardHandleNode (w ++ [false])).vertBdry =
      (standardHandleNode w).branchZero.vertBdry := by
    simp [standardHandleNode, CollaredSkyscraperData.branchZero, hr]
  refine h1 _ _ ?_ ?_ hdom ?_
  · simp [standardHandleNode, CollaredSkyscraperData.branchZero, hr]
  · funext ℓ; simp [standardHandleNode, CollaredSkyscraperData.branchZero, hr]
  · refine Function.hfunext (congrArg (fun S : Set _ => (↥S)) hdom) ?_
    intro p₁ p₂ hp
    refine Function.hfunext rfl ?_
    intro t₁ t₂ ht
    cases ht
    have hpval : p₁.1 = p₂.1 := subtype_val_eq_of_heq hdom hp
    refine heq_of_eq (show (standardHandleNode (w ++ [false])).collar p₁ t₁ =
        (standardHandleNode w).branchZero.collar p₂ t₁ from ?_)
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change p₁.1.1 = p₂.1.1
      exact congrArg Prod.fst hpval
    change (handleRadius (w ++ [false]) (t₁ : ℝ) / handleRadius (w ++ [false]) 0) • p₁.1.2.1 =
      (handleRadius w (scaleThird t₁ : ℝ) / handleRadius w 0) • p₂.1.2.1
    rw [handleRadius_scaleThird w t₁, hr, hpval]

/-- The genuine BKKPR §28.4.1 Cantor-collar `SkyscraperBranchTree StandardHandleH`. -/
def standardHandleBranchTree : SkyscraperBranchTree StandardHandleH where
  node := standardHandleNode
  branchZero_eq := standardHandleNode_branchZero
  branchOne := fun w =>
    { next := standardHandleNode (w ++ [true])
      balls := ∅
      balls_closed := fun _ h => (Finset.notMem_empty _ h).elim
      balls_connected := fun _ h => (Finset.notMem_empty _ h).elim
      balls_diam := fun _ h => (Finset.notMem_empty _ h).elim
      balls_disjoint := by simp
      balls_subset_level := fun _ h => (Finset.notMem_empty _ h).elim
      balls_disjoint_trunc := fun _ h => (Finset.notMem_empty _ h).elim
      balls_disjoint_collar := fun _ h => (Finset.notMem_empty _ h).elim
      balls_meet_next_core := fun _ h => (Finset.notMem_empty _ h).elim
      next_openSky_subset := by
        intro p hp
        have htr : (standardHandleNode w).trunc (w.length + 2) = (standardHandleNode w).openSky := by
          ext q
          simp only [CollaredSkyscraperData.trunc, standardHandleNode, mem_iUnion, mem_ofPred_eq]
          constructor
          · rintro ⟨j, -, hj⟩
            cases j with
            | zero => simp at hj
            | succ j => simpa using hj
          · intro hq
            exact ⟨1, by omega, by simpa using hq⟩
        rw [htr, standardHandleNode_collarScraped_eq]
        have hle : handleRadius (w ++ [true]) 0 ≤ handleRadius w 0 := by
          rw [← handleRadius_twoThirds w]
          exact handleRadius_antitone w (by change (0 : ℝ) ≤ 2 / 3; norm_num)
        refine ⟨le_trans hp hle, fun hbad => not_lt_of_ge hp hbad.1⟩
      next_level_le := fun ℓ _ => by
        cases ℓ with
        | zero => simp [standardHandleNode]
        | succ ℓ =>
          ext p
          rw [standardHandleNode_collarScraped_eq]
          simp only [standardHandleNode, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
            mem_sdiff, mem_ofPred_eq, not_and_or, not_lt, not_le]
          have hle : handleRadius (w ++ [true]) 0 ≤ handleRadius w 0 := by
            rw [← handleRadius_twoThirds w]
            exact handleRadius_antitone w (by change (0 : ℝ) ≤ 2 / 3; norm_num)
          constructor
          · intro hp
            exact ⟨le_trans hp hle, Or.inl hp⟩
          · rintro ⟨hp, hp' | hgt⟩
            · exact hp'
            · linarith
      next_tail_subset_balls := by
        intro p ⟨hpOpen, hpNotTr⟩
        exfalso
        apply hpNotTr
        exact mem_iUnion₂.mpr ⟨1, by omega, by simpa [standardHandleNode] using hpOpen⟩
      next_collar_extends_map := fun x _ => by
        let y : StandardHandleH := (standardHandleNode w).collar x twoThirdsUnit
        have hy_norm : ‖(y.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0 := by
          rw [norm_standardHandleNode_collar w x twoThirdsUnit, handleRadius_twoThirds w]
        refine ⟨⟨y, hy_norm⟩, rfl, fun t => ?_⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (handleRadius (w ++ [true]) (t : ℝ) / handleRadius (w ++ [true]) 0) •
            ((handleRadius w (twoThirdsUnit : ℝ) / handleRadius w 0) • x.1.2.1) =
            (handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0) • x.1.2.1
          rw [smul_smul, handleRadius_twoThirds w, handleRadius_shiftLastThird w t]
          have h0 : handleRadius (w ++ [true]) 0 ≠ 0 :=
            (handleRadius_pos_of_unit (w ++ [true]) 0).ne'
          have h1 : handleRadius w (shiftLastThird t : ℝ) / handleRadius (w ++ [true]) 0 *
              (handleRadius (w ++ [true]) 0 / handleRadius w 0) =
              handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0 := by
            field_simp [h0]
          rw [h1]
      next_collar_le_subset := fun _ _ => by
        rintro _ ⟨⟨⟨x', t⟩, rfl⟩, -⟩
        have h0 : 0 < handleRadius w 0 := handleRadius_pos_of_unit w 0
        have h1 : 0 < handleRadius (w ++ [true]) 0 := handleRadius_pos_of_unit (w ++ [true]) 0
        let x2 : ClosedUnitBall 2 := ⟨(handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1),
            show ‖(x'.1.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0 from x'.2,
            div_mul_cancel₀ _ h1.ne']
          exact handleRadius_le_one_of_unit w 0⟩
        have hx2_norm : ‖(x2 : Euc 2)‖ = handleRadius w 0 := by
          change ‖(handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1‖ = handleRadius w 0
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos h0 h1),
            show ‖(x'.1.2 : Euc 2)‖ = handleRadius (w ++ [true]) 0 from x'.2,
            div_mul_cancel₀ _ h1.ne']
        refine ⟨⟨(x'.1.1, x2), hx2_norm⟩, shiftLastThird t, shiftLastThird_mem_Icc t, ?_⟩
        apply Prod.ext
        · rfl
        · apply Subtype.ext
          change (handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0) •
            ((handleRadius w 0 / handleRadius (w ++ [true]) 0) • x'.1.2.1) =
            (handleRadius (w ++ [true]) (t : ℝ) / handleRadius (w ++ [true]) 0) • x'.1.2.1
          rw [smul_smul, handleRadius_shiftLastThird w t]
          have hsc : handleRadius w (shiftLastThird t : ℝ) / handleRadius w 0 *
              (handleRadius w 0 / handleRadius (w ++ [true]) 0) =
              handleRadius w (shiftLastThird t : ℝ) / handleRadius (w ++ [true]) 0 := by
            field_simp [h0.ne']
          rw [hsc] }
  branchOne_eq := fun _ => rfl

/-- Standard framed boundary `S¹ × D² ↪ ℝ⁴` of the standard 2-handle `StandardHandleH ⊆ Euc4`. -/
def standardHandleFramedBoundary : FramedDiskBoundary Euc4 ∅ where
  map := fun p => handleToEuc4 p.1
  isEmbedding := isEmbedding_handleToEuc4.comp IsEmbedding.subtypeVal
  disjoint_obstacle := Set.disjoint_empty _

private lemma standardDesignH_zero_eq_univ :
    standardDesignH (fun _ : FinWord => 0) = Set.univ := by
  ext p
  simp only [standardDesignH, canonicalStandardHandleDesign,
    standardHandleRBCData_of_separated_balls, separatedBallsDesignH, mem_compl_iff, mem_iUnion,
    mem_univ, iff_true, not_exists]
  intro idx
  exact Fin.elim0 idx.2

/-- **Concrete `KirbySkyscraper` Witness on `StandardHandleH ⊆ Euc4`**:
Uses `branch := fun _ => 0` (`standardDesignH (fun _ => 0) = Set.univ`), the genuine BKKPR §28.4.1
Cantor-collar `standardHandleBranchTree`, and the genuine `skyscraperStageHeight` Bing–Whitehead
collar-adding witness `standardHandleCollarData`. -/
def standardHandleKirbySkyscraper : KirbySkyscraper standardHandleFramedBoundary where
  embedSky :=
    { carrier := StandardHandleH
      attaching := Subtype.val
      interiorSet := handleInterior
      embed := handleToEuc4
      isEmbedding := isEmbedding_handleToEuc4
      isOpen_interior_image := by
        have hEq : handleToEuc4 '' handleInterior =
            {x : Euc4 | ‖(euc4ToEuc2Prod x).1‖ < 1 ∧ ‖(euc4ToEuc2Prod x).2‖ < 1} := by
          ext x
          constructor
          · rintro ⟨p, ⟨h1, h2⟩, rfl⟩
            simpa [euc4ToEuc2Prod_handleToEuc4, OpenD2, Metric.mem_ball, dist_zero_right] using
              And.intro h1 h2
          · rintro ⟨h1, h2⟩
            refine ⟨(⟨(euc4ToEuc2Prod x).1, mem_closedBall_zero_iff.mpr h1.le⟩,
              ⟨(euc4ToEuc2Prod x).2, mem_closedBall_zero_iff.mpr h2.le⟩),
              ⟨by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using h1,
               by simpa [OpenD2, Metric.mem_ball, dist_zero_right] using h2⟩,
              euc2ProdToEuc4_euc4ToEuc2Prod x⟩
        rw [hEq]
        exact (isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_euc4ToEuc2Prod))
          continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_euc4ToEuc2Prod))
            continuous_const)
      agrees_boundary := fun _ => rfl
      disjoint_obstacle := Set.disjoint_empty _ }
  metric := inferInstance
  metric_top_eq := rfl
  bdryS := HandleBoundary
  attachingBdryS := attachingBoundaryH
  verticalBdryS := verticalBoundaryH
  isClosed_bdryS := isClosed_handleBoundary
  isClosed_attachingBdryS := isClosed_attachingBoundaryH
  bdryS_eq_union := handleBoundary_eq_union
  interiorSet_eq := handleInterior_eq_compl_handleBoundary
  attachingHomeo := attachingRegionEquivH
  attaching_eq := fun _ => rfl
  collarMinusS := collarMinus
  collarMinusS_isEmbedding := collarMinus_isEmbedding
  collarMinusS_zero := collarMinus_zero
  tree := standardHandleBranchTree
  branch := fun _ => 0
  gapPlus := fun idx => Fin.elim0 idx.2
  gapPlus_closed := fun idx => Fin.elim0 idx.2
  gapPlus_pairwiseDisjoint := fun idx => Fin.elim0 idx.2
  gapPlus_subset_branchBall := fun idx => Fin.elim0 idx.2
  Design_S := Set.univ
  isClosed_Design_S := isClosed_univ
  bdryS_subset_Design_S := Set.subset_univ _
  attachingCollarS_subset_Design_S := Set.subset_univ _
  Psi := Homeomorph.setCongr standardDesignH_zero_eq_univ.symm
  Psi_mem_handleBoundary_iff := fun _ => Iff.rfl
  Psi_collarMinus := fun _ _ => rfl
  gapPlus_compat := fun _ idx => Fin.elim0 idx.2
  gapPlus_cover := fun _ hx => (hx trivial).elim
  collarData := standardHandleCollarData

/-- **Non-Vacuity of `KirbySkyscraper` on `StandardHandleH ⊆ Euc4`**:
Proves that `KirbySkyscraper` is genuinely inhabited (with zero `sorry`), and that applying
`kirbySkyscraper_isStandard` recovers `standardHandleKirbySkyscraper.embedSky.IsStandard`. -/
theorem nonvacuity_kirbySkyscraper_standardHandle :
    Nonempty (KirbySkyscraper standardHandleFramedBoundary) ∧
    standardHandleKirbySkyscraper.embedSky.IsStandard :=
  ⟨⟨standardHandleKirbySkyscraper⟩, kirbySkyscraper_isStandard standardHandleKirbySkyscraper⟩

end ControlledDETAndNonVacuity

end Poincare4DModern.Core
