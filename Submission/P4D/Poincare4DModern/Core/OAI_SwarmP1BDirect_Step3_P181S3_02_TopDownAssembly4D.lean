import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_03B_PushOffAndDownToStage34D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Module 02:
# Top-Down Assembly of `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`
(`OAI_SwarmP1BDirect_Step3_P181S3_02_TopDownAssembly4D`)

Implements the complete top-down reduction of
**`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`** to exactly **3 explicit named `Prop` pieces**
(`P1`, `P2`, `P3`), proving the ENTIRE global pairwise-separation `Nat.rec` loop, finite live-slot
pre-allocation, non-blowup `(12, 40) + 2*(12, 40) = (36, 120) ≤ (48, 499)` hop-jump, eventual
stabilization, and `F7_pos ∪ F7_neg` merging into `P1BStep3Prop181Step3Data D H5` unconditionally:

1. **Section 1 — Indices, Mixed-Chain Helpers, `baseNonReg` & `pushAvoidSet`**:
   - `P1BStep3P181S3PosIdx'`, `P1BStep3P181S3NegIdx'`, `p1bStep3_p181s3_negBranch`,
     `p1bStep3_p181s3_mRoom`, `p1bStep3_p181s3_baseNonReg` (proved `IsClosed`),
     `p1bStep3_p181s3_pushAvoidSet`, and tower-disjointness helpers for arbitrary `SwarmLevel4OutletDisk`s.
2. **Section 2 — The 3 Explicit Named `Prop` Pieces (`k = 3`)**:
   - `P1BStep3P181S3_P1_HandleRoomsAndNegGenPos` (`P1`): compact-closure pairwise-disjoint open
     handle rooms `Ω_pkg s ⊆ mixedRoom s.1 3 10` containing `K_dual_core s` + boundary-shrunk
     `G_pos_sh`, plus globally mutually transverse, finite-DP, triple-free balanced `(-)`-side caps
     `G0` inside `mixedRoom k 12 40` avoiding `⋃ s, Ω_pkg s`.
   - `P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear` (`P2`): per-handle `(+)`-side balanced
     outlet disks `F7_pos` inside `Ω_pkg s \ Z_bad` + abstract live-slot family `Slot` (`M_slots s`
     slots) equipped with the Stage-3 clearing operation `clearStage3`.
   - `P1BStep3P181S3_P3_PushOffAndPushDownToStage3` (`P3`): push-off + push-down driver (`C → C₂`)
     with minimal `hK_base : Disjoint K_prot (p1bStep3_p181s3_pushAvoidSet (T6_all l) (dec l) s)`.
3. **Section 3 — Single-Pair Separation Step (`(a, b₀)`) & Inner `Fin` Induction**.
4. **Section 4 — Global `Nat.rec` Loop, Stabilization, & `p1bStep3_p181s3_step3_of_pieces`**.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Indices, Mixed-Chain Helpers, `baseNonReg` & `pushAvoidSet` -/

section SetupAndGeometry

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global index of `(+)`-side terminals on `P2.T6₂`. -/
abbrev P1BStep3P181S3PosIdx' (P2 : P1BStep3Prop181Step2Data D H5) : Type :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}

/-- Global index of `(-)`-side terminals on `P2.T6₂`. -/
abbrev P1BStep3P181S3NegIdx' (P2 : P1BStep3Prop181Step2Data D H5) : Type :=
  Σ k : OG.κ, {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}

/-- Map each `(-)`-side terminal `b = ⟨l, s⟩` to its Stage-3 branch `⟨l, i₁, i₂⟩`. -/
def p1bStep3_p181s3_negBranch (P2 : P1BStep3Prop181Step2Data D H5)
    (b : P1BStep3P181S3NegIdx' P2) : P1BStep3UniDualMinusStage3Idx P2 :=
  let j := ((P2.dec₂ b.1).terminalToSigma b.2.1).1
  ⟨b.1, j.1, ⟨j.2.1, b.2.2⟩⟩

/-- Mixed-chain open ball of radius `(a, b)` around `(T6 k).collar.collarMap anchorCollarPt`. -/
def p1bStep3_p181s3_mRoom (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) (a b : ℕ) : Set M :=
  {x : M | P1BStep3MixedChain r ε a b x ((T6 k).collar.collarMap p1bStep3_t6_anchorCollarPt)}

lemma p1bStep3_p181s3_mRoom_isOpen (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a b : ℕ} (hab : 1 ≤ a ∨ 1 ≤ b) :
    IsOpen (p1bStep3_p181s3_mRoom T6 k a b) :=
  p1bStep3_mixedChain_isOpen_left P.continuous_r hab _

lemma p1bStep3_p181s3_mRoom_mono (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a₁ b₁ a₂ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    p1bStep3_p181s3_mRoom T6 k a₁ b₁ ⊆ p1bStep3_p181s3_mRoom T6 k a₂ b₂ :=
  fun _ hx => p1bStep3_mixedChain_mono ha hb hx

lemma p1bStep3_p181s3_H5U_sub_mRoom (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    (k : OG.κ) {a b : ℕ} (hb : 1 ≤ b) :
    H5.U k ⊆ p1bStep3_p181s3_mRoom T6 k a b := fun _ hx =>
  p1bStep3_mixedChain_mono (Nat.zero_le a) hb (p1bStep3_mixedChain_of_mem_H5U (T6 k) hx)

lemma p1bStep3_p181s3_jump_36_120 (T6 : ∀ k, P1BDirectRerootedSixLevel D H5.U k)
    {k l : OG.κ} {C₀ G C_prev C_new : Set M}
    (hC₀ : C₀ ⊆ p1bStep3_p181s3_mRoom T6 k 12 40)
    (hG : G ⊆ p1bStep3_p181s3_mRoom T6 l 12 40)
    (hPrev : C_prev ⊆ p1bStep3_p181s3_mRoom T6 k 36 120)
    (hHit : (C₀ ∩ G).Nonempty)
    (hNew : C_new ⊆ C_prev ∪ p1bStep3_p181s3_mRoom T6 l 12 40) :
    C_new ⊆ p1bStep3_p181s3_mRoom T6 k 36 120 := by
  intro y hy
  rcases hNew hy with hyP | hyR
  · exact hPrev hyP
  · obtain ⟨x, hxC, hxG⟩ := hHit
    exact p1bStep3_mixedChain_jump (hC₀ hxC) (hG hxG) hyR

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma p1bStep3_p181s3_lf_inter_cpt {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {S : Set M} (hS : IsCompact S) :
    {i : α | (f i ∩ S).Nonempty}.Finite := by
  have hcov : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ {i : α | (f i ∩ U).Nonempty}.Finite := by
    intro x
    obtain ⟨V, hVx, hfin⟩ := hlf x
    obtain ⟨U, hUV, hUo, hxU⟩ := _root_.mem_nhds_iff.mp hVx
    exact ⟨U, hUo, hxU, hfin.subset fun i hi => hi.mono (inter_subset_inter_right _ hUV)⟩
  choose U hUo hxU hfinU using hcov
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hS.elim_finite_subcover_image (fun x _ => hUo x)
    (fun x hx => mem_biUnion hx (hxU x))
  refine (ht_fin.biUnion fun x _ => hfinU x).subset fun i ⟨y, hyf, hyS⟩ => ?_
  obtain ⟨x, hxt, hyU⟩ := mem_iUnion₂.mp (ht_cov hyS)
  exact mem_biUnion hxt ⟨y, hyf, hyU⟩

/-- Exact non-regular-Stage-3 part of the global union of all base carriers for a `(-)`-side
Stage-3 branch `s = ⟨l, i₁, i₂⟩`. -/
def p1bStep3_p181s3_baseNonReg (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2) : Set M :=
  (⋃ m : OG.κ, (P2.T6₂ m).baseCarrier) \
    ((P2.T6₂ s.1).Φ ''
      (((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.parametrization ''
        ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.sites.regularInterior))

/-- Exact minimal tower set that `K_prot` must avoid during the Stage-6→Stage-3 push-down on
target terminal `s` of `T6`. -/
def p1bStep3_p181s3_pushAvoidSet {l : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (s : T6.tower.Terminal) : Set M :=
  let σ := dec.terminalToSigma s
  let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
  T6.Φ '' (T6.tower.terminalBoundary s).support ∪
  T6.Φ '' ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.parametrization ''
    (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.regularInterior) ∪
  T6.Φ '' ((dec.r₅ i₁ i₂ i₃ i₄).surface.image ∪ (dec.r₄ i₁ i₂ i₃).surface.image) ∪
  T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles)

lemma p1bStep3_p181s3_pushAvoidSet_sub_baseCarrier {l : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (s : T6.tower.Terminal) :
    p1bStep3_p181s3_pushAvoidSet T6 dec s ⊆ T6.baseCarrier := by
  let σ := dec.terminalToSigma s
  let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
  have hsub1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
  have hsub2 : (dec.h₂ i₁ i₂).support ⊆ T6.tower.support := (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂).trans hsub1
  have hsub3 : (dec.h₃ i₁ i₂ i₃).support ⊆ T6.tower.support := (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.child_subset _ i₃).trans hsub2
  have hsub4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ T6.tower.support := (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.child_subset _ i₄).trans hsub3
  have hsub5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ T6.tower.support := (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.child_subset _ i₅).trans hsub4
  have hr3 : (dec.r₃ i₁ i₂).surface.image ⊆ T6.tower.support :=
    ((dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)).trans hsub2
  have hr4 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ T6.tower.support :=
    ((dec.r₄ i₁ i₂ i₃).body.trans (congrArg Tower.support (dec.eq₄ i₁ i₂ i₃) ▸ Tower.stage _)).trans hsub3
  have hr5 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ T6.tower.support :=
    ((dec.r₅ i₁ i₂ i₃ i₄).body.trans (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stage _)).trans hsub4
  have hr6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image ⊆ T6.tower.support :=
    ((dec.r₆ i₁ i₂ i₃ i₄ i₅).body.trans (congrArg Tower.support (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stage _)).trans hsub5
  refine union_subset (union_subset (union_subset ?_ ?_) ?_) ?_
  · exact (image_mono ((T6.tower.outlet_subset s).trans subset_union_left)).trans subset_union_left
  · exact (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans (hr6.trans subset_union_left))).trans subset_union_left
  · exact (image_mono ((union_subset hr5 hr4).trans subset_union_left)).trans subset_union_left
  · exact (image_mono ((image_mono fun _ hx => ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior hx).1).trans
      (hr3.trans subset_union_left))).trans subset_union_left

lemma p1bStep3_p181s3_pushAvoidSet_sub_baseNonReg
    (P2 : P1BStep3Prop181Step2Data D H5)
    (b : P1BStep3P181S3NegIdx' P2) (s' : P1BStep3UniDualMinusStage3Idx P2) :
    p1bStep3_p181s3_pushAvoidSet (P2.T6₂ b.1) (P2.dec₂ b.1) b.2.1 ⊆
      p1bStep3_p181s3_baseNonReg P2 s' := by
  intro y hy
  have hyBase : y ∈ (P2.T6₂ b.1).baseCarrier :=
    p1bStep3_p181s3_pushAvoidSet_sub_baseCarrier (P2.T6₂ b.1) (P2.dec₂ b.1) b.2.1 hy
  refine ⟨mem_iUnion.mpr ⟨b.1, hyBase⟩, ?_⟩
  by_cases hkl : b.1 = s'.1
  · rcases s' with ⟨l', j₁, ⟨j₂, hj₂⟩⟩
    rcases b with ⟨l, ⟨s, hs⟩⟩
    dsimp only at hkl; subst hkl
    let T6 := P2.T6₂ l; let dec := P2.dec₂ l
    let σ := dec.terminalToSigma s
    let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
    have ha₂' : (Tower.attach (dec.r₂ j₁) (dec.h₂ j₁)).Admissible := dec.eq₂ j₁ ▸ ha₁.sub j₁
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
    have ha₃' : (Tower.attach (dec.r₃ j₁ j₂) (dec.h₃ j₁ j₂)).Admissible := dec.eq₃ j₁ j₂ ▸ ha₂'.sub j₂
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
    have hT_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
    have hr3'_W : (dec.r₃ j₁ j₂).surface.image ⊆ T6.W :=
      ((dec.r₃ j₁ j₂).body.trans (congrArg Tower.support (dec.eq₃ j₁ j₂) ▸ Tower.stage _)).trans
        ((congrArg Tower.support (dec.eq₂ j₁) ▸ Tower.child_subset _ j₂).trans
          ((congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ j₁).trans hT_W))
    have hReg'_int_h2 : (dec.r₃ j₁ j₂).surface.parametrization '' (dec.r₃ j₁ j₂).surface.sites.regularInterior ⊆
        (dec.h₂ j₁ j₂).interiorSupport := by
      rintro _ ⟨x, hx, rfl⟩
      rw [dec.eq₃ j₁ j₂]
      exact Tower.stageInterior_subset _ (Or.inl ((dec.r₃ j₁ j₂).surface.interiorImage_eq_image ▸
        mem_image_of_mem _ hx.1))
    have hReg'_int_h1 : (dec.h₂ j₁ j₂).interiorSupport ⊆ (dec.h₁ j₁).interiorSupport :=
      dec.eq₂ j₁ ▸ ((dec.h₂ j₁ j₂).nostrict.trans (ha₂'.inside j₂))
    -- Every point of `pushAvoidSet` maps from `h₂(i₁, i₂).support`
    have hy_in_h2 : ∃ z ∈ (dec.h₂ i₁ i₂).support,
        (z ∈ (dec.h₃ i₁ i₂ i₃).support ∨ z ∈ (dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ∧
        T6.Φ z = y := by
      have hsub3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
      have hsub4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
      have hsub5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
      have hr4 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support :=
        (dec.r₄ i₁ i₂ i₃).body.trans (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _)
      have hr5 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support :=
        ((dec.r₅ i₁ i₂ i₃ i₄).body.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _)).trans hsub4
      have hr6 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support :=
        ((dec.r₆ i₁ i₂ i₃ i₄ i₅).body.trans (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _)).trans (hsub5.trans hsub4)
      have hs_h3 : (T6.tower.terminalBoundary s).support ⊆ (dec.h₃ i₁ i₂ i₃).support := by
        have hEq : s = dec.terminalToSigma.symm σ := (dec.terminalToSigma.symm_apply_apply s).symm
        have ha₆ : (Tower.attach (dec.r₆ i₁ i₂ i₃ i₄ i₅) (dec.h₆ i₁ i₂ i₃ i₄ i₅)).Admissible :=
          dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ ha₅.sub i₅
        have hgerm : SameBoundaryGerm (T6.tower.terminalBoundary s).chart
            ((dec.r₆ i₁ i₂ i₃ i₄ i₅).outletCircle σ.2).chart := by
          rw [hEq, dec.terminalBoundary_symm σ.1 σ.2]; exact ha₆.entry σ.2
        rw [hgerm.framedCircle_image_eq]
        exact (((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary_subset_interior σ.2.1).trans sdiff_subset).trans hr6
      rcases hy with ((h1 | h2) | h3) | h4
      · rcases h1 with ⟨z, hz, rfl⟩; exact ⟨z, hsub3 (hs_h3 hz), Or.inl (hs_h3 hz), rfl⟩
      · rcases h2 with ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨_, hsub3 (hr6 (mem_image_of_mem _ hx.1.1)), Or.inl (hr6 (mem_image_of_mem _ hx.1.1)), rfl⟩
      · rcases h3 with ⟨z, hz5 | hz4, rfl⟩
        · exact ⟨z, hsub3 (hr5 hz5), Or.inl (hr5 hz5), rfl⟩
        · exact ⟨z, hsub3 (hr4 hz4), Or.inl (hr4 hz4), rfl⟩
      · rcases h4 with ⟨z, ⟨x, hx, rfl⟩, rfl⟩
        have hz_r3 : (dec.r₃ i₁ i₂).surface.parametrization x ∈ (dec.h₂ i₁ i₂).support :=
          (dec.r₃ i₁ i₂).body (mem_image_of_mem _ ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior hx).1)
            |> (dec.eq₃ i₁ i₂ ▸ Tower.stage _)
        exact ⟨_, hz_r3, Or.inr ⟨x, hx, rfl⟩, rfl⟩
    rintro ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    obtain ⟨z, hz_h2, hz_cases, hz_eq⟩ := hy_in_h2
    have hz_W : z ∈ T6.W :=
      ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂) hz_h2 |>
        (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁)) |> hT_W
    have hzx : z = (dec.r₃ j₁ j₂).surface.parametrization x :=
      T6.injective hz_W (hr3'_W (mem_image_of_mem _ hx_reg.1.1)) (hz_eq.trans hEq.symm)
    by_cases h1 : j₁ = i₁
    · subst h1
      by_cases h2 : j₂ = i₂
      · subst h2
        rcases hz_cases with hz_h3 | ⟨x', hx'_ax, hx'_eq⟩
        · have hct : z ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
            ha₃.contact i₃ ▸ ⟨subset_union_left (hzx ▸ mem_image_of_mem _ hx_reg.1.1), hz_h3⟩
          rw [(ha₃.entry i₃).framedCircle_image_eq, TowerStage.outletCircle,
            ((dec.r₃ i₁ i₂).surface.outgoingBoundary i₃.1).image_eq_range_circle] at hct
          obtain ⟨v, hv⟩ := hct
          rw [(dec.r₃ i₁ i₂).surface.circle_outgoingBoundary i₃.1] at hv
          have hxx := (dec.r₃ i₁ i₂).surface.embeddingOn_parametrization.injOn hx_reg.1.1
            ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior
              ((dec.r₃ i₁ i₂).surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1 (hzx.symm.trans hv.symm)
          exact hx_reg.2 (hxx ▸ (dec.r₃ i₁ i₂).surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
        · have hxx := (dec.r₃ i₁ i₂).surface.embeddingOn_parametrization.injOn hx_reg.1.1
            ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior hx'_ax).1 (hzx.symm.trans hx'_eq.symm)
          exact hx_reg.2 (hxx ▸ hx'_ax)
      · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2)
          (hReg'_int_h2 ⟨x, hx_reg, rfl⟩) (hzx ▸ hz_h2)
    · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1)
        (hReg'_int_h1 (hReg'_int_h2 ⟨x, hx_reg, rfl⟩))
        (hzx ▸ (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂ hz_h2))
  · rintro ⟨_, ⟨x, hx, rfl⟩, hEq⟩
    have hr3'_base : (P2.T6₂ s'.1).Φ ((P2.dec₂ s'.1).r₃ s'.2.1 s'.2.2.1 |>.surface.parametrization x) ∈
        (P2.T6₂ s'.1).baseCarrier :=
      Or.inl ⟨_, Or.inl ((((P2.dec₂ s'.1).r₃ s'.2.1 s'.2.2.1).body (mem_image_of_mem _ hx.1.1) |>
        (congrArg Tower.support ((P2.dec₂ s'.1).eq₃ s'.2.1 s'.2.2.1) ▸ Tower.stage _)) |>
        (congrArg Tower.support ((P2.dec₂ s'.1).eq₂ s'.2.1) ▸ Tower.child_subset _ s'.2.2.1) |>
        (congrArg Tower.support (P2.dec₂ s'.1).eq₁ ▸ Tower.child_subset _ s'.2.1)), rfl⟩
    exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hkl) hyBase (hEq ▸ hr3'_base)

/-- `p1bStep3_p181s3_baseNonReg P2 s` is always closed. -/
lemma p1bStep3_p181s3_baseNonReg_isClosed (P2 : P1BStep3Prop181Step2Data D H5)
    (s : P1BStep3UniDualMinusStage3Idx P2) :
    IsClosed (p1bStep3_p181s3_baseNonReg P2 s) := by
  classical
  let l := s.1; let T6 := P2.T6₂ l; let dec := P2.dec₂ l
  let i₁ := s.2.1; let i₂ := s.2.2.1; let r₃ := dec.r₃ i₁ i₂
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  let S_sib1 : Set complexTwoSpace := ⋃ j : dec.r₁.Outlet, if j ≠ i₁ then (dec.h₁ j).support else ∅
  let S_sib2 : Set complexTwoSpace := ⋃ j : (dec.r₂ i₁).Outlet, if j ≠ i₂ then (dec.h₂ i₁ j).support else ∅
  let S_out3 : Set complexTwoSpace := dec.r₁.surface.image ∪ S_sib1 ∪ (dec.r₂ i₁).surface.image ∪ S_sib2
  let K_c : Set complexTwoSpace :=
    S_out3 ∪ r₃.surface.attachingBoundary.support ∪
      (r₃.surface.parametrization '' r₃.surface.sites.axisCircles) ∪
      (⋃ i₃ : r₃.Outlet, (dec.h₃ i₁ i₂ i₃).support) ∪ T6.L
  have hKc_cpt : IsCompact K_c := by
    have h1 : IsCompact S_out3 :=
      ((dec.r₁.surface.isCompact_image.union
        (isCompact_iUnion fun j => by split_ifs; exact (dec.h₁ j).compact_support; exact isCompact_empty)).union
        (dec.r₂ i₁).surface.isCompact_image).union
        (isCompact_iUnion fun j => by split_ifs; exact (dec.h₂ i₁ j).compact_support; exact isCompact_empty)
    have h2 : IsCompact r₃.surface.attachingBoundary.support :=
      isCompact_attachingCircle.image_of_continuousOn r₃.surface.attachingBoundary.diffeoOn.cont
    have h3 : IsCompact (r₃.surface.parametrization '' r₃.surface.sites.axisCircles) := by
      let _instS : Fintype r₃.surface.sites.sites := r₃.surface.sites.finite.fintype
      have hax : r₃.surface.parametrization '' r₃.surface.sites.axisCircles =
          ⋃ p : r₃.surface.sites.sites,
            ((r₃.surface.outgoingBoundary (p, .first)).support ∪
             (r₃.surface.outgoingBoundary (p, .second)).support) := by
        ext z; simp only [mem_image, mem_iUnion, mem_union]
        constructor
        · rintro ⟨x, hx, rfl⟩
          obtain ⟨p, hp, f, v, rfl⟩ := r₃.surface.sites.axisCircles_iff.mp hx
          refine ⟨⟨p, hp⟩, ?_⟩
          cases f
          · left; rw [(r₃.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨v, (r₃.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)).symm ▸ rfl⟩
          · right; rw [(r₃.surface.outgoingBoundary (⟨p, hp⟩, .second)).image_eq_range_circle]
            exact ⟨v, (r₃.surface.circle_outgoingBoundary (⟨p, hp⟩, .second)).symm ▸ rfl⟩
        · rintro ⟨p, hz1 | hz2⟩
          · rw [(r₃.surface.outgoingBoundary (p, .first)).image_eq_range_circle] at hz1
            rcases hz1 with ⟨v, rfl⟩
            exact ⟨_, r₃.surface.sites.generatingCircle_axisCircles p.2 .first v,
              (congrFun (r₃.surface.circle_outgoingBoundary (p, .first)) v).symm⟩
          · rw [(r₃.surface.outgoingBoundary (p, .second)).image_eq_range_circle] at hz2
            rcases hz2 with ⟨v, rfl⟩
            exact ⟨_, r₃.surface.sites.generatingCircle_axisCircles p.2 .second v,
              (congrFun (r₃.surface.circle_outgoingBoundary (p, .second)) v).symm⟩
      rw [hax]
      exact isCompact_iUnion fun p =>
        (isCompact_attachingCircle.image_of_continuousOn (r₃.surface.outgoingBoundary (p, .first)).diffeoOn.cont).union
          (isCompact_attachingCircle.image_of_continuousOn (r₃.surface.outgoingBoundary (p, .second)).diffeoOn.cont)
    have h4 : IsCompact (⋃ i₃ : r₃.Outlet, (dec.h₃ i₁ i₂ i₃).support) :=
      isCompact_iUnion fun i₃ => (dec.h₃ i₁ i₂ i₃).compact_support
    exact (((h1.union h2).union h3).union h4).union T6.compactL
  have hT_split : T6.tower.support = S_out3 ∪ r₃.surface.image ∪ ⋃ i₃ : r₃.Outlet, (dec.h₃ i₁ i₂ i₃).support := by
    have h1 : T6.tower.support = dec.r₁.surface.image ∪ S_sib1 ∪ (dec.h₁ i₁).support :=
      congrArg Tower.support dec.eq₁ ▸ p1bStep3_uncapped_support_split i₁
    have h2 : (dec.h₁ i₁).support = (dec.r₂ i₁).surface.image ∪ S_sib2 ∪ (dec.h₂ i₁ i₂).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ p1bStep3_uncapped_support_split i₂
    have h3 : (dec.h₂ i₁ i₂).support = r₃.surface.image ∪ ⋃ i₃ : r₃.Outlet, (dec.h₃ i₁ i₂ i₃).support := by
      rw [dec.eq₃ i₁ i₂, Tower.support, r₃.support_of_single_sheet (by decide)]
    rw [h1, h2, h3]; simp only [S_out3, union_assoc]
  have hKc_W : K_c ⊆ T6.W := by
    have hT_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
    have hsub_r3 : r₃.surface.image ⊆ T6.tower.support := by rw [hT_split]; exact subset_union_right.trans subset_union_left
    refine union_subset (union_subset (union_subset (union_subset ?_ ?_) ?_) ?_) (subset_union_right.trans T6.base_sub)
    · exact (by rw [hT_split]; exact subset_union_left.trans subset_union_left : S_out3 ⊆ T6.tower.support).trans hT_W
    · exact r₃.surface.attachingBoundary_subset_image.trans (hsub_r3.trans hT_W)
    · exact (image_mono fun _ hx => (r₃.surface.sites.axisCircles_subset_interior hx).1).trans (hsub_r3.trans hT_W)
    · exact (by rw [hT_split]; exact subset_union_right : (⋃ i₃, (dec.h₃ i₁ i₂ i₃).support) ⊆ T6.tower.support).trans hT_W
  have hFor_cl : IsClosed (⋃ m : {m : OG.κ // m ≠ l}, (P2.T6₂ m.1).baseCarrier) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (P2.T6₂ m.1).isCompact_baseCarrier.isClosed
  have hCol_cpt : IsCompact (range T6.collar.collarMap) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
        IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
    exact isCompact_range T6.collar.isEmbedding.continuous
  have hOwn_cl : IsClosed (T6.Φ '' K_c ∪ range T6.collar.collarMap) :=
    ((hKc_cpt.image_of_continuousOn (T6.smooth.continuousOn.mono hKc_W)).union hCol_cpt).isClosed
  have hEq : p1bStep3_p181s3_baseNonReg P2 s =
      (⋃ m : {m : OG.κ // m ≠ l}, (P2.T6₂ m.1).baseCarrier) ∪ (T6.Φ '' K_c ∪ range T6.collar.collarMap) := by
    ext y; constructor
    · rintro ⟨hyU, hynReg⟩
      rcases mem_iUnion.mp hyU with ⟨m, hym⟩
      by_cases hml : m = l
      · subst hml; right
        rcases hym with ⟨z, hzT | hzL, rfl⟩ | hcol
        · left; rw [hT_split] at hzT
          rcases hzT with (hO | hR3) | hH3
          · exact ⟨z, Or.inl (Or.inl (Or.inl (Or.inl hO))), rfl⟩
          · rcases hR3 with ⟨x, hx, rfl⟩
            by_cases hx_bdy : r₃.surface.parametrization x ∈ r₃.surface.attachingBoundary.support
            · exact ⟨_, Or.inl (Or.inl (Or.inl (Or.inr hx_bdy))), rfl⟩
            · have hx_int : x ∈ r₃.surface.sites.interior := by
                have hmem : r₃.surface.parametrization x ∈ r₃.surface.interiorImage := ⟨⟨x, hx, rfl⟩, hx_bdy⟩
                rw [r₃.surface.interiorImage_eq_image] at hmem
                rcases hmem with ⟨x', hx', hEqx⟩
                exact (r₃.surface.embeddingOn_parametrization.injOn hx hx'.1 hEqx.symm) ▸ hx'
              by_cases hx_ax : x ∈ r₃.surface.sites.axisCircles
              · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨x, hx_ax, rfl⟩)), rfl⟩
              · exact (hynReg ⟨_, ⟨x, ⟨hx_int, hx_ax⟩, rfl⟩, rfl⟩).elim
          · exact ⟨z, Or.inl (Or.inr hH3), rfl⟩
        · exact Or.inl ⟨z, Or.inr hzL, rfl⟩
        · exact Or.inr hcol
      · exact Or.inl (mem_iUnion.mpr ⟨⟨m, hml⟩, hym⟩)
    · rintro (hFor | (⟨z, hzK, rfl⟩ | hCol))
      · rcases mem_iUnion.mp hFor with ⟨⟨m, hml⟩, hym⟩
        refine ⟨mem_iUnion.mpr ⟨m, hym⟩, ?_⟩
        rintro ⟨_, ⟨x, hx, rfl⟩, hEq⟩
        have hr3_base : T6.Φ (r₃.surface.parametrization x) ∈ T6.baseCarrier :=
          Or.inl ⟨_, Or.inl (by rw [hT_split]; exact Or.inl (Or.inr ⟨x, hx.1.1, rfl⟩)), rfl⟩
        exact Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hml) hym (hEq ▸ hr3_base)
      · have hz_base : T6.Φ z ∈ T6.baseCarrier := by
          rcases hzK with (((hO | hB) | hA) | hH3) | hL
          · exact Or.inl ⟨z, Or.inl (by rw [hT_split]; exact Or.inl (Or.inl hO)), rfl⟩
          · exact Or.inl ⟨z, Or.inl (by rw [hT_split]; exact Or.inl (Or.inr (r₃.surface.attachingBoundary_subset_image hB))), rfl⟩
          · rcases hA with ⟨x, hx, rfl⟩
            exact Or.inl ⟨_, Or.inl (by rw [hT_split]; exact Or.inl (Or.inr ⟨x, (r₃.surface.sites.axisCircles_subset_interior hx).1, rfl⟩)), rfl⟩
          · exact Or.inl ⟨z, Or.inl (by rw [hT_split]; exact Or.inr hH3), rfl⟩
          · exact Or.inl ⟨z, Or.inr hL, rfl⟩
        refine ⟨mem_iUnion.mpr ⟨l, hz_base⟩, ?_⟩
        rintro ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
        have hr3_W : r₃.surface.parametrization x ∈ T6.W :=
          (subset_union_left.trans T6.base_sub) (by rw [hT_split]; exact Or.inl (Or.inr ⟨x, hx_reg.1.1, rfl⟩))
        have hzx : z = r₃.surface.parametrization x := T6.injective (hKc_W hzK) hr3_W hEq.symm
        have hr3_int_h2 : r₃.surface.parametrization x ∈ (dec.h₂ i₁ i₂).interiorSupport := by
          rw [dec.eq₃ i₁ i₂]; exact Tower.stageInterior_subset _ (Or.inl (r₃.surface.interiorImage_eq_image ▸ ⟨x, hx_reg.1, rfl⟩))
        have hr3_int_h1 : r₃.surface.parametrization x ∈ (dec.h₁ i₁).interiorSupport :=
          (dec.eq₂ i₁ ▸ ((dec.h₂ i₁ i₂).nostrict.trans (ha₂.inside i₂))) hr3_int_h2
        rcases hzK with (((hO | hB) | hA) | hH3) | hL
        · rcases hO with ((h1 | h1s) | h2) | h2s
          · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) hr3_int_h1 (hzx ▸ dec.r₁.body h1)
          · rcases mem_iUnion.mp h1s with ⟨j, hj⟩
            split_ifs at hj with hji
            · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hji.symm) hr3_int_h1 (hzx ▸ hj)
            · exact hj
          · exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) hr3_int_h2 (hzx ▸ (dec.r₂ i₁).body h2)
          · rcases mem_iUnion.mp h2s with ⟨j, hj⟩
            split_ifs at hj with hji
            · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hji.symm) hr3_int_h2 (hzx ▸ hj)
            · exact hj
        · have hmem : r₃.surface.parametrization x ∈ r₃.surface.interiorImage :=
            r₃.surface.interiorImage_eq_image ▸ ⟨x, hx_reg.1, rfl⟩
          exact hmem.2 (hzx ▸ hB)
        · rcases hA with ⟨x', hx', hx'eq⟩
          have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
            (r₃.surface.sites.axisCircles_subset_interior hx').1 (hzx.symm.trans hx'eq.symm)
          exact hx_reg.2 (hxx ▸ hx')
        · rcases mem_iUnion.mp hH3 with ⟨i₃, hi₃⟩
          have hct : z ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support :=
            ha₃.contact i₃ ▸ ⟨subset_union_left (hzx ▸ ⟨x, hx_reg.1.1, rfl⟩), hi₃⟩
          rw [(ha₃.entry i₃).framedCircle_image_eq, TowerStage.outletCircle,
            (r₃.surface.outgoingBoundary i₃.1).image_eq_range_circle] at hct
          obtain ⟨v, hv⟩ := hct
          rw [r₃.surface.circle_outgoingBoundary i₃.1] at hv
          have hxx := r₃.surface.embeddingOn_parametrization.injOn hx_reg.1.1
            (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)).1
            (hzx.symm.trans hv.symm)
          exact hx_reg.2 (hxx ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 v)
        · exact Set.disjoint_left.mp (P2.collar_L_shrunk₂ l dec i₁) (Or.inr ⟨z, hL, rfl⟩)
            ⟨_, (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂ (dec.eq₃ i₁ i₂ ▸ Tower.stage _ (r₃.body ⟨x, hx_reg.1.1, rfl⟩))), hEq⟩
      · refine ⟨mem_iUnion.mpr ⟨l, Or.inr hCol⟩, ?_⟩
        rintro ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
        exact Set.disjoint_left.mp (P2.collar_L_shrunk₂ l dec i₁) (Or.inl hCol)
          ⟨_, (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂ (dec.eq₃ i₁ i₂ ▸ Tower.stage _ (r₃.body ⟨x, hx_reg.1.1, rfl⟩))), hEq⟩
  rw [hEq]; exact hFor_cl.union hOwn_cl

/-- Any `SwarmLevel4OutletDisk` with `open_own` and `foreign_base` is disjoint from
`T6.Φ '' r₃.regularInterior` on every `(-)`-side Stage-3 branch `s`. -/
lemma p1bStep3_p181s3_outletDisk_disj_r3Reg
    (P2 : P1BStep3Prop181Step2Data D H5)
    {k : OG.κ} {t : (P2.T6₂ k).tower.Terminal}
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t))
    (hopen : ∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier)
    (hfor : ∀ m, m ≠ k → Disjoint (range F.disc.disc.core) (P2.T6₂ m).baseCarrier)
    (s : P1BStep3UniDualMinusStage3Idx P2) :
    Disjoint (range F.disc.disc.core)
      ((P2.T6₂ s.1).Φ ''
        (((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.parametrization ''
          ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.sites.regularInterior)) := by
  let l := s.1; let T6 := P2.T6₂ l; let dec := P2.dec₂ l
  let i₁ := s.2.1; let i₂ := s.2.2.1; let r₃ := dec.r₃ i₁ i₂
  have hr3_T : r₃.surface.image ⊆ T6.tower.support :=
    (r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)).trans
      ((congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂).trans
        (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁))
  have hr3_base : T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) ⊆ T6.baseCarrier :=
    (image_mono ((image_mono (by exact fun _ hx => hx.1.1)).trans (hr3_T.trans subset_union_left))).trans subset_union_left
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨x, hx_reg, rfl⟩, hEq⟩
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hc : F.disc.disc.core u = F.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (F.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hopen u.1 hu (hc ▸ hEq ▸ hr3_base ⟨_, ⟨x, hx_reg, rfl⟩, rfl⟩)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hbdy : F.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t).support :=
        (p1bStep3_outletDisk_core_bdy_eq F) ▸ ⟨u, hu1, rfl⟩
      rcases hbdy with ⟨z, hz, hzEq⟩
      have hT_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
      have hzx : z = r₃.surface.parametrization x :=
        T6.injective (hT_W (T6.tower.outlet_subset t hz)) (hT_W (hr3_T ⟨x, hx_reg.1.1, rfl⟩)) (hzEq.trans hEq.symm)
      have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
      rcases hσ : dec.terminalToSigma t with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
      have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
      have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
      have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
      have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
      have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
      have hgerm : SameBoundaryGerm (T6.tower.terminalBoundary t).chart ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).chart := by
        have ht_eq : t = dec.terminalToSigma.symm ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩ := by
          rw [← hσ, dec.terminalToSigma.symm_apply_apply]
        rw [ht_eq, dec.terminalBoundary_symm ⟨a₁, a₂, a₃, a₄, a₅⟩ ao]; exact ha6'.entry ao
      rw [hgerm.framedCircle_image_eq] at hz
      have h_int5 : ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
        ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
          (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
      have h_int4 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₅ a₁ a₂ a₃ a₄) ▸ ((dec.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
      have h_int3 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₄ a₁ a₂ a₃) ▸ ((dec.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
      have h_int2 : (dec.h₃ a₁ a₂ a₃).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₃ a₁ a₂) ▸ ((dec.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
      have h_int1 : (dec.h₂ a₁ a₂).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₂ a₁) ▸ ((dec.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
      have hz_int3 : z ∈ (dec.h₃ a₁ a₂ a₃).interiorSupport := h_int3 (h_int4 (h_int5 hz))
      have ha2 : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
      have ha3 : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha2.sub i₂
      have hr3_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support := r₃.body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)
      have hr3_h1 : r₃.surface.image ⊆ (dec.h₁ i₁).support := hr3_h2.trans (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂)
      by_cases h1 : a₁ = i₁
      · subst h1
        by_cases h2 : a₂ = i₂
        · subst h2
          exact Set.disjoint_left.mp (ha3.interior_disjoint a₃) hz_int3 (hzx ▸ r₃.body ⟨x, hx_reg.1.1, rfl⟩)
        · exact Set.disjoint_left.mp (ha2.sibling_interior_disjoint h2) (h_int2 hz_int3) (hzx ▸ hr3_h2 ⟨x, hx_reg.1.1, rfl⟩)
      · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1) (h_int1 (h_int2 hz_int3)) (hzx ▸ hr3_h1 ⟨x, hx_reg.1.1, rfl⟩)
  · exact (hfor l (Ne.symm hkl)).mono_right hr3_base

/-- Any `SwarmLevel4OutletDisk` at `⟨k, t⟩ ≠ ⟨l, s⟩` with `open_own` and `foreign_base` is disjoint
from `p1bStep3_p181s3_pushAvoidSet (P2.T6₂ l) (P2.dec₂ l) s`. -/
lemma p1bStep3_p181s3_outletDisk_disj_pushAvoidSet
    (P2 : P1BStep3Prop181Step2Data D H5)
    {k : OG.κ} {t : (P2.T6₂ k).tower.Terminal}
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t))
    (hopen : ∀ u : Euc2, ‖u‖ < 1 → F.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier)
    (hfor : ∀ m, m ≠ k → Disjoint (range F.disc.disc.core) (P2.T6₂ m).baseCarrier)
    {l : OG.κ} {s : (P2.T6₂ l).tower.Terminal}
    (hne : (⟨k, t⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩) :
    Disjoint (range F.disc.disc.core) (p1bStep3_p181s3_pushAvoidSet (P2.T6₂ l) (P2.dec₂ l) s) := by
  by_cases hkl : k = l
  · subst hkl
    have hts : t ≠ s := fun h => hne (by subst h; rfl)
    let T6 := P2.T6₂ k; let dec := P2.dec₂ k
    let σ := dec.terminalToSigma s
    let i₁ := σ.1.1; let i₂ := σ.1.2.1; let i₃ := σ.1.2.2.1; let i₄ := σ.1.2.2.2.1; let i₅ := σ.1.2.2.2.2
    have hT_W : T6.tower.support ⊆ T6.W := subset_union_left.trans T6.base_sub
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
    have ha₄ : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ ha₃.sub i₃
    have ha₅ : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible := dec.eq₅ i₁ i₂ i₃ i₄ ▸ ha₄.sub i₄
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hy
    by_cases hu : ‖(u : Euc2)‖ < 1
    · have hc : F.disc.disc.core u = F.disc.disc.extMap (euc2ProdToEuc4 (u.1, 0)) :=
        (F.disc.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hopen u.1 hu (hc ▸ p1bStep3_p181s3_pushAvoidSet_sub_baseCarrier T6 dec s hy)
    · have hu1 : ‖(u : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      have hbdy : F.disc.disc.core u ∈ T6.Φ '' (T6.tower.terminalBoundary t).support :=
        (p1bStep3_outletDisk_core_bdy_eq F) ▸ ⟨u, hu1, rfl⟩
      rcases hbdy with ⟨z, hz, hzEq⟩
      rcases hσt : dec.terminalToSigma t with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩
      have ha2' : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
      have ha3' : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha2'.sub a₂
      have ha4' : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha3'.sub a₃
      have ha5' : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha4'.sub a₄
      have ha6' : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha5'.sub a₅
      have hgerm : SameBoundaryGerm (T6.tower.terminalBoundary t).chart ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).chart := by
        have ht_eq : t = dec.terminalToSigma.symm ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ao⟩ := by
          rw [← hσt, dec.terminalToSigma.symm_apply_apply]
        rw [ht_eq, dec.terminalBoundary_symm ⟨a₁, a₂, a₃, a₄, a₅⟩ ao]; exact ha6'.entry ao
      have hz_out : z ∈ ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support := hgerm.framedCircle_image_eq ▸ hz
      have h_int5 : ((dec.r₆ a₁ a₂ a₃ a₄ a₅).outletCircle ao).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
        ((dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.outgoingBoundary_subset_interior ao.1).trans
          (subset_union_left.trans (congrArg Tower.interiorSupport (dec.eq₆ a₁ a₂ a₃ a₄ a₅) ▸ Tower.stageInterior_subset _))
      have h_int4 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₅ a₁ a₂ a₃ a₄) ▸ ((dec.h₅ a₁ a₂ a₃ a₄ a₅).nostrict.trans (ha5'.inside a₅))
      have h_int3 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₄ a₁ a₂ a₃) ▸ ((dec.h₄ a₁ a₂ a₃ a₄).nostrict.trans (ha4'.inside a₄))
      have h_int2 : (dec.h₃ a₁ a₂ a₃).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₃ a₁ a₂) ▸ ((dec.h₃ a₁ a₂ a₃).nostrict.trans (ha3'.inside a₃))
      have h_int1 : (dec.h₂ a₁ a₂).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport :=
        congrArg Tower.interiorSupport (dec.eq₂ a₁) ▸ ((dec.h₂ a₁ a₂).nostrict.trans (ha2'.inside a₂))
      have hsub1 : (dec.h₁ i₁).support ⊆ T6.tower.support := congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
      have hsub2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := dec.eq₂ i₁ ▸ Tower.child_subset _ i₂
      have hsub3 : (dec.h₃ i₁ i₂ i₃).support ⊆ (dec.h₂ i₁ i₂).support := dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃
      have hsub4 : (dec.h₄ i₁ i₂ i₃ i₄).support ⊆ (dec.h₃ i₁ i₂ i₃).support := dec.eq₄ i₁ i₂ i₃ ▸ Tower.child_subset _ i₄
      have hsub5 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).support ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.child_subset _ i₅
      have hr3_h2 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support := (dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)
      have hr4_h3 : (dec.r₄ i₁ i₂ i₃).surface.image ⊆ (dec.h₃ i₁ i₂ i₃).support := (dec.r₄ i₁ i₂ i₃).body.trans (dec.eq₄ i₁ i₂ i₃ ▸ Tower.stage _)
      have hr5_h4 : (dec.r₅ i₁ i₂ i₃ i₄).surface.image ⊆ (dec.h₄ i₁ i₂ i₃ i₄).support := (dec.r₅ i₁ i₂ i₃ i₄).body.trans (dec.eq₅ i₁ i₂ i₃ i₄ ▸ Tower.stage _)
      have hr6_h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.image ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support := (dec.r₆ i₁ i₂ i₃ i₄ i₅).body.trans (dec.eq₆ i₁ i₂ i₃ i₄ i₅ ▸ Tower.stage _)
      rcases hy with ((h1 | h2) | h3) | h4
      · rcases h1 with ⟨w, hw, hwEq⟩
        have hzw := T6.injective (hT_W (T6.tower.outlet_subset t hz)) (hT_W (T6.tower.outlet_subset s hw)) (hzEq.trans hwEq.symm)
        exact Set.disjoint_left.mp (p1bStep3_terminalBoundary_pw T6.admissible T6.levels T6.uncapped_nonempty hts) hz (hzw ▸ hw)
      · rcases h2 with ⟨w, ⟨x, hx_reg, rfl⟩, hwEq⟩
        have hw_h5 : (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.parametrization x ∈ (dec.h₅ i₁ i₂ i₃ i₄ i₅).support :=
          hr6_h5 ⟨x, hx_reg.1.1, rfl⟩
        have hzw := T6.injective (hT_W (T6.tower.outlet_subset t hz))
          (hT_W (hsub1 (hsub2 (hsub3 (hsub4 (hsub5 hw_h5)))))) (hzEq.trans hwEq.symm)
        by_cases h1' : a₁ = i₁
        · subst h1'
          by_cases h2' : a₂ = i₂
          · subst h2'
            by_cases h3' : a₃ = i₃
            · subst h3'
              by_cases h4' : a₄ = i₄
              · subst h4'
                by_cases h5' : a₅ = i₅
                · subst h5'
                  rw [hzw, TowerStage.outletCircle, ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.outgoingBoundary ao.1).image_eq_range_circle] at hz_out
                  obtain ⟨v, hv⟩ := hz_out
                  rw [(dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.circle_outgoingBoundary ao.1] at hv
                  have hxx := (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.embeddingOn_parametrization.injOn hx_reg.1.1
                    ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.axisCircles_subset_interior
                      ((dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)).1 hv.symm
                  exact hx_reg.2 (hxx ▸ (dec.r₆ i₁ i₂ i₃ i₄ i₅).surface.sites.generatingCircle_axisCircles ao.1.1.2 ao.1.2 v)
                · exact Set.disjoint_left.mp (ha₅.sibling_interior_disjoint h5') (h_int5 hz_out) (hzw ▸ hw_h5)
              · exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint h4') (h_int4 (h_int5 hz_out)) (hzw ▸ hsub5 hw_h5)
            · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3') (h_int3 (h_int4 (h_int5 hz_out))) (hzw ▸ hsub4 (hsub5 hw_h5))
          · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2') (h_int2 (h_int3 (h_int4 (h_int5 hz_out)))) (hzw ▸ hsub3 (hsub4 (hsub5 hw_h5)))
        · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1') (h_int1 (h_int2 (h_int3 (h_int4 (h_int5 hz_out))))) (hzw ▸ hsub2 (hsub3 (hsub4 (hsub5 hw_h5))))
      · rcases h3 with ⟨w, hw5 | hw4, hwEq⟩
        · have hzw := T6.injective (hT_W (T6.tower.outlet_subset t hz))
            (hT_W (hsub1 (hsub2 (hsub3 (hsub4 (hr5_h4 hw5)))))) (hzEq.trans hwEq.symm)
          by_cases h1' : a₁ = i₁
          · subst h1'
            by_cases h2' : a₂ = i₂
            · subst h2'
              by_cases h3' : a₃ = i₃
              · subst h3'
                by_cases h4' : a₄ = i₄
                · subst h4'
                  exact Set.disjoint_left.mp (ha₅.interior_disjoint a₅) (h_int5 hz_out) (hzw ▸ (dec.r₅ i₁ i₂ i₃ i₄).body hw5)
                · exact Set.disjoint_left.mp (ha₄.sibling_interior_disjoint h4') (h_int4 (h_int5 hz_out)) (hzw ▸ hr5_h4 hw5)
              · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3') (h_int3 (h_int4 (h_int5 hz_out))) (hzw ▸ hsub4 (hr5_h4 hw5))
            · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2') (h_int2 (h_int3 (h_int4 (h_int5 hz_out)))) (hzw ▸ hsub3 (hsub4 (hr5_h4 hw5)))
          · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1') (h_int1 (h_int2 (h_int3 (h_int4 (h_int5 hz_out))))) (hzw ▸ hsub2 (hsub3 (hsub4 (hr5_h4 hw5))))
        · have hzw := T6.injective (hT_W (T6.tower.outlet_subset t hz))
            (hT_W (hsub1 (hsub2 (hsub3 (hr4_h3 hw4))))) (hzEq.trans hwEq.symm)
          by_cases h1' : a₁ = i₁
          · subst h1'
            by_cases h2' : a₂ = i₂
            · subst h2'
              by_cases h3' : a₃ = i₃
              · subst h3'
                exact Set.disjoint_left.mp (ha₄.interior_disjoint a₄) (h_int4 (h_int5 hz_out)) (hzw ▸ (dec.r₄ i₁ i₂ i₃).body hw4)
              · exact Set.disjoint_left.mp (ha₃.sibling_interior_disjoint h3') (h_int3 (h_int4 (h_int5 hz_out))) (hzw ▸ hr4_h3 hw4)
            · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2') (h_int2 (h_int3 (h_int4 (h_int5 hz_out)))) (hzw ▸ hsub3 (hr4_h3 hw4))
          · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1') (h_int1 (h_int2 (h_int3 (h_int4 (h_int5 hz_out))))) (hzw ▸ hsub2 (hsub3 (hr4_h3 hw4)))
      · rcases h4 with ⟨w, ⟨x, hx_ax, rfl⟩, hwEq⟩
        have hw_r3 : (dec.r₃ i₁ i₂).surface.parametrization x ∈ (dec.r₃ i₁ i₂).surface.image :=
          ⟨x, ((dec.r₃ i₁ i₂).surface.sites.axisCircles_subset_interior hx_ax).1, rfl⟩
        have hzw := T6.injective (hT_W (T6.tower.outlet_subset t hz))
          (hT_W (hsub1 (hsub2 (hr3_h2 hw_r3)))) (hzEq.trans hwEq.symm)
        by_cases h1' : a₁ = i₁
        · subst h1'
          by_cases h2' : a₂ = i₂
          · subst h2'
            exact Set.disjoint_left.mp (ha₃.interior_disjoint a₃) (h_int3 (h_int4 (h_int5 hz_out))) (hzw ▸ (dec.r₃ i₁ i₂).body hw_r3)
          · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2') (h_int2 (h_int3 (h_int4 (h_int5 hz_out)))) (hzw ▸ hr3_h2 hw_r3)
        · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1') (h_int1 (h_int2 (h_int3 (h_int4 (h_int5 hz_out))))) (hzw ▸ hsub2 (hr3_h2 hw_r3))
  · exact (hfor l (Ne.symm hkl)).mono_right (p1bStep3_p181s3_pushAvoidSet_sub_baseCarrier (P2.T6₂ l) (P2.dec₂ l) s)

omit [SecondCountableTopology M] in
lemma p1bStep3_p181s3_transverseSign_congr_germ
    (orient : SmoothOrientation4D M) {f₁ g₁ f₂ g₂ : Euc2 → M} {u v : Euc2}
    (hf1 : f₁ =ᶠ[𝓝 u] g₁) (hf2 : f₂ =ᶠ[𝓝 v] g₂) :
    manifoldTransverseSign4D orient f₁ f₂ u v = manifoldTransverseSign4D orient g₁ g₂ u v := by
  unfold manifoldTransverseSign4D transverseSign transverseDiffMap
  have heq : f₁ u = g₁ u := hf1.self_of_nhds
  have h1 : fderiv ℝ (chartAt Euc4 (f₁ u) ∘ f₁) u = fderiv ℝ (chartAt Euc4 (g₁ u) ∘ g₁) u := by
    rw [heq]; exact (hf1.fun_comp _).fderiv_eq
  have h2 : fderiv ℝ (chartAt Euc4 (f₁ u) ∘ f₂) v = fderiv ℝ (chartAt Euc4 (g₁ u) ∘ g₂) v := by
    rw [heq]; exact (hf2.fun_comp _).fderiv_eq
  dsimp only
  rw [h1, h2, heq]

end SetupAndGeometry

/-! ## Section 2 — The 3 Explicit Named `Prop` Pieces (`P1`, `P2`, `P3`) -/

section NamedPieces

section PerInstance

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Output data of Piece 1 (`P1_HandleRoomsAndNegGenPos`): globally pairwise-disjoint open handle
rooms `Ω_pkg s ⊆ mixedRoom s.1 3 10`, boundary-shrunk height-2 `(+)`-side gropes `G_pos_sh` inside
`Ω_pkg`, and globally mutually transverse, finite-DP, triple-free balanced `(-)`-side caps `G0`
inside `mixedRoom k 12 40` disjoint from ALL `Ω_pkg s`. -/
structure P1BStep3P181S3HandleRoomsAndNegGP (P2 : P1BStep3Prop181Step2Data D H5) where
  Ω_pkg : P1BStep3UniDualMinusStage3Idx P2 → Set M
  Ω_open : ∀ s, IsOpen (Ω_pkg s)
  Ω_obs : ∀ s, Disjoint (Ω_pkg s) OG.obstacleWExt
  Ω_foreign_base : ∀ s m, m ≠ s.1 → Disjoint (Ω_pkg s) (P2.T6₂ m).baseCarrier
  Ω_pw : Pairwise fun s₁ s₂ => Disjoint (Ω_pkg s₁) (Ω_pkg s₂)
  Ω_mixed : ∀ s, Ω_pkg s ⊆ p1bStep3_p181s3_mRoom P2.T6₂ s.1 3 10
  Ω_core : ∀ s, p1bStep3_uniDual_dualCoreCompact P2 s ⊆ Ω_pkg s
  G_pos_sh : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
    P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ
  G_pos_sh_pw : Pairwise fun a b : P1BStep3P181S3PosIdx' P2 =>
    Disjoint (G_pos_sh a.1 a.2).grope.carrier (G_pos_sh b.1 b.2).grope.carrier
  G_pos_sh_open_base : ∀ k t,
    Disjoint ((G_pos_sh k t).grope.carrier \ range (G_pos_sh k t).b.map) (P2.T6₂ k).baseCarrier
  G_pos_sh_sub_Ω : ∀ k t,
    (G_pos_sh k t).grope.carrier ⊆ Ω_pkg (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  G0 : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1)
  G0_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (G0 k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier
  G0_foreign_base : ∀ k t m, m ≠ k → Disjoint (range (G0 k t).disc.disc.core) (P2.T6₂ m).baseCarrier
  G0_obs : ∀ k t, Disjoint (range (G0 k t).disc.disc.core) OG.obstacleWExt
  G0_disj_Ω : ∀ k t s, Disjoint (range (G0 k t).disc.disc.core) (Ω_pkg s)
  G0_mixed : ∀ k t, range (G0 k t).disc.disc.core ⊆ p1bStep3_p181s3_mRoom P2.T6₂ k 12 40
  G0_global_tr : ∀ (a b : P1BStep3P181S3NegIdx' P2) (x y : ClosedD2),
    (a, x) ≠ (b, y) → (G0 a.1 a.2).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
    ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
    manifoldTransverseSign4D P.orient
      (discCoreMap4D (G0 a.1 a.2).disc.disc)
      (discCoreMap4D (G0 b.1 b.2).disc.disc) x.1 y.1 ≠ 0
  G0_fin_dp : ∀ (a b : P1BStep3P181S3NegIdx' P2),
    {p : ClosedD2 × ClosedD2 | (a, p.1) ≠ (b, p.2) ∧
      (G0 a.1 a.2).disc.disc.core p.1 = (G0 b.1 b.2).disc.disc.core p.2}.Finite
  G0_no_triple : ∀ (a b c : P1BStep3P181S3NegIdx' P2) (x y z : ClosedD2),
    (a, x) ≠ (b, y) → (a, x) ≠ (c, z) → (b, y) ≠ (c, z) →
    (G0 a.1 a.2).disc.disc.core x = (G0 b.1 b.2).disc.disc.core y →
    (G0 a.1 a.2).disc.disc.core x ≠ (G0 c.1 c.2).disc.disc.core z

/-- Encapsulated live-slot family & Stage-3 clearing operator for one `(-)`-side Stage-3 handle
`s = ⟨l, i₁, i₂⟩` inside `Ω_pkg s` avoiding `Z_bad`. -/
structure P1BStep3P181S3HandleSlots (P2 : P1BStep3Prop181Step2Data D H5)
    (Ω_pkg : P1BStep3UniDualMinusStage3Idx P2 → Set M)
    (Z_bad : Set M)
    (s : P1BStep3UniDualMinusStage3Idx P2) (M_slots : ℕ) where
  Slot : Type
  carrier : Slot → Set M
  tag : Slot → ℂ
  init : Fin M_slots → Slot
  carrier_cpt : ∀ S : Slot, IsCompact (carrier S)
  carrier_sub_Ω : ∀ S : Slot, carrier S ⊆ Ω_pkg s
  carrier_disj_Z : ∀ S : Slot, Disjoint (carrier S) Z_bad
  carrier_disj_baseNonReg : ∀ S : Slot, Disjoint (carrier S) (p1bStep3_p181s3_baseNonReg P2 s)
  init_pw : Pairwise fun q₁ q₂ : Fin M_slots => Disjoint (carrier (init q₁)) (carrier (init q₂))
  init_tag_inj : Function.Injective fun q : Fin M_slots => tag (init q)
  clearStage3 : ∀ {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC),
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite →
    P1BStep2GoodSurfaceHits P.orient C.disc ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface (P2.T6₂ s.1).Φ →
    ∀ {K_other X_forbid : Set M},
      IsClosed K_other →
      Disjoint K_other ((P2.T6₂ s.1).Φ ''
        (((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.parametrization ''
          ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.sites.regularInterior)) →
      X_forbid.Finite → X_forbid ⊆ K_other →
    ∀ (S_use : Slot) {M_oth : ℕ} (S_oth : Fin M_oth → Slot),
      Disjoint (carrier S_use) K_other →
      Disjoint (carrier S_use) (range C.disc.disc.core) →
      (∀ r, Disjoint (carrier (S_oth r)) (carrier S_use)) →
      Pairwise (fun r₁ r₂ => Disjoint (carrier (S_oth r₁)) (carrier (S_oth r₂))) →
      (∀ r, Disjoint (carrier (S_oth r)) (range C.disc.disc.core)) →
      Function.Injective (fun r => tag (S_oth r)) →
      ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
        (S_oth' : Fin M_oth → Slot) (O_X : Set M),
        (∀ r, tag (S_oth' r) = tag (S_oth r)) ∧
        (∀ r, carrier (S_oth' r) ⊆ carrier (S_oth r)) ∧
        Disjoint (range C'.disc.disc.core)
          ((P2.T6₂ s.1).Φ '' ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.image) ∧
        (∀ r, Disjoint (range C'.disc.disc.core) (carrier (S_oth' r))) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
        Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
        range C'.disc.disc.core ⊆
          range C.disc.disc.core ∪
            (((P2.T6₂ s.1).Φ '' (P2.T6₂ s.1).W ∪ Ω_pkg s) \
              (K_other ∪ (⋃ r, carrier (S_oth' r)) ∪
                (P2.T6₂ s.1).Φ '' ((P2.dec₂ s.1).r₃ s.2.1 s.2.2.1).surface.image ∪ OG.obstacleWExt)) ∧
        range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other ∧
        (∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
          C'.disc.disc.core u = C.disc.disc.core u) ∧
        IsOpen O_X ∧ X_forbid ⊆ O_X ∧
        (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
          C'.disc.disc.core u = C.disc.disc.core u) ∧
        (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
          discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc)

/-- Output data of Piece 2 (`P2_HandleDualFactoryAndStage3Clear`): balanced `(+)`-side outlet disks
`F7_pos` inside `Ω_pkg \ Z_bad` plus live-slot clearing handles `H s` with `M_slots s` slots. -/
structure P1BStep3P181S3FactoryPkg (P2 : P1BStep3Prop181Step2Data D H5)
    (R : P1BStep3P181S3HandleRoomsAndNegGP P2)
    (Z_bad : Set M) (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ) where
  F7_pos : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1)
  F7_pos_open_own : ∀ k t (u : Euc2), ‖u‖ < 1 →
    (F7_pos k t).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier
  F7_pos_foreign_base : ∀ k t m, m ≠ k → Disjoint (range (F7_pos k t).disc.disc.core) (P2.T6₂ m).baseCarrier
  F7_pos_obs : ∀ k t, Disjoint (range (F7_pos k t).disc.disc.core) OG.obstacleWExt
  F7_pos_sub_Ω : ∀ k t,
    range (F7_pos k t).disc.disc.core ⊆ R.Ω_pkg (p1bStep3_uniDual_plusTerm_to_minusStage3 P2 k t)
  F7_pos_disj_Z : ∀ k t, Disjoint (range (F7_pos k t).disc.disc.core) Z_bad
  F7_pos_pw : Pairwise fun a b : P1BStep3P181S3PosIdx' P2 =>
    Disjoint (range (F7_pos a.1 a.2).disc.disc.core) (range (F7_pos b.1 b.2).disc.disc.core)
  H : ∀ s, P1BStep3P181S3HandleSlots P2 R.Ω_pkg Z_bad s (M_slots s)
  slot_disj_F7_pos : ∀ s (q : Fin (M_slots s)) (p : P1BStep3P181S3PosIdx' P2),
    Disjoint ((H s).carrier ((H s).init q)) (range (F7_pos p.1 p.2).disc.disc.core)

end PerInstance

/-- **Piece 1 (`P1BStep3P181S3_P1_HandleRoomsAndNegGenPos`)**:
Constructs globally pairwise-disjoint handle rooms `Ω_pkg`, boundary-shrunk height-2 `(+)`-side
gropes `G_pos_sh ⊆ Ω_pkg`, and globally mutually transverse, finite-DP, triple-free `(-)`-side caps
`G0` at `(12, 40)` disjoint from `⋃ s, Ω_pkg s`. -/
def P1BStep3P181S3_P1_HandleRoomsAndNegGenPos : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P2 : P1BStep3Prop181Step2Data D H5),
    Nonempty (P1BStep3P181S3HandleRoomsAndNegGP P2)

/-- **Piece 2 (`P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear`)**:
Builds `F7_pos` and `M_slots s` live height-2 dual slots with Stage-3 hit-clearing on every handle
`s` inside `R.Ω_pkg s \ Z_bad` for any closed `Z_bad` disjoint from `⋃ s, R.Ω_pkg s`. -/
def P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (P2 : P1BStep3Prop181Step2Data D H5)
    (R : P1BStep3P181S3HandleRoomsAndNegGP P2)
    (Z_bad : Set M) (_hZ_cl : IsClosed Z_bad)
    (_hZ_disj_Ω : ∀ s, Disjoint Z_bad (R.Ω_pkg s))
    (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ),
    Nonempty (P1BStep3P181S3FactoryPkg P2 R Z_bad M_slots)

/-- **Piece 3 (`P1BStep3P181S3_P3_PushOffAndPushDownToStage3`)**:
Push-off + push-down driver (`C → C₂`) on `T6_all` with minimal `hK_base` against
`p1bStep3_p181s3_pushAvoidSet (T6_all l) (dec l) s`. -/
def P1BStep3P181S3_P3_PushOffAndPushDownToStage3 : Prop :=
  ∀ (ε : ControlRadius) {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι)
    (OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε))
    (D : P1BDirectPreparedData ε P OG) (H5 : P1BDirectHeight5GropeFamily D)
    (T6_all : ∀ m, P1BDirectRerootedSixLevel D H5.U m)
    (_hCol : ∀ m (dec : SixLevelTowerDecomp (T6_all m).tower) (i₁ : dec.r₁.Outlet),
      Disjoint (range (T6_all m).collar.collarMap ∪ (T6_all m).Φ '' (T6_all m).L)
        ((T6_all m).Φ '' (dec.h₁ i₁).support))
    (dec : ∀ m, SixLevelTowerDecomp (T6_all m).tower)
    {k : OG.κ} {t : (T6_all k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all k).tower.terminalBoundary t) (T6_all k).Φ ((T6_all k).D_o t) ((T6_all k).U_mod t))
    (_hC_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (_hC_open_own : ∀ u : Euc2, ‖u‖ < 1 → C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6_all k).baseCarrier)
    (_hC_foreign : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (T6_all m).baseCarrier)
    (_hC_obs : Disjoint (range C.disc.disc.core) OG.obstacleWExt)
    {l : OG.κ} {s : (T6_all l).tower.Terminal}
    (G : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all l).tower.terminalBoundary s) (T6_all l).Φ ((T6_all l).D_o s) ((T6_all l).U_mod s))
    (_hne : (⟨k, t⟩ : Σ m, (T6_all m).tower.Terminal) ≠ ⟨l, s⟩)
    (_hG_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ G.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hG_open_own : ∀ u : Euc2, ‖u‖ < 1 → G.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (T6_all l).baseCarrier)
    (_hG_foreign : ∀ m, m ≠ l → Disjoint (range G.disc.disc.core) (T6_all m).baseCarrier)
    (_hG_obs : Disjoint (range G.disc.disc.core) OG.obstacleWExt)
    (_hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = G.disc.disc.core p.2}.Finite)
    (_hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc.disc) (discCoreMap4D G.disc.disc) x.1 y.1 ≠ 0)
    (_hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x)
    (_hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = G.disc.disc.core y →
      ∀ w : ClosedD2, G.disc.disc.core w = G.disc.disc.core y → w = y)
    {Ω_room K_prot X_keep : Set M}
    (_hΩ_open : IsOpen Ω_room) (_hG_Ω : range G.disc.disc.core ⊆ Ω_room) (_hU_Ω : H5.U l ⊆ Ω_room)
    (_hK_cl : IsClosed K_prot)
    (_hK_base : Disjoint K_prot (p1bStep3_p181s3_pushAvoidSet (T6_all l) (dec l) s))
    (_hK_G_fin : {u : ClosedD2 | G.disc.disc.core u ∈ K_prot}.Finite)
    (_hK_disj_CG : Disjoint (range C.disc.disc.core ∩ range G.disc.disc.core) K_prot)
    (_hX_fin : X_keep.Finite)
    (_hX_disj_G : Disjoint X_keep (range G.disc.disc.core))
    (_hX_disj_base : Disjoint X_keep (T6_all l).baseCarrier),
    let i₁ := ((dec l).terminalToSigma s).1.1
    let i₂ := ((dec l).terminalToSigma s).1.2.1
    let r₃ := (dec l).r₃ i₁ i₂
    ∃ (C₂ : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((T6_all k).tower.terminalBoundary t) (T6_all k).Φ ((T6_all k).D_o t) ((T6_all k).U_mod t))
      (O_X : Set M),
      Disjoint (range C₂.disc.disc.core) (range G.disc.disc.core) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.disc.core p.1 = C₂.disc.disc.core p.2}.Finite ∧
      P1BStep2GoodSurfaceHits P.orient C₂.disc r₃.surface (T6_all l).Φ ∧
      (∀ u : Euc2, ‖u‖ < 1 →
        C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉
          (T6_all k).baseCarrier \ (T6_all l).Φ '' r₃.surface.image) ∧
      (∀ m, m ≠ k →
        Disjoint (range C₂.disc.disc.core)
          ((T6_all m).baseCarrier \ (T6_all l).Φ '' r₃.surface.image)) ∧
      Disjoint (range C₂.disc.disc.core) OG.obstacleWExt ∧
      range C₂.disc.disc.core ⊆
        range C.disc.disc.core ∪
          (Ω_room \ (K_prot ∪ ((⋃ m : OG.κ, (T6_all m).baseCarrier) \ (T6_all l).Φ '' r₃.surface.image) ∪ OG.obstacleWExt)) ∧
      range C₂.disc.disc.core ∩ K_prot = range C.disc.disc.core ∩ K_prot ∧
      (∀ u : ClosedD2, C₂.disc.disc.core u ∈ K_prot → C₂.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_keep ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C₂.disc.disc.core u ∈ O_X) →
        C₂.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C₂.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc)

end NamedPieces

/-! ## Section 3 — Global Separation State & Single-Pair Step (`(a, b₀)`) -/

section GlobalSeparationLoop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global separation state parameterized by outer step `n` and an active-pair predicate `pairDone`
(representing which earlier-vs-target pairs `(a, b)` with `enum b = n` have already been separated). -/
private structure P181S3SepState
    (P2 : P1BStep3Prop181Step2Data D H5)
    (R : P1BStep3P181S3HandleRoomsAndNegGP P2)
    (Z_bad : Set M)
    (enum : P1BStep3P181S3NegIdx' P2 → ℕ)
    (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ)
    (slotPair : ∀ s, Fin (M_slots s) → P1BStep3P181S3NegIdx' P2 × P1BStep3P181S3NegIdx' P2)
    (F : P1BStep3P181S3FactoryPkg P2 R Z_bad M_slots)
    (n : ℕ) (pairDone : P1BStep3P181S3NegIdx' P2 → Prop) where
  cap : ∀ a : P1BStep3P181S3NegIdx' P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ
      ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1)
  slot : ∀ s, Fin (M_slots s) → (F.H s).Slot
  unmod_ge : ∀ c, n ≤ enum c → cap c = R.G0 c.1 c.2
  open_own : ∀ c (u : Euc2), ‖u‖ < 1 →
    (cap c).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ c.1).baseCarrier
  foreign_base : ∀ c m, m ≠ c.1 → Disjoint (range (cap c).disc.disc.core) (P2.T6₂ m).baseCarrier
  obs_clear : ∀ c, Disjoint (range (cap c).disc.disc.core) OG.obstacleWExt
  fin_dp : ∀ c, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
    (cap c).disc.disc.core p.1 = (cap c).disc.disc.core p.2}.Finite
  mixed : ∀ c, range (cap c).disc.disc.core ⊆ p1bStep3_p181s3_mRoom P2.T6₂ c.1 36 120
  disj_Fpos : ∀ c (p : P1BStep3P181S3PosIdx' P2),
    Disjoint (range (cap c).disc.disc.core) (range (F.F7_pos p.1 p.2).disc.disc.core)
  pw_lt : ∀ c₁ c₂, enum c₁ < n → enum c₂ < n → c₁ ≠ c₂ →
    Disjoint (range (cap c₁).disc.disc.core) (range (cap c₂).disc.disc.core)
  done_disj : ∀ c d, enum c < n → enum d = n → pairDone c →
    Disjoint (range (cap c).disc.disc.core) (range (R.G0 d.1 d.2).disc.disc.core)
  inter_future : ∀ c d, enum c < n → n ≤ enum d → ¬ (enum d = n ∧ pairDone c) →
    range (cap c).disc.disc.core ∩ range (R.G0 d.1 d.2).disc.disc.core =
      range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 d.1 d.2).disc.disc.core
  pt_future : ∀ c d, enum c < n → n ≤ enum d → ¬ (enum d = n ∧ pairDone c) →
    ∀ u : ClosedD2, ((R.G0 c.1 c.2).disc.disc.core u ∈ range (R.G0 d.1 d.2).disc.disc.core ∨
      (cap c).disc.disc.core u ∈ range (R.G0 d.1 d.2).disc.disc.core) →
      (cap c).disc.disc.core u = (R.G0 c.1 c.2).disc.disc.core u
  germ_future : ∀ c d, enum c < n → n ≤ enum d → ¬ (enum d = n ∧ pairDone c) →
    ∀ u : ClosedD2, (R.G0 c.1 c.2).disc.disc.core u ∈ range (R.G0 d.1 d.2).disc.disc.core →
      discCoreMap4D (cap c).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (R.G0 c.1 c.2).disc.disc
  -- Active-slot invariants: a slot `q` on handle `s` is active when `n < enum b' ∨ (enum b' = n ∧ ¬ pairDone a')`
  slot_tag : ∀ s q,
    (n < enum (slotPair s q).2 ∨ (enum (slotPair s q).2 = n ∧ ¬ pairDone (slotPair s q).1)) →
    (F.H s).tag (slot s q) = (F.H s).tag ((F.H s).init q)
  slot_sub_init : ∀ s q,
    (n < enum (slotPair s q).2 ∨ (enum (slotPair s q).2 = n ∧ ¬ pairDone (slotPair s q).1)) →
    (F.H s).carrier (slot s q) ⊆ (F.H s).carrier ((F.H s).init q)
  slot_disj_cap : ∀ s q,
    (n < enum (slotPair s q).2 ∨ (enum (slotPair s q).2 = n ∧ ¬ pairDone (slotPair s q).1)) →
    ∀ c, Disjoint ((F.H s).carrier (slot s q)) (range (cap c).disc.disc.core)
  slot_pw : ∀ s q₁ q₂,
    (n < enum (slotPair s q₁).2 ∨ (enum (slotPair s q₁).2 = n ∧ ¬ pairDone (slotPair s q₁).1)) →
    (n < enum (slotPair s q₂).2 ∨ (enum (slotPair s q₂).2 = n ∧ ¬ pairDone (slotPair s q₂).1)) →
    q₁ ≠ q₂ → Disjoint ((F.H s).carrier (slot s q₁)) ((F.H s).carrier (slot s q₂))

/-- Cast a `P181S3SepState` across a `pairDone` equality while keeping `cap` and `slot`
definitionally identical. -/
private def P181S3SepState.castDone
    {P2 : P1BStep3Prop181Step2Data D H5}
    {R : P1BStep3P181S3HandleRoomsAndNegGP P2}
    {Z_bad : Set M}
    {enum : P1BStep3P181S3NegIdx' P2 → ℕ}
    {M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ}
    {slotPair : ∀ s, Fin (M_slots s) → P1BStep3P181S3NegIdx' P2 × P1BStep3P181S3NegIdx' P2}
    {F : P1BStep3P181S3FactoryPkg P2 R Z_bad M_slots}
    {n : ℕ} {p q : P1BStep3P181S3NegIdx' P2 → Prop}
    (h : p = q)
    (st : P181S3SepState P2 R Z_bad enum M_slots slotPair F n p) :
    P181S3SepState P2 R Z_bad enum M_slots slotPair F n q where
  cap := st.cap
  slot := st.slot
  unmod_ge := st.unmod_ge
  open_own := st.open_own
  foreign_base := st.foreign_base
  obs_clear := st.obs_clear
  fin_dp := st.fin_dp
  mixed := st.mixed
  disj_Fpos := st.disj_Fpos
  pw_lt := st.pw_lt
  done_disj := h ▸ st.done_disj
  inter_future := h ▸ st.inter_future
  pt_future := h ▸ st.pt_future
  germ_future := h ▸ st.germ_future
  slot_tag := h ▸ st.slot_tag
  slot_sub_init := h ▸ st.slot_sub_init
  slot_disj_cap := h ▸ st.slot_disj_cap
  slot_pw := h ▸ st.slot_pw

set_option maxHeartbeats 2400000 in
/-- Single-pair separation step: given `a` (`enum a < n`, `¬ pairDone a`) and target `b₀`
(`enum b₀ = n`) with `(G0 a ∩ G0 b₀).Nonempty` and assigned active slot `q_use` on `s₀ = negBranch b₀`,
runs `P3` (`PushOffAndPushDownToStage3`) followed by `(F.H s₀).clearStage3`, advancing `pairDone`
to `fun x => pairDone x ∨ x = a` and keeping EVERY other cap unchanged! -/
private theorem p1bStep3_p181s3_sep_one_pair
    (hP3 : P1BStep3P181S3_P3_PushOffAndPushDownToStage3)
    (P2 : P1BStep3Prop181Step2Data D H5)
    (R : P1BStep3P181S3HandleRoomsAndNegGP P2)
    (Z_bad : Set M) (hZ_eq : Z_bad = ⋃ c : P1BStep3P181S3NegIdx' P2, range (R.G0 c.1 c.2).disc.disc.core)
    (enum : P1BStep3P181S3NegIdx' P2 → ℕ) (henum_inj : Function.Injective enum)
    (M_slots : P1BStep3UniDualMinusStage3Idx P2 → ℕ)
    (slotPair : ∀ s, Fin (M_slots s) → P1BStep3P181S3NegIdx' P2 × P1BStep3P181S3NegIdx' P2)
    (_hslotPair_inj : ∀ s, Function.Injective (slotPair s))
    (F : P1BStep3P181S3FactoryPkg P2 R Z_bad M_slots)
    (n : ℕ) (pairDone : P1BStep3P181S3NegIdx' P2 → Prop)
    (st : P181S3SepState P2 R Z_bad enum M_slots slotPair F n pairDone)
    (a b₀ : P1BStep3P181S3NegIdx' P2)
    (ha_lt : enum a < n) (hb₀_eq : enum b₀ = n) (ha_not_done : ¬ pairDone a)
    (hHit0 : (range (R.G0 a.1 a.2).disc.disc.core ∩ range (R.G0 b₀.1 b₀.2).disc.disc.core).Nonempty)
    (q_use : Fin (M_slots (p1bStep3_p181s3_negBranch P2 b₀)))
    (hq_use_pair : slotPair (p1bStep3_p181s3_negBranch P2 b₀) q_use = (a, b₀)) :
    ∃ st' : P181S3SepState P2 R Z_bad enum M_slots slotPair F n (fun x => pairDone x ∨ x = a),
      ∀ c, c ≠ a → st'.cap c = st.cap c := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let NegI := P1BStep3P181S3NegIdx' P2
  let PosI := P1BStep3P181S3PosIdx' P2
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  let s₀ : SIdx := p1bStep3_p181s3_negBranch P2 b₀
  let l := b₀.1; let s := b₀.2.1; let k := a.1; let t := a.2.1
  let decL := P2.dec₂ l; let T6L := P2.T6₂ l
  let r₃ := decL.r₃ s₀.2.1 s₀.2.2.1
  have hab_ne : a ≠ b₀ := fun h => ne_of_lt ha_lt (by rw [h, hb₀_eq])
  have hkt_ls_ne : (⟨k, t⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩ := fun h => by
    apply hab_ne
    have h1 : a.1 = b₀.1 := (Sigma.mk.inj_iff.mp h).1
    rcases a with ⟨k', ⟨t', ht'⟩⟩; rcases b₀ with ⟨l', ⟨s', hs'⟩⟩
    dsimp only at h1; subst h1
    have h2 : t' = s' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    subst h2; rfl
  have hb₀_cap : st.cap b₀ = R.G0 l b₀.2 := st.unmod_ge b₀ (le_of_eq hb₀_eq.symm)
  let act (s' : SIdx) (q : Fin (M_slots s')) : Prop :=
    n < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n ∧ ¬ pairDone (slotPair s' q).1)
  have hq_use_act : act s₀ q_use := Or.inr ⟨by rw [hq_use_pair]; exact hb₀_eq, by rw [hq_use_pair]; exact ha_not_done⟩
  -- Local finiteness helpers for closedness & finiteness proofs.
  have hCaps_lf : LocallyFinite (fun c : NegI => range (st.cap c).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 36) (m_del := 120) (by omega) (by omega)
      (fun m u => range (st.cap ⟨m, u⟩).disc.disc.core) (fun m u _ hx => st.mixed ⟨m, u⟩ hx)
  have hG0_lf : LocallyFinite (fun c : NegI => range (R.G0 c.1 c.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
      (fun m u => range (R.G0 m u).disc.disc.core) (fun m u _ hx => R.G0_mixed m u hx)
  have hFpos_lf : LocallyFinite (fun p : PosI => range (F.F7_pos p.1 p.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by omega) (by omega)
      (fun m u => range (F.F7_pos m u).disc.disc.core)
      (fun m u _ hx => R.Ω_mixed _ (F.F7_pos_sub_Ω m u hx))
  have hSIdx_lf : ∀ (U : SIdx → Set M), (∀ s', U s' ⊆ R.Ω_pkg s') → LocallyFinite U := by
    intro U hU
    let I (m : OG.κ) := Σ i₁ : (P2.dec₂ m).r₁.Outlet,
      {i₂ : ((P2.dec₂ m).r₂ i₁).Outlet // (P2.dec₂ m).isPlus2 i₂ = false}
    have : ∀ m, Finite (I m) := fun m => by
      have : Finite (P2.dec₂ m).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ m).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    have hlf := p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by omega) (by omega) (fun m j => U ⟨m, j.1, j.2⟩) (fun m j _ hx => R.Ω_mixed _ (hU _ hx))
    intro x
    obtain ⟨V, hVx, hfin⟩ := hlf x
    refine ⟨V, hVx, (hfin.image fun p => (⟨p.1, p.2.1, p.2.2⟩ : SIdx)).subset ?_⟩
    rintro ⟨m, i₁, i₂⟩ hx; exact ⟨⟨m, i₁, i₂⟩, hx, rfl⟩
  -- Build `K_caps_other`, `K_Fpos`, `K_slots_live`, `K_slots_other_h`, `K_prot`, `K_other`.
  let K_caps_other : Set M := ⋃ c : {c : NegI // c ≠ a ∧ c ≠ b₀}, range (st.cap c.1).disc.disc.core
  let K_Fpos : Set M := ⋃ p : PosI, range (F.F7_pos p.1 p.2).disc.disc.core
  let K_slots_at (s' : SIdx) : Set M := ⋃ q : {q : Fin (M_slots s') // act s' q}, (F.H s').carrier (st.slot s' q.1)
  let K_slots_live : Set M := ⋃ s' : SIdx, K_slots_at s'
  let K_slots_other_h : Set M := ⋃ s' : {s' : SIdx // s' ≠ s₀}, K_slots_at s'.1
  let K_prot : Set M := K_caps_other ∪ K_Fpos ∪ K_slots_live
  have hKcaps_cl : IsClosed K_caps_other :=
    (hCaps_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      fun c => (isCompact_range (st.cap c.1).disc.disc.core.continuous).isClosed
  have hKFpos_cl : IsClosed K_Fpos :=
    hFpos_lf.isClosed_iUnion fun p => (isCompact_range (F.F7_pos p.1 p.2).disc.disc.core.continuous).isClosed
  have hKslotsAt_cpt (s' : SIdx) : IsCompact (K_slots_at s') :=
    isCompact_iUnion fun q => (F.H s').carrier_cpt (st.slot s' q.1)
  have hKslotsAt_sub (s' : SIdx) : K_slots_at s' ⊆ R.Ω_pkg s' :=
    iUnion_subset fun q => (F.H s').carrier_sub_Ω (st.slot s' q.1)
  have hKslotsLive_cl : IsClosed K_slots_live :=
    (hSIdx_lf K_slots_at hKslotsAt_sub).isClosed_iUnion fun s' => (hKslotsAt_cpt s').isClosed
  have hKslotsOth_cl : IsClosed K_slots_other_h :=
    ((hSIdx_lf K_slots_at hKslotsAt_sub).comp_injective Subtype.val_injective).isClosed_iUnion
      fun s' => (hKslotsAt_cpt s'.1).isClosed
  have hKprot_cl : IsClosed K_prot := (hKcaps_cl.union hKFpos_cl).union hKslotsLive_cl
  -- Key intersection identity `st.cap a ∩ G0 b₀ = G0 a ∩ G0 b₀`.
  have ha_not_done_b₀ : ¬ (enum b₀ = n ∧ pairDone a) := fun h => ha_not_done h.2
  have hCG_inter : range (st.cap a).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core =
      range (R.G0 a.1 a.2).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core :=
    st.inter_future a b₀ ha_lt (le_of_eq hb₀_eq.symm) ha_not_done_b₀
  have hCG_pt : ∀ u : ClosedD2, ((R.G0 a.1 a.2).disc.disc.core u ∈ range (R.G0 l b₀.2).disc.disc.core ∨
      (st.cap a).disc.disc.core u ∈ range (R.G0 l b₀.2).disc.disc.core) →
      (st.cap a).disc.disc.core u = (R.G0 a.1 a.2).disc.disc.core u :=
    st.pt_future a b₀ ha_lt (le_of_eq hb₀_eq.symm) ha_not_done_b₀
  have hCG_germ : ∀ u : ClosedD2, (R.G0 a.1 a.2).disc.disc.core u ∈ range (R.G0 l b₀.2).disc.disc.core →
      discCoreMap4D (st.cap a).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (R.G0 a.1 a.2).disc.disc :=
    st.germ_future a b₀ ha_lt (le_of_eq hb₀_eq.symm) ha_not_done_b₀
  -- Verify `hCG_fin`, `hCG_transv`, `hCG_simple_C`, `hCG_simple_G`.
  have hCG_fin : {p : ClosedD2 × ClosedD2 | (st.cap a).disc.disc.core p.1 = (R.G0 l b₀.2).disc.disc.core p.2}.Finite := by
    refine (R.G0_fin_dp a b₀).subset fun p hp => ?_
    have hpt := hCG_pt p.1 (Or.inr ⟨p.2, hp.symm⟩)
    exact ⟨fun h => hab_ne (congrArg Prod.fst h), hpt.symm.trans hp⟩
  have hCG_transv : ∀ x y : ClosedD2, (st.cap a).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y →
      ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D (st.cap a).disc.disc)
        (discCoreMap4D (R.G0 l b₀.2).disc.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have hpt := hCG_pt x (Or.inr ⟨y, hEq.symm⟩)
    have hEq0 : (R.G0 a.1 a.2).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y := hpt.symm.trans hEq
    have h0 := R.G0_global_tr a b₀ x y (fun h => hab_ne (congrArg Prod.fst h)) hEq0
    refine ⟨h0.1, h0.2.1, ?_⟩
    rw [p1bStep3_p181s3_transverseSign_congr_germ P.orient (hCG_germ x ⟨y, hEq0.symm⟩) EventuallyEq.rfl]
    exact h0.2.2
  have hCG_simple_C : ∀ x y : ClosedD2, (st.cap a).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y →
      ∀ v : ClosedD2, (st.cap a).disc.disc.core v = (st.cap a).disc.disc.core x → v = x := by
    intro x y hEq v hv
    by_contra hvx
    have hx0 : (R.G0 a.1 a.2).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y :=
      (hCG_pt x (Or.inr ⟨y, hEq.symm⟩)).symm.trans hEq
    have hv0 : (R.G0 a.1 a.2).disc.disc.core v = (R.G0 l b₀.2).disc.disc.core y :=
      (hCG_pt v (Or.inr ⟨y, (hv.trans hEq).symm⟩)).symm.trans (hv.trans hEq)
    exact R.G0_no_triple a b₀ a x y v (fun h => hab_ne (congrArg Prod.fst h))
      (fun h => hvx (congrArg Prod.snd h).symm) (fun h => hab_ne (congrArg Prod.fst h).symm)
      hx0 (hx0.trans hv0.symm)
  have hCG_simple_G : ∀ x y : ClosedD2, (st.cap a).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y →
      ∀ w : ClosedD2, (R.G0 l b₀.2).disc.disc.core w = (R.G0 l b₀.2).disc.disc.core y → w = y := by
    intro x y hEq w hw
    by_contra hwy
    have hx0 : (R.G0 a.1 a.2).disc.disc.core x = (R.G0 l b₀.2).disc.disc.core y :=
      (hCG_pt x (Or.inr ⟨y, hEq.symm⟩)).symm.trans hEq
    exact R.G0_no_triple a b₀ b₀ x y w (fun h => hab_ne (congrArg Prod.fst h))
      (fun h => hab_ne (congrArg Prod.fst h)) (fun h => hwy (congrArg Prod.snd h).symm)
      hx0 (hx0.trans hw.symm)
  -- Helper: any intersection of `st.cap c` (`c ≠ b₀`) with `G0 b₀` is an original intersection `G0 c ∩ G0 b₀`.
  have hc_hit_G0_sub : ∀ c : NegI, c ≠ b₀ →
      range (st.cap c).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core ⊆
        range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core := by
    intro c hcb y hy
    by_cases hcn : enum c < n
    · by_cases hcd : pairDone c
      · exact (Set.disjoint_left.mp (st.done_disj c b₀ hcn hb₀_eq hcd) hy.1 hy.2).elim
      · exact (st.inter_future c b₀ hcn (le_of_eq hb₀_eq.symm) (fun h => hcd h.2)) ▸ hy
    · have hc_eq := st.unmod_ge c (not_lt.mp hcn)
      exact ⟨hc_eq ▸ hy.1, hy.2⟩
  -- Verify `hK_base`, `hK_G_fin`, `hK_disj_CG`, `hX_fin`, `hX_disj_G`, `hX_disj_base`.
  have hK_base : Disjoint K_prot (p1bStep3_p181s3_pushAvoidSet T6L decL s) := by
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
    · refine disjoint_iUnion_left.mpr fun ⟨c, _, hcb⟩ => ?_
      have hne_term : (⟨c.1, c.2.1⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩ := fun h => by
        apply hcb
        have h1 : c.1 = b₀.1 := (Sigma.mk.inj_iff.mp h).1
        rcases c with ⟨m, ⟨u, hu⟩⟩; rcases b₀ with ⟨l', ⟨s', hs'⟩⟩
        dsimp only at h1; subst h1
        have h2 : u = s' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst h2; rfl
      exact p1bStep3_p181s3_outletDisk_disj_pushAvoidSet P2 (st.cap c) (st.open_own c) (st.foreign_base c) hne_term
    · refine disjoint_iUnion_left.mpr fun p => ?_
      have hne_term : (⟨p.1, p.2.1⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩ := fun h => by
        have h1 : p.1 = b₀.1 := (Sigma.mk.inj_iff.mp h).1
        rcases p with ⟨m, ⟨u, hu⟩⟩; rcases b₀ with ⟨l', ⟨s', hs'⟩⟩
        dsimp only at h1; subst h1
        have h2 : u = s' := eq_of_heq (Sigma.mk.inj_iff.mp h).2
        subst h2; have := hu.symm.trans hs'; cases this
      exact p1bStep3_p181s3_outletDisk_disj_pushAvoidSet P2 (F.F7_pos p.1 p.2)
        (F.F7_pos_open_own p.1 p.2) (F.F7_pos_foreign_base p.1 p.2) hne_term
    · refine disjoint_iUnion_left.mpr fun s' => disjoint_iUnion_left.mpr fun q => ?_
      exact ((F.H s').carrier_disj_baseNonReg (st.slot s' q.1)).mono_right
        (p1bStep3_p181s3_pushAvoidSet_sub_baseNonReg P2 b₀ s')
  have hG0_disj_KFpos : Disjoint (range (R.G0 l b₀.2).disc.disc.core) K_Fpos :=
    disjoint_iUnion_right.mpr fun p => (R.G0_disj_Ω l b₀.2 _).mono_right (F.F7_pos_sub_Ω p.1 p.2)
  have hG0_disj_Kslots : Disjoint (range (R.G0 l b₀.2).disc.disc.core) K_slots_live :=
    disjoint_iUnion_right.mpr fun s' => (R.G0_disj_Ω l b₀.2 s').mono_right (hKslotsAt_sub s')
  have hK_G_fin : {u : ClosedD2 | (R.G0 l b₀.2).disc.disc.core u ∈ K_prot}.Finite := by
    let N_b : Set NegI := {c : NegI | (range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core).Nonempty}
    have hNb_fin : N_b.Finite :=
      p1bStep3_p181s3_lf_inter_cpt hG0_lf (isCompact_range (R.G0 l b₀.2).disc.disc.core.continuous)
    refine (hNb_fin.biUnion fun c _ => (R.G0_fin_dp c b₀).image Prod.snd).subset fun u hu => ?_
    rcases hu with (hC | hFp) | hSl
    · rcases mem_iUnion.mp hC with ⟨⟨c, _, hcb⟩, huc⟩
      have h0 := hc_hit_G0_sub c hcb ⟨huc, ⟨u, rfl⟩⟩
      rcases h0.1 with ⟨v, hvEq⟩
      exact mem_biUnion ⟨_, h0⟩ ⟨(v, u), ⟨fun h => hcb (congrArg Prod.fst h), hvEq⟩, rfl⟩
    · exact (Set.disjoint_left.mp hG0_disj_KFpos ⟨u, rfl⟩ hFp).elim
    · exact (Set.disjoint_left.mp hG0_disj_Kslots ⟨u, rfl⟩ hSl).elim
  have hK_disj_CG : Disjoint (range (st.cap a).disc.disc.core ∩ range (R.G0 l b₀.2).disc.disc.core) K_prot := by
    rw [hCG_inter, Set.disjoint_left]; rintro y ⟨⟨x, hxEq⟩, ⟨u, huEq⟩⟩ hyK
    rcases hyK with (hC | hFp) | hSl
    · rcases mem_iUnion.mp hC with ⟨⟨c, hca, hcb⟩, hyc⟩
      rcases (hc_hit_G0_sub c hcb ⟨hyc, ⟨u, huEq⟩⟩).1 with ⟨v, hvEq⟩
      exact R.G0_no_triple a b₀ c x u v
        (fun h => hab_ne (congrArg Prod.fst h)) (fun h => hca (congrArg Prod.fst h).symm)
        (fun h => hcb (congrArg Prod.fst h).symm) (hxEq.trans huEq.symm) (hxEq.trans hvEq.symm)
    · exact Set.disjoint_left.mp hG0_disj_KFpos ⟨u, huEq⟩ hFp
    · exact Set.disjoint_left.mp hG0_disj_Kslots ⟨u, huEq⟩ hSl
  -- Define `X_keep := range (st.cap a).core ∩ K_prot` and verify finiteness + disjointnesses.
  let X_keep : Set M := range (st.cap a).disc.disc.core ∩ K_prot
  have hCa_disj_KFpos : Disjoint (range (st.cap a).disc.disc.core) K_Fpos :=
    disjoint_iUnion_right.mpr fun p => st.disj_Fpos a p
  have hCa_disj_Kslots : Disjoint (range (st.cap a).disc.disc.core) K_slots_live :=
    disjoint_iUnion_right.mpr fun s' => disjoint_iUnion_right.mpr fun q => (st.slot_disj_cap s' q.1 q.2 a).symm
  have hXkeep_eq : X_keep = ⋃ c : {c : NegI // n ≤ enum c ∧ c ≠ b₀},
      range (R.G0 a.1 a.2).disc.disc.core ∩ range (R.G0 c.1.1 c.1.2).disc.disc.core := by
    ext y; constructor
    · rintro ⟨hyA, (hC | hFp) | hSl⟩
      · rcases mem_iUnion.mp hC with ⟨⟨c, hca, hcb⟩, hyC⟩
        by_cases hcn : enum c < n
        · exact (Set.disjoint_left.mp (st.pw_lt a c ha_lt hcn hca.symm) hyA hyC).elim
        · have hge : n ≤ enum c := not_lt.mp hcn
          have hceq : st.cap c = R.G0 c.1 c.2 := st.unmod_ge c hge
          have hcn_ne : enum c ≠ n := fun h => hcb (henum_inj (h.trans hb₀_eq.symm))
          have hint := st.inter_future a c ha_lt hge (fun h => hcn_ne h.1)
          exact mem_iUnion.mpr ⟨⟨c, hge, hcb⟩, hint ▸ ⟨hyA, hceq ▸ hyC⟩⟩
      · exact (Set.disjoint_left.mp hCa_disj_KFpos hyA hFp).elim
      · exact (Set.disjoint_left.mp hCa_disj_Kslots hyA hSl).elim
    · intro hy; rcases mem_iUnion.mp hy with ⟨⟨c, hge, hcb⟩, hy0⟩
      have hca : c ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
      have hcn_ne : enum c ≠ n := fun h => hcb (henum_inj (h.trans hb₀_eq.symm))
      have hint := st.inter_future a c ha_lt hge (fun h => hcn_ne h.1)
      have hy' := hint.symm ▸ hy0
      exact ⟨hy'.1, Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, (st.unmod_ge c hge).symm ▸ hy'.2⟩))⟩
  have hXkeep_fin : X_keep.Finite := by
    rw [hXkeep_eq]
    let N_a : Set NegI := {c : NegI | (range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 a.1 a.2).disc.disc.core).Nonempty}
    have hNa_fin : N_a.Finite :=
      p1bStep3_p181s3_lf_inter_cpt hG0_lf (isCompact_range (R.G0 a.1 a.2).disc.disc.core.continuous)
    refine (hNa_fin.biUnion fun c _ => (R.G0_fin_dp a c).image fun p => (R.G0 a.1 a.2).disc.disc.core p.1).subset ?_
    intro y hy; rcases mem_iUnion.mp hy with ⟨⟨c, hge, _⟩, ⟨⟨x, hxEq⟩, ⟨v, hvEq⟩⟩⟩
    have hca : c ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
    exact mem_biUnion ⟨y, ⟨v, hvEq⟩, ⟨x, hxEq⟩⟩
      ⟨(x, v), ⟨fun h => hca (congrArg Prod.fst h).symm, hxEq.trans hvEq.symm⟩, hxEq⟩
  have hXkeep_disj_G : Disjoint X_keep (range (R.G0 l b₀.2).disc.disc.core) := by
    rw [Set.disjoint_left]; rintro y ⟨hyA, hyK⟩ hyG
    exact Set.disjoint_left.mp hK_disj_CG ⟨hyA, hyG⟩ hyK
  have hXkeep_disj_base : Disjoint X_keep T6L.baseCarrier := by
    rw [hXkeep_eq, Set.disjoint_left]; intro y hy hyB
    rcases mem_iUnion.mp hy with ⟨⟨c, hge, _⟩, ⟨⟨x, hxEq⟩, ⟨v, hvEq⟩⟩⟩
    have hca : c ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
    have hlt := (R.G0_global_tr a c x v (fun h => hca (congrArg Prod.fst h).symm) (hxEq.trans hvEq.symm)).1
    by_cases hkl : a.1 = b₀.1
    · have hc : (R.G0 a.1 a.2).disc.disc.core x = (R.G0 a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (x.1, 0)) :=
        ((R.G0 a.1 a.2).disc.disc.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact R.G0_open_own a.1 a.2 x.1 hlt (hc ▸ hxEq ▸ (hkl.symm ▸ hyB))
    · exact Set.disjoint_left.mp (R.G0_foreign_base a.1 a.2 b₀.1 (Ne.symm hkl)) ⟨x, hxEq⟩ hyB
  -- **PHASE 1**: Run `hP3` (`PushOffAndPushDownToStage3`) inside `Ω_room = mRoom P2.T6₂ l 12 40`!
  let Ω_room : Set M := p1bStep3_p181s3_mRoom P2.T6₂ l 12 40
  obtain ⟨C₂, O_X1, hC2_disj_G, hC2_fin, hC2_hits, hC2_open_own, hC2_for, hC2_obs, hC2_sub,
      hC2_Kinter, hC2_Kpt, hOX1_o, hX_OX1, hOX1_pt, hOX1_germ⟩ :=
    hP3 ε P OG D H5 P2.T6₂ P2.collar_L_shrunk₂ P2.dec₂
      (st.cap a) (st.fin_dp a) (st.open_own a) (st.foreign_base a) (st.obs_clear a)
      (R.G0 l b₀.2) hkt_ls_ne
      ((R.G0_fin_dp b₀ b₀).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩)
      (R.G0_open_own l b₀.2) (R.G0_foreign_base l b₀.2) (R.G0_obs l b₀.2)
      hCG_fin hCG_transv hCG_simple_C hCG_simple_G
      (p1bStep3_p181s3_mRoom_isOpen P2.T6₂ l (Or.inl (by omega)))
      (R.G0_mixed l b₀.2) (p1bStep3_p181s3_H5U_sub_mRoom P2.T6₂ l (by omega))
      hKprot_cl hK_base hK_G_fin hK_disj_CG hXkeep_fin hXkeep_disj_G hXkeep_disj_base
  -- **PHASE 2**: Run `(F.H s₀).clearStage3` on `C₂` using `S_use = st.slot s₀ q_use` and protecting `S_oth`!
  let OthIdx := {q : Fin (M_slots s₀) // act s₀ q ∧ q ≠ q_use}
  let M_oth : ℕ := Fintype.card OthIdx
  let eOth : Fin M_oth ≃ OthIdx := (Fintype.equivFin OthIdx).symm
  let S_use : (F.H s₀).Slot := st.slot s₀ q_use
  let S_oth : Fin M_oth → (F.H s₀).Slot := fun r => st.slot s₀ (eOth r).1
  let K_other : Set M := K_caps_other ∪ K_Fpos ∪ K_slots_other_h ∪
    p1bStep3_p181s3_baseNonReg P2 s₀ ∪ range (R.G0 l b₀.2).disc.disc.core
  have hKother_cl : IsClosed K_other :=
    (((hKcaps_cl.union hKFpos_cl).union hKslotsOth_cl).union
      (p1bStep3_p181s3_baseNonReg_isClosed P2 s₀)).union
      (isCompact_range (R.G0 l b₀.2).disc.disc.core.continuous).isClosed
  have hKother_disj_reg : Disjoint K_other
      (T6L.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_left.mpr fun ⟨c, _, _⟩ =>
        p1bStep3_p181s3_outletDisk_disj_r3Reg P2 (st.cap c) (st.open_own c) (st.foreign_base c) s₀
    · exact disjoint_iUnion_left.mpr fun p =>
        p1bStep3_p181s3_outletDisk_disj_r3Reg P2 (F.F7_pos p.1 p.2)
          (F.F7_pos_open_own p.1 p.2) (F.F7_pos_foreign_base p.1 p.2) s₀
    · refine disjoint_iUnion_left.mpr fun ⟨s', hs'⟩ => ?_
      have hr3_core : T6L.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) ⊆
          R.Ω_pkg s₀ :=
        ((image_mono (by exact fun _ hx => hx.1.1)) |> image_mono).trans
          ((image_mono (subset_union_left.trans subset_union_left)).trans (R.Ω_core s₀))
      exact (R.Ω_pw hs').mono (hKslotsAt_sub s') hr3_core
    · exact disjoint_sdiff_self_left
    · exact p1bStep3_p181s3_outletDisk_disj_r3Reg P2 (R.G0 l b₀.2) (R.G0_open_own l b₀.2) (R.G0_foreign_base l b₀.2) s₀
  have hX_sub_Kother : X_keep ⊆ K_other := fun y hy => by
    rcases hy.2 with (hC | hFp) | hSl
    · exact Or.inl (Or.inl (Or.inl (Or.inl hC)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hFp)))
    · exact (Set.disjoint_left.mp hCa_disj_Kslots hy.1 hSl).elim
  have hSuse_disj_Kother : Disjoint ((F.H s₀).carrier S_use) K_other := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_) ?_
    · exact disjoint_iUnion_right.mpr fun ⟨c, _, _⟩ => st.slot_disj_cap s₀ q_use hq_use_act c
    · exact disjoint_iUnion_right.mpr fun p =>
        (F.slot_disj_F7_pos s₀ q_use p).mono_left (st.slot_sub_init s₀ q_use hq_use_act)
    · exact disjoint_iUnion_right.mpr fun ⟨s', hs'⟩ =>
        (R.Ω_pw hs'.symm).mono ((F.H s₀).carrier_sub_Ω S_use) (hKslotsAt_sub s')
    · exact (F.H s₀).carrier_disj_baseNonReg S_use
    · exact ((F.H s₀).carrier_disj_Z S_use).mono_right
        (hZ_eq ▸ subset_iUnion (fun c : NegI => range (R.G0 c.1 c.2).disc.disc.core) b₀)
  have hSuse_disj_C2 : Disjoint ((F.H s₀).carrier S_use) (range C₂.disc.disc.core) := by
    have hsubK : (F.H s₀).carrier S_use ⊆ K_prot :=
      (subset_iUnion (fun q : {q // act s₀ q} => (F.H s₀).carrier (st.slot s₀ q.1)) ⟨q_use, hq_use_act⟩).trans
        ((subset_iUnion K_slots_at s₀).trans subset_union_right)
    rw [Set.disjoint_left]; intro y hyS hyC2
    have hyC : y ∈ range (st.cap a).disc.disc.core := (hC2_Kinter.subset ⟨hyC2, hsubK hyS⟩).1
    exact Set.disjoint_left.mp (st.slot_disj_cap s₀ q_use hq_use_act a) hyS hyC
  have hSoth_disj_Suse : ∀ r, Disjoint ((F.H s₀).carrier (S_oth r)) ((F.H s₀).carrier S_use) := fun r =>
    st.slot_pw s₀ (eOth r).1 q_use (eOth r).2.1 hq_use_act (eOth r).2.2
  have hSoth_pw : Pairwise fun r₁ r₂ => Disjoint ((F.H s₀).carrier (S_oth r₁)) ((F.H s₀).carrier (S_oth r₂)) :=
    fun r₁ r₂ hne => st.slot_pw s₀ (eOth r₁).1 (eOth r₂).1 (eOth r₁).2.1 (eOth r₂).2.1
      (fun h => hne (eOth.injective (Subtype.ext h)))
  have hSoth_disj_C2 : ∀ r, Disjoint ((F.H s₀).carrier (S_oth r)) (range C₂.disc.disc.core) := fun r => by
    have hsubK : (F.H s₀).carrier (S_oth r) ⊆ K_prot :=
      (subset_iUnion (fun q : {q // act s₀ q} => (F.H s₀).carrier (st.slot s₀ q.1)) ⟨(eOth r).1, (eOth r).2.1⟩).trans
        ((subset_iUnion K_slots_at s₀).trans subset_union_right)
    rw [Set.disjoint_left]; intro y hyS hyC2
    have hyC : y ∈ range (st.cap a).disc.disc.core := (hC2_Kinter.subset ⟨hyC2, hsubK hyS⟩).1
    exact Set.disjoint_left.mp (st.slot_disj_cap s₀ (eOth r).1 (eOth r).2.1 a) hyS hyC
  have hSoth_tag_inj : Function.Injective fun r => (F.H s₀).tag (S_oth r) := fun r₁ r₂ hEq => by
    dsimp only [S_oth] at hEq
    rw [st.slot_tag s₀ (eOth r₁).1 (eOth r₁).2.1, st.slot_tag s₀ (eOth r₂).1 (eOth r₂).2.1] at hEq
    exact eOth.injective (Subtype.ext ((F.H s₀).init_tag_inj hEq))
  obtain ⟨C', S_oth', O_X2, hSoth'_tag, hSoth'_sub, hC'_disj_r3, hC'_disj_Soth', hC'_fin, hC'_obs,
      hC'_sub, hC'_Kinter, hC'_Kpt, hOX2_o, hX_OX2, hOX2_pt, hOX2_germ⟩ :=
    (F.H s₀).clearStage3 C₂ hC2_fin hC2_hits hKother_cl hKother_disj_reg hXkeep_fin hX_sub_Kother
      S_use S_oth hSuse_disj_Kother hSuse_disj_C2 hSoth_disj_Suse hSoth_pw hSoth_disj_C2 hSoth_tag_inj
  -- Package updated `cap'` and `slot'`!
  let cap' : ∀ c : NegI, SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ c.1).tower.terminalBoundary c.2.1) (P2.T6₂ c.1).Φ ((P2.T6₂ c.1).D_o c.2.1) ((P2.T6₂ c.1).U_mod c.2.1) :=
    fun c => if h : c = a then h.symm ▸ C' else st.cap c
  have hcap'_a : cap' a = C' := by simp only [cap', ↓reduceDIte]
  have hcap'_ne (c : NegI) (hne : c ≠ a) : cap' c = st.cap c := by simp only [cap', hne, ↓reduceDIte]
  let slot' : ∀ s', Fin (M_slots s') → (F.H s').Slot := fun s' q =>
    if hs' : s' = s₀ then
      let q₀ : Fin (M_slots s₀) := cast (congrArg (fun x => Fin (M_slots x)) hs') q
      if hq : act s₀ q₀ ∧ q₀ ≠ q_use then
        cast (congrArg (fun x => (F.H x).Slot) hs'.symm) (S_oth' (eOth.symm ⟨q₀, hq⟩))
      else st.slot s' q
    else st.slot s' q
  have hslot'_other (s' : SIdx) (hs' : s' ≠ s₀) (q : Fin (M_slots s')) : slot' s' q = st.slot s' q := by
    simp only [slot', hs', ↓reduceDIte]
  have hslot'_s0 (q : Fin (M_slots s₀)) (hq : act s₀ q ∧ q ≠ q_use) :
      slot' s₀ q = S_oth' (eOth.symm ⟨q, hq⟩) := by
    dsimp only [slot']
    split_ifs with hs' hq'
    · simp only [cast_eq]
    · exact absurd hq hq'
    · exact absurd rfl hs'
  let act' (s' : SIdx) (q : Fin (M_slots s')) : Prop :=
    n < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n ∧ ¬ (pairDone (slotPair s' q).1 ∨ (slotPair s' q).1 = a))
  have hact'_imp : ∀ s' q, act' s' q → act s' q := fun s' q h => by
    rcases h with h1 | ⟨h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, fun hd => h3 (Or.inl hd)⟩
  have hact'_ne_quse : ∀ q, act' s₀ q → q ≠ q_use := fun q hq hEq => by
    subst hEq
    rcases hq with h1 | ⟨_, h3⟩
    · rw [hq_use_pair] at h1; exact lt_irrefl _ (hb₀_eq ▸ h1)
    · rw [hq_use_pair] at h3; exact h3 (Or.inr rfl)
  -- Verify `open_own`, `foreign_base`, `mixed`, `disj_G0`, `disj_Fpos`, `K_caps_other` preservation for `C'`!
  have hC'_open_own : ∀ u : Euc2, ‖u‖ < 1 → C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ k).baseCarrier := by
    intro u hu hbase
    let ud : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
    have hc' : C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = C'.disc.disc.core ud :=
      C'.disc.disc.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hc'] at hbase
    have hnR3 : C'.disc.disc.core ud ∉ T6L.Φ '' r₃.surface.image := Set.disjoint_left.mp hC'_disj_r3 ⟨ud, rfl⟩
    have hmem_nonreg : C'.disc.disc.core ud ∈ p1bStep3_p181s3_baseNonReg P2 s₀ :=
      ⟨mem_iUnion.mpr ⟨k, hbase⟩, fun hr => hnR3 ((image_mono (image_mono (by exact fun _ hx => hx.1.1))) hr)⟩
    have hEq_c2 : C'.disc.disc.core ud = C₂.disc.disc.core ud :=
      hC'_Kpt ud (Or.inr (Or.inl (Or.inr hmem_nonreg)))
    have hc2 : C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) = C₂.disc.disc.core ud :=
      C₂.disc.disc.extMap_eq (ud, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact hC2_open_own u hu ⟨hc2.symm ▸ hEq_c2 ▸ hbase, hc2.symm ▸ hEq_c2 ▸ hnR3⟩
  have hC'_for : ∀ m, m ≠ k → Disjoint (range C'.disc.disc.core) (P2.T6₂ m).baseCarrier := by
    intro m hmk; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hmB
    have hnR3 : C'.disc.disc.core u ∉ T6L.Φ '' r₃.surface.image := Set.disjoint_left.mp hC'_disj_r3 ⟨u, rfl⟩
    have hmem_nonreg : C'.disc.disc.core u ∈ p1bStep3_p181s3_baseNonReg P2 s₀ :=
      ⟨mem_iUnion.mpr ⟨m, hmB⟩, fun hr => hnR3 ((image_mono (image_mono (by exact fun _ hx => hx.1.1))) hr)⟩
    have hEq_c2 : C'.disc.disc.core u = C₂.disc.disc.core u :=
      hC'_Kpt u (Or.inr (Or.inl (Or.inr hmem_nonreg)))
    exact Set.disjoint_left.mp (hC2_for m hmk) ⟨u, rfl⟩ ⟨hEq_c2 ▸ hmB, hEq_c2 ▸ hnR3⟩
  have hC'_mixed : range C'.disc.disc.core ⊆ p1bStep3_p181s3_mRoom P2.T6₂ k 36 120 := by
    refine p1bStep3_p181s3_jump_36_120 P2.T6₂ (R.G0_mixed k a.2) (R.G0_mixed l b₀.2) (st.mixed a) hHit0 ?_
    intro y hy
    rcases hC'_sub hy with hyC2 | ⟨hWΩ, _⟩
    · rcases hC2_sub hyC2 with hyC | ⟨hyΩ, _⟩
      · exact Or.inl hyC
      · exact Or.inr hyΩ
    · right; rcases hWΩ with hW | hΩ
      · exact p1bStep3_p181s3_H5U_sub_mRoom P2.T6₂ l (by omega) (T6L.image_sub hW)
      · exact p1bStep3_p181s3_mRoom_mono P2.T6₂ l (by omega) (by omega) (R.Ω_mixed s₀ hΩ)
  have hC'_disj_G0b : Disjoint (range C'.disc.disc.core) (range (R.G0 l b₀.2).disc.disc.core) := by
    rw [Set.disjoint_left]; intro y hyC' hyG
    have hyC2 : y ∈ range C₂.disc.disc.core := (hC'_Kinter.subset ⟨hyC', Or.inr hyG⟩).1
    exact Set.disjoint_left.mp hC2_disj_G hyC2 hyG
  have hC'_disj_Fpos : ∀ p : PosI, Disjoint (range C'.disc.disc.core) (range (F.F7_pos p.1 p.2).disc.disc.core) := by
    intro p; rw [Set.disjoint_left]; intro y hyC' hyFp
    have hyC2 : y ∈ range C₂.disc.disc.core :=
      (hC'_Kinter.subset ⟨hyC', Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hyFp⟩))))⟩).1
    have hyC : y ∈ range (st.cap a).disc.disc.core :=
      (hC2_Kinter.subset ⟨hyC2, Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hyFp⟩))⟩).1
    exact Set.disjoint_left.mp (st.disj_Fpos a p) hyC hyFp
  -- Key preservation for any `c ≠ a, c ≠ b₀` (on `K_caps_other`):
  have hC'_Kcaps_inter : ∀ c : NegI, c ≠ a → c ≠ b₀ →
      range C'.disc.disc.core ∩ range (st.cap c).disc.disc.core =
        range (st.cap a).disc.disc.core ∩ range (st.cap c).disc.disc.core := by
    intro c hca hcb
    have hsub_Kother : range (st.cap c).disc.disc.core ⊆ K_other :=
      (subset_iUnion (fun x : {x : NegI // x ≠ a ∧ x ≠ b₀} => range (st.cap x.1).disc.disc.core) ⟨c, hca, hcb⟩).trans
        (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
    have hsub_Kprot : range (st.cap c).disc.disc.core ⊆ K_prot :=
      (subset_iUnion (fun x : {x : NegI // x ≠ a ∧ x ≠ b₀} => range (st.cap x.1).disc.disc.core) ⟨c, hca, hcb⟩).trans
        (subset_union_left.trans subset_union_left)
    ext y; constructor
    · rintro ⟨hyC', hyc⟩
      have hyC2 : y ∈ range C₂.disc.disc.core := (hC'_Kinter.subset ⟨hyC', hsub_Kother hyc⟩).1
      exact ⟨(hC2_Kinter.subset ⟨hyC2, hsub_Kprot hyc⟩).1, hyc⟩
    · rintro ⟨hyC, hyc⟩
      have hyC2 : y ∈ range C₂.disc.disc.core := (hC2_Kinter.symm.subset ⟨hyC, hsub_Kprot hyc⟩).1
      exact ⟨(hC'_Kinter.symm.subset ⟨hyC2, hsub_Kother hyc⟩).1, hyc⟩
  have hC'_Kprot_pt : ∀ (u : ClosedD2),
      ((st.cap a).disc.disc.core u ∈ K_caps_other ∨ C'.disc.disc.core u ∈ K_caps_other) →
      C'.disc.disc.core u = (st.cap a).disc.disc.core u := by
    intro u hu
    rcases hu with h1 | h2
    · have h1X : (st.cap a).disc.disc.core u ∈ X_keep := ⟨⟨u, rfl⟩, Or.inl (Or.inl h1)⟩
      have heq1 : C₂.disc.disc.core u = (st.cap a).disc.disc.core u := hOX1_pt u (Or.inl (hX_OX1 h1X))
      have h2X : C₂.disc.disc.core u ∈ X_keep := heq1.symm ▸ h1X
      exact (hOX2_pt u (Or.inl (hX_OX2 h2X))).trans heq1
    · have heq2 : C'.disc.disc.core u = C₂.disc.disc.core u :=
        hC'_Kpt u (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h2)))))
      have h2' : C₂.disc.disc.core u ∈ K_prot := Or.inl (Or.inl (heq2 ▸ h2))
      exact heq2.trans (hC2_Kpt u h2')
  have hC'_Kcaps_germ : ∀ (u : ClosedD2), (st.cap a).disc.disc.core u ∈ K_caps_other →
      discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (st.cap a).disc.disc := by
    intro u hu
    have h1X : (st.cap a).disc.disc.core u ∈ X_keep := ⟨⟨u, rfl⟩, Or.inl (Or.inl hu)⟩
    have heq1 : C₂.disc.disc.core u = (st.cap a).disc.disc.core u := hOX1_pt u (Or.inl (hX_OX1 h1X))
    have h2X : C₂.disc.disc.core u ∈ O_X2 := hX_OX2 (heq1.symm ▸ h1X)
    exact (hOX2_germ u h2X).trans (hOX1_germ u (hX_OX1 h1X))
  refine ⟨{
    cap := cap', slot := slot',
    unmod_ge := fun c hge => by
      have hca : c ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
      rw [hcap'_ne c hca]; exact st.unmod_ge c hge,
    open_own := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_open_own
      · rw [hcap'_ne c h]; exact st.open_own c,
    foreign_base := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_for
      · rw [hcap'_ne c h]; exact st.foreign_base c,
    obs_clear := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_obs
      · rw [hcap'_ne c h]; exact st.obs_clear c,
    fin_dp := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_fin
      · rw [hcap'_ne c h]; exact st.fin_dp c,
    mixed := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_mixed
      · rw [hcap'_ne c h]; exact st.mixed c,
    disj_Fpos := fun c => by
      by_cases h : c = a
      · subst c; rw [hcap'_a]; exact hC'_disj_Fpos
      · rw [hcap'_ne c h]; exact st.disj_Fpos c,
    pw_lt := fun c₁ c₂ h1 h2 hne => by
      by_cases hc1 : c₁ = a
      · subst c₁; rw [hcap'_a, hcap'_ne c₂ hne.symm]
        have hc2b : c₂ ≠ b₀ := fun h => ne_of_lt h2 (by rw [h, hb₀_eq])
        rw [Set.disjoint_iff_inter_eq_empty, hC'_Kcaps_inter c₂ hne.symm hc2b]
        exact Set.disjoint_iff_inter_eq_empty.mp (st.pw_lt a c₂ ha_lt h2 hne)
      · by_cases hc2 : c₂ = a
        · subst c₂; rw [hcap'_ne c₁ hc1, hcap'_a]
          have hc1b : c₁ ≠ b₀ := fun h => ne_of_lt h1 (by rw [h, hb₀_eq])
          exact (Set.disjoint_iff_inter_eq_empty.mpr ((hC'_Kcaps_inter c₁ hc1 hc1b).trans
            (Set.disjoint_iff_inter_eq_empty.mp (st.pw_lt a c₁ ha_lt h1 hne.symm)))).symm
        · rw [hcap'_ne c₁ hc1, hcap'_ne c₂ hc2]; exact st.pw_lt c₁ c₂ h1 h2 hne,
    done_disj := fun c d hcn hdn hdone => by
      have hdb : d = b₀ := henum_inj (hdn.trans hb₀_eq.symm); subst d
      by_cases hca : c = a
      · subst c; rw [hcap'_a]; exact hC'_disj_G0b
      · rw [hcap'_ne c hca]
        exact st.done_disj c b₀ hcn hb₀_eq (hdone.resolve_right hca),
    inter_future := fun c d hcn hge hnd => by
      by_cases hca : c = a
      · subst c; rw [hcap'_a]
        have hdb : d ≠ b₀ := fun h => hnd ⟨h ▸ hb₀_eq, Or.inr rfl⟩
        have hda : d ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
        have hdeq : st.cap d = R.G0 d.1 d.2 := st.unmod_ge d hge
        have hnd0 : ¬ (enum d = n ∧ pairDone a) := fun h => hnd ⟨h.1, Or.inl h.2⟩
        rw [← hdeq, hC'_Kcaps_inter d hda hdb, hdeq]
        exact st.inter_future a d ha_lt hge hnd0
      · rw [hcap'_ne c hca]
        exact st.inter_future c d hcn hge (fun h => hnd ⟨h.1, Or.inl h.2⟩),
    pt_future := fun c d hcn hge hnd u hu => by
      by_cases hca : c = a
      · subst c; rw [hcap'_a] at hu ⊢
        have hdb : d ≠ b₀ := fun h => hnd ⟨h ▸ hb₀_eq, Or.inr rfl⟩
        have hda : d ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
        have hdeq : st.cap d = R.G0 d.1 d.2 := st.unmod_ge d hge
        have hnd0 : ¬ (enum d = n ∧ pairDone a) := fun h => hnd ⟨h.1, Or.inl h.2⟩
        have hsubK : range (R.G0 d.1 d.2).disc.disc.core ⊆ K_caps_other :=
          hdeq ▸ subset_iUnion (fun x : {x : NegI // x ≠ a ∧ x ≠ b₀} => range (st.cap x.1).disc.disc.core) ⟨d, hda, hdb⟩
        rcases hu with h0 | h1
        · have hpt0 := st.pt_future a d ha_lt hge hnd0 u (Or.inl h0)
          exact (hC'_Kprot_pt u (Or.inl (hpt0.symm ▸ hsubK h0))).trans hpt0
        · have heq := hC'_Kprot_pt u (Or.inr (hsubK h1))
          exact heq.trans (st.pt_future a d ha_lt hge hnd0 u (Or.inr (heq ▸ h1)))
      · rw [hcap'_ne c hca] at hu ⊢
        exact st.pt_future c d hcn hge (fun h => hnd ⟨h.1, Or.inl h.2⟩) u hu,
    germ_future := fun c d hcn hge hnd u hu => by
      by_cases hca : c = a
      · subst c; rw [hcap'_a]
        have hdb : d ≠ b₀ := fun h => hnd ⟨h ▸ hb₀_eq, Or.inr rfl⟩
        have hda : d ≠ a := fun h => not_lt.mpr hge (h ▸ ha_lt)
        have hdeq : st.cap d = R.G0 d.1 d.2 := st.unmod_ge d hge
        have hnd0 : ¬ (enum d = n ∧ pairDone a) := fun h => hnd ⟨h.1, Or.inl h.2⟩
        have hpt0 := st.pt_future a d ha_lt hge hnd0 u (Or.inl hu)
        have hsubK : range (R.G0 d.1 d.2).disc.disc.core ⊆ K_caps_other :=
          hdeq ▸ subset_iUnion (fun x : {x : NegI // x ≠ a ∧ x ≠ b₀} => range (st.cap x.1).disc.disc.core) ⟨d, hda, hdb⟩
        exact (hC'_Kcaps_germ u (hpt0.symm ▸ hsubK hu)).trans (st.germ_future a d ha_lt hge hnd0 u hu)
      · rw [hcap'_ne c hca]
        exact st.germ_future c d hcn hge (fun h => hnd ⟨h.1, Or.inl h.2⟩) u hu,
    slot_tag := fun s' q hq => by
      by_cases hs' : s' = s₀
      · subst s'
        have hq' : act s₀ q ∧ q ≠ q_use := ⟨hact'_imp s₀ q hq, hact'_ne_quse q hq⟩
        rw [hslot'_s0 q hq', hSoth'_tag]
        dsimp only [S_oth]; rw [eOth.apply_symm_apply]
        exact st.slot_tag s₀ q hq'.1
      · rw [hslot'_other s' hs' q]; exact st.slot_tag s' q (hact'_imp s' q hq),
    slot_sub_init := fun s' q hq => by
      by_cases hs' : s' = s₀
      · subst s'
        have hq' : act s₀ q ∧ q ≠ q_use := ⟨hact'_imp s₀ q hq, hact'_ne_quse q hq⟩
        rw [hslot'_s0 q hq']
        refine (hSoth'_sub (eOth.symm ⟨q, hq'⟩)).trans ?_
        dsimp only [S_oth]; rw [eOth.apply_symm_apply]
        exact st.slot_sub_init s₀ q hq'.1
      · rw [hslot'_other s' hs' q]; exact st.slot_sub_init s' q (hact'_imp s' q hq),
    slot_disj_cap := fun s' q hq c => by
      by_cases hs' : s' = s₀
      · subst s'
        have hq' : act s₀ q ∧ q ≠ q_use := ⟨hact'_imp s₀ q hq, hact'_ne_quse q hq⟩
        rw [hslot'_s0 q hq']
        by_cases hca : c = a
        · subst c; rw [hcap'_a]; exact (hC'_disj_Soth' (eOth.symm ⟨q, hq'⟩)).symm
        · rw [hcap'_ne c hca]
          have hsub : (F.H s₀).carrier (S_oth' (eOth.symm ⟨q, hq'⟩)) ⊆ (F.H s₀).carrier (st.slot s₀ q) := by
            refine (hSoth'_sub (eOth.symm ⟨q, hq'⟩)).trans ?_
            dsimp only [S_oth]; rw [eOth.apply_symm_apply]
          exact (st.slot_disj_cap s₀ q hq'.1 c).mono_left hsub
      · rw [hslot'_other s' hs' q]
        by_cases hca : c = a
        · subst c; rw [hcap'_a]
          have hsubO : (F.H s').carrier (st.slot s' q) ⊆ K_other :=
            ((subset_iUnion (fun x : {x // act s' x} => (F.H s').carrier (st.slot s' x.1)) ⟨q, hact'_imp s' q hq⟩).trans
              (subset_iUnion (fun x : {x : SIdx // x ≠ s₀} => K_slots_at x.1) ⟨s', hs'⟩)).trans
              (subset_union_right.trans (subset_union_left.trans subset_union_left))
          have hsubP : (F.H s').carrier (st.slot s' q) ⊆ K_prot :=
            ((subset_iUnion (fun x : {x // act s' x} => (F.H s').carrier (st.slot s' x.1)) ⟨q, hact'_imp s' q hq⟩).trans
              (subset_iUnion K_slots_at s')).trans subset_union_right
          rw [Set.disjoint_left]; intro y hyS hyC'
          have hyC2 : y ∈ range C₂.disc.disc.core := (hC'_Kinter.subset ⟨hyC', hsubO hyS⟩).1
          have hyC : y ∈ range (st.cap a).disc.disc.core := (hC2_Kinter.subset ⟨hyC2, hsubP hyS⟩).1
          exact Set.disjoint_left.mp (st.slot_disj_cap s' q (hact'_imp s' q hq) a) hyS hyC
        · rw [hcap'_ne c hca]; exact st.slot_disj_cap s' q (hact'_imp s' q hq) c,
    slot_pw := fun s' q₁ q₂ h1 h2 hne => by
      by_cases hs' : s' = s₀
      · subst s'
        have h1' : act s₀ q₁ ∧ q₁ ≠ q_use := ⟨hact'_imp s₀ q₁ h1, hact'_ne_quse q₁ h1⟩
        have h2' : act s₀ q₂ ∧ q₂ ≠ q_use := ⟨hact'_imp s₀ q₂ h2, hact'_ne_quse q₂ h2⟩
        rw [hslot'_s0 q₁ h1', hslot'_s0 q₂ h2']
        have hsub1 : (F.H s₀).carrier (S_oth' (eOth.symm ⟨q₁, h1'⟩)) ⊆ (F.H s₀).carrier (st.slot s₀ q₁) := by
          refine (hSoth'_sub (eOth.symm ⟨q₁, h1'⟩)).trans ?_
          dsimp only [S_oth]; rw [eOth.apply_symm_apply]
        have hsub2 : (F.H s₀).carrier (S_oth' (eOth.symm ⟨q₂, h2'⟩)) ⊆ (F.H s₀).carrier (st.slot s₀ q₂) := by
          refine (hSoth'_sub (eOth.symm ⟨q₂, h2'⟩)).trans ?_
          dsimp only [S_oth]; rw [eOth.apply_symm_apply]
        exact (st.slot_pw s₀ q₁ q₂ h1'.1 h2'.1 hne).mono hsub1 hsub2
      · rw [hslot'_other s' hs' q₁, hslot'_other s' hs' q₂]
        exact st.slot_pw s' q₁ q₂ (hact'_imp s' q₁ h1) (hact'_imp s' q₂ h2) hne
  }, fun c hca => hcap'_ne c hca⟩

end GlobalSeparationLoop

/-! ## Section 4 — Outer `Nat.rec`, Stabilization, & Top-Down Assembly (`p1bStep3_p181s3_step3_of_pieces`) -/

section TopDownAssembly

set_option maxHeartbeats 2400000 in
/-- **Top-Down Assembly Theorem (`p1bStep3_p181s3_step3_of_pieces`)**:
Reduces **`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`** unconditionally to the 3 explicit
named `Prop` pieces:
- `hP1 : P1BStep3P181S3_P1_HandleRoomsAndNegGenPos`,
- `hP2 : P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear`,
- `hP3 : P1BStep3P181S3_P3_PushOffAndPushDownToStage3`,
delivering `P1BStep3Prop181Step3Data D H5` at exact mixed-chain radius `(36, 120) ≤ (48, 499)`. -/
theorem p1bStep3_p181s3_step3_of_pieces
    (hP1 : P1BStep3P181S3_P1_HandleRoomsAndNegGenPos)
    (hP2 : P1BStep3P181S3_P2_HandleDualFactoryAndStage3Clear)
    (hP3 : P1BStep3P181S3_P3_PushOffAndPushDownToStage3) :
    P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate := by
  classical
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  obtain ⟨R⟩ := hP1 ε P OG D H5 P2
  let NegI := P1BStep3P181S3NegIdx' P2
  let PosI := P1BStep3P181S3PosIdx' P2
  let SIdx := P1BStep3UniDualMinusStage3Idx P2
  -- Enumerate all `(-)`-side terminals injectively into `ℕ`.
  have hNeg_cnt : Countable NegI := by
    have : Countable OG.κ := p1bStep3_t6_kappa_countable P2.T6₂
    have : ∀ k, Countable {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false} :=
      fun _ => inferInstance
    infer_instance
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat NegI
  have hG0_lf : LocallyFinite (fun c : NegI => range (R.G0 c.1 c.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by omega) (by omega)
      (fun m u => range (R.G0 m u).disc.disc.core) (fun m u _ hx => R.G0_mixed m u hx)
  let Z_bad : Set M := ⋃ c : NegI, range (R.G0 c.1 c.2).disc.disc.core
  have hZ_cl : IsClosed Z_bad :=
    hG0_lf.isClosed_iUnion fun c => (isCompact_range (R.G0 c.1 c.2).disc.disc.core.continuous).isClosed
  have hZ_disj_Ω : ∀ s, Disjoint Z_bad (R.Ω_pkg s) := fun s =>
    disjoint_iUnion_left.mpr fun c => R.G0_disj_Ω c.1 c.2 s
  -- Pre-allocate finite slot count `M_slots s` for every `(-)`-side Stage-3 handle `s`.
  let SlotReq (s : SIdx) : Set (NegI × NegI) :=
    {p : NegI × NegI | p1bStep3_p181s3_negBranch P2 p.2 = s ∧ enum p.1 < enum p.2 ∧
      (range (R.G0 p.1.1 p.1.2).disc.disc.core ∩ range (R.G0 p.2.1 p.2.2).disc.disc.core).Nonempty}
  have hSlotReq_fin (s : SIdx) : (SlotReq s).Finite := by
    let B_s : Set NegI := {b : NegI | p1bStep3_p181s3_negBranch P2 b = s}
    have hBs_fin : B_s.Finite := by
      have : Finite {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = false} := inferInstance
      refine (Set.toFinite (range fun t : {t : (P2.T6₂ s.1).tower.Terminal // (P2.dec₂ s.1).isPlusTerminal t = false} =>
        (⟨s.1, t⟩ : NegI))).subset fun b hb => ?_
      have h1 : b.1 = s.1 := congrArg Sigma.fst hb
      rcases b with ⟨l, t⟩; dsimp only at h1; subst h1; exact ⟨t, rfl⟩
    have hHits_fin (b : NegI) : {a : NegI | (range (R.G0 a.1 a.2).disc.disc.core ∩
        range (R.G0 b.1 b.2).disc.disc.core).Nonempty}.Finite :=
      p1bStep3_p181s3_lf_inter_cpt hG0_lf (isCompact_range (R.G0 b.1 b.2).disc.disc.core.continuous)
    refine (hBs_fin.biUnion fun b _ => (hHits_fin b).image fun a => (a, b)).subset ?_
    rintro ⟨a, b⟩ ⟨hbr, _, hhit⟩; exact mem_biUnion hbr ⟨a, hhit, rfl⟩
  let M_slots (s : SIdx) : ℕ := @Fintype.card (SlotReq s) (hSlotReq_fin s).fintype
  let slotEquiv (s : SIdx) : Fin (M_slots s) ≃ SlotReq s :=
    (@Fintype.equivFin (SlotReq s) (hSlotReq_fin s).fintype).symm
  let slotPair (s : SIdx) (q : Fin (M_slots s)) : NegI × NegI := (slotEquiv s q).1
  have hslotPair_inj (s : SIdx) : Function.Injective (slotPair s) :=
    Subtype.val_injective.comp (slotEquiv s).injective
  -- Run Piece 2 (`P2_HandleDualFactoryAndStage3Clear`) once globally!
  obtain ⟨F⟩ := hP2 ε P OG D H5 P2 R Z_bad hZ_cl hZ_disj_Ω M_slots
  -- Base state `st₀` at `n = 0` (`pairDone = fun _ => False`).
  let st₀ : P181S3SepState P2 R Z_bad enum M_slots slotPair F 0 (fun _ => False) := {
    cap := fun c => R.G0 c.1 c.2,
    slot := fun s q => (F.H s).init q,
    unmod_ge := fun _ _ => rfl,
    open_own := fun c => R.G0_open_own c.1 c.2,
    foreign_base := fun c => R.G0_foreign_base c.1 c.2,
    obs_clear := fun c => R.G0_obs c.1 c.2,
    fin_dp := fun c => (R.G0_fin_dp c c).subset fun p hp => ⟨fun h => hp.1 (congrArg Prod.snd h), hp.2⟩,
    mixed := fun c => (R.G0_mixed c.1 c.2).trans (p1bStep3_p181s3_mRoom_mono P2.T6₂ c.1 (by omega) (by omega)),
    disj_Fpos := fun c p => (R.G0_disj_Ω c.1 c.2 _).mono_right (F.F7_pos_sub_Ω p.1 p.2),
    pw_lt := fun _ _ h => absurd h (Nat.not_lt_zero _),
    done_disj := fun _ _ h => absurd h (Nat.not_lt_zero _),
    inter_future := fun _ _ h => absurd h (Nat.not_lt_zero _),
    pt_future := fun _ _ h => absurd h (Nat.not_lt_zero _),
    germ_future := fun _ _ h => absurd h (Nat.not_lt_zero _),
    slot_tag := fun _ _ _ => rfl,
    slot_sub_init := fun _ _ _ => Subset.rfl,
    slot_disj_cap := fun s q _ c => (R.G0_disj_Ω c.1 c.2 s).symm.mono_left ((F.H s).carrier_sub_Ω _),
    slot_pw := fun s _ _ _ _ hne => (F.H s).init_pw hne }
  -- Outer step `n → n + 1`: process all `a` with `enum a < n` hitting `b₀` (`enum b₀ = n`).
  have hOuterStep : ∀ (n : ℕ) (st : P181S3SepState P2 R Z_bad enum M_slots slotPair F n (fun _ => False)),
      ∃ st' : P181S3SepState P2 R Z_bad enum M_slots slotPair F (n + 1) (fun _ => False),
        ∀ c : NegI, (∀ b : NegI, enum b = n →
          ¬ (range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 b.1 b.2).disc.disc.core).Nonempty) →
          st'.cap c = st.cap c := by
    intro n st
    by_cases hex : ∃ b : NegI, enum b = n
    · obtain ⟨b₀, hb₀⟩ := hex
      let A_set : Set NegI := {a : NegI | enum a < n ∧
        (range (R.G0 a.1 a.2).disc.disc.core ∩ range (R.G0 b₀.1 b₀.2).disc.disc.core).Nonempty}
      have hA_fin : A_set.Finite :=
        (p1bStep3_p181s3_lf_inter_cpt hG0_lf (isCompact_range (R.G0 b₀.1 b₀.2).disc.disc.core.continuous)).subset fun _ h => h.2
      let mA : ℕ := @Fintype.card A_set hA_fin.fintype
      let eA : Fin mA ≃ A_set := (@Fintype.equivFin A_set hA_fin.fintype).symm
      let doneAt (j : ℕ) (x : NegI) : Prop := ∃ i : Fin mA, i.1 < j ∧ (eA i).1 = x
      have hInner : ∀ j : ℕ, j ≤ mA →
          ∃ stJ : P181S3SepState P2 R Z_bad enum M_slots slotPair F n (doneAt j),
            ∀ c : NegI, ¬ doneAt j c → stJ.cap c = st.cap c := by
        intro j
        induction j with
        | zero =>
          intro _
          have h0 : (fun _ : NegI => False) = doneAt 0 :=
            funext fun x => propext ⟨False.elim, fun ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
          exact ⟨st.castDone h0, fun _ _ => rfl⟩
        | succ j ih =>
          intro hj
          obtain ⟨stJ, hstJ_eq⟩ := ih (Nat.le_of_succ_le hj)
          let idx : Fin mA := ⟨j, hj⟩
          let a : NegI := (eA idx).1
          have ha_lt : enum a < n := (eA idx).2.1
          have ha_hit : (range (R.G0 a.1 a.2).disc.disc.core ∩ range (R.G0 b₀.1 b₀.2).disc.disc.core).Nonempty := (eA idx).2.2
          have ha_not_done : ¬ doneAt j a := by
            rintro ⟨i, hi, hEq⟩
            have hi_eq : i = idx := eA.injective (Subtype.ext hEq)
            rw [hi_eq] at hi; exact lt_irrefl _ hi
          let s₀ := p1bStep3_p181s3_negBranch P2 b₀
          let q_use : Fin (M_slots s₀) := (slotEquiv s₀).symm ⟨(a, b₀), rfl, hb₀.symm ▸ ha_lt, ha_hit⟩
          have hquse_pair : slotPair s₀ q_use = (a, b₀) := by
            dsimp only [slotPair, q_use]; rw [(slotEquiv s₀).apply_symm_apply]
          obtain ⟨stJ', hstJ'_eq⟩ := p1bStep3_p181s3_sep_one_pair hP3 P2 R Z_bad rfl enum henum_inj
            M_slots slotPair hslotPair_inj F n (doneAt j) stJ a b₀ ha_lt hb₀ ha_not_done ha_hit q_use hquse_pair
          have hdone_eq : (fun x => doneAt j x ∨ x = a) = doneAt (j + 1) := by
            funext x; apply propext; constructor
            · rintro (⟨i, hi, rfl⟩ | rfl)
              · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
              · exact ⟨idx, Nat.lt_succ_self j, rfl⟩
            · rintro ⟨i, hi, rfl⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
              · exact Or.inl ⟨i, hlt, rfl⟩
              · exact Or.inr (congrArg (fun u : Fin mA => (eA u).1) (Fin.ext heq))
          refine ⟨stJ'.castDone hdone_eq, fun c hnot => ?_⟩
          have hnot_j : ¬ doneAt j c := fun h => hnot (hdone_eq ▸ Or.inl h)
          have hca : c ≠ a := fun h => hnot (hdone_eq ▸ Or.inr h)
          exact (hstJ'_eq c hca).trans (hstJ_eq c hnot_j)
      obtain ⟨stEnd, hstEnd_eq⟩ := hInner mA le_rfl
      have hdoneAll : ∀ c : NegI, c ∈ A_set → doneAt mA c := fun c hc =>
        ⟨eA.symm ⟨c, hc⟩, (eA.symm ⟨c, hc⟩).2, congrArg Subtype.val (eA.apply_symm_apply ⟨c, hc⟩)⟩
      have hact_imp : ∀ s' q,
          (n + 1 < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n + 1 ∧ ¬ False)) →
          (n < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n ∧ ¬ doneAt mA (slotPair s' q).1)) := by
        intro s' q hq; left; rcases hq with h1 | ⟨h2, _⟩ <;> omega
      refine ⟨{
        cap := stEnd.cap, slot := stEnd.slot,
        unmod_ge := fun c hge => stEnd.unmod_ge c (Nat.le_of_succ_le hge),
        open_own := stEnd.open_own, foreign_base := stEnd.foreign_base, obs_clear := stEnd.obs_clear,
        fin_dp := stEnd.fin_dp, mixed := stEnd.mixed, disj_Fpos := stEnd.disj_Fpos,
        pw_lt := fun c₁ c₂ h1 h2 hne => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | h1e
          · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
            · exact stEnd.pw_lt c₁ c₂ h1' h2' hne
            · have hc2b : c₂ = b₀ := henum_inj (h2e.trans hb₀.symm); subst c₂
              rw [stEnd.unmod_ge b₀ (le_of_eq hb₀.symm)]
              by_cases hhit : (range (R.G0 c₁.1 c₁.2).disc.disc.core ∩ range (R.G0 b₀.1 b₀.2).disc.disc.core).Nonempty
              · exact stEnd.done_disj c₁ b₀ h1' hb₀ (hdoneAll c₁ ⟨h1', hhit⟩)
              · have hnotd : ¬ doneAt mA c₁ := by rintro ⟨i, _, hEq⟩; exact hhit (hEq ▸ (eA i).2.2)
                rw [Set.disjoint_iff_inter_eq_empty, stEnd.inter_future c₁ b₀ h1' (le_of_eq hb₀.symm) (fun h => hnotd h.2)]
                exact Set.not_nonempty_iff_eq_empty.mp hhit
          · have hc1b : c₁ = b₀ := henum_inj (h1e.trans hb₀.symm); subst c₁
            have h2' : enum c₂ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => hne (henum_inj (hb₀.trans h.symm))
            rw [stEnd.unmod_ge b₀ (le_of_eq hb₀.symm)]
            by_cases hhit : (range (R.G0 c₂.1 c₂.2).disc.disc.core ∩ range (R.G0 b₀.1 b₀.2).disc.disc.core).Nonempty
            · exact (stEnd.done_disj c₂ b₀ h2' hb₀ (hdoneAll c₂ ⟨h2', hhit⟩)).symm
            · have hnotd : ¬ doneAt mA c₂ := by rintro ⟨i, _, hEq⟩; exact hhit (hEq ▸ (eA i).2.2)
              exact (Set.disjoint_iff_inter_eq_empty.mpr ((stEnd.inter_future c₂ b₀ h2' (le_of_eq hb₀.symm) (fun h => hnotd h.2)).trans
                (Set.not_nonempty_iff_eq_empty.mp hhit))).symm,
        done_disj := fun _ _ _ _ h => h.elim,
        inter_future := fun c d hcn hge _ => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hcn with hlt | heq
          · exact stEnd.inter_future c d hlt (Nat.le_of_succ_le hge) (fun h => by omega)
          · rw [stEnd.unmod_ge c (le_of_eq heq.symm)]
        pt_future := fun c d hcn hge _ u hu => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hcn with hlt | heq
          · exact stEnd.pt_future c d hlt (Nat.le_of_succ_le hge) (fun h => by omega) u hu
          · rw [stEnd.unmod_ge c (le_of_eq heq.symm)]
        germ_future := fun c d hcn hge _ u hu => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hcn with hlt | heq
          · exact stEnd.germ_future c d hlt (Nat.le_of_succ_le hge) (fun h => by omega) u hu
          · rw [stEnd.unmod_ge c (le_of_eq heq.symm)]
        slot_tag := fun s' q hq => stEnd.slot_tag s' q (hact_imp s' q hq),
        slot_sub_init := fun s' q hq => stEnd.slot_sub_init s' q (hact_imp s' q hq),
        slot_disj_cap := fun s' q hq => stEnd.slot_disj_cap s' q (hact_imp s' q hq),
        slot_pw := fun s' q₁ q₂ h1 h2 => stEnd.slot_pw s' q₁ q₂ (hact_imp s' q₁ h1) (hact_imp s' q₂ h2)
      }, fun c hno => hstEnd_eq c fun ⟨i, _, hEq⟩ => hno b₀ hb₀ (hEq ▸ (eA i).2.2)⟩
    · -- No `b` has `enum b = n`: carry state directly from `n` to `n + 1`!
      have hact_imp : ∀ s' q,
          (n + 1 < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n + 1 ∧ ¬ False)) →
          (n < enum (slotPair s' q).2 ∨ (enum (slotPair s' q).2 = n ∧ ¬ False)) := by
        intro s' q hq; left; rcases hq with h1 | ⟨h2, _⟩ <;> omega
      refine ⟨{
        cap := st.cap, slot := st.slot,
        unmod_ge := fun c hge => st.unmod_ge c (Nat.le_of_succ_le hge),
        open_own := st.open_own, foreign_base := st.foreign_base, obs_clear := st.obs_clear,
        fin_dp := st.fin_dp, mixed := st.mixed, disj_Fpos := st.disj_Fpos,
        pw_lt := fun c₁ c₂ h1 h2 hne => st.pw_lt c₁ c₂
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun h => hex ⟨c₁, h⟩)
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun h => hex ⟨c₂, h⟩) hne,
        done_disj := fun _ _ _ _ h => h.elim,
        inter_future := fun c d hcn hge _ => st.inter_future c d
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hcn) fun h => hex ⟨c, h⟩) (Nat.le_of_succ_le hge) (fun h => h.2),
        pt_future := fun c d hcn hge _ => st.pt_future c d
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hcn) fun h => hex ⟨c, h⟩) (Nat.le_of_succ_le hge) (fun h => h.2),
        germ_future := fun c d hcn hge _ => st.germ_future c d
          (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hcn) fun h => hex ⟨c, h⟩) (Nat.le_of_succ_le hge) (fun h => h.2),
        slot_tag := fun s' q hq => st.slot_tag s' q (hact_imp s' q hq),
        slot_sub_init := fun s' q hq => st.slot_sub_init s' q (hact_imp s' q hq),
        slot_disj_cap := fun s' q hq => st.slot_disj_cap s' q (hact_imp s' q hq),
        slot_pw := fun s' q₁ q₂ h1 h2 => st.slot_pw s' q₁ q₂ (hact_imp s' q₁ h1) (hact_imp s' q₂ h2)
      }, fun _ _ => rfl⟩
  -- Deterministic `Nat.rec` across all `n : ℕ`.
  let S : ∀ n : ℕ, P181S3SepState P2 R Z_bad enum M_slots slotPair F n (fun _ => False) :=
    Nat.rec st₀ fun n st => (hOuterStep n st).choose
  have hS_stab : ∀ n (c : NegI),
      (∀ b : NegI, enum b = n →
        ¬ (range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 b.1 b.2).disc.disc.core).Nonempty) →
      (S (n + 1)).cap c = (S n).cap c := fun n c h => (hOuterStep n (S n)).choose_spec c h
  -- Eventual stabilization time `N_stab c` for each `c : NegI` (via local finiteness of `G0`!).
  have hNstab_ex : ∀ c : NegI, ∃ N : ℕ, enum c < N ∧
      ∀ b : NegI, (range (R.G0 c.1 c.2).disc.disc.core ∩ range (R.G0 b.1 b.2).disc.disc.core).Nonempty →
        enum b < N := by
    intro c
    let H_c : Set NegI := {b : NegI | (range (R.G0 b.1 b.2).disc.disc.core ∩ range (R.G0 c.1 c.2).disc.disc.core).Nonempty}
    have hHc_fin : H_c.Finite :=
      p1bStep3_p181s3_lf_inter_cpt hG0_lf (isCompact_range (R.G0 c.1 c.2).disc.disc.core.continuous)
    refine ⟨max (enum c + 1) (hHc_fin.toFinset.sup enum + 1), Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _), ?_⟩
    intro b hb
    have hb_mem : b ∈ H_c := by obtain ⟨x, hx1, hx2⟩ := hb; exact ⟨x, hx2, hx1⟩
    have hb' : b ∈ hHc_fin.toFinset := hHc_fin.mem_toFinset.mpr hb_mem
    exact Nat.lt_of_le_of_lt (Finset.le_sup (f := enum) hb') (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  choose N_stab hNstab_gt hNstab_hits using hNstab_ex
  have hS_const : ∀ (c : NegI) (m : ℕ), N_stab c ≤ m → (S m).cap c = (S (N_stab c)).cap c := by
    intro c m hm
    induction m with
    | zero => exact absurd (lt_of_lt_of_le (hNstab_gt c) hm) (Nat.not_lt_zero _)
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le hm with heq | hlt
      · rw [heq]
      · have hle : N_stab c ≤ k := Nat.le_of_lt_succ hlt
        refine (hS_stab k c fun b hb hhit => ?_).trans (ih hle)
        exact absurd (hb ▸ hNstab_hits c b hhit) (not_lt.mpr hle)
  -- Final `(-)`-side disks `F7_neg` and merged `F7` on `P2.T6₂`!
  let F7_neg (k : OG.κ) (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}) :=
    (S (N_stab ⟨k, t⟩)).cap ⟨k, t⟩
  let F7 (k : OG.κ) (t : (P2.T6₂ k).tower.Terminal) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t) :=
    if h : (P2.dec₂ k).isPlusTerminal t = true then F.F7_pos k ⟨t, h⟩
    else F7_neg k ⟨t, Bool.eq_false_iff.mpr h⟩
  have hF7_pos (k : OG.κ) (t : (P2.T6₂ k).tower.Terminal)
      (ht : (P2.dec₂ k).isPlusTerminal t = true) :
      F7 k t = F.F7_pos k ⟨t, ht⟩ := by
    dsimp only [F7]; split_ifs <;> first | rfl | contradiction
  have hF7_neg (k : OG.κ) (t : (P2.T6₂ k).tower.Terminal)
      (ht : (P2.dec₂ k).isPlusTerminal t ≠ true) :
      F7 k t = F7_neg k ⟨t, Bool.eq_false_iff.mpr ht⟩ := by
    dsimp only [F7]; split_ifs <;> first | rfl | contradiction
  have hF7_neg_pw : Pairwise fun a b : NegI =>
      Disjoint (range (F7_neg a.1 a.2).disc.disc.core) (range (F7_neg b.1 b.2).disc.disc.core) := by
    intro a b hab
    let N := max (N_stab a) (N_stab b)
    have haN : enum a < N := lt_of_lt_of_le (hNstab_gt a) (le_max_left _ _)
    have hbN : enum b < N := lt_of_lt_of_le (hNstab_gt b) (le_max_right _ _)
    dsimp only [F7_neg]
    rw [← hS_const a N (le_max_left _ _), ← hS_const b N (le_max_right _ _)]
    exact (S N).pw_lt a b haN hbN hab
  have hF7_disj_any : ∀ (k l : OG.κ) (t : (P2.T6₂ k).tower.Terminal) (s : (P2.T6₂ l).tower.Terminal),
      (⟨k, t⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩ →
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core) := by
    intro k l t s hne
    by_cases ht : (P2.dec₂ k).isPlusTerminal t = true <;> by_cases hs : (P2.dec₂ l).isPlusTerminal s = true
    · rw [hF7_pos k t ht, hF7_pos l s hs]
      have hneP : (⟨k, ⟨t, ht⟩⟩ : PosI) ≠ ⟨l, ⟨s, hs⟩⟩ := fun h => hne (by cases h; rfl)
      exact F.F7_pos_pw hneP
    · rw [hF7_pos k t ht, hF7_neg l s hs]
      exact ((S (N_stab ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩)).disj_Fpos
        ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩ ⟨k, ⟨t, ht⟩⟩).symm
    · rw [hF7_neg k t ht, hF7_pos l s hs]
      exact (S (N_stab ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩)).disj_Fpos
        ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ ⟨l, ⟨s, hs⟩⟩
    · rw [hF7_neg k t ht, hF7_neg l s hs]
      have hneN : (⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ : NegI) ≠ ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩ :=
        fun h => hne (by cases h; rfl)
      exact hF7_neg_pw hneN
  refine ⟨{
    T6' := P2.T6₂, F7 := F7,
    open_own := fun k t => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t ht]; exact F.F7_pos_open_own k ⟨t, ht⟩
      · rw [hF7_neg k t ht]
        exact (S (N_stab ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩)).open_own ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩,
    foreign_base := fun k t l hkl => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t ht]; exact F.F7_pos_foreign_base k ⟨t, ht⟩ l hkl.symm
      · rw [hF7_neg k t ht]
        exact (S (N_stab ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩)).foreign_base ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ l hkl.symm,
    obs_clear := fun k t => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t ht]; exact F.F7_pos_obs k ⟨t, ht⟩
      · rw [hF7_neg k t ht]
        exact (S (N_stab ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩)).obs_clear ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩,
    pair_same := fun k t s hts => hF7_disj_any k k t s fun h => hts (by cases h; rfl),
    pair_cross := fun k l hkl t s => hF7_disj_any k l t s fun h => hkl (congrArg Sigma.fst h),
    m_eps := 36, m_del := 120, hm_eps := by omega, hm_del := by omega,
    F7_mixed := fun k t x hx => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos k t ht] at hx
        exact p1bStep3_p181s3_mRoom_mono P2.T6₂ k (by omega) (by omega)
          (R.Ω_mixed _ (F.F7_pos_sub_Ω k ⟨t, ht⟩ hx))
      · rw [hF7_neg k t ht] at hx
        exact (S (N_stab ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩)).mixed ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ hx
  }⟩

end TopDownAssembly

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_p181s3_baseNonReg_isClosed
#print axioms Poincare4DModern.Core.p1bStep3_p181s3_step3_of_pieces
