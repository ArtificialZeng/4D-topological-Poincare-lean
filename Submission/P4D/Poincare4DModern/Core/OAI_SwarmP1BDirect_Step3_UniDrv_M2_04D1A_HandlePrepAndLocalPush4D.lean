import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_13_RichProtectedCaps4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_03B_NegGenPosAndRooms4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 1 Piece 2 Bridge 1 (`M2_04D1A`):
# Handle Preparation, Closed Non-Patch Base Decomposition, Localized Normal Shear,
# & Single-Handle Localized Push-Down + Patch Sliding
(`OAI_SwarmP1BDirect_Step3_UniDrv_M2_04D1A_HandlePrepAndLocalPush4D`)

Provides the clean local engines needed by `M2_04D1B` to wire `P1BStep3P181S3_Step1Piece1RichData`
into `M2_04C2.p1bStep3_uniDrv_multiPatch_tube_h4_exactCollar_avoidSurf`:
1. **`M2RichHandlePrep` & `m2_04d1a_build_handlePrep`**:
   - Proves `P1.z_patch h '' OpenD2` is open in `ℂ` via `p1bStep2_framedSurface_planeChart` + IFT.
   - Restricts `P1.F_patch h` to inner radius `r_F h := (1 + ‖P1.u₀ h‖) / 2` and normal fiber
     `ρ_F h > 0` so `range (F_patch' h).framing ∩ Z_base ⊆ range (F_patch' h).core`, with precompact
     open `O_F' h ⊆ P1.O_F h`, guard ball `closedBall (z_g0 h) (r_g h) ⊆ z_patch' h '' OpenD2`,
     and safe point `x_safe h ∈ OpenD2`.
   - Normal-thins `P1.D_pos3 h` off `Z_Sclean` and off `Z_base \ ball (z_g0 h) (r_g h)` into open
     `V_ext' h ⊆ P1.V_ext h` so `V_ext' h ∩ Z_base ⊆ range (F_patch' h).core` and
     `Disjoint (range (D_pos3' h).disc.framing) Z_Sclean`.
   - Proves `Z_keep_base`, `Z_base`, `Z_Sclean`, and `Z_base \ ⋃ h, (F_patch' h).core '' OpenD2`
     are all closed in `M`.
2. **`m2_04d1a_embeddedCap_genPos_in_open`**:
   - Uses a compactly supported smooth bump `χ` on `W_k ⊆ OpenD2` and `localShear4D χ c`
     (which is the LITERAL identity outside `W_k` for ALL `v ∈ Euc2`) to put an embedded cap into
     `P1BStep2GenericCap` + `P1BStep2GoodTowerHits` against `T` while leaving every point outside
     `U_h` verbatim unchanged!
3. **`m2_04d1a_singleHandle_pushDown_and_slide`**:
   - Runs the `n`-cap localized push-down loop (`m2_04d1a_embeddedCap_genPos_in_open` +
     `p1bStep2_pushDown_tower_to_root` inside `U_in`) followed by the `m`-hit slide loop inside
     `U_in`, preserving global framing injectivity, pairwise framing disjointness, `Z_prot`,
     verbatim identity outside `U_h`, and invariance of `U_h`!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private fplus06c2_local_curve_bad_shifts_null fplus06c2_transv_congr_left
  fplus06c2_genericCap_of_injective fplus06c2_goodTowerHits_of_transv
  fplus06c2_towerTransvAt_vac fplus06c2_regularInterior_disj_towerAboveRoot
  fplus06c2_mapDiffeoRel_injective fplus06c2_rem2_sub_rem34 fplus06c2_rem34_sub_chart
  fplus06c2_slide_plane_avoiding_compact_and_balls fplus06c2_slide_torus_to_seam_avoiding_compact from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D

open private step1_tower_attach_inj from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_03_Step1Assembly4D

/-! ## Section 1 — Base/Tower Decompositions & Handle Preparation (`M2RichHandlePrep`) -/

section HandlePrep

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Foreign tower collar is disjoint from `H5.U l₀`. -/
theorem m2_04d1a_t6_collar_disj_foreign_H5U
    {l l₀ : OG.κ} (T6l : P1BDirectRerootedSixLevel D H5.U l) (hne : l ≠ l₀) :
    Disjoint (range T6l.collar.collarMap) (H5.U l₀) := by
  refine Set.disjoint_left.mpr fun x hxCol hxU0 => ?_
  have hxSt1 : x ∈ (H5.G5 l).stage.toThickened.thickening := by
    rw [H5.stage1_eq l]; exact T6l.collar_sub_stage1 hxCol
  have hxCar : x ∈ (H5.G5 l).carrier :=
    Or.inl (subset_union_left.trans subset_union_left <| hxSt1)
  by_cases hB : x ∈ range (OG.b_W l).map
  · rcases hB with ⟨p, rfl⟩
    let q : outerCollarAnnulus :=
      ⟨(⟨(1 / 2 : ℝ) • (p.1.1 : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
            mem_sphere_zero_iff_norm.mp p.2]; norm_num⟩, p.1.2), by
        change (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
        norm_num⟩
    have hq_mem : (OG.b_W l).map p ∈ OG.obstacleWExt := Or.inr (mem_iUnion.mpr ⟨l, ⟨q, by
      change (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℝ) • (p.1.1 : Euc2)‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp p.2]
      norm_num, (OG.outerCollar l).seam_eq p⟩⟩)
    exact H5.U_sub_ext l₀ hxU0 hq_mem
  · exact Set.disjoint_left.mp (H5.U_pw hne) (H5.carrier_sdiff_sub l ⟨hxCar, hB⟩) hxU0

/-- Foreign `baseCarrier` is disjoint from `H5.U l₀`. -/
theorem m2_04d1a_t6_baseCarrier_disj_foreign_H5U
    {l l₀ : OG.κ} (T6l : P1BDirectRerootedSixLevel D H5.U l) (hne : l ≠ l₀) :
    Disjoint T6l.baseCarrier (H5.U l₀) :=
  Disjoint.union_left
    ((H5.U_pw hne).mono_left ((image_mono T6l.base_sub).trans T6l.image_sub))
    (m2_04d1a_t6_collar_disj_foreign_H5U T6l hne)

/-- Collar + `L` shrinkage for `P1.T6₁` from `hCol : P1BStep3CollarAndLShrunk C1`. -/
theorem m2_04d1a_collar_L_shrunk₁
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) :
    Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L)
      ((P1.T6₁ k).Φ '' ((P1.dec₁ k).h₁ i₁).support) := by
  have hCL_sub :
      range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L ⊆
        range (C1.T6 k).collar.collarMap ∪ (C1.T6 k).Φ '' (C1.T6 k).L :=
    union_subset (P1.hCol_eq k ▸ subset_union_left) ((P1.hL_img_sub k).trans subset_union_right)
  have hUclean_disj_colL (j₁ : (S0.dec k).r₁.Outlet) :
      Disjoint (range (P1.T6₁ k).collar.collarMap ∪ (P1.T6₁ k).Φ '' (P1.T6₁ k).L) (P0.U_clean k j₁) := by
    refine Disjoint.mono_left hCL_sub ((P0.U_clean_disj_r1_L_col k j₁).symm.mono ?_ subset_closure)
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  refine Disjoint.mono_right (P1.h1_sub k i₁) (Disjoint.union_right ?_ (hUclean_disj_colL _))
  exact Disjoint.mono_left hCL_sub (hCol k (S0.dec k) _)

/-- Every `(+)`-handle subtower `(dec₁ h.1).h₂ h.2.1 h.2.2.1` has support inside `(T6₁ h.1).tower.support ⊆ (T6₁ h.1).W`. -/
theorem m2_04d1a_h2_sub_tower
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ (P1.T6₁ h.1).tower.support := by
  have h1 : ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support ⊆ ((P1.dec₁ h.1).h₁ h.2.1).support :=
    congrArg Tower.support ((P1.dec₁ h.1).eq₂ h.2.1) ▸ Tower.child_subset _ h.2.2.1
  have h2 : ((P1.dec₁ h.1).h₁ h.2.1).support ⊆ (P1.T6₁ h.1).tower.support :=
    congrArg Tower.support (P1.dec₁ h.1).eq₁ ▸ Tower.child_subset _ h.2.1
  exact h1.trans h2

/-- Every `(+)`-handle subtower `(dec₁ h.1).h₂ h.2.1 h.2.2.1` is admissible. -/
theorem m2_04d1a_h2_admissible
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).Admissible := by
  have ha₁ : (Tower.attach (P1.dec₁ h.1).r₁ (P1.dec₁ h.1).h₁).Admissible :=
    (P1.dec₁ h.1).eq₁ ▸ (P1.T6₁ h.1).admissible
  have ha₂ : (Tower.attach ((P1.dec₁ h.1).r₂ h.2.1) ((P1.dec₁ h.1).h₂ h.2.1)).Admissible :=
    (P1.dec₁ h.1).eq₂ h.2.1 ▸ ha₁.sub h.2.1
  exact ha₂.sub h.2.2.1

/-- Every Stage-3 surface `r₃.surface.image` lies inside `h₂.support ⊆ tower.support ⊆ W`. -/
theorem m2_04d1a_r3_sub_h2
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆ ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).support :=
  congrArg Tower.support ((P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1) ▸
    ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).body.trans (Tower.stage _)

/-- Compact non-`(+)`-handle part of `(P1.T6₁ l).baseCarrier`:
`collar ∪ Φ '' L ∪ Φ '' r₁ ∪ ⋃ j₁, Φ '' r₂ j₁ ∪ ⋃ (j₁, j₂⁻), Φ '' h₂⁻`. -/
def m2_04d1a_keepBase
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) (l : OG.κ) : Set M :=
  range (P1.T6₁ l).collar.collarMap ∪
  (P1.T6₁ l).Φ '' (P1.T6₁ l).L ∪
  (P1.T6₁ l).Φ '' (P1.dec₁ l).r₁.surface.image ∪
  (⋃ j₁ : (P1.dec₁ l).r₁.Outlet, (P1.T6₁ l).Φ '' ((P1.dec₁ l).r₂ j₁).surface.image) ∪
  (⋃ j₁ : (P1.dec₁ l).r₁.Outlet,
    ⋃ j₂ : {j₂ : ((P1.dec₁ l).r₂ j₁).Outlet // (P1.dec₁ l).isPlus2 j₂ = false},
      (P1.T6₁ l).Φ '' ((P1.dec₁ l).h₂ j₁ j₂.1).support)

theorem m2_04d1a_keepBase_sub_baseCarrier
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) (l : OG.κ) :
    m2_04d1a_keepBase P1 l ⊆ (P1.T6₁ l).baseCarrier := by
  rintro y ((((hCol | hL) | hr1) | hr2) | hh2)
  · exact Or.inr hCol
  · rcases hL with ⟨z, hzL, rfl⟩; exact Or.inl ⟨z, Or.inr hzL, rfl⟩
  · rcases hr1 with ⟨z, hz1, rfl⟩
    exact Or.inl ⟨z, Or.inl (congrArg Tower.support (P1.dec₁ l).eq₁ ▸
      Tower.stage _ ((P1.dec₁ l).r₁.body hz1)), rfl⟩
  · rcases mem_iUnion.mp hr2 with ⟨j₁, ⟨z, hz2, rfl⟩⟩
    have hsub : ((P1.dec₁ l).r₂ j₁).surface.image ⊆ (P1.T6₁ l).tower.support :=
      (((P1.dec₁ l).r₂ j₁).body.trans (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.stage _)).trans
        (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁)
    exact Or.inl ⟨z, Or.inl (hsub hz2), rfl⟩
  · rcases mem_iUnion.mp hh2 with ⟨j₁, h2'⟩
    rcases mem_iUnion.mp h2' with ⟨j₂, ⟨z, hz, rfl⟩⟩
    have hsub : ((P1.dec₁ l).h₂ j₁ j₂.1).support ⊆ (P1.T6₁ l).tower.support :=
      (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1).trans
        (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁)
    exact Or.inl ⟨z, Or.inl (hsub hz), rfl⟩

theorem m2_04d1a_keepBase_isCompact
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) (l : OG.κ) :
    IsCompact (m2_04d1a_keepBase P1 l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hT_W := (P1.T6₁ l).base_sub
  have hr1_W : (P1.dec₁ l).r₁.surface.image ⊆ (P1.T6₁ l).W :=
    ((P1.dec₁ l).r₁.body.trans (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.stage _)).trans
      (subset_union_left.trans hT_W)
  have hr2_W (j₁) : ((P1.dec₁ l).r₂ j₁).surface.image ⊆ (P1.T6₁ l).W :=
    ((((P1.dec₁ l).r₂ j₁).body.trans (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.stage _)).trans
      (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁)).trans
      (subset_union_left.trans hT_W)
  have hh2_W (j₁ j₂) : ((P1.dec₁ l).h₂ j₁ j₂).support ⊆ (P1.T6₁ l).W :=
    ((congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂).trans
      (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁)).trans
      (subset_union_left.trans hT_W)
  exact ((((isCompact_range (P1.T6₁ l).collar.isEmbedding.continuous).union
    ((P1.T6₁ l).compactL.image_of_continuousOn ((P1.T6₁ l).smooth.continuousOn.mono
      (subset_union_right.trans hT_W)))).union
    ((P1.dec₁ l).r₁.surface.isCompact_image.image_of_continuousOn
      ((P1.T6₁ l).smooth.continuousOn.mono hr1_W))).union
    (isCompact_iUnion fun j₁ => ((P1.dec₁ l).r₂ j₁).surface.isCompact_image.image_of_continuousOn
      ((P1.T6₁ l).smooth.continuousOn.mono (hr2_W j₁)))).union
    (isCompact_iUnion fun j₁ => isCompact_iUnion fun j₂ =>
      ((P1.dec₁ l).h₂ j₁ j₂.1).compact_support.image_of_continuousOn
        ((P1.T6₁ l).smooth.continuousOn.mono (hh2_W j₁ j₂.1)))

/-- Decomposition of `(P1.T6₁ l).baseCarrier` into `m2_04d1a_keepBase P1 l` plus all `(+)`-handle
`h₂` supports (each split into `r₃.surface.image ∪ p1bStep2_towerAboveRoot h₂`). -/
theorem m2_04d1a_baseCarrier_cover
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0) (l : OG.κ) :
    (P1.T6₁ l).baseCarrier ⊆
      m2_04d1a_keepBase P1 l ∪
        ⋃ (i₁ : (P1.dec₁ l).r₁.Outlet)
          (i₂ : {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true}),
          (P1.T6₁ l).Φ '' ((P1.dec₁ l).h₂ i₁ i₂.1).support := by
  rintro y (⟨z, hzT | hzL, rfl⟩ | hCol)
  · rw [congrArg Tower.support (P1.dec₁ l).eq₁, Tower.support] at hzT
    rcases hzT with h1 | hm1
    · rw [(P1.dec₁ l).r₁.support_of_single_sheet (by decide)] at h1
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨z, h1, rfl⟩)))
    · rcases mem_iUnion.mp hm1 with ⟨j₁, hj₁⟩
      rw [congrArg Tower.support ((P1.dec₁ l).eq₂ j₁), Tower.support] at hj₁
      rcases hj₁ with h2 | hm2
      · rw [((P1.dec₁ l).r₂ j₁).support_of_single_sheet (by decide)] at h2
        exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j₁, z, h2, rfl⟩)))
      · rcases mem_iUnion.mp hm2 with ⟨j₂, hj₂⟩
        cases hp : (P1.dec₁ l).isPlus2 j₂
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨⟨j₂, hp⟩, z, hj₂, rfl⟩⟩))
        · exact Or.inr (mem_iUnion.mpr ⟨j₁, mem_iUnion.mpr ⟨⟨j₂, hp⟩, z, hj₂, rfl⟩⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨z, hzL, rfl⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hCol))))

/-- For any `(+)`-handle `h` and any open `U_c ⊆ ball 0 1 ∩ r₃.sites.remainingPlane (closedDisk 2)`,
the complement in `Z_base := ⋃ l, (P1.T6₁ l).baseCarrier` of the planar image of `U_c` is **closed**! -/
theorem m2_04d1a_baseCarrier_diff_openPlane_isClosed
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (U_c : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set ℂ)
    (hUc_open : ∀ h, IsOpen (U_c h))
    (hUc_sub : ∀ h, U_c h ⊆ ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2)) :
    IsClosed ((⋃ l, (P1.T6₁ l).baseCarrier) \
      ⋃ h : P181S3PlusHdl P1.T6₁ P1.dec₁,
        (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
          (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U_c h))) := by
  -- For each `l`, build a compact `K_rem l ⊆ (P1.T6₁ l).baseCarrier` whose `⋃ l` equals the target set!
  let imgOf (h : P181S3PlusHdl P1.T6₁ P1.dec₁) : Set M :=
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U_c h))
  have himg_reg (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
      imgOf h ⊆ (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior) := by
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    have hz' := hUc_sub h hz
    have hsrc := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz'.2)
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion_regularInterior hsrc).mpr
        (mem_ball_zero_iff.mp hz'.1)))
  have hreg_int (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
      ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
        ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.regularInterior ⊆
        ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport := by
    rintro _ ⟨x, hx, rfl⟩
    rw [(P1.dec₁ h.1).eq₃ h.2.1 h.2.2.1]
    exact Tower.stageInterior_subset _ (subset_union_left
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.interiorImage_eq_image ▸ ⟨x, hx.1, rfl⟩))
  let K_rem (l : OG.κ) : Set M :=
    m2_04d1a_keepBase P1 l ∪
    ⋃ (i₁ : (P1.dec₁ l).r₁.Outlet)
      (i₂ : {i₂ : ((P1.dec₁ l).r₂ i₁).Outlet // (P1.dec₁ l).isPlus2 i₂ = true}),
      ((P1.T6₁ l).Φ '' p1bStep2_towerAboveRoot ((P1.dec₁ l).h₂ i₁ i₂.1) ∪
       (P1.T6₁ l).Φ '' (((P1.dec₁ l).r₃ i₁ i₂.1).surface.parametrization ''
         (((P1.dec₁ l).r₃ i₁ i₂.1).surface.sites.surface \
           ((P1.dec₁ l).r₃ i₁ i₂.1).surface.sites.planeInclusion '' U_c ⟨l, i₁, i₂⟩)))
  have hKrem_sub (l : OG.κ) : K_rem l ⊆ (P1.T6₁ l).baseCarrier := by
    refine union_subset (m2_04d1a_keepBase_sub_baseCarrier P1 l) (iUnion_subset fun i₁ => iUnion_subset fun i₂ => ?_)
    refine union_subset ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have hsub : p1bStep2_towerAboveRoot ((P1.dec₁ l).h₂ i₁ i₂.1) ⊆ ((P1.dec₁ l).h₂ i₁ i₂.1).support := by
        rw [(P1.dec₁ l).eq₃ i₁ i₂.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
      exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 ⟨l, i₁, i₂⟩ (hsub hz)), rfl⟩
    · rintro _ ⟨_, ⟨x, ⟨hxs, _⟩, rfl⟩, rfl⟩
      exact Or.inl ⟨_, Or.inl (m2_04d1a_h2_sub_tower P1 ⟨l, i₁, i₂⟩
        (m2_04d1a_r3_sub_h2 P1 ⟨l, i₁, i₂⟩ ⟨x, hxs, rfl⟩)), rfl⟩
  have hKrem_cpt (l : OG.κ) : IsCompact (K_rem l) := by
    refine (m2_04d1a_keepBase_isCompact P1 l).union
      (isCompact_iUnion fun i₁ => isCompact_iUnion fun i₂ => ?_)
    let h : P181S3PlusHdl P1.T6₁ P1.dec₁ := ⟨l, i₁, i₂⟩
    let S := ((P1.dec₁ l).r₃ i₁ i₂.1).surface
    have hAb_W : p1bStep2_towerAboveRoot ((P1.dec₁ l).h₂ i₁ i₂.1) ⊆ (P1.T6₁ l).W := by
      have hs : p1bStep2_towerAboveRoot ((P1.dec₁ l).h₂ i₁ i₂.1) ⊆ ((P1.dec₁ l).h₂ i₁ i₂.1).support := by
        rw [(P1.dec₁ l).eq₃ i₁ i₂.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
      exact (hs.trans (m2_04d1a_h2_sub_tower P1 h)).trans (subset_union_left.trans (P1.T6₁ l).base_sub)
    have hU_open_surf : IsOpen (S.sites.planeInclusion '' U_c h) :=
      (S.sites.diffeoOn_planeInclusion.mono fun z hz =>
        fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hUc_sub h hz).2)).image (hUc_open h)
    have hS_W : S.image ⊆ (P1.T6₁ l).W :=
      ((m2_04d1a_r3_sub_h2 P1 h).trans (m2_04d1a_h2_sub_tower P1 h)).trans (subset_union_left.trans (P1.T6₁ l).base_sub)
    exact ((p1bStep2_towerAboveRoot_compact _).image_of_continuousOn
        ((P1.T6₁ l).smooth.continuousOn.mono hAb_W)).union
      (((S.sites.isCompact_surface.diff hU_open_surf).image_of_continuousOn
        (S.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
        ((P1.T6₁ l).smooth.continuousOn.mono ((image_mono sdiff_subset).trans hS_W)))
  -- Prove exact set equality `⋃ l, K_rem l = (⋃ l, baseCarrier l) \ ⋃ h, imgOf h`!
  have hSetEq : (⋃ l, (P1.T6₁ l).baseCarrier) \ (⋃ h, imgOf h) = ⋃ l, K_rem l := by
    ext y; constructor
    · rintro ⟨hyB, hynI⟩
      rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
      refine mem_iUnion.mpr ⟨l, ?_⟩
      rcases m2_04d1a_baseCarrier_cover P1 l hyl with hKeep | hPlus
      · exact Or.inl hKeep
      · rcases mem_iUnion.mp hPlus with ⟨i₁, h2'⟩
        rcases mem_iUnion.mp h2' with ⟨i₂, ⟨z, hz, rfl⟩⟩
        rw [(P1.dec₁ l).eq₃ i₁ i₂.1, p1bStep2_towerAboveRoot_support_eq] at hz
        refine Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂, ?_⟩⟩)
        rcases hz with ⟨x, hxs, rfl⟩ | hAb
        · right
          refine ⟨_, ⟨x, ⟨hxs, fun ⟨z', hz', hxEq⟩ => hynI (mem_iUnion.mpr
            ⟨⟨l, i₁, i₂⟩, _, ⟨_, ⟨z', hz', rfl⟩, rfl⟩, by rw [hxEq]⟩)⟩, rfl⟩, rfl⟩
        · left; exact ⟨z, (P1.dec₁ l).eq₃ i₁ i₂.1 ▸ hAb, rfl⟩
    · intro hyK
      rcases mem_iUnion.mp hyK with ⟨l, hyl⟩
      refine ⟨mem_iUnion.mpr ⟨l, hKrem_sub l hyl⟩, fun hyI => ?_⟩
      rcases mem_iUnion.mp hyI with ⟨⟨l', i₁', i₂'⟩, hyh⟩
      let h : P181S3PlusHdl P1.T6₁ P1.dec₁ := ⟨l', i₁', i₂'⟩
      have hyh_reg := himg_reg h hyh
      have hyh_int : y ∈ (P1.T6₁ l').Φ '' ((P1.dec₁ l').h₂ i₁' i₂'.1).interiorSupport :=
        image_mono (hreg_int h) hyh_reg
      have hyh_H5U : y ∈ H5.U l' :=
        (P1.T6₁ l').image_sub (image_mono (((Tower.nostrict _).trans (m2_04d1a_h2_sub_tower P1 h)).trans
          (subset_union_left.trans (P1.T6₁ l').base_sub)) hyh_int)
      by_cases hl : l' = l
      · subst l'
        rcases hyh with ⟨_, ⟨_, ⟨z, hzU, rfl⟩, rfl⟩, rfl⟩
        have ha₁ : (Tower.attach (P1.dec₁ l).r₁ (P1.dec₁ l).h₁).Admissible :=
          (P1.dec₁ l).eq₁ ▸ (P1.T6₁ l).admissible
        have ha₂ : (Tower.attach ((P1.dec₁ l).r₂ i₁') ((P1.dec₁ l).h₂ i₁')).Admissible :=
          (P1.dec₁ l).eq₂ i₁' ▸ ha₁.sub i₁'
        have hpt_int : ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.parametrization
            (((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion z) ∈
            ((P1.dec₁ l).h₂ i₁' i₂'.1).interiorSupport := by
          apply hreg_int h
          have hz' := hUc_sub h hzU
          have hsrc := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz'.2)
          exact mem_image_of_mem _ ((((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion_regularInterior hsrc).mpr
            (mem_ball_zero_iff.mp hz'.1))
        have hpt_h1_int : ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.parametrization
            (((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion z) ∈
            ((P1.dec₁ l).h₁ i₁').interiorSupport :=
          (P1.dec₁ l).eq₂ i₁' ▸ ha₂.inside i₂'.1 (Tower.nostrict _ hpt_int)
        have hpt_W : ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.parametrization
            (((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion z) ∈ (P1.T6₁ l).W :=
          (P1.T6₁ l).base_sub (Or.inl (m2_04d1a_h2_sub_tower P1 h (Tower.nostrict _ hpt_int)))
        rcases hyl with hKeep | hPlus
        · rcases hKeep with (((hC | hL) | hr1) | hr2) | hh2m
          · exact disjoint_left.mp (m2_04d1a_collar_L_shrunk₁ hCol P1 l i₁') (Or.inl hC)
              ⟨_, Tower.nostrict _ hpt_h1_int, rfl⟩
          · exact disjoint_left.mp (m2_04d1a_collar_L_shrunk₁ hCol P1 l i₁') (Or.inr hL)
              ⟨_, Tower.nostrict _ hpt_h1_int, rfl⟩
          · rcases hr1 with ⟨w, hw, hwEq⟩
            have hwW : w ∈ (P1.T6₁ l).W := (P1.T6₁ l).base_sub (Or.inl
              (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.stage _ ((P1.dec₁ l).r₁.body hw)))
            have hEq := (P1.T6₁ l).injective hwW hpt_W hwEq
            exact disjoint_left.mp (ha₁.interior_disjoint i₁') (hEq ▸ hpt_h1_int) ((P1.dec₁ l).r₁.body hw)
          · rcases mem_iUnion.mp hr2 with ⟨j₁, ⟨w, hw, hwEq⟩⟩
            have hwW : w ∈ (P1.T6₁ l).W := (P1.T6₁ l).base_sub (Or.inl
              ((((P1.dec₁ l).r₂ j₁).body.trans (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.stage _)).trans
                (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁) hw))
            have hEq := (P1.T6₁ l).injective hwW hpt_W hwEq
            by_cases hj : j₁ = i₁'
            · subst j₁
              exact disjoint_left.mp (ha₂.interior_disjoint i₂'.1) (hEq ▸ hpt_int) (((P1.dec₁ l).r₂ i₁').body hw)
            · exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hj))
                (hEq ▸ hpt_h1_int)
                (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.stage _ (((P1.dec₁ l).r₂ j₁).body hw))
          · rcases mem_iUnion.mp hh2m with ⟨j₁, h2'⟩
            rcases mem_iUnion.mp h2' with ⟨j₂, ⟨w, hw, hwEq⟩⟩
            have hwW : w ∈ (P1.T6₁ l).W := (P1.T6₁ l).base_sub (Or.inl
              ((congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1).trans
                (congrArg Tower.support (P1.dec₁ l).eq₁ ▸ Tower.child_subset _ j₁) hw))
            have hEq := (P1.T6₁ l).injective hwW hpt_W hwEq
            by_cases hj : j₁ = i₁'
            · subst j₁
              have hne2 : j₂.1 ≠ i₂'.1 := fun hEq2 => by
                have := j₂.2; rw [hEq2, i₂'.2] at this; exact Bool.noConfusion this
              exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hne2)) (hEq ▸ hpt_int) hw
            · exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hj))
                (hEq ▸ hpt_h1_int)
                (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1 hw)
        · rcases mem_iUnion.mp hPlus with ⟨j₁, h2'⟩
          rcases mem_iUnion.mp h2' with ⟨j₂, hAb | hRem⟩
          · rcases hAb with ⟨w, hw, hwEq⟩
            have hAb_sub : p1bStep2_towerAboveRoot ((P1.dec₁ l).h₂ j₁ j₂.1) ⊆ ((P1.dec₁ l).h₂ j₁ j₂.1).support := by
              rw [(P1.dec₁ l).eq₃ j₁ j₂.1, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
            have hwW : w ∈ (P1.T6₁ l).W := (P1.T6₁ l).base_sub (Or.inl (m2_04d1a_h2_sub_tower P1 ⟨l, j₁, j₂⟩ (hAb_sub hw)))
            have hEq := (P1.T6₁ l).injective hwW hpt_W hwEq
            by_cases hj1 : j₁ = i₁'
            · subst j₁
              by_cases hj2 : j₂.1 = i₂'.1
              · have hj2' : j₂ = i₂' := Subtype.ext hj2
                subst j₂
                have hz' := hUc_sub h hzU
                have hsrc := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz'.2)
                have hreg : ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion z ∈
                    ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.regularInterior :=
                  (((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion_regularInterior hsrc).mpr
                    (mem_ball_zero_iff.mp hz'.1)
                exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot
                  ((P1.dec₁ l).r₃ i₁' i₂'.1) ((P1.dec₁ l).h₃ i₁' i₂'.1)
                  ((P1.dec₁ l).eq₃ i₁' i₂'.1 ▸ m2_04d1a_h2_admissible P1 h))
                  ⟨_, hreg, rfl⟩ ((P1.dec₁ l).eq₃ i₁' i₂'.1 ▸ (hEq ▸ hw))
              · exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hj2)) (hEq ▸ hpt_int) (hAb_sub hw)
            · exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hj1))
                (hEq ▸ hpt_h1_int)
                (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1 (hAb_sub hw))
          · rcases hRem with ⟨_, ⟨x, ⟨hxs, hxnu⟩, rfl⟩, hwEq⟩
            have hwW : ((P1.dec₁ l).r₃ j₁ j₂.1).surface.parametrization x ∈ (P1.T6₁ l).W :=
              (P1.T6₁ l).base_sub (Or.inl (m2_04d1a_h2_sub_tower P1 ⟨l, j₁, j₂⟩
                (m2_04d1a_r3_sub_h2 P1 ⟨l, j₁, j₂⟩ ⟨x, hxs, rfl⟩)))
            have hEq := (P1.T6₁ l).injective hwW hpt_W hwEq
            by_cases hj1 : j₁ = i₁'
            · subst j₁
              by_cases hj2 : j₂.1 = i₂'.1
              · have hj2' : j₂ = i₂' := Subtype.ext hj2
                subst j₂
                have hz' := hUc_sub h hzU
                have hsrc := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz'.2)
                have hzs : ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion z ∈
                    ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.surface :=
                  (((P1.dec₁ l).r₃ i₁' i₂'.1).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
                    (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz'.1).le)
                have hxEq := ((P1.dec₁ l).r₃ i₁' i₂'.1).surface.embeddingOn_parametrization.injOn hxs hzs hEq
                exact hxnu ⟨z, hzU, hxEq.symm⟩
              · exact disjoint_left.mp (ha₂.sibling_interior_disjoint (Ne.symm hj2))
                  (hEq ▸ hpt_int) (m2_04d1a_r3_sub_h2 P1 ⟨l, i₁', j₂⟩ ⟨x, hxs, rfl⟩)
            · exact disjoint_left.mp (ha₁.sibling_interior_disjoint (Ne.symm hj1))
                (hEq ▸ hpt_h1_int)
                (congrArg Tower.support ((P1.dec₁ l).eq₂ j₁) ▸ Tower.child_subset _ j₂.1
                  (m2_04d1a_r3_sub_h2 P1 ⟨l, j₁, j₂⟩ ⟨x, hxs, rfl⟩))
      · exact disjoint_left.mp (m2_04d1a_t6_baseCarrier_disj_foreign_H5U (P1.T6₁ l) (Ne.symm hl))
          (hKrem_sub l hyl) hyh_H5U
  rw [hSetEq]
  have hLF : LocallyFinite K_rem :=
    (p1bStep3_mixedRad_locallyFinite P1.T6₁ (m_eps := 0) (m_del := 1) (by omega) (by omega)
      _ fun l _ hx => p1bStep3_mixedChain_of_mem_baseCarrier (P1.T6₁ l) hx).subset hKrem_sub
  exact hLF.isClosed_iUnion fun l => (hKrem_cpt l).isClosed

/-- Single-handle corollary: `Z_base \ imgOf_h U` is closed whenever `U ⊆ ball 0 1 ∩ r₃.remainingPlane 2` is open. -/
theorem m2_04d1a_baseCarrier_diff_singleOpenPlane_isClosed
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h₀ : P181S3PlusHdl P1.T6₁ P1.dec₁) {U : Set ℂ} (hUo : IsOpen U)
    (hU_sub : U ⊆ ball (0 : ℂ) 1 ∩ ((P1.dec₁ h₀.1).r₃ h₀.2.1 h₀.2.2.1).surface.sites.remainingPlane (closedDisk 2)) :
    IsClosed ((⋃ l, (P1.T6₁ l).baseCarrier) \
      ((P1.T6₁ h₀.1).Φ '' (((P1.dec₁ h₀.1).r₃ h₀.2.1 h₀.2.2.1).surface.parametrization ''
        (((P1.dec₁ h₀.1).r₃ h₀.2.1 h₀.2.2.1).surface.sites.planeInclusion '' U)))) := by
  let U_c : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set ℂ := fun h => if h = h₀ then U else ∅
  have hEq : (⋃ h, (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' U_c h))) =
      (P1.T6₁ h₀.1).Φ '' (((P1.dec₁ h₀.1).r₃ h₀.2.1 h₀.2.2.1).surface.parametrization ''
        (((P1.dec₁ h₀.1).r₃ h₀.2.1 h₀.2.2.1).surface.sites.planeInclusion '' U)) := by
    ext y; constructor
    · rintro hy; rcases mem_iUnion.mp hy with ⟨h, hh⟩
      dsimp only [U_c] at hh; split_ifs at hh with heq
      · subst heq; exact hh
      · simp at hh
    · intro hy; refine mem_iUnion.mpr ⟨h₀, ?_⟩; simpa [U_c] using hy
  rw [← hEq]
  exact m2_04d1a_baseCarrier_diff_openPlane_isClosed hCol P1 U_c
    (fun h => by dsimp only [U_c]; split_ifs; exact hUo; exact isOpen_empty)
    (fun h => by dsimp only [U_c]; split_ifs with heq; subst heq; exact hU_sub; exact empty_subset _)

/-- Open-map property for `P1.z_patch h`: for any open `V ⊆ OpenD2`, `P1.z_patch h '' {u | u.1 ∈ V}`
is **open** in `ℂ` (via `p1bStep2_framedSurface_planeChart` + Inverse Function Theorem)! -/
theorem m2_04d1a_zPatch_isOpen_image
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
    {V : Set Euc2} (hVo : IsOpen V) (hV_sub : V ⊆ OpenD2) :
    IsOpen (P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ V}) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let T6 := P1.T6₁ h.1
  let surf := ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface
  have hImg_sub : surf.image ⊆ T6.W :=
    ((m2_04d1a_r3_sub_h2 P1 h).trans (m2_04d1a_h2_sub_tower P1 h)).trans (subset_union_left.trans T6.base_sub)
  let K_pl : Set Euc2 := (fun x : ClosedD2 => complexToEuc2CLE_A8 (P1.z_patch h x)) '' univ
  have hK_cpt : IsCompact K_pl := isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp (P1.hz_cont h))
  have hK_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ surf.sites.planeChartSource := by
    rintro _ ⟨x, -, rfl⟩
    simpa using fplus06c2_rem34_sub_chart surf.sites (fplus06c2_rem2_sub_rem34 surf.sites (P1.hz_props h x).1.2)
  have hK_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨x, -, rfl⟩
    simpa [complexToEuc2CLE_A8_norm] using (mem_ball_zero_iff.mp (P1.hz_props h x).1.1).le
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart surf T6.openW T6.smooth T6.injective T6.regular
      hImg_sub hK_cpt hK_src hK_disk
  let F_pl := p1bStep2_planeChartMap surf T6.Φ
  let ψ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv (discCoreMap4D (P1.F_patch h) u))).1
  have hPl_core (z : ℂ) : F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 z, 0)) =
      T6.Φ (surf.parametrization (surf.sites.planeInclusion z)) := by
    simp [F_pl, p1bStep2_planeChartMap, FramedSurface.parametrization, HandleSites.thickenedBase,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hFcore_mem_FW (x : ClosedD2) : discCoreMap4D (P1.F_patch h) x.1 ∈ F_pl '' W := by
    rw [discCoreMap4D_eq_core, (P1.hz_props h x).2, ← hPl_core]
    exact ⟨_, hBox _ ⟨x, trivial, rfl⟩ 0 (by simpa using hr_pos), rfl⟩
  have hψ_eq (x : ClosedD2) : ψ x.1 = complexToEuc2CLE_A8 (P1.z_patch h x) := by
    have hEq : discCoreMap4D (P1.F_patch h) x.1 = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (P1.z_patch h x), 0)) := by
      rw [discCoreMap4D_eq_core, (P1.hz_props h x).2, hPl_core]
    dsimp only [ψ]; rw [hEq, hleft _ (hBox _ ⟨x, trivial, rfl⟩ 0 (by simpa using hr_pos)),
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcore_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (P1.F_patch h)) :=
    (P1.F_patch h).contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hψ_cd (u : Euc2) (hu : u ∈ OpenD2) : ContDiffAt ℝ ∞ ψ u := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv ∘ discCoreMap4D (P1.F_patch h)) u :=
      (hinv_cd.contMDiffAt (hFW_o.mem_nhds (hFcore_mem_FW ⟨u, ball_subset_closedBall hu⟩))).comp u
        hcore_sm.contMDiffAt
    exact euc4FstCLM.contDiff.contDiffAt.comp u (contMDiffAt_iff_contDiffAt.mp h1)
  have hψ_bij (u : Euc2) (hu : u ∈ OpenD2) : Function.Bijective (fderiv ℝ ψ u) := by
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
    have hG_ev : (fun w => inv (discCoreMap4D (P1.F_patch h) w)) =ᶠ[𝓝 u] (fun w => euc2ProdToEuc4 (ψ w, 0)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      let wC : ClosedD2 := ⟨w, ball_subset_closedBall hw⟩
      have hEq : discCoreMap4D (P1.F_patch h) w = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (P1.z_patch h wC), 0)) := by
        show discCoreMap4D (P1.F_patch h) wC.1 = _
        rw [discCoreMap4D_eq_core, (P1.hz_props h wC).2, hPl_core]
      rw [hEq, hleft _ (hBox _ ⟨wC, trivial, rfl⟩ 0 (by simpa using hr_pos)), hψ_eq wC]
    have hinv_diff : DifferentiableAt ℝ (inv ∘ discCoreMap4D (P1.F_patch h)) u :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hinv_cd.contMDiffAt (hFW_o.mem_nhds (hFcore_mem_FW uC))).comp u hcore_sm.contMDiffAt)).differentiableAt (by simp)
    have hch_inv_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D (P1.F_patch h) u) ∘ F_pl)
        (inv (discCoreMap4D (P1.F_patch h) u)) := by
      let c := chartAt Euc4 (discCoreMap4D (P1.F_patch h) u)
      have hmemW : inv (discCoreMap4D (P1.F_patch h) u) ∈ W := by
        have hEq : discCoreMap4D (P1.F_patch h) u = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (P1.z_patch h uC), 0)) := by
          show discCoreMap4D (P1.F_patch h) uC.1 = _
          rw [discCoreMap4D_eq_core, (P1.hz_props h uC).2, hPl_core]
        rw [hEq, hleft _ (hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos))]
        exact hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
      have hFr : F_pl (inv (discCoreMap4D (P1.F_patch h) u)) = discCoreMap4D (P1.F_patch h) u :=
        hright _ (hFcore_mem_FW uC)
      have hc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (F_pl (inv (discCoreMap4D (P1.F_patch h) u))) :=
        hFr.symm ▸ (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (hc_at.comp _ (hF_cd.contMDiffAt (hW_o.mem_nhds hmemW)))).differentiableAt (by simp)
    have hcomp_ev : (chartAt Euc4 (discCoreMap4D (P1.F_patch h) u) ∘ discCoreMap4D (P1.F_patch h)) =ᶠ[𝓝 u]
        ((chartAt Euc4 (discCoreMap4D (P1.F_patch h) u) ∘ F_pl) ∘ (inv ∘ discCoreMap4D (P1.F_patch h))) := by
      filter_upwards [hcore_sm.continuous.continuousAt.eventually (hFW_o.mem_nhds (hFcore_mem_FW uC))] with w hw
      change chartAt Euc4 _ (discCoreMap4D (P1.F_patch h) w) = chartAt Euc4 _ (F_pl (inv (discCoreMap4D (P1.F_patch h) w)))
      rw [show F_pl (inv (discCoreMap4D (P1.F_patch h) w)) = discCoreMap4D (P1.F_patch h) w from hright _ hw]
    have hcore_inj : Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D (P1.F_patch h) u) ∘ discCoreMap4D (P1.F_patch h)) u) := by
      let j₀ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.id ℝ Euc2 |>.prod 0)
      have hj₀_inj : Injective j₀ := fun v₁ v₂ hEq => by
        simpa [j₀, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z => (euc4ToEuc2Prod z).1) hEq
      have hFext_diff : DifferentiableAt ℝ (chartAt Euc4 ((P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0))) ∘ (P1.F_patch h).extMap)
          (euc2ProdToEuc4 (u, 0)) := by
        let c := chartAt Euc4 ((P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0)))
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ (P1.F_patch h).contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (chartAt Euc4 (discCoreMap4D (P1.F_patch h) u) ∘ discCoreMap4D (P1.F_patch h)) u =
          (fderiv ℝ (chartAt Euc4 ((P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0))) ∘ (P1.F_patch h).extMap)
            (euc2ProdToEuc4 (u, 0))).comp j₀ :=
        (hFext_diff.hasFDerivAt.comp u j₀.hasFDerivAt).fderiv
      rw [hfd_eq]
      exact (P1.hF_bij h (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).1.comp hj₀_inj
    have hψ_inj : Injective (fderiv ℝ ψ u) := fun v₁ v₂ hv => by
      have hψ_diff : DifferentiableAt ℝ ψ u := (hψ_cd u hu).differentiableAt (by simp)
      have hfdG : fderiv ℝ (inv ∘ discCoreMap4D (P1.F_patch h)) u =
          euc2ProdToEuc4CLM.comp ((fderiv ℝ ψ u).prod 0) := by
        change fderiv ℝ (fun w => inv (discCoreMap4D (P1.F_patch h) w)) u = _
        rw [hG_ev.fderiv_eq]
        exact (euc2ProdToEuc4CLM.hasFDerivAt.comp u (hψ_diff.hasFDerivAt.prodMk (hasFDerivAt_const 0 u))).fderiv
      have hEq1 : (fderiv ℝ (inv ∘ discCoreMap4D (P1.F_patch h)) u) v₁ =
          (fderiv ℝ (inv ∘ discCoreMap4D (P1.F_patch h)) u) v₂ := by
        rw [hfdG]; simp [hv]
      have hfdC := hcomp_ev.fderiv_eq.trans (fderiv_comp u hch_inv_diff hinv_diff)
      exact hcore_inj (by rw [hfdC]; change fderiv ℝ _ _ (fderiv ℝ _ _ v₁) = fderiv ℝ _ _ (fderiv ℝ _ _ v₂); rw [hEq1])
    exact ⟨hψ_inj, LinearMap.injective_iff_surjective.mp hψ_inj⟩
  -- Use `ContDiffAt.toOpenPartialHomeomorph` at every `u ∈ V` to show `ψ '' V` is open in `Euc2`!
  have hψV_open : IsOpen (ψ '' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, huV, rfl⟩
    have huO : u ∈ OpenD2 := hV_sub huV
    let L : Euc2 ≃L[ℝ] Euc2 := (LinearEquiv.ofBijective (fderiv ℝ ψ u).toLinearMap (hψ_bij u huO)).toContinuousLinearEquiv
    have hL_eq : (L : Euc2 →L[ℝ] Euc2) = fderiv ℝ ψ u := ContinuousLinearMap.ext fun _ => rfl
    have hfd : HasFDerivAt ψ (L : Euc2 →L[ℝ] Euc2) u := by rw [hL_eq]; exact ((hψ_cd u huO).differentiableAt (by simp)).hasFDerivAt
    let ph := (hψ_cd u huO).toOpenPartialHomeomorph ψ hfd (by simp)
    have hu_src : u ∈ ph.source := (hψ_cd u huO).mem_toOpenPartialHomeomorph_source hfd (by simp)
    have hImg_o : IsOpen (ph '' (ph.source ∩ V)) :=
      ph.isOpen_image_of_subset_source (ph.open_source.inter hVo) inter_subset_left
    have hSub : ph '' (ph.source ∩ V) ⊆ ψ '' V := by
      rintro _ ⟨w, hw, rfl⟩; exact ⟨w, hw.2, rfl⟩
    exact Filter.mem_of_superset (hImg_o.mem_nhds ⟨u, ⟨hu_src, huV⟩, rfl⟩) hSub
  have hEq_img : P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ V} = complexToEuc2CLE_A8 ⁻¹' (ψ '' V) := by
    ext z; constructor
    · rintro ⟨x, hxV, rfl⟩; exact ⟨x.1, hxV, hψ_eq x⟩
    · rintro ⟨u, huV, huEq⟩
      let uC : ClosedD2 := ⟨u, ball_subset_closedBall (hV_sub huV)⟩
      refine ⟨uC, huV, complexToEuc2CLE_A8.injective ((hψ_eq uC).symm.trans huEq)⟩
  rw [hEq_img]
  exact hψV_open.preimage complexToEuc2CLE_A8.continuous

/-- Every `S_clean k i₁` closed carrier avoids every `range (P1.F_patch h).core`! -/
theorem m2_04d1a_Sclean_disj_r3_regInt
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hS_for : ∀ k i₁ l, k ≠ l → Disjoint (S_clean k i₁).closedCarrier (P1.T6₁ l).baseCarrier)
    (k : OG.κ) (i₁ : (P1.dec₁ k).r₁.Outlet) (h : P181S3PlusHdl P1.T6₁ P1.dec₁) :
    Disjoint (S_clean k i₁).closedCarrier
      ((P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).h₂ h.2.1 h.2.2.1).interiorSupport) := by
  rcases h with ⟨l, i₁', i₂'⟩
  let h : P181S3PlusHdl P1.T6₁ P1.dec₁ := ⟨l, i₁', i₂'⟩
  by_cases hkh : l = k
  · subst l
    rw [disjoint_left]; intro y hyS hyInt
    have hyBase : y ∈ (P1.T6₁ k).baseCarrier :=
      Or.inl (image_mono ((Tower.nostrict _).trans ((m2_04d1a_h2_sub_tower P1 h).trans subset_union_left)) hyInt)
    have hyR2 : y ∈ (P1.T6₁ k).Φ '' ((P1.dec₁ k).r₂ i₁).surface.image := by
      rcases hyS with ((hΔ | hM) | hV) | hF
      · exact (disjoint_left.mp (S_clean k i₁).Δ_clV_disj_base (Or.inl hΔ) hyBase).elim
      · rcases hM with ⟨p, rfl⟩
        rcases (S_clean k i₁).M_base_loc p hyBase with ⟨u, -, huEq⟩
        rw [← huEq, ((S_clean k i₁).z_props u).2]
        have hz := ((S_clean k i₁).z_props u).1
        have hsrc := fplus06c2_rem34_sub_chart _ hz.2
        exact mem_image_of_mem _ (mem_image_of_mem _
          ((((P1.dec₁ k).r₂ i₁).surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
            (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
      · exact (disjoint_left.mp (S_clean k i₁).Δ_clV_disj_base (Or.inr hV) hyBase).elim
      · by_contra hnot
        exact disjoint_left.mp (S_clean k i₁).F_disj_other_base hF ⟨hyBase, hnot⟩
    rcases hyInt with ⟨z₁, hz₁, rfl⟩
    rcases hyR2 with ⟨z₂, hz₂, hzEq⟩
    have hz₁W : z₁ ∈ (P1.T6₁ k).W := (P1.T6₁ k).base_sub (Or.inl (m2_04d1a_h2_sub_tower P1 h (Tower.nostrict _ hz₁)))
    have hz₂W : z₂ ∈ (P1.T6₁ k).W := (P1.T6₁ k).base_sub (Or.inl
      ((((P1.dec₁ k).r₂ i₁).body.trans (congrArg Tower.support ((P1.dec₁ k).eq₂ i₁) ▸ Tower.stage _)).trans
        (congrArg Tower.support (P1.dec₁ k).eq₁ ▸ Tower.child_subset _ i₁) hz₂))
    have hEq := (P1.T6₁ k).injective hz₂W hz₁W hzEq
    have ha₁ : (Tower.attach (P1.dec₁ k).r₁ (P1.dec₁ k).h₁).Admissible := (P1.dec₁ k).eq₁ ▸ (P1.T6₁ k).admissible
    have ha₂ : (Tower.attach ((P1.dec₁ k).r₂ i₁') ((P1.dec₁ k).h₂ i₁')).Admissible :=
      (P1.dec₁ k).eq₂ i₁' ▸ ha₁.sub i₁'
    by_cases hi : i₁' = i₁
    · subst i₁'; exact disjoint_left.mp (ha₂.interior_disjoint i₂'.1) (hEq ▸ hz₁) (((P1.dec₁ k).r₂ i₁).body hz₂)
    · exact disjoint_left.mp (ha₁.sibling_interior_disjoint hi)
        (hEq ▸ ((P1.dec₁ k).eq₂ i₁' ▸ ha₂.inside i₂'.1 (Tower.nostrict _ hz₁)))
        (congrArg Tower.support ((P1.dec₁ k).eq₂ i₁) ▸ Tower.stage _ (((P1.dec₁ k).r₂ i₁).body hz₂))
  · exact (hS_for k i₁ l (Ne.symm hkh)).mono_right (by
      rintro _ ⟨z, hz, rfl⟩
      exact Or.inl ⟨z, Or.inl (m2_04d1a_h2_sub_tower P1 h (Tower.nostrict _ hz)), rfl⟩)

/-- **Handle-Level Prepared Data (`M2RichHandlePrep`)**:
Prepared patches `(F_patch', z_patch')`, guard balls `(z_g0, r_g)`, safe points `x_safe`,
precompact `O_F' ⊆ P1.O_F`, and thinned `D_pos3'` inside `V_ext' ⊆ P1.V_ext` avoiding `Z_Sclean`
and restricting `Z_base` strictly into `range (F_patch' h).core`! -/
structure M2RichHandlePrep
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁) where
  b_F' : P181S3PlusHdl P1.T6₁ P1.dec₁ → FramedDiskBoundary M OG.obstacleWExt
  F_patch' : ∀ h, CInfFramedDisc (b_F' h)
  z_patch' : P181S3PlusHdl P1.T6₁ P1.dec₁ → ClosedD2 → ℂ
  u₀' : P181S3PlusHdl P1.T6₁ P1.dec₁ → Euc2
  z_g0 : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℂ
  r_g : P181S3PlusHdl P1.T6₁ P1.dec₁ → ℝ
  x_safe : P181S3PlusHdl P1.T6₁ P1.dec₁ → Euc2
  O_F' : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M
  V_ext' : P181S3PlusHdl P1.T6₁ P1.dec₁ → Set M
  D_pos3' : ∀ h, SmoothCap4D (P1.b_pos3 h)
  -- Patch regularity & inclusions:
  hF'_inj : ∀ h, Function.Injective (F_patch' h).framing
  hF'_bij : ∀ h (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((F_patch' h).extMap (handleToEuc4 p)) ∘ (F_patch' h).extMap) (handleToEuc4 p))
  hOF'_open : ∀ h, IsOpen (O_F' h)
  hOF'_cpt : ∀ h, IsCompact (closure (O_F' h))
  hOF'_sub : ∀ h, O_F' h ⊆ P1.O_F h
  hF'_sub_OF' : ∀ h, range (F_patch' h).framing ⊆ O_F' h
  hF'_inter_base : ∀ h, range (F_patch' h).framing ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range (F_patch' h).core
  hz'_cont : ∀ h, Continuous (z_patch' h)
  hz'_inj : ∀ h, Function.Injective (z_patch' h)
  hz'_open : ∀ h, IsOpen (z_patch' h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
  hz'_props : ∀ h (x : ClosedD2),
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    z_patch' h x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
    (F_patch' h).core x = (P1.T6₁ h.1).Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch' h x)))
  hF'_transv_of_plane : ∀ h (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    α y = discCoreMap4D (F_patch' h) x →
    manifoldTransverseSign4D P.orient α
      (fun u => p1bStep2_planeChartMap r₃.surface (P1.T6₁ h.1).Φ (euc2ProdToEuc4 (u, 0)))
      y (complexToEuc2CLE_A8 (z_patch' h ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
    manifoldTransverseSign4D P.orient α (discCoreMap4D (F_patch' h)) y x ≠ 0
  -- Guard ball & safe point:
  hu₀'_open : ∀ h, u₀' h ∈ OpenD2
  hzg0_eq : ∀ h, z_g0 h = z_patch' h ⟨u₀' h, ball_subset_closedBall (hu₀'_open h)⟩
  hrg_pos : ∀ h, 0 < r_g h
  hBg_sub : ∀ h, closedBall (z_g0 h) (r_g h) ⊆ z_patch' h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  hxsafe_open : ∀ h, x_safe h ∈ OpenD2
  hxsafe_nBg : ∀ h, z_patch' h ⟨x_safe h, ball_subset_closedBall (hxsafe_open h)⟩ ∉ closedBall (z_g0 h) (r_g h)
  -- Thinned `D_pos3'` & `V_ext'`:
  hVext'_open : ∀ h, IsOpen (V_ext' h)
  hVext'_sub : ∀ h, V_ext' h ⊆ P1.V_ext h
  hD'_sub_Vext' : ∀ h, range (D_pos3' h).disc.framing ⊆ V_ext' h
  hD'_sub_orig : ∀ h, range (D_pos3' h).disc.framing ⊆ range (P1.D_pos3 h).disc.framing
  hD'_inj : ∀ h, InjOn (D_pos3' h).disc.framing univ
  hD'_hit0 : ∀ h, (D_pos3' h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
    (F_patch' h).extMap (euc2ProdToEuc4 (u₀' h, 0))
  hD'_uniq0 : ∀ h (x : ClosedD2), (D_pos3' h).disc.core x ∈ range (F_patch' h).core →
    x = ⟨0, mem_closedBall_self zero_le_one⟩
  hD'_tr0 : ∀ h, IsManifoldTransverseAt 4 (discCoreMap4D (D_pos3' h).disc)
    (fun u : Euc2 => (F_patch' h).extMap (euc2ProdToEuc4 (u, 0))) 0 (u₀' h)
  hFpos3_inter_D' : ∀ h, (P1.F_pos3 h).bodyCarrier ∩ range (D_pos3' h).disc.framing = range (P1.b_pos3 h).map
  hFpos3_open_disj_D' : ∀ h, Disjoint (P1.F_pos3 h).openCapsCarrier (range (D_pos3' h).disc.framing)
  hVext'_disj_Sclean : ∀ h k i₁, Disjoint (V_ext' h) (S_clean k i₁).closedCarrier
  hVext'_inter_base : ∀ h, V_ext' h ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' ball (z_g0 h) (r_g h)))

set_option maxHeartbeats 2400000 in
/-- Unconditionally builds `M2RichHandlePrep P1 S_clean` from `P1`, `hCol`, and `S_clean`! -/
theorem m2_04d1a_build_handlePrep
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hCol : P1BStep3CollarAndLShrunk C1)
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (S_clean : ∀ k (i₁ : (P1.dec₁ k).r₁.Outlet), P1BStep3Stage2DualSphere (P1.T6₁ k) (P1.dec₁ k) i₁)
    (hS_UA1 : ∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (closure (P1.U_A1 h)))
    (hS_Dpos3 : ∀ k i₁ h, Disjoint (S_clean k i₁).closedCarrier (range (P1.D_pos3 h).disc.core))
    (hS_mix46 : ∀ k i₁, ∀ x ∈ (S_clean k i₁).closedCarrier,
      P1BStep3MixedChain r ε 4 6 x ((P1.T6₁ k).collar.collarMap p1bStep3_t6_anchorCollarPt)) :
    Nonempty (M2RichHandlePrep P1 S_clean) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let Z_base : Set M := ⋃ l, (P1.T6₁ l).baseCarrier
  let Z_Sclean : Set M := ⋃ a : (Σ k, (P1.dec₁ k).r₁.Outlet), (S_clean a.1 a.2).closedCarrier
  have hS_lf : LocallyFinite (fun a : (Σ k, (P1.dec₁ k).r₁.Outlet) => (S_clean a.1 a.2).closedCarrier) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P1.T6₁ (m_eps := 4) (m_del := 6) (by omega) (by omega) _ hS_mix46
  have hZSclean_cl : IsClosed Z_Sclean :=
    hS_lf.isClosed_iUnion fun a => (S_clean a.1 a.2).isCompact_closedCarrier.isClosed
  -- Build per-handle prepared data independently for each `h : P181S3PlusHdl`:
  have hOne : ∀ h : P181S3PlusHdl P1.T6₁ P1.dec₁,
      ∃ (b_F' : FramedDiskBoundary M OG.obstacleWExt) (F_patch' : CInfFramedDisc b_F')
        (z_patch' : ClosedD2 → ℂ) (u₀' : Euc2) (z_g0 : ℂ) (r_g : ℝ) (x_safe : Euc2)
        (O_F' V_ext' : Set M) (D_pos3' : SmoothCap4D (P1.b_pos3 h)),
        Function.Injective F_patch'.framing ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) (handleToEuc4 p))) ∧
        IsOpen O_F' ∧ IsCompact (closure O_F') ∧ O_F' ⊆ P1.O_F h ∧
        range F_patch'.framing ⊆ O_F' ∧
        range F_patch'.framing ∩ Z_base ⊆ range F_patch'.core ∧
        Continuous z_patch' ∧ Function.Injective z_patch' ∧
        IsOpen (z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) ∧
        (∀ x : ClosedD2,
          let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
          z_patch' x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
          F_patch'.core x = (P1.T6₁ h.1).Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch' x)))) ∧
        (∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
          let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
          α y = discCoreMap4D F_patch' x →
          manifoldTransverseSign4D P.orient α
            (fun u => p1bStep2_planeChartMap r₃.surface (P1.T6₁ h.1).Φ (euc2ProdToEuc4 (u, 0)))
            y (complexToEuc2CLE_A8 (z_patch' ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
          manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch') y x ≠ 0) ∧
        (∃ hu₀' : u₀' ∈ OpenD2,
          z_g0 = z_patch' ⟨u₀', ball_subset_closedBall hu₀'⟩ ∧
          0 < r_g ∧
          closedBall z_g0 r_g ⊆ z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∧
          (∃ hxs : x_safe ∈ OpenD2, z_patch' ⟨x_safe, ball_subset_closedBall hxs⟩ ∉ closedBall z_g0 r_g) ∧
          IsOpen V_ext' ∧ V_ext' ⊆ P1.V_ext h ∧
          range D_pos3'.disc.framing ⊆ V_ext' ∧
          range D_pos3'.disc.framing ⊆ range (P1.D_pos3 h).disc.framing ∧
          InjOn D_pos3'.disc.framing univ ∧
          D_pos3'.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch'.extMap (euc2ProdToEuc4 (u₀', 0)) ∧
          (∀ x : ClosedD2, D_pos3'.disc.core x ∈ range F_patch'.core → x = ⟨0, mem_closedBall_self zero_le_one⟩) ∧
          IsManifoldTransverseAt 4 (discCoreMap4D D_pos3'.disc)
            (fun u : Euc2 => F_patch'.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀' ∧
          (P1.F_pos3 h).bodyCarrier ∩ range D_pos3'.disc.framing = range (P1.b_pos3 h).map ∧
          Disjoint (P1.F_pos3 h).openCapsCarrier (range D_pos3'.disc.framing) ∧
          (∀ k i₁, Disjoint V_ext' (S_clean k i₁).closedCarrier) ∧
          V_ext' ∩ Z_base ⊆ (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
            (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion '' ball z_g0 r_g))) := by
    intro h
    let T6 := P1.T6₁ h.1
    let r₃ := (P1.dec₁ h.1).r₃ h.2.1 h.2.2.1
    let F := P1.F_patch h
    let r_F : ℝ := (1 + ‖P1.u₀ h‖) / 2
    have hu0_lt1 : ‖P1.u₀ h‖ < 1 := mem_ball_zero_iff.mp (P1.hu₀_open h)
    have hrF_pos : 0 < r_F := by dsimp [r_F]; linarith [norm_nonneg (P1.u₀ h)]
    have hrF_gt : ‖P1.u₀ h‖ < r_F := by dsimp [r_F]; linarith
    have hrF_lt1 : r_F < 1 := by dsimp [r_F]; linarith
    -- Open planar image of `OpenD2` under `P1.z_patch h`:
    let U_zOpen : Set ℂ := P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
    have hUzOpen_o : IsOpen U_zOpen := m2_04d1a_zPatch_isOpen_image P1 h isOpen_ball Subset.rfl
    have hUzOpen_sub : U_zOpen ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) := by
      rintro _ ⟨x, -, rfl⟩; exact (P1.hz_props h x).1
    let K_outF : Set M := Z_base \ (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' U_zOpen)))
    have hKoutF_cl : IsClosed K_outF :=
      m2_04d1a_baseCarrier_diff_singleOpenPlane_isClosed hCol P1 h hUzOpen_o hUzOpen_sub
    -- Compact `r_F`-core avoids `K_outF`, so choose `ρ_F ∈ (0, 1]` so `F.extMap (r_F • u, ρ_F • v)` avoids `K_outF`!
    let K_rF : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) r_F ×ˢ {(0 : Euc2)})
    have hKrF_cpt : IsCompact K_rF :=
      ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
    have hKrF_pre : K_rF ⊆ F.extMap ⁻¹' K_outFᶜ := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩ hmem
      have hw0 : w = 0 := hw; subst hw0
      have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_lt (mem_closedBall_zero_iff.mp hu) hrF_lt1
      let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu_lt1.le⟩
      have hcore : F.extMap (euc2ProdToEuc4 (u, 0)) =
          T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (P1.z_patch h uC))) := by
        rw [show euc2ProdToEuc4 (u, 0) = handleToEuc4 (uC, ⟨0, mem_closedBall_self zero_le_one⟩) from rfl,
          F.extMap_eq]; exact (P1.hz_props h uC).2
      exact hmem.2 (hcore ▸ ⟨_, ⟨_, ⟨P1.z_patch h uC, ⟨uC, mem_ball_zero_iff.mpr hu_lt1, rfl⟩, rfl⟩, rfl⟩, rfl⟩)
    obtain ⟨δ_F, hδF0, hδF_sub⟩ :=
      hKrF_cpt.exists_thickening_subset_open (hKoutF_cl.isOpen_compl.preimage F.contMDiff_extMap.continuous) hKrF_pre
    let ρ_F : ℝ := min 1 (δ_F / 2)
    have hρF0 : 0 < ρ_F := lt_min zero_lt_one (half_pos hδF0)
    have hρF1 : ρ_F ≤ 1 := min_le_left _ _
    -- Build `b_F'`, `F_patch'` via affine map `(u, v) ↦ (r_F • u, ρ_F • v)`!
    let L_F : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r_F • euc4FstCLM).prod (ρ_F • euc4SndCLM))
    have hLF_bij : Bijective L_F := by
      let L_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r_F⁻¹ • euc4FstCLM).prod (ρ_F⁻¹ • euc4SndCLM))
      have hLI : Function.LeftInverse L_inv L_F := fun z => by
        simp [L_inv, L_F, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, smul_smul,
          inv_mul_cancel₀ hrF_pos.ne', inv_mul_cancel₀ hρF0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
      have hRI : Function.RightInverse L_inv L_F := fun z => by
        simp [L_inv, L_F, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, smul_smul,
          mul_inv_cancel₀ hrF_pos.ne', mul_inv_cancel₀ hρF0.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
      exact ⟨hLI.injective, hRI.surjective⟩
    let scF : StandardHandle → StandardHandle := fun p =>
      (⟨r_F • p.1.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hrF_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
       ⟨ρ_F • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρF0.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    have hscF_eq (p : StandardHandle) : L_F (handleToEuc4 p) = handleToEuc4 (scF p) := by
      simp [L_F, scF, handleToEuc4, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM]
    have hscF_inj : Injective scF := fun p₁ p₂ hEq => by
      have h1 : r_F • p₁.1.1 = r_F • p₂.1.1 := congrArg (fun q : StandardHandle => q.1.1) hEq
      have h2 : ρ_F • p₁.2.1 = ρ_F • p₂.2.1 := congrArg (fun q : StandardHandle => q.2.1) hEq
      exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hrF_pos.ne' h1))
        (Subtype.ext (smul_right_injective Euc2 hρF0.ne' h2))
    let ext' : Euc4 → M := F.extMap ∘ ⇑L_F
    have hext'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext' := F.contMDiff_extMap.comp L_F.contDiff.contMDiff
    have hext'_fr (p : StandardHandle) : ext' (handleToEuc4 p) = F.framing (scF p) := by
      change F.extMap (L_F (handleToEuc4 p)) = F.framing (scF p); rw [hscF_eq p, F.extMap_eq]
    have hfr'_inj : Injective (fun p : StandardHandle => ext' (handleToEuc4 p)) := fun p₁ p₂ hEq => by
      dsimp only at hEq
      rw [hext'_fr p₁, hext'_fr p₂] at hEq; exact hscF_inj (P1.hF_inj h hEq)
    let b_F' : FramedDiskBoundary M OG.obstacleWExt :=
      { map := fun p => ext' (handleToEuc4 p.1)
        isEmbedding := ((hext'_cd.continuous.comp
          (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
            fun p₁ p₂ hEq => Subtype.ext (hfr'_inj hEq)).isEmbedding
        disjoint_obstacle := disjoint_left.mpr (by
          rintro _ ⟨p, rfl⟩ hK
          exact disjoint_left.mp F.disjoint_K ⟨scF p.1, (hext'_fr p.1).symm⟩ hK) }
    let F_patch' : CInfFramedDisc b_F' :=
      { framing := ⟨fun p => ext' (handleToEuc4 p), hext'_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
        extMap := ext'
        contMDiff_extMap := hext'_cd
        extMap_eq := fun _ => rfl
        agrees_boundary := fun _ => rfl
        locally_injective := fun _ => ⟨univ, univ_mem, fun _ _ _ _ hEq => hfr'_inj hEq⟩
        disjoint_K := disjoint_left.mpr (by
          rintro _ ⟨p, rfl⟩ hK
          exact disjoint_left.mp F.disjoint_K ⟨scF p, (hext'_fr p).symm⟩ hK) }
    have hF'_bij (p : StandardHandle) : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) (handleToEuc4 p)) := by
      have hcomp : (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) =
          (chartAt Euc4 (F.extMap (handleToEuc4 (scF p))) ∘ F.extMap) ∘ L_F := by
        funext z
        simp only [Function.comp_apply]
        change chartAt Euc4 (F.extMap (L_F (handleToEuc4 p))) (F.extMap (L_F z)) = _
        rw [hscF_eq p]
      rw [hcomp]
      have hdiff_F : DifferentiableAt ℝ (chartAt Euc4 (F.extMap (handleToEuc4 (scF p))) ∘ F.extMap) (L_F (handleToEuc4 p)) := by
        rw [hscF_eq p]
        exact (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            F.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp (handleToEuc4 p) hdiff_F L_F.differentiableAt, L_F.fderiv, hscF_eq p]
      exact (P1.hF_bij h (scF p)).comp hLF_bij
    -- `range F_patch'.framing ⊆ range F.framing ⊆ P1.O_F h`, and choose precompact `O_F' ⊆ P1.O_F h`!
    have hF'_sub_OF : range F_patch'.framing ⊆ P1.O_F h := by
      rintro _ ⟨p, rfl⟩; exact P1.hF_sub_OF h ⟨scF p, (hext'_fr p).symm⟩
    obtain ⟨O_F', hOF'_o, hF'_OF', hOF'_cl_sub, hOF'_cpt⟩ :=
      exists_open_between_and_isCompact_closure (isCompact_range F_patch'.framing.continuous) (P1.hOF_open h) hF'_sub_OF
    -- Crucial base-restriction property: `range F_patch'.framing ∩ Z_base ⊆ range F_patch'.core`!
    have hF'_inter_base : range F_patch'.framing ∩ Z_base ⊆ range F_patch'.core := by
      rintro _ ⟨⟨p, rfl⟩, hyB⟩
      have hnotOut : F_patch'.framing p ∉ K_outF := by
        change F.extMap (L_F (handleToEuc4 p)) ∉ K_outF
        refine hδF_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_F • p.1.1, 0),
          ⟨(r_F • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hrF_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]), rfl⟩, rfl⟩, ?_⟩)
        rw [dist_eq_norm, hscF_eq p]; unfold handleToEuc4 scF
        have hle := norm_euc2ProdToEuc4_sub_le (r_F • p.1.1) (ρ_F • p.2.1) (r_F • p.1.1) 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρF0.le] at hle
        have hρle : ρ_F ≤ δ_F / 2 := min_le_right _ _
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      have hmemU : F_patch'.framing p ∈ T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' U_zOpen)) := by
        by_contra hnot; exact hnotOut ⟨hyB, hnot⟩
      rcases hmemU with ⟨_, ⟨_, ⟨_, ⟨u', -, rfl⟩, rfl⟩, rfl⟩, hEq⟩
      have hF_eq : F.framing (u', ⟨0, mem_closedBall_self zero_le_one⟩) = F.framing (scF p) := by
        change F.core u' = _; rw [(P1.hz_props h u').2, hEq]; exact hext'_fr p
      have hp2 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := by
        have h2 := congrArg (fun q : StandardHandle => q.2.1) (P1.hF_inj h hF_eq)
        change (0 : Euc2) = ρ_F • p.2.1 at h2
        exact Subtype.ext (smul_right_injective Euc2 hρF0.ne' (show ρ_F • p.2.1 = ρ_F • (0 : Euc2) by rw [smul_zero]; exact h2.symm))
      exact ⟨p.1, by change F_patch'.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch'.framing p; rw [← hp2]⟩
    -- Define `z_patch'`, `u₀'`, `z_g0`, `r_g`, `x_safe`:
    let scD : ClosedD2 → ClosedD2 := fun x => ⟨r_F • x.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrF_pos.le]; nlinarith [mem_closedBall_zero_iff.mp x.2])⟩
    let z_patch' : ClosedD2 → ℂ := fun x => P1.z_patch h (scD x)
    have hscD_cont : Continuous scD := (continuous_subtype_val.const_smul r_F).subtype_mk _
    have hz'_cont : Continuous z_patch' := (P1.hz_cont h).comp hscD_cont
    have hz'_inj : Injective z_patch' := fun x₁ x₂ hEq =>
      Subtype.ext (smul_right_injective Euc2 hrF_pos.ne' (congrArg Subtype.val (P1.hz_inj h hEq)))
    have hz'_open : IsOpen (z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
      have hEq : z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} =
          P1.z_patch h '' {u : ClosedD2 | (u : Euc2) ∈ ball (0 : Euc2) r_F} := by
        ext z; constructor
        · rintro ⟨x, hx, rfl⟩
          refine ⟨scD x, mem_ball_zero_iff.mpr ?_, rfl⟩
          change ‖r_F • x.1‖ < r_F
          rw [norm_smul, Real.norm_of_nonneg hrF_pos.le]; nlinarith [mem_ball_zero_iff.mp hx]
        · rintro ⟨x, hx, rfl⟩
          have hxlt : ‖r_F⁻¹ • x.1‖ < 1 := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrF_pos.le)]
            rw [inv_mul_lt_iff₀ hrF_pos]; simpa [mem_ball_zero_iff] using hx
          refine ⟨⟨r_F⁻¹ • x.1, mem_closedBall_zero_iff.mpr hxlt.le⟩, mem_ball_zero_iff.mpr hxlt, ?_⟩
          dsimp [z_patch', scD]; congr 1
          exact Subtype.ext (show r_F • (r_F⁻¹ • x.1) = x.1 by rw [smul_smul, mul_inv_cancel₀ hrF_pos.ne', one_smul])
      rw [hEq]
      exact m2_04d1a_zPatch_isOpen_image P1 h isOpen_ball (ball_subset_ball hrF_lt1.le)
    have hz'_props (x : ClosedD2) :
        z_patch' x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
        F_patch'.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch' x))) := by
      have h1 := P1.hz_props h (scD x)
      refine ⟨h1.1, ?_⟩
      change ext' (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
      rw [hext'_fr]
      have hsc0 : scF (x, ⟨0, mem_closedBall_self zero_le_one⟩) = (scD x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        Prod.ext rfl (Subtype.ext (by simp [scF]))
      rw [hsc0]; exact h1.2
    have hF'_tr_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
        α y = discCoreMap4D F_patch' x →
        manifoldTransverseSign4D P.orient α
          (fun u => p1bStep2_planeChartMap r₃.surface T6.Φ (euc2ProdToEuc4 (u, 0)))
          y (complexToEuc2CLE_A8 (z_patch' ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
        manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch') y x ≠ 0 := fun α y x hx hEq hSgn => by
      have hrx_open : r_F • x ∈ OpenD2 := by
        rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hrF_pos.le]
        nlinarith [mem_ball_zero_iff.mp hx]
      have hcore_eq (w : Euc2) : discCoreMap4D F_patch' w = discCoreMap4D F (r_F • w) := by
        change F.extMap (L_F (euc2ProdToEuc4 (w, 0))) = F.extMap (euc2ProdToEuc4 (r_F • w, 0))
        congr 1; simp [L_F, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM]
      have hEq_F : α y = discCoreMap4D F (r_F • x) := hEq.trans (hcore_eq x)
      have hSgn_F := P1.hF_transv_of_plane h α y (r_F • x) hrx_open hEq_F (by
        have hscEq : (⟨r_F • x, ball_subset_closedBall hrx_open⟩ : ClosedD2) =
            scD ⟨x, ball_subset_closedBall hx⟩ := rfl
        rw [hscEq]; exact hSgn)
      have hTr_F : IsManifoldTransverseAt 4 α (discCoreMap4D F) y (r_F • x) :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_F).mp hSgn_F
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mpr ?_
      intro _
      have hspan := hTr_F hEq_F
      dsimp only at hspan ⊢
      let e := chartAt Euc4 (α y)
      have hF_diff : DifferentiableAt ℝ (e ∘ discCoreMap4D F) (r_F • x) := by
        have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F) :=
          F.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (discCoreMap4D F (r_F • x)) :=
          hEq_F ▸ contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hsm.contMDiffAt)).differentiableAt (by simp)
      have hsc_fd : HasFDerivAt (fun w : Euc2 => r_F • w) (r_F • ContinuousLinearMap.id ℝ Euc2) x :=
        (hasFDerivAt_id x).const_smul r_F
      have hfn : e ∘ discCoreMap4D F_patch' = (e ∘ discCoreMap4D F) ∘ fun w : Euc2 => r_F • w :=
        funext fun w => congrArg e (hcore_eq w)
      have hfd : fderiv ℝ (e ∘ discCoreMap4D F_patch') x =
          (fderiv ℝ (e ∘ discCoreMap4D F) (r_F • x)).comp (r_F • ContinuousLinearMap.id ℝ Euc2) := by
        rw [hfn, fderiv_comp x hF_diff hsc_fd.differentiableAt, hsc_fd.fderiv]
      have hrng : LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D F_patch') x).toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D F) (r_F • x)).toLinearMap := by
        rw [hfd]; ext v; constructor
        · rintro ⟨w, rfl⟩; exact ⟨r_F • w, rfl⟩
        · rintro ⟨w, rfl⟩; exact ⟨r_F⁻¹ • w, by
            change fderiv ℝ (e ∘ discCoreMap4D F) (r_F • x) (r_F • (r_F⁻¹ • w)) = _
            rw [smul_smul, mul_inv_cancel₀ hrF_pos.ne', one_smul]; rfl⟩
      rw [show chartAt Euc4 (α y) = e from rfl, hrng]; exact hspan
    let u₀' : Euc2 := r_F⁻¹ • P1.u₀ h
    have hu₀'_open : u₀' ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrF_pos.le),
        inv_mul_lt_iff₀ hrF_pos, mul_one]; exact hrF_gt
    let z_g0 : ℂ := z_patch' ⟨u₀', ball_subset_closedBall hu₀'_open⟩
    obtain ⟨r_g0, hrg0_pos, hrg0_sub⟩ := Metric.isOpen_iff.mp hz'_open z_g0
      ⟨⟨u₀', ball_subset_closedBall hu₀'_open⟩, hu₀'_open, rfl⟩
    let r_g : ℝ := r_g0 / 2
    have hrg_pos : 0 < r_g := half_pos hrg0_pos
    have hBg_sub : closedBall z_g0 r_g ⊆ z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} :=
      (closedBall_subset_ball (by dsimp [r_g]; linarith)).trans hrg0_sub
    -- Pick a safe point `x_safe ∈ OpenD2` outside `closedBall z_g0 r_g`:
    have hxs_ex : ∃ x_s : Euc2, ∃ hxs : x_s ∈ OpenD2, z_patch' ⟨x_s, ball_subset_closedBall hxs⟩ ∉ closedBall z_g0 r_g := by
      have hz_diff : (z_patch' '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} \ closedBall z_g0 r_g).Nonempty := by
        let z_t : ℂ := z_g0 + ((3 * r_g0 / 4 : ℝ) : ℂ)
        have hzt_in : z_t ∈ ball z_g0 r_g0 := by
          rw [mem_ball, dist_eq_norm, show z_t - z_g0 = ((3 * r_g0 / 4 : ℝ) : ℂ) by ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
        have hzt_out : z_t ∉ closedBall z_g0 r_g := by
          rw [mem_closedBall, dist_eq_norm, show z_t - z_g0 = ((3 * r_g0 / 4 : ℝ) : ℂ) by ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]; dsimp [r_g]; linarith
        exact ⟨z_t, hrg0_sub hzt_in, hzt_out⟩
      obtain ⟨_, ⟨x, hxO, rfl⟩, hxOut⟩ := hz_diff
      exact ⟨x.1, hxO, hxOut⟩
    obtain ⟨x_safe, hxs_open, hxs_nBg⟩ := hxs_ex
    -- Thin `P1.D_pos3 h` into `V_ext' := P1.V_ext h \ (K_out_rg ∪ Z_Sclean)`!
    have hBrg_sub_r2 : ball z_g0 r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) := fun z hz => by
      rcases hBg_sub (ball_subset_closedBall hz) with ⟨x, -, rfl⟩; exact (hz'_props x).1
    let K_out_rg : Set M := Z_base \ (T6.Φ '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' ball z_g0 r_g)))
    have hKoutrg_cl : IsClosed K_out_rg :=
      m2_04d1a_baseCarrier_diff_singleOpenPlane_isClosed hCol P1 h isOpen_ball hBrg_sub_r2
    let V_ext' : Set M := P1.V_ext h \ (K_out_rg ∪ Z_Sclean)
    have hVext'_o : IsOpen V_ext' := (P1.hVext_open h).sdiff (hKoutrg_cl.union hZSclean_cl)
    have hD_core_V' : range (P1.D_pos3 h).disc.core ⊆ V_ext' := by
      rintro _ ⟨x, rfl⟩
      refine ⟨P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset (mem_range_self x)), ?_⟩
      rintro (⟨hyB, hynB⟩ | hyS)
      · rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
        by_cases hl : l = h.1
        · subst hl
          have hx0 : x = ⟨0, mem_closedBall_self zero_le_one⟩ := P1.hDpos3_core_inter_base h x hyl
          subst hx0
          have hhit : (P1.D_pos3 h).disc.core ⟨0, mem_closedBall_self zero_le_one⟩ =
              T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_g0)) := by
            rw [P1.hDpos3_hit0 h]
            have hEq_F : F.extMap (euc2ProdToEuc4 (P1.u₀ h, 0)) = F_patch'.core ⟨u₀', ball_subset_closedBall hu₀'_open⟩ := by
              change _ = F.extMap (L_F (handleToEuc4 (⟨u₀', _⟩, ⟨0, _⟩)))
              congr 1; simp [L_F, u₀', handleToEuc4, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM,
                smul_smul, mul_inv_cancel₀ hrF_pos.ne']
            rw [hEq_F, (hz'_props _).2]
          exact hynB (hhit ▸ ⟨_, ⟨_, ⟨z_g0, mem_ball_self hrg_pos, rfl⟩, rfl⟩, rfl⟩)
        · exact disjoint_left.mp (m2_04d1a_t6_baseCarrier_disj_foreign_H5U (P1.T6₁ l) hl) hyl
            (P1.hWh_sub_H5U h (P1.hVext_sub_W h (P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset (mem_range_self x)))))
      · rcases mem_iUnion.mp hyS with ⟨⟨k, i₁⟩, hki⟩
        exact disjoint_left.mp (hS_Dpos3 k i₁ h) hki (mem_range_self x)
    have hD_bdy_V' : range (P1.b_pos3 h).map ⊆ V_ext' := by
      rintro _ ⟨p, rfl⟩
      have hpD : (P1.b_pos3 h).map p ∈ range (P1.D_pos3 h).disc.framing :=
        ⟨p.1, (P1.D_pos3 h).disc.agrees_boundary p⟩
      have hpU1 : (P1.b_pos3 h).map p ∈ P1.U_A1 h := by
        have hm : (P1.b_pos3 h).map p ∈ (P1.F_pos3 h).bodyCarrier :=
          ((Set.ext_iff.mp (P1.hFpos3_inter_D h) _).mpr ⟨p, rfl⟩).1
        exact P1.hFpos3_sub h (Or.inl hm)
      refine ⟨P1.hDpos3_sub_Vext h hpD, ?_⟩
      rintro (⟨hyB, _⟩ | hyS)
      · rcases mem_iUnion.mp hyB with ⟨l, hyl⟩
        by_cases hl : l = h.1
        · subst hl; exact (P1.hUA1_cl_sub h (subset_closure hpU1)).2 hyl
        · exact disjoint_left.mp (m2_04d1a_t6_baseCarrier_disj_foreign_H5U (P1.T6₁ l) hl) hyl
            (P1.hWh_sub_H5U h (P1.hUA1_cl_sub h (subset_closure hpU1)).1)
      · rcases mem_iUnion.mp hyS with ⟨⟨k, i₁⟩, hki⟩
        exact disjoint_left.mp (hS_UA1 k i₁ h) hki (subset_closure hpU1)
    obtain ⟨D_pos3', hD'_V', hD'_sub, _, hD'_core, hD'_cm, hD'_inj_fn, _⟩ :=
      p1bStep3_thinNormal_into_open_of_core_and_bdy (P1.D_pos3 h) hVext'_o hD_core_V' hD_bdy_V'
    have hF'_core_sub : range F_patch'.core ⊆ range F.core := by
      rintro _ ⟨x, rfl⟩
      refine ⟨scD x, ?_⟩
      change F.framing (scD x, ⟨0, _⟩) = F_patch'.framing (x, ⟨0, _⟩)
      rw [show F_patch'.framing (x, ⟨0, _⟩) = F.framing (scF (x, ⟨0, _⟩)) from hext'_fr _]
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scF]))
    have hD'_hit0 : D_pos3'.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ = F_patch'.extMap (euc2ProdToEuc4 (u₀', 0)) := by
      rw [hD'_core, P1.hDpos3_hit0 h]
      change F.extMap (euc2ProdToEuc4 (P1.u₀ h, 0)) = F.extMap (L_F (euc2ProdToEuc4 (u₀', 0)))
      congr 1; simp [L_F, u₀', euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM, smul_smul, mul_inv_cancel₀ hrF_pos.ne']
    have hD'_tr0 : IsManifoldTransverseAt 4 (discCoreMap4D D_pos3'.disc)
        (fun u : Euc2 => F_patch'.extMap (euc2ProdToEuc4 (u, 0))) 0 u₀' := by
      have htr := P1.hDpos3_tr0 h
      have hcm : discCoreMap4D D_pos3'.disc = discCoreMap4D (P1.D_pos3 h).disc := funext hD'_cm
      rw [hcm]
      intro hEq
      have hF'_fn (u : Euc2) : F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = F.extMap (euc2ProdToEuc4 (r_F • u, 0)) := by
        change F.extMap (L_F (euc2ProdToEuc4 (u, 0))) = _; congr 1
        simp [L_F, euc2ProdToEuc4CLM, euc4FstCLM, euc4SndCLM]
      have hru : r_F • u₀' = P1.u₀ h := by
        dsimp [u₀']; rw [smul_smul, mul_inv_cancel₀ hrF_pos.ne', one_smul]
      have hEq' : discCoreMap4D (P1.D_pos3 h).disc 0 = F.extMap (euc2ProdToEuc4 (P1.u₀ h, 0)) := by
        dsimp only at hEq; rw [hEq, hF'_fn, hru]
      have hspan := htr hEq'
      dsimp only at hspan ⊢
      let e := chartAt Euc4 (discCoreMap4D (P1.D_pos3 h).disc 0)
      have hF_diff : DifferentiableAt ℝ (e ∘ fun u : Euc2 => F.extMap (euc2ProdToEuc4 (u, 0))) (P1.u₀ h) := by
        have hsm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => F.extMap (euc2ProdToEuc4 (u, 0))) :=
          F.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
        have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F.extMap (euc2ProdToEuc4 (P1.u₀ h, 0))) :=
          hEq' ▸ contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))
        exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (P1.u₀ h) hsm.contMDiffAt)).differentiableAt (by simp)
      have hsc_fd : HasFDerivAt (fun u : Euc2 => r_F • u) (r_F • ContinuousLinearMap.id ℝ Euc2) u₀' :=
        (hasFDerivAt_id u₀').const_smul r_F
      have hfn : e ∘ (fun u : Euc2 => F_patch'.extMap (euc2ProdToEuc4 (u, 0))) =
          (e ∘ fun u : Euc2 => F.extMap (euc2ProdToEuc4 (u, 0))) ∘ fun u : Euc2 => r_F • u :=
        funext fun u => congrArg e (hF'_fn u)
      have hfd : fderiv ℝ (e ∘ fun u : Euc2 => F_patch'.extMap (euc2ProdToEuc4 (u, 0))) u₀' =
          (fderiv ℝ (e ∘ fun u : Euc2 => F.extMap (euc2ProdToEuc4 (u, 0))) (P1.u₀ h)).comp
            (r_F • ContinuousLinearMap.id ℝ Euc2) := by
        rw [hfn, fderiv_comp u₀' (hru.symm ▸ hF_diff) hsc_fd.differentiableAt, hsc_fd.fderiv, hru]
      have hrng : LinearMap.range (fderiv ℝ (e ∘ fun u : Euc2 => F_patch'.extMap (euc2ProdToEuc4 (u, 0))) u₀').toLinearMap =
          LinearMap.range (fderiv ℝ (e ∘ fun u : Euc2 => F.extMap (euc2ProdToEuc4 (u, 0))) (P1.u₀ h)).toLinearMap := by
        rw [hfd]; ext v; constructor
        · rintro ⟨w, rfl⟩; exact ⟨r_F • w, rfl⟩
        · rintro ⟨w, rfl⟩; exact ⟨r_F⁻¹ • w, by
            change fderiv ℝ _ _ (r_F • (r_F⁻¹ • w)) = _
            rw [smul_smul, mul_inv_cancel₀ hrF_pos.ne', one_smul]; rfl⟩
      rw [show chartAt Euc4 (discCoreMap4D (P1.D_pos3 h).disc 0) = e from rfl, hrng]; exact hspan
    refine ⟨b_F', F_patch', z_patch', u₀', z_g0, r_g, x_safe, O_F', V_ext', D_pos3',
      hfr'_inj, hF'_bij, hOF'_o, hOF'_cpt, subset_closure.trans hOF'_cl_sub,
      hF'_OF', hF'_inter_base, hz'_cont, hz'_inj, hz'_open, hz'_props, hF'_tr_plane,
      hu₀'_open, rfl, hrg_pos, hBg_sub, ⟨hxs_open, hxs_nBg⟩,
      hVext'_o, sdiff_subset, hD'_V', hD'_sub,
      (hD'_inj_fn (injOn_univ.mp (P1.hDpos3_inj h))).injOn,
      hD'_hit0, fun x hx => P1.hDpos3_uniq0 h x (hD'_core x ▸ hF'_core_sub hx), hD'_tr0, ?_,
      (P1.hFpos3_open_disj_D h).mono_right hD'_sub,
      fun k i₁ => disjoint_left.mpr fun _ hx hS => hx.2 (Or.inr (mem_iUnion.mpr ⟨⟨k, i₁⟩, hS⟩)),
      fun _ ⟨hxV, hxB⟩ => by by_contra hnot; exact hxV.2 (Or.inl ⟨hxB, hnot⟩)⟩
    · refine Subset.antisymm ((inter_subset_inter_right _ hD'_sub).trans (P1.hFpos3_inter_D h).subset) ?_
      rintro _ ⟨p, rfl⟩
      exact ⟨((Set.ext_iff.mp (P1.hFpos3_inter_D h) _).mpr ⟨p, rfl⟩).1,
        ⟨p.1, D_pos3'.disc.agrees_boundary p⟩⟩
  choose b_F' F_patch' z_patch' u₀' z_g0 r_g x_safe O_F' V_ext' D_pos3'
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hRest using hOne
  exact ⟨{
    b_F' := b_F', F_patch' := F_patch', z_patch' := z_patch', u₀' := u₀', z_g0 := z_g0,
    r_g := r_g, x_safe := x_safe, O_F' := O_F', V_ext' := V_ext', D_pos3' := D_pos3',
    hF'_inj := h1, hF'_bij := h2, hOF'_open := h3, hOF'_cpt := h4, hOF'_sub := h5,
    hF'_sub_OF' := h6, hF'_inter_base := h7, hz'_cont := h8, hz'_inj := h9, hz'_open := h10,
    hz'_props := h11, hF'_transv_of_plane := h12,
    hu₀'_open := fun h => (hRest h).1,
    hzg0_eq := fun h => (hRest h).2.1,
    hrg_pos := fun h => (hRest h).2.2.1,
    hBg_sub := fun h => (hRest h).2.2.2.1,
    hxsafe_open := fun h => (hRest h).2.2.2.2.1.1,
    hxsafe_nBg := fun h => (hRest h).2.2.2.2.1.2,
    hVext'_open := fun h => (hRest h).2.2.2.2.2.1,
    hVext'_sub := fun h => (hRest h).2.2.2.2.2.2.1,
    hD'_sub_Vext' := fun h => (hRest h).2.2.2.2.2.2.2.1,
    hD'_sub_orig := fun h => (hRest h).2.2.2.2.2.2.2.2.1,
    hD'_inj := fun h => (hRest h).2.2.2.2.2.2.2.2.2.1,
    hD'_hit0 := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.1,
    hD'_uniq0 := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.1,
    hD'_tr0 := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFpos3_inter_D' := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hFpos3_open_disj_D' := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hVext'_disj_Sclean := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hVext'_inter_base := fun h => (hRest h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }⟩

end HandlePrep

/-! ## Section 2 — Localized Normal-Bundle Shear & General Position Inside Open `U_h` -/

section LocalGenPos

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Elementary `C^∞` bump `χ : Euc 2 → ℝ` equal to `1` on an open neighborhood of compact `K ⊆ W`
and `0` outside a compact subset `K_supp ⊆ W`! -/
private lemma m2_04d1a_exists_smooth_bump_on_compact
    {K W : Set (Euc 2)} (hK_cpt : IsCompact K) (hW_open : IsOpen W) (hKW : K ⊆ W) :
    ∃ (χ : Euc 2 → ℝ) (U_one K_supp : Set (Euc 2)),
      ContDiff ℝ ∞ χ ∧
      (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      IsOpen U_one ∧ K ⊆ U_one ∧ (∀ u ∈ U_one, χ u = 1) ∧
      IsCompact K_supp ∧ K_supp ⊆ W ∧ (∀ u ∉ K_supp, χ u = 0) := by
  classical
  have hBall : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ closedBall x r ⊆ W := fun x hx => by
    obtain ⟨ε, hε0, hB⟩ := Metric.isOpen_iff.mp hW_open x (hKW hx)
    exact ⟨ε / 2, half_pos hε0, (closedBall_subset_ball (half_lt_self hε0)).trans hB⟩
  choose rad hrad_pos hrad_sub using hBall
  obtain ⟨F, hF_cov⟩ := hK_cpt.elim_finite_subcover
    (fun x : K => ball x.1 (rad x.1 x.2 / 2)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrad_pos x hx))⟩)
  let b (x : K) (u : Euc 2) : ℝ :=
    1 - Real.smoothTransition ((‖u - x.1‖ ^ 2 - (rad x.1 x.2 / 2) ^ 2) /
      ((3 * rad x.1 x.2 / 4) ^ 2 - (rad x.1 x.2 / 2) ^ 2))
  have hden (x : K) : 0 < (3 * rad x.1 x.2 / 4) ^ 2 - (rad x.1 x.2 / 2) ^ 2 := by
    have := hrad_pos x.1 x.2; nlinarith
  have hb_cd (x : K) : ContDiff ℝ ∞ (b x) :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).sub contDiff_const).div_const _))
  have hb_bnd (x : K) (u : Euc 2) : 0 ≤ b x u ∧ b x u ≤ 1 := by
    dsimp [b]; constructor
    · linarith [Real.smoothTransition.le_one ((‖u - x.1‖ ^ 2 - (rad x.1 x.2 / 2) ^ 2) /
        ((3 * rad x.1 x.2 / 4) ^ 2 - (rad x.1 x.2 / 2) ^ 2))]
    · linarith [Real.smoothTransition.nonneg ((‖u - x.1‖ ^ 2 - (rad x.1 x.2 / 2) ^ 2) /
        ((3 * rad x.1 x.2 / 4) ^ 2 - (rad x.1 x.2 / 2) ^ 2))]
  have hb_one (x : K) {u : Euc 2} (hu : u ∈ ball x.1 (rad x.1 x.2 / 2)) : b x u = 1 := by
    dsimp [b]
    have hlt : ‖u - x.1‖ < rad x.1 x.2 / 2 := by simpa [mem_ball, dist_eq_norm] using hu
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by nlinarith [norm_nonneg (u - x.1), hrad_pos x.1 x.2]) (hden x).le), sub_zero]
  have hb_zero (x : K) {u : Euc 2} (hu : u ∉ closedBall x.1 (3 * rad x.1 x.2 / 4)) : b x u = 0 := by
    dsimp [b]
    have hgt : 3 * rad x.1 x.2 / 4 < ‖u - x.1‖ := by simpa [mem_closedBall, dist_eq_norm, not_le] using hu
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (hden x)).mpr
      (by nlinarith [norm_nonneg (u - x.1), hrad_pos x.1 x.2])), sub_self]
  have hprod_cd : ContDiff ℝ ∞ (fun u => ∏ x ∈ F, (1 - b x u)) := by
    suffices ∀ G : Finset K, ContDiff ℝ ∞ (fun u => ∏ x ∈ G, (1 - b x u)) from this F
    intro G; induction G using Finset.induction_on with
    | empty => simpa using contDiff_const
    | insert a s ha ih =>
      simpa [Finset.prod_insert ha] using (contDiff_const.sub (hb_cd a)).mul ih
  have hprod_bnd (u : Euc 2) : 0 ≤ ∏ x ∈ F, (1 - b x u) ∧ ∏ x ∈ F, (1 - b x u) ≤ 1 := by
    suffices ∀ G : Finset K, 0 ≤ ∏ x ∈ G, (1 - b x u) ∧ ∏ x ∈ G, (1 - b x u) ≤ 1 from this F
    intro G; induction G using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 := (hb_bnd a u).1; have ha1 := (hb_bnd a u).2
      exact ⟨mul_nonneg (by linarith) ih.1, by nlinarith [ih.1, ih.2]⟩
  let χ : Euc 2 → ℝ := fun u => 1 - ∏ x ∈ F, (1 - b x u)
  let U_one : Set (Euc 2) := ⋃ x ∈ F, ball x.1 (rad x.1 x.2 / 2)
  let K_supp : Set (Euc 2) := ⋃ x ∈ F, closedBall x.1 (3 * rad x.1 x.2 / 4)
  refine ⟨χ, U_one, K_supp,
    contDiff_const.sub hprod_cd,
    fun u => ?_, isOpen_biUnion fun _ _ => isOpen_ball, hF_cov, fun u hu => ?_,
    F.isCompact_biUnion fun _ _ => isCompact_closedBall _ _,
    iUnion₂_subset fun x _ => (closedBall_subset_closedBall (by linarith [hrad_pos x.1 x.2])).trans (hrad_sub x.1 x.2),
    fun u hu => ?_⟩
  · dsimp [χ]; constructor <;> linarith [(hprod_bnd u).1, (hprod_bnd u).2]
  · rcases mem_iUnion₂.mp hu with ⟨x, hxF, hux⟩
    dsimp [χ]; rw [Finset.prod_eq_zero hxF (by rw [hb_one x hux, sub_self]), sub_zero]
  · dsimp [χ]
    rw [Finset.prod_eq_one fun x hxF => by
      rw [hb_zero x fun hm => hu (mem_iUnion₂.mpr ⟨x, hxF, hm⟩), sub_zero], sub_self]

/-- Localized normal-bundle shear diffeomorphism of `Euc4`:
`S(u, v) = (u, (1 - (1/2) * χ u) • v + χ u • c)`.
Equals the LITERAL identity `(u, v)` at every `u` with `χ u = 0` (for ALL `v ∈ Euc2`)! -/
private def m2LocalShear4D (χ : Euc 2 → ℝ) (c : Euc 2) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, (1 - (1 / 2 : ℝ) * χ uv.1) • uv.2 + χ uv.1 • c)

private def m2LocalShear4DInv (χ : Euc 2 → ℝ) (c : Euc 2) (z : Euc4) : Euc4 :=
  let uv := euc4ToEuc2Prod z
  euc2ProdToEuc4 (uv.1, (1 - (1 / 2 : ℝ) * χ uv.1)⁻¹ • (uv.2 - χ uv.1 • c))

/-- Applies `m2LocalShear4D χ c` to a globally embedded `SmoothCap4D b`. -/
private def m2_04d1a_localShearCap
    {K : Set M} {b : FramedDiskBoundary M K} (C : SmoothCap4D b)
    (χ : Euc 2 → ℝ) (hχ_cd : ContDiff ℝ ∞ χ) (hχ_bnd : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχ_bdy : ∀ u : Euc 2, 1 ≤ ‖u‖ → χ u = 0)
    (c : Euc 2) (hc_norm : ‖c‖ ≤ 1 / 4) :
    SmoothCap4D b := by
  have hscale_pos (u : Euc 2) : 0 < 1 - (1 / 2 : ℝ) * χ u := by linarith [(hχ_bnd u).2]
  have hS_cd : ContDiff ℝ ∞ (m2LocalShear4D χ c) := by
    unfold m2LocalShear4D
    have hχc := hχ_cd.comp euc4FstCLM.contDiff
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (((contDiff_const.sub (contDiff_const.mul hχc)).smul euc4SndCLM.contDiff).add
        (hχc.smul contDiff_const)))
  have hSinv_cd : ContDiff ℝ ∞ (m2LocalShear4DInv χ c) := by
    unfold m2LocalShear4DInv
    have hχc := hχ_cd.comp euc4FstCLM.contDiff
    have hinv : ContDiff ℝ ∞ (fun z : Euc4 => (1 - (1 / 2 : ℝ) * χ (euc4FstCLM z))⁻¹) :=
      (contDiff_const.sub (contDiff_const.mul hχc)).inv fun z => (hscale_pos _).ne'
    exact euc2ProdToEuc4CLM.contDiff.comp (euc4FstCLM.contDiff.prodMk
      (hinv.smul (euc4SndCLM.contDiff.sub (hχc.smul contDiff_const))))
  have hleft (z : Euc4) : m2LocalShear4DInv χ c (m2LocalShear4D χ c z) = z := by
    unfold m2LocalShear4DInv m2LocalShear4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul,
      inv_mul_cancel₀ (hscale_pos _).ne', one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hright (z : Euc4) : m2LocalShear4D χ c (m2LocalShear4DInv χ c z) = z := by
    unfold m2LocalShear4DInv m2LocalShear4D
    simp only [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul,
      mul_inv_cancel₀ (hscale_pos _).ne', one_smul, sub_add_cancel]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hS_bij (z : Euc4) : Bijective (fderiv ℝ (m2LocalShear4D χ c) z) := by
    have hd1 := hS_cd.differentiable (by simp) z
    have hd2 := hSinv_cd.differentiable (by simp) (m2LocalShear4D χ c z)
    have h1 : (fderiv ℝ (m2LocalShear4DInv χ c) (m2LocalShear4D χ c z)).comp (fderiv ℝ (m2LocalShear4D χ c) z) =
        ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hd2 hd1, show m2LocalShear4DInv χ c ∘ m2LocalShear4D χ c = id from funext hleft, fderiv_id]
    have hd_b' : DifferentiableAt ℝ (m2LocalShear4D χ c) (m2LocalShear4DInv χ c (m2LocalShear4D χ c z)) := by
      rw [hleft z]; exact hd1
    have h2' : (fderiv ℝ (m2LocalShear4D χ c) z).comp (fderiv ℝ (m2LocalShear4DInv χ c) (m2LocalShear4D χ c z)) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hcomp := fderiv_comp (m2LocalShear4D χ c z) hd_b' hd2
      rw [hleft z, show m2LocalShear4D χ c ∘ m2LocalShear4DInv χ c = id from funext hright, fderiv_id] at hcomp
      exact hcomp.symm
    exact ⟨Function.LeftInverse.injective fun v => by
        simpa using congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v) h1,
      Function.RightInverse.surjective fun v => by
        simpa using congrArg (fun f : Euc4 →L[ℝ] Euc4 => f v) h2'⟩
  have hmaps (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ m2LocalShear4D χ c (handleToEuc4 p) = handleToEuc4 q := by
    let v' : Euc 2 := (1 - (1 / 2 : ℝ) * χ p.1.1) • p.2.1 + χ p.1.1 • c
    have hv' : ‖v'‖ ≤ 1 := by
      calc ‖v'‖ ≤ ‖(1 - (1 / 2 : ℝ) * χ p.1.1) • p.2.1‖ + ‖χ p.1.1 • c‖ := norm_add_le _ _
        _ = (1 - (1 / 2 : ℝ) * χ p.1.1) * ‖p.2.1‖ + χ p.1.1 * ‖c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (hscale_pos _).le, Real.norm_of_nonneg (hχ_bnd _).1]
        _ ≤ (1 - (1 / 2 : ℝ) * χ p.1.1) * 1 + χ p.1.1 * (1 / 4) := by
          nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hχ_bnd p.1.1).1, (hχ_bnd p.1.1).2, norm_nonneg p.2.1, norm_nonneg c]
        _ ≤ 1 := by linarith [(hχ_bnd p.1.1).1]
    exact ⟨(p.1, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩), rfl, by
      simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']⟩
  let ext' : Euc4 → M := C.disc.extMap ∘ m2LocalShear4D χ c
  have hext'_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext' :=
    C.disc.contMDiff_extMap.comp hS_cd.contMDiff
  have hloc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, InjOn (fun q : StandardHandle => ext' (handleToEuc4 q)) U := fun p => by
    obtain ⟨q, -, hq⟩ := hmaps p
    obtain ⟨Vq, hVq, hVq_inj⟩ := C.disc.locally_injective q
    let ψH : StandardHandle → StandardHandle := fun r =>
      (r.1, ⟨(1 - (1 / 2 : ℝ) * χ r.1.1) • r.2.1 + χ r.1.1 • c, mem_closedBall_zero_iff.mpr (by
        calc ‖(1 - (1 / 2 : ℝ) * χ r.1.1) • r.2.1 + χ r.1.1 • c‖
            ≤ ‖(1 - (1 / 2 : ℝ) * χ r.1.1) • r.2.1‖ + ‖χ r.1.1 • c‖ :=
              norm_add_le ((1 - (1 / 2 : ℝ) * χ r.1.1) • r.2.1) (χ r.1.1 • c)
          _ = (1 - (1 / 2 : ℝ) * χ r.1.1) * ‖r.2.1‖ + χ r.1.1 * ‖c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hscale_pos r.1.1).le, Real.norm_of_nonneg (hχ_bnd r.1.1).1]
          _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp r.2.2, (hχ_bnd r.1.1).1, (hχ_bnd r.1.1).2, norm_nonneg r.2.1, norm_nonneg c])⟩)
    have hψH_cont : Continuous ψH := continuous_fst.prodMk
      (((((continuous_const.sub (continuous_const.mul (hχ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)))).smul
        (continuous_subtype_val.comp continuous_snd)).add
        ((hχ_cd.continuous.comp (continuous_subtype_val.comp continuous_fst)).smul continuous_const))).subtype_mk _)
    have hψH_eq (r : StandardHandle) : handleToEuc4 (ψH r) = m2LocalShear4D χ c (handleToEuc4 r) := by
      simp [ψH, m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hψH_p : ψH p = q := isEmbedding_handleToEuc4.injective ((hψH_eq p).trans hq)
    refine ⟨ψH ⁻¹' Vq, hψH_cont.continuousAt.preimage_mem_nhds (hψH_p.symm ▸ hVq), fun r₁ hr₁ r₂ hr₂ hEq => ?_⟩
    have h1 : C.disc.framing (ψH r₁) = C.disc.framing (ψH r₂) := by
      rw [← C.disc.extMap_eq, ← C.disc.extMap_eq, hψH_eq, hψH_eq]; exact hEq
    have h2 : ψH r₁ = ψH r₂ := hVq_inj hr₁ hr₂ h1
    have h3 : m2LocalShear4D χ c (handleToEuc4 r₁) = m2LocalShear4D χ c (handleToEuc4 r₂) := by
      rw [← hψH_eq r₁, ← hψH_eq r₂, h2]
    exact isEmbedding_handleToEuc4.injective (by
      have := congrArg (m2LocalShear4DInv χ c) h3; rwa [hleft, hleft] at this)
  exact {
    disc := {
      framing := ⟨fun p => ext' (handleToEuc4 p), hext'_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      extMap := ext'
      contMDiff_extMap := hext'_cd
      extMap_eq := fun _ => rfl
      agrees_boundary := fun p => by
        change C.disc.extMap (m2LocalShear4D χ c (handleToEuc4 p.1)) = b.map p
        have h0 : χ p.1.1.1 = 0 := hχ_bdy p.1.1.1 (mem_sphere_zero_iff_norm.mp p.2).ge
        have hId : m2LocalShear4D χ c (handleToEuc4 p.1) = handleToEuc4 p.1 := by
          simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h0]
        rw [hId, C.disc.extMap_eq, C.disc.agrees_boundary p]
      locally_injective := hloc_inj
      disjoint_K := disjoint_left.mpr (by
        rintro _ ⟨p, rfl⟩ hK
        obtain ⟨q, -, hq⟩ := hmaps p
        exact disjoint_left.mp C.disc.disjoint_K ⟨q, by rw [← C.disc.extMap_eq, ← hq]; rfl⟩ hK) }
    bij_fderiv := fun p => by
      obtain ⟨q, -, hq⟩ := hmaps p
      have hcomp : (chartAt Euc4 (ext' (handleToEuc4 p)) ∘ ext') =
          (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap) ∘ m2LocalShear4D χ c := by
        funext z; simp only [Function.comp_apply, ext']; rw [hq]
      rw [hcomp]
      have hdiff_C : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) ∘ C.disc.extMap)
          (m2LocalShear4D χ c (handleToEuc4 p)) := by
        rw [hq]
        exact (contMDiffAt_iff_contDiffAt.mp
          ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      rw [fderiv_comp (handleToEuc4 p) hdiff_C (hS_cd.differentiable (by simp) _), hq]
      exact (C.bij_fderiv q).comp (hS_bij (handleToEuc4 p))
    open_disj_bdy := disjoint_left.mpr (by
      rintro _ ⟨p, hp, rfl⟩ hB
      obtain ⟨q, hq1, hq⟩ := hmaps p
      exact disjoint_left.mp C.open_disj_bdy ⟨q, show (q.1 : Euc2) ∈ OpenD2 by rw [hq1]; exact hp,
        by rw [← C.disc.extMap_eq, ← hq]; rfl⟩ hB) }

set_option maxHeartbeats 2400000 in
/-- **Localized Embedded-Cap General Position Inside Open `U_h` (`m2_04d1a_embeddedCap_genPos_in_open`)**:
Puts globally embedded `C : SmoothCap4D b` into `P1BStep2GenericCap` + `P1BStep2GoodTowerHits`
against `T` via ONE localized normal shear (`m2_04d1a_localShearCap`) leaving EVERY point outside
`U_h` verbatim unchanged! -/
theorem m2_04d1a_embeddedCap_genPos_in_open
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hC_inj : Function.Injective C.disc.framing)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (hT_sub : T.support ⊆ W_amb)
    (hBdy_disj : Disjoint (Set.range b.map) (Φ_emb '' T.support))
    {U_in U_h : Set M} (_hUin_open : IsOpen U_in) (hUh_open : IsOpen U_h)
    (hT_Uin : Φ_emb '' T.support ⊆ U_in)
    (hFit : ∀ u : ClosedD2, C.disc.core u ∈ U_in → ∀ v : ClosedD2, C.disc.framing (u, v) ∈ U_h) :
    ∃ C' : SmoothCap4D b,
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range C.disc.framing ∧
      (∀ p : StandardHandle, C.disc.framing p ∉ U_h → C'.disc.framing p = C.disc.framing p) ∧
      (∀ p : StandardHandle, C.disc.framing p ∈ U_h → C'.disc.framing p ∈ U_h) ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ U_in → ∀ v : ClosedD2, C'.disc.framing (u, v) ∈ U_h) ∧
      P1BStep2GenericCap orient C' ∧
      P1BStep2GoodTowerHits orient C' T Φ_emb := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hT_cpt : IsCompact (Φ_emb '' T.support) :=
    T.compact_support.image_of_continuousOn (hΦ_cd.continuousOn.mono hT_sub)
  have hT_cl : IsClosed (Φ_emb '' T.support) := hT_cpt.isClosed
  -- Step 1: Compact `K_hit := {u ∈ ClosedD2 | C.disc.core u ∈ Φ_emb '' T.support}` inside open `W_k ⊆ OpenD2`!
  let K_hit : Set (Euc 2) := {u : Euc 2 | ‖u‖ ≤ 1 ∧ discCoreMap4D C.disc u ∈ Φ_emb '' T.support}
  have hCore_cont : Continuous (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
  have hKhit_cpt : IsCompact K_hit :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_norm continuous_const).inter (hT_cl.preimage hCore_cont))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.1)
  -- Tube lemma: `W_k := {u ∈ OpenD2 | ∀ v : ClosedD2, C.disc.framing (u, v) ∈ U_h}` is open and contains `K_hit`!
  let W_k : Set (Euc 2) := {u : Euc 2 | u ∈ OpenD2 ∧ ∀ v : ClosedD2, C.disc.extMap (euc2ProdToEuc4 (u, v.1)) ∈ U_h}
  have hWk_open : IsOpen W_k := by
    rw [isOpen_iff_mem_nhds]; intro u ⟨huO, huV⟩
    have hK_u : IsCompact (euc2ProdToEuc4 '' ({u} ×ˢ ClosedD2)) :=
      (isCompact_singleton.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hK_pre : euc2ProdToEuc4 '' ({u} ×ˢ ClosedD2) ⊆ C.disc.extMap ⁻¹' U_h := by
      rintro _ ⟨⟨u', v⟩, ⟨hu', hv⟩, rfl⟩; have hu'e : u' = u := hu'; subst hu'e; exact huV ⟨v, hv⟩
    obtain ⟨δ, hδ0, hδ_sub⟩ :=
      hK_u.exists_thickening_subset_open (hUh_open.preimage C.disc.contMDiff_extMap.continuous) hK_pre
    obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.isOpen_iff.mp isOpen_ball u huO
    filter_upwards [Metric.ball_mem_nhds u (lt_min hr₁0 hδ0)] with w hw
    refine ⟨hr₁_sub (Metric.ball_subset_ball (min_le_left _ _) hw), fun v => hδ_sub (Metric.mem_thickening_iff.mpr
      ⟨euc2ProdToEuc4 (u, v.1), ⟨(u, v.1), ⟨rfl, v.2⟩, rfl⟩, ?_⟩)⟩
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le w v.1 u v.1
    rw [sub_self, norm_zero, add_zero] at hle
    exact hle.trans_lt (lt_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hw) (min_le_right _ _))
  have hKhit_Wk : K_hit ⊆ W_k := by
    intro u ⟨hu1, huT⟩
    let uC : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu1⟩
    have hu_lt1 : ‖u‖ < 1 := lt_of_le_of_ne hu1 fun hEq1 => by
      let p : attachingRegion := ⟨(uC, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hEq1⟩
      exact disjoint_left.mp hBdy_disj ⟨p, ((discCoreMap4D_eq_core C.disc uC).trans (C.disc.agrees_boundary p)).symm⟩ huT
    refine ⟨mem_ball_zero_iff.mpr hu_lt1, fun v => ?_⟩
    rw [show euc2ProdToEuc4 (u, v.1) = handleToEuc4 (uC, v) from rfl, C.disc.extMap_eq]
    exact hFit uC (hT_Uin ((discCoreMap4D_eq_core C.disc uC) ▸ huT)) v
  obtain ⟨χ, U_one, K_supp, hχ_cd, hχ_bnd, hUone_o, hKhit_Uone, hχ_one, hKsupp_cpt, hKsupp_Wk, hχ_zero⟩ :=
    m2_04d1a_exists_smooth_bump_on_compact hKhit_cpt hWk_open hKhit_Wk
  -- Compact `K_out := ClosedD2 \ U_one` avoids `Φ_emb '' T.support`; get uniform normal margin `ε_out > 0`!
  let K_out : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 \ U_one) ×ˢ {(0 : Euc 2)})
  have hKout_cpt : IsCompact K_out :=
    (((isCompact_closedBall (0 : Euc 2) 1).diff hUone_o).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKout_pre : K_out ⊆ C.disc.extMap ⁻¹' (Φ_emb '' T.support)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨hu1, hunU⟩, hw⟩, rfl⟩ hmem
    have hw0 : w = 0 := hw; subst hw0
    exact hunU (hKhit_Uone ⟨mem_closedBall_zero_iff.mp hu1, hmem⟩)
  obtain ⟨ε_out, hεout0, hεout_sub⟩ :=
    hKout_cpt.exists_thickening_subset_open (hT_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKout_pre
  have hOut_avoid (u : ClosedD2) (hunU : u.1 ∉ U_one) (v : Euc 2) (hv : ‖v‖ < ε_out) :
      C.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ Φ_emb '' T.support := by
    refine hεout_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0),
      ⟨(u.1, 0), ⟨⟨u.2, hunU⟩, rfl⟩, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le u.1 v u.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero] at hle; exact hle.trans_lt hv
  -- Step 2: Cover `T` via `p1bStep2_tower_cover_smooth` and cover compact `K_hit` by Sard balls inside `U_one`!
  obtain ⟨B, surf, C_c, K_c, curve, hsurf_sm, _hKc_cpt, hcurve_sm, hCov_spec⟩ :=
    p1bStep2_tower_cover_smooth T hW_open hΦ_cd hΦ_inj hΦ_reg hT_sub
  -- Choose precompact open `V_mid` with `K_hit ⊆ V_mid`, `closure V_mid ⊆ U_one ∩ OpenD2`!
  obtain ⟨V_mid, hVmid_o, hKhit_Vmid, hVmid_cl_sub, hVmid_cpt⟩ :=
    exists_open_between_and_isCompact_closure hKhit_cpt (hUone_o.inter isOpen_ball)
      (fun u hu => ⟨hKhit_Uone hu, (hKhit_Wk hu).1⟩)
  -- Also uniform normal margin on `ClosedD2 \ V_mid` avoiding `Φ_emb '' T.support`:
  let K_out2 : Set Euc4 := euc2ProdToEuc4 '' ((ClosedD2 \ V_mid) ×ˢ {(0 : Euc 2)})
  have hKout2_cpt : IsCompact K_out2 :=
    (((isCompact_closedBall (0 : Euc 2) 1).diff hVmid_o).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKout2_pre : K_out2 ⊆ C.disc.extMap ⁻¹' (Φ_emb '' T.support)ᶜ := by
    rintro _ ⟨⟨u, w⟩, ⟨⟨hu1, hunV⟩, hw⟩, rfl⟩ hmem
    have hw0 : w = 0 := hw; subst hw0
    exact hunV (hKhit_Vmid ⟨mem_closedBall_zero_iff.mp hu1, hmem⟩)
  obtain ⟨ε_out2, hεout20, hεout2_sub⟩ :=
    hKout2_cpt.exists_thickening_subset_open (hT_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hKout2_pre
  have hLoc : ∀ u₀ ∈ closure V_mid,
      ∃ (ru ηu : ℝ) (Bu : Set (Euc 2)),
        0 < ru ∧ 0 < ηu ∧ volume Bu = 0 ∧
        (∀ c ∈ Metric.ball (0 : Euc 2) ηu, c ∉ Bu →
          ∀ u ∈ Metric.ball u₀ ru,
            (∀ idx : Fin C_c, ∀ t ∈ K_c idx, C.disc.extMap (euc2ProdToEuc4 (u, c)) ≠ curve idx t) ∧
            (∀ j : Fin B, ∀ y ∈ ClosedD2,
              IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y)) := by
    intro u₀ hu₀
    have hu₀_le1 : ‖u₀‖ ≤ 1 := (mem_ball_zero_iff.mp (hVmid_cl_sub hu₀).2).le
    have hbij₀ : Bijective
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u₀, 0))) ∘ C.disc.extMap)
          (euc2ProdToEuc4 (u₀, 0))) :=
      C.bij_fderiv (⟨u₀, mem_closedBall_zero_iff.mpr hu₀_le1⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    choose r_s η_s hr_s hη_s hvol_s using fun j : Fin B =>
      measure_zero_bad_normal_shift_local C.disc.contMDiff_extMap u₀ hbij₀ isOpen_univ (hsurf_sm j).contMDiffOn
    obtain ⟨δ_c, ρ_c, hδc0, hρc0, Bc, hBc_vol, hBc_spec⟩ :=
      fplus06c2_local_curve_bad_shifts_null C.disc hbij₀ curve hcurve_sm
    let r_set : Finset ℝ := insert δ_c (Finset.univ.image r_s)
    let η_set : Finset ℝ := insert ρ_c (Finset.univ.image η_s)
    let ru : ℝ := r_set.min' (Finset.insert_nonempty _ _)
    let ηu : ℝ := η_set.min' (Finset.insert_nonempty _ _)
    have hru0 : 0 < ru := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact hδc0
      rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hr_s j
    have hηu0 : 0 < ηu := by
      rw [Finset.lt_min'_iff]; intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'; exact hρc0
      rcases Finset.mem_image.mp hx' with ⟨j, _, rfl⟩; exact hη_s j
    let Bu : Set (Euc 2) := Bc ∪ ⋃ j : Fin B,
      {c : Euc 2 | c ∈ Metric.ball (0 : Euc 2) (η_s j) ∧
        ∃ u ∈ Metric.ball u₀ (r_s j), ∃ y ∈ Set.univ,
          C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y ∧
          ¬ IsManifoldTransverseAt 4 (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) (surf j) u y}
    refine ⟨ru, ηu, Bu, hru0, hηu0, measure_union_null hBc_vol (measure_iUnion_null hvol_s),
      fun c hc hc_nB u hu => ⟨fun idx t _ hEq => ?_, fun j y _ => ?_⟩⟩
    · exact hc_nB (Or.inl (hBc_spec u c ((Metric.mem_ball.mp hu).trans_le (Finset.min'_le r_set _ (Finset.mem_insert_self _ _)))
        ((mem_ball_zero_iff.mp hc).trans_le (Finset.min'_le η_set _ (Finset.mem_insert_self _ _))) ⟨idx, t, hEq⟩))
    · by_contra hnot
      have hEq : C.disc.extMap (euc2ProdToEuc4 (u, c)) = surf j y := by
        by_contra hne; exact hnot fun h => (hne h).elim
      exact hc_nB (Or.inr (mem_iUnion.mpr ⟨j,
        Metric.ball_subset_ball (Finset.min'_le η_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))) hc,
        u, Metric.ball_subset_ball (Finset.min'_le r_set _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))) hu,
        y, trivial, hEq, hnot⟩))
  choose ru ηu Bu hru0 hηu0 hBu_vol hLoc_spec using hLoc
  obtain ⟨F_cov, hF_cov⟩ := hVmid_cpt.elim_finite_subcover
    (fun a : closure V_mid => ball a.1 (ru a.1 a.2)) (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hru0 u hu)⟩)
  let η_fin : Finset ℝ := insert (min (1 / 4) (min ε_out ε_out2)) (F_cov.image fun a => ηu a.1 a.2)
  let η_all : ℝ := η_fin.min' (Finset.insert_nonempty _ _)
  have hηall0 : 0 < η_all := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact lt_min (by norm_num) (lt_min hεout0 hεout20)
    · rcases Finset.mem_image.mp hx' with ⟨a, _, rfl⟩; exact hηu0 a.1 a.2
  have hηall_le_q : η_all ≤ 1 / 4 := (Finset.min'_le η_fin _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hηall_le_out2 : η_all ≤ ε_out2 :=
    (Finset.min'_le η_fin _ (Finset.mem_insert_self _ _)).trans ((min_le_right _ _).trans (min_le_right _ _))
  let Bad : Set (Euc 2) := ⋃ a ∈ F_cov, Bu a.1 a.2
  have hBad_vol : volume Bad = 0 := by
    have hEq : (⋃ a ∈ F_cov, Bu a.1 a.2) = ⋃ a : {x // x ∈ F_cov}, Bu a.1.1 a.1.2 := by
      ext x; simp only [mem_iUnion, Subtype.exists]
    dsimp only [Bad]; rw [hEq]; exact measure_iUnion_null fun a => hBu_vol a.1.1 a.1.2
  have hNonempty : (ball (0 : Euc 2) η_all \ Bad).Nonempty := by
    by_contra hEmp
    have hsub : ball (0 : Euc 2) η_all ⊆ Bad := fun x hx => by by_contra hn; exact hEmp ⟨x, hx, hn⟩
    exact (Metric.measure_ball_pos volume (0 : Euc 2) hηall0).ne' (measure_mono_null hsub hBad_vol)
  obtain ⟨c, hc_ball, hc_nBad⟩ := hNonempty
  have hc_lt_out2 : ‖c‖ < ε_out2 := (mem_ball_zero_iff.mp hc_ball).trans_le hηall_le_out2
  have hc_le_q : ‖c‖ ≤ 1 / 4 := (mem_ball_zero_iff.mp hc_ball).le.trans hηall_le_q
  -- Step 3: Build `C' := m2_04d1a_localShearCap C χ ... c ...`!
  have hχ_bdy (u : Euc 2) (hu : 1 ≤ ‖u‖) : χ u = 0 :=
    hχ_zero u fun hm => by linarith [mem_ball_zero_iff.mp (hKsupp_Wk hm).1]
  let C' : SmoothCap4D b := m2_04d1a_localShearCap C χ hχ_cd hχ_bnd hχ_bdy c hc_le_q
  have hC'_fr (p : StandardHandle) :
      C'.disc.framing p = C.disc.extMap (m2LocalShear4D χ c (handleToEuc4 p)) := rfl
  have hC'_maps (p : StandardHandle) :
      ∃ q : StandardHandle, q.1 = p.1 ∧ C'.disc.framing p = C.disc.framing q := by
    let v' : Euc 2 := (1 - (1 / 2 : ℝ) * χ p.1.1) • p.2.1 + χ p.1.1 • c
    have hv' : ‖v'‖ ≤ 1 := by
      calc ‖v'‖ ≤ ‖(1 - (1 / 2 : ℝ) * χ p.1.1) • p.2.1‖ + ‖χ p.1.1 • c‖ :=
            norm_add_le ((1 - (1 / 2 : ℝ) * χ p.1.1) • p.2.1) (χ p.1.1 • c)
        _ = (1 - (1 / 2 : ℝ) * χ p.1.1) * ‖p.2.1‖ + χ p.1.1 * ‖c‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(hχ_bnd p.1.1).2]),
              Real.norm_of_nonneg (hχ_bnd p.1.1).1]
        _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p.2.2, (hχ_bnd p.1.1).1, (hχ_bnd p.1.1).2, norm_nonneg p.2.1, norm_nonneg c]
    exact ⟨(p.1, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩), rfl, by
      rw [hC'_fr, ← C.disc.extMap_eq]; congr 1; simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, v']⟩
  have hC'_inj : Injective C'.disc.framing := fun p₁ p₂ hEq => by
    obtain ⟨q₁, -, hq₁⟩ := hC'_maps p₁
    obtain ⟨q₂, -, hq₂⟩ := hC'_maps p₂
    have hq : q₁ = q₂ := hC_inj (hq₁.symm.trans (hEq.trans hq₂))
    have hS1 : m2LocalShear4D χ c (handleToEuc4 p₁) = handleToEuc4 q₁ := by
      have h1 : C.disc.extMap (m2LocalShear4D χ c (handleToEuc4 p₁)) = C.disc.framing q₁ := hq₁
      let v' : Euc 2 := (1 - (1 / 2 : ℝ) * χ p₁.1.1) • p₁.2.1 + χ p₁.1.1 • c
      have hv' : ‖v'‖ ≤ 1 := by
        calc ‖v'‖ ≤ ‖(1 - (1 / 2 : ℝ) * χ p₁.1.1) • p₁.2.1‖ + ‖χ p₁.1.1 • c‖ :=
              norm_add_le ((1 - (1 / 2 : ℝ) * χ p₁.1.1) • p₁.2.1) (χ p₁.1.1 • c)
          _ = (1 - (1 / 2 : ℝ) * χ p₁.1.1) * ‖p₁.2.1‖ + χ p₁.1.1 * ‖c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(hχ_bnd p₁.1.1).2]),
                Real.norm_of_nonneg (hχ_bnd p₁.1.1).1]
          _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p₁.2.2, (hχ_bnd p₁.1.1).1, (hχ_bnd p₁.1.1).2, norm_nonneg p₁.2.1, norm_nonneg c]
      let r₁ : StandardHandle := (p₁.1, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
      have hr₁ : m2LocalShear4D χ c (handleToEuc4 p₁) = handleToEuc4 r₁ := by
        simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, r₁, v']
      rw [hr₁, C.disc.extMap_eq] at h1
      rw [hr₁, hC_inj h1]
    have hS2 : m2LocalShear4D χ c (handleToEuc4 p₂) = handleToEuc4 q₂ := by
      have h2 : C.disc.extMap (m2LocalShear4D χ c (handleToEuc4 p₂)) = C.disc.framing q₂ := hq₂
      let v' : Euc 2 := (1 - (1 / 2 : ℝ) * χ p₂.1.1) • p₂.2.1 + χ p₂.1.1 • c
      have hv' : ‖v'‖ ≤ 1 := by
        calc ‖v'‖ ≤ ‖(1 - (1 / 2 : ℝ) * χ p₂.1.1) • p₂.2.1‖ + ‖χ p₂.1.1 • c‖ :=
              norm_add_le ((1 - (1 / 2 : ℝ) * χ p₂.1.1) • p₂.2.1) (χ p₂.1.1 • c)
          _ = (1 - (1 / 2 : ℝ) * χ p₂.1.1) * ‖p₂.2.1‖ + χ p₂.1.1 * ‖c‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [(hχ_bnd p₂.1.1).2]),
                Real.norm_of_nonneg (hχ_bnd p₂.1.1).1]
          _ ≤ 1 := by nlinarith [mem_closedBall_zero_iff.mp p₂.2.2, (hχ_bnd p₂.1.1).1, (hχ_bnd p₂.1.1).2, norm_nonneg p₂.2.1, norm_nonneg c]
      let r₂ : StandardHandle := (p₂.1, ⟨v', mem_closedBall_zero_iff.mpr hv'⟩)
      have hr₂ : m2LocalShear4D χ c (handleToEuc4 p₂) = handleToEuc4 r₂ := by
        simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, r₂, v']
      rw [hr₂, C.disc.extMap_eq] at h2
      rw [hr₂, hC_inj h2]
    have hS_eq : m2LocalShear4D χ c (handleToEuc4 p₁) = m2LocalShear4D χ c (handleToEuc4 p₂) := by rw [hS1, hS2, hq]
    have hleft (z : Euc4) : m2LocalShear4DInv χ c (m2LocalShear4D χ c z) = z := by
      unfold m2LocalShear4DInv m2LocalShear4D
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, add_sub_cancel_right, smul_smul,
        inv_mul_cancel₀ (show (1 - (1 / 2 : ℝ) * χ (euc4ToEuc2Prod z).1) ≠ 0 by
          linarith [(hχ_bnd (euc4ToEuc2Prod z).1).2]), one_smul]
      exact euc2ProdToEuc4_euc4ToEuc2Prod z
    exact isEmbedding_handleToEuc4.injective (by have := congrArg (m2LocalShear4DInv χ c) hS_eq; rwa [hleft, hleft] at this)
  have hC'_coreMap (u : Euc 2) : discCoreMap4D C'.disc u = C.disc.extMap (euc2ProdToEuc4 (u, χ u • c)) := by
    change C.disc.extMap (m2LocalShear4D χ c (euc2ProdToEuc4 (u, 0))) = _
    simp [m2LocalShear4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hC'_transv (u : ClosedD2) : P1BStep2TowerTransvAt orient (discCoreMap4D C'.disc) u.1 T Φ_emb := by
    by_cases hu : u.1 ∈ V_mid
    · obtain ⟨a, haF, hua⟩ := mem_iUnion₂.mp (hF_cov (subset_closure hu))
      have hc_a : c ∈ ball (0 : Euc 2) (ηu a.1 a.2) :=
        ball_subset_ball (Finset.min'_le η_fin _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ haF))) hc_ball
      have hspec := hLoc_spec a.1 a.2 c hc_a (fun h => hc_nBad (mem_biUnion haF h)) u.1 hua
      have hev : discCoreMap4D C'.disc =ᶠ[𝓝 u.1] fun w => C.disc.extMap (euc2ProdToEuc4 (w, c)) := by
        filter_upwards [hUone_o.mem_nhds ((hVmid_cl_sub (subset_closure hu)).1)] with w hw
        rw [hC'_coreMap, hχ_one w hw, one_smul]
      refine hCov_spec orient (discCoreMap4D C'.disc) u.1 (fun idx t ht => ?_) (fun j y hy => ?_)
      · rw [hev.eq_of_nhds]; exact hspec.1 idx t ht
      · exact fplus06c2_transv_congr_left hev (hspec.2 j y hy)
    · refine fplus06c2_towerTransvAt_vac orient T (discCoreMap4D C'.disc) u.1 ?_
      rw [hC'_coreMap]
      have hnorm_lt : ‖χ u.1 • c‖ < ε_out2 := by
        rw [norm_smul, Real.norm_of_nonneg (hχ_bnd u.1).1]
        nlinarith [(hχ_bnd u.1).2, norm_nonneg c, hc_lt_out2]
      refine hεout2_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u.1, 0),
        ⟨(u.1, 0), ⟨⟨u.2, hu⟩, rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le u.1 (χ u.1 • c) u.1 0
      rw [sub_self, norm_zero, zero_add, sub_zero] at hle; exact hle.trans_lt hnorm_lt
  have hC'_out (p : StandardHandle) (hp : C.disc.framing p ∉ U_h) : C'.disc.framing p = C.disc.framing p := by
    have hnotW : p.1.1 ∉ W_k := fun hW => hp (by
      rw [← C.disc.extMap_eq]; exact hW.2 p.2)
    have h0 : χ p.1.1 = 0 := hχ_zero p.1.1 fun hm => hnotW (hKsupp_Wk hm)
    rw [hC'_fr, ← C.disc.extMap_eq]; congr 1
    simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h0]
  have hC'_in (p : StandardHandle) (hp : C.disc.framing p ∈ U_h) : C'.disc.framing p ∈ U_h := by
    by_cases hW : p.1.1 ∈ W_k
    · obtain ⟨q, hq1, hq⟩ := hC'_maps p
      rw [hq, ← C.disc.extMap_eq, show handleToEuc4 q = euc2ProdToEuc4 (p.1.1, q.2.1) by rw [← hq1]; rfl]
      exact hW.2 q.2
    · have h0 : χ p.1.1 = 0 := hχ_zero p.1.1 fun hm => hW (hKsupp_Wk hm)
      rw [hC'_fr, show m2LocalShear4D χ c (handleToEuc4 p) = handleToEuc4 p by
        simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h0], C.disc.extMap_eq]
      exact hp
  have hC'_fit (u : ClosedD2) (hu : C'.disc.core u ∈ U_in) (v : ClosedD2) : C'.disc.framing (u, v) ∈ U_h := by
    by_cases hW : u.1 ∈ W_k
    · obtain ⟨q, hq1, hq⟩ := hC'_maps (u, v)
      rw [hq, ← C.disc.extMap_eq, show handleToEuc4 q = euc2ProdToEuc4 (u.1, q.2.1) by simp [handleToEuc4, hq1]]
      exact hW.2 q.2
    · have h0 : χ u.1 = 0 := hχ_zero u.1 fun hm => hW (hKsupp_Wk hm)
      have hcore0 : C'.disc.core u = C.disc.core u := by
        change C.disc.extMap (m2LocalShear4D χ c (handleToEuc4 (u, ⟨0, _⟩))) = C.disc.framing (u, ⟨0, _⟩)
        rw [show m2LocalShear4D χ c (handleToEuc4 (u, ⟨0, _⟩)) = handleToEuc4 (u, ⟨0, _⟩) by
          simp [m2LocalShear4D, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, h0], C.disc.extMap_eq]
      rw [hcore0] at hu
      exact hC'_in (u, v) (hFit u hu v)
  exact ⟨C', hC'_inj, by rintro _ ⟨p, rfl⟩; obtain ⟨q, -, hq⟩ := hC'_maps p; exact ⟨q, hq.symm⟩,
    hC'_out, hC'_in, hC'_fit,
    fplus06c2_genericCap_of_injective orient C' hC'_inj,
    fplus06c2_goodTowerHits_of_transv orient hK_obs C' (fun u v h => congrArg Prod.fst (hC'_inj h))
      hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub hBdy_disj hC'_transv⟩

end LocalGenPos

/-! ## Section 3 — Single-Handle Localized Push-Down + Patch Sliding -/

section SingleHandleLocalPushAndSlide

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 3200000 in
/-- **Single-Handle Localized Push-Down + Patch Sliding (`m2_04d1a_singleHandle_pushDown_and_slide`)**:
For ONE handle `T = Tower.attach r₃ h₃` and ONE finite family of embedded pairwise-disjoint caps
`C : Fin n → SmoothCap4D (b_C i)` satisfying `hFit` (`core u ∈ U_in → framing (u, v) ∈ U_h`) and
`hBdy_disj_T` and `hC_disj_Bg`, pushes ALL `n` caps down `T` onto `r₃.surface` and slides ALL
their `r₃`-hits into distinct 4D-transverse hits on `F_patch'.core '' OpenD2` strictly inside `U_h`,
leaving EVERY point of EVERY cap outside `U_h` **verbatim unchanged**! -/
theorem m2_04d1a_singleHandle_pushDown_and_slide
    (orient : SmoothOrientation4D M)
    {K_obs : Set M} (hK_obs : IsClosed K_obs)
    {W_amb : Set complexTwoSpace} {Φ_emb : complexTwoSpace → M}
    (hW_open : IsOpen W_amb)
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_emb W_amb)
    (hΦ_inj : InjOn Φ_emb W_amb)
    (hΦ_reg : ∀ y ∈ W_amb, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_emb y) ∘ Φ_emb) y))
    (T : Tower) (r₃ : TowerStage .uncapped) (h₃ : r₃.Outlet → Tower)
    (hT_eq : T = Tower.attach r₃ h₃) (hT_adm : T.Admissible) (hT_sub : T.support ⊆ W_amb)
    {b_F : FramedDiskBoundary M K_obs} (F_patch : CInfFramedDisc b_F) (z_patch : ClosedD2 → ℂ)
    (hF_inj : Function.Injective F_patch.framing)
    (hz_cont : Continuous z_patch) (_hz_inj : Function.Injective z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch x))))
    (hF_transv_of_plane : ∀ (α : Euc 2 → M) (y x : Euc 2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D orient α
        (fun u => p1bStep2_planeChartMap r₃.surface Φ_emb (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D orient α (discCoreMap4D F_patch) y x ≠ 0)
    (z_g0 : ℂ) {r_g : ℝ} (hrg_pos : 0 < r_g)
    (hBg_sub : closedBall z_g0 r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2))
    (x_safe : Euc 2) (hxsafe_open : x_safe ∈ OpenD2)
    (hxsafe_nBg : z_patch ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉ closedBall z_g0 r_g)
    {n : ℕ} {b_C : Fin n → FramedDiskBoundary M K_obs}
    (C : ∀ i : Fin n, SmoothCap4D (b_C i))
    (hC_inj : ∀ i, Function.Injective (C i).disc.framing)
    (hC_pw : Pairwise fun i₁ i₂ => Disjoint (Set.range (C i₁).disc.framing) (Set.range (C i₂).disc.framing))
    (hC_disj_Bg : ∀ i, Disjoint (Set.range (C i).disc.framing)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z_g0 r_g))))
    {U_in U_h Z_prot O_bdy : Set M}
    (hUin_open : IsOpen U_in) (hUh_open : IsOpen U_h) (hUin_sub_Uh : U_in ⊆ U_h)
    (hT_Uin : Φ_emb '' T.support ⊆ U_in)
    (hFit : ∀ i (u : ClosedD2), (C i).disc.core u ∈ U_in → ∀ v : ClosedD2, (C i).disc.framing (u, v) ∈ U_h)
    (hObdy_open : IsOpen O_bdy) (hObdy_sub : ∀ i, Set.range (b_C i).map ⊆ O_bdy)
    (hObdy_Z : O_bdy ⊆ Z_prot) (hK_Z : K_obs ⊆ Z_prot)
    (hBg_Z : Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall z_g0 r_g)) ⊆ Z_prot)
    (hZ_disj_act : Disjoint (closure Z_prot) (Φ_emb '' p1bStep2_towerActiveAboveRoot T))
    (hZ_disj_pl : Disjoint (closure Z_prot)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \ closedBall z_g0 r_g)))))
    (hZ_disj_tor : ∀ p ∈ r₃.surface.sites.sites, Disjoint (closure Z_prot)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))))
    (hBdy_disj_T : ∀ i, Disjoint (Set.range (b_C i).map) (Φ_emb '' T.support)) :
    ∃ C_loc : ∀ i : Fin n, SmoothCap4D (b_C i),
      (∀ i, Function.Injective (C_loc i).disc.framing) ∧
      Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_loc i₁).disc.framing) (Set.range (C_loc i₂).disc.framing)) ∧
      (∀ i (p : StandardHandle), (C i).disc.framing p ∉ U_h → (C_loc i).disc.framing p = (C i).disc.framing p) ∧
      (∀ i (p : StandardHandle), (C i).disc.framing p ∈ U_h → (C_loc i).disc.framing p ∈ U_h) ∧
      (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_loc i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
      (∀ i, Disjoint (Set.range (C_loc i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T)) ∧
      (∀ i, P1BStep2GoodSurfaceHits orient (C_loc i) r₃.surface Φ_emb) ∧
      (∀ i (x : ClosedD2), (C_loc i).disc.core x ∈ Φ_emb '' r₃.surface.image →
        ∃ u ∈ OpenD2, F_patch.extMap (euc2ProdToEuc4 (u, 0)) = (C_loc i).disc.core x) ∧
      (∀ i (x : ClosedD2) (u : Euc 2), u ∈ OpenD2 →
        IsManifoldTransverseAt 4 (discCoreMap4D (C_loc i).disc)
          (fun w : Euc 2 => F_patch.extMap (euc2ProdToEuc4 (w, 0))) x.1 u) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hImg_sub : r₃.surface.image ⊆ W_amb :=
    (hT_eq ▸ r₃.body.trans (Tower.stage h₃)).trans hT_sub
  have hImg_Uin : Φ_emb '' r₃.surface.image ⊆ U_in :=
    (image_mono (hT_eq ▸ r₃.body.trans (Tower.stage h₃))).trans hT_Uin
  have hAct_sub : p1bStep2_towerActiveAboveRoot T ⊆ p1bStep2_towerAboveRoot T :=
    p1bStep2_towerActiveAboveRoot_sub_aboveRoot hT_adm
  have hAbv_sub_T : p1bStep2_towerAboveRoot T ⊆ T.support := by
    rw [hT_eq, p1bStep2_towerAboveRoot_support_eq]; exact subset_union_right
  have hReg_disj_above : Disjoint (Φ_emb '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior))
      (Φ_emb '' p1bStep2_towerAboveRoot T) := by
    rw [disjoint_left]; rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hEq⟩
    have hy₁W : y₁ ∈ W_amb := by rcases hy₁ with ⟨x, hx, rfl⟩; exact hImg_sub ⟨x, hx.1.1, rfl⟩
    have hy₂W : y₂ ∈ W_amb := hT_sub (hAbv_sub_T hy₂)
    exact disjoint_left.mp (fplus06c2_regularInterior_disj_towerAboveRoot r₃ h₃ (hT_eq ▸ hT_adm))
      hy₁ (hΦ_inj hy₁W hy₂W hEq.symm ▸ (hT_eq ▸ hy₂))
  -- STAGE A: Push down `0, 1, ..., n - 1` onto `r₃.surface`, preserving `hOut`, `hIn`, `hFit`, `hZ_prot`!
  have hPushLoop : ∀ k : ℕ, k ≤ n →
      ∃ C_k : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Function.Injective (C_k i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (Set.range (C_k i₁).disc.framing) (Set.range (C_k i₂).disc.framing)) ∧
        (∀ i (p : StandardHandle), (C i).disc.framing p ∉ U_h → (C_k i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i (p : StandardHandle), (C i).disc.framing p ∈ U_h → (C_k i).disc.framing p ∈ U_h) ∧
        (∀ i (u : ClosedD2), (C_k i).disc.core u ∈ U_in → ∀ v : ClosedD2, (C_k i).disc.framing (u, v) ∈ U_h) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ Set.range (C_k i).disc.framing → x ∈ Set.range (C i).disc.framing) ∧
        (∀ i : Fin n, i.1 < k →
          Disjoint (Set.range (C_k i).disc.core) (Φ_emb '' p1bStep2_towerAboveRoot T) ∧
          P1BStep2GoodSurfaceHits orient (C_k i) r₃.surface Φ_emb) := by
    intro k; induction k with
    | zero =>
      intro _
      exact ⟨C, hC_inj, hC_pw, fun _ _ _ => rfl, fun _ _ hp => hp, hFit, fun _ _ _ hx => hx,
        fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkle
      obtain ⟨C_k, hCk_inj, hCk_pw, hCk_out, hCk_in, hCk_fit, hCk_Z, hCk_done⟩ := ih (Nat.le_of_succ_le hkle)
      let i₀ : Fin n := ⟨k, hkle⟩
      obtain ⟨C_gp, hCgp_inj, hCgp_sub, hCgp_out, hCgp_in, hCgp_fit, hCgp_gen, hCgp_good⟩ :=
        m2_04d1a_embeddedCap_genPos_in_open orient hK_obs (C_k i₀) (hCk_inj i₀)
          hW_open hΦ_cd hΦ_inj hΦ_reg T hT_sub (hBdy_disj_T i₀) hUin_open hUh_open hT_Uin (hCk_fit i₀)
      let C_mid : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i => if h : i = i₀ then h ▸ C_gp else C_k i
      have hCmid_eq0 : C_mid i₀ = C_gp := by simp [C_mid]
      have hCmid_ne (i : Fin n) (hne : i ≠ i₀) : C_mid i = C_k i := by simp [C_mid, hne]
      have hCmid_sub (i : Fin n) : range (C_mid i).disc.framing ⊆ range (C_k i).disc.framing := by
        by_cases h : i = i₀; · subst h; rw [hCmid_eq0]; exact hCgp_sub
        · rw [hCmid_ne i h]
      have hCmid_inj (i : Fin n) : Injective (C_mid i).disc.framing := by
        by_cases h : i = i₀; · subst h; rw [hCmid_eq0]; exact hCgp_inj
        · rw [hCmid_ne i h]; exact hCk_inj i
      have hCmid_pw : Pairwise fun i₁ i₂ => Disjoint (range (C_mid i₁).disc.framing) (range (C_mid i₂).disc.framing) :=
        fun i₁ i₂ hne => (hCk_pw hne).mono (hCmid_sub i₁) (hCmid_sub i₂)
      have hCmid_out (i : Fin n) (p : StandardHandle) (hp : (C i).disc.framing p ∉ U_h) :
          (C_mid i).disc.framing p = (C i).disc.framing p := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0, hCgp_out p (by rwa [hCk_out i₀ p hp]), hCk_out i₀ p hp]
        · rw [hCmid_ne i h, hCk_out i p hp]
      have hCmid_in (i : Fin n) (p : StandardHandle) (hp : (C i).disc.framing p ∈ U_h) :
          (C_mid i).disc.framing p ∈ U_h := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0]; exact hCgp_in p (hCk_in i₀ p hp)
        · rw [hCmid_ne i h]; exact hCk_in i p hp
      have hCmid_fit (i : Fin n) (u : ClosedD2) (hu : (C_mid i).disc.core u ∈ U_in) (v : ClosedD2) :
          (C_mid i).disc.framing (u, v) ∈ U_h := by
        by_cases h : i = i₀
        · subst h; rw [hCmid_eq0] at hu ⊢; exact hCgp_fit u hu v
        · rw [hCmid_ne i h] at hu ⊢; exact hCk_fit i u hu v
      let K_prev : Set M := ⋃ j : {j : Fin n // j.1 < k}, range (C_k j.1).disc.core
      have hKprev_cpt : IsCompact K_prev := isCompact_iUnion fun j => isCompact_range (C_k j.1).disc.core.continuous
      let Z_ext : Set M := Z_prot ∪ K_prev
      have hZext_disj_act : Disjoint (closure Z_ext) (Φ_emb '' p1bStep2_towerActiveAboveRoot T) := by
        rw [closure_union, hKprev_cpt.isClosed.closure_eq, disjoint_union_left]
        exact ⟨hZ_disj_act, disjoint_iUnion_left.mpr fun j => (hCk_done j.1 j.2).1.mono_right (image_mono hAct_sub)⟩
      let X_ext : Set M := ⋃ j : {j : Fin n // j.1 < k}, (range (C_k j.1).disc.core ∩ Φ_emb '' r₃.surface.image)
      have hXext_fin : X_ext.Finite := Set.finite_iUnion fun j =>
        ((hCk_done j.1 j.2).2.1.image (C_k j.1).disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)
      have hXext_disj_above : Disjoint X_ext (Φ_emb '' p1bStep2_towerAboveRoot T) :=
        disjoint_iUnion_left.mpr fun j => hReg_disj_above.mono_left (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩
          obtain ⟨_, _, x, hx_reg, hx_eq, _⟩ := (hCk_done j.1 j.2).2.2 u huS
          exact ⟨r₃.surface.parametrization x, ⟨x, hx_reg, rfl⟩, hx_eq⟩)
      obtain ⟨Φ, C_pd, O_keep, _, hOk_open, hOk_sub, hΦ_out, hΦ_Zext, hΦ_Ok, _, _, _, hCpd_pt,
          _, _, _, hCpd_disjAbove, hCpd_goodS, _, _, _, _⟩ :=
        p1bStep2_pushDown_tower_to_root orient hW_open hΦ_cd hΦ_inj hΦ_reg T r₃ h₃ hT_eq hT_adm hT_sub
          C_gp hUin_open hT_Uin hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
          (hK_Z.trans subset_union_left) hZext_disj_act hXext_fin hXext_disj_above hCgp_gen hCgp_good
      have hΦ_Zprot : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_Zext x (Or.inl hx)
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Zprot _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' range (C_mid i).disc.framing) K_obs := by
        rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        exact disjoint_left.mp (C_mid i).disc.disjoint_K hx ((Φ.injective (hΦ_Zprot (Φ x) (hK_Z hK))) ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i => (C_mid i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : range (C_next i).disc.framing = Φ '' range (C_mid i).disc.framing :=
        ((C_mid i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hΦ_maps_Uh (x : M) (hx : x ∈ U_h) : Φ x ∈ U_h := by
        by_cases h1 : x ∈ U_in
        · by_contra hnout
          exact hnout (hUin_sub_Uh ((Φ.injective (hΦ_out (Φ x) fun hm => hnout (hUin_sub_Uh hm))).symm ▸ h1))
        · rw [hΦ_out x h1]; exact hx
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_mid i) (hCmid_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩; exact disjoint_left.mp (hCmid_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i p hp => by
          change Φ ((C_mid i).disc.framing p) = (C i).disc.framing p
          rw [hCmid_out i p hp]; exact hΦ_out _ fun hm => hp (hUin_sub_Uh hm),
        fun i p hp => hΦ_maps_Uh _ (hCmid_in i p hp),
        fun i u hu v => by
          change Φ ((C_mid i).disc.framing (u, v)) ∈ U_h
          have hu_mid : (C_mid i).disc.core u ∈ U_in := by
            by_contra hnout; have := hΦ_out _ hnout; change Φ ((C_mid i).disc.core u) ∈ U_in at hu
            rw [this] at hu; exact hnout hu
          exact hΦ_maps_Uh _ (hCmid_fit i u hu_mid v),
        fun i x hxZ hxNext => by
          rw [hCnext_fr i] at hxNext; rcases hxNext with ⟨y, hy, hyEq⟩
          exact hCk_Z i x hxZ (hCmid_sub i ((Φ.injective (hyEq.trans (hΦ_Zprot x hxZ).symm)) ▸ hy)),
        fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : i ≠ i₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          have hFix_core (u : ClosedD2) : (C_next i).disc.core u = (C_k i).disc.core u := by
            change Φ ((C_mid i).disc.core u) = _; rw [hCmid_ne i hne]
            exact hΦ_Zext _ (Or.inr (mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩⟩))
          have hRange_core : range (C_next i).disc.core = range (C_k i).disc.core := by ext y; simp [hFix_core]
          refine ⟨hRange_core ▸ (hCk_done i hlt).1, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | (C_k i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by ext u; simp [hFix_core]
            rw [hSetEq]; exact (hCk_done i hlt).2.1
          · rw [hFix_core u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := (hCk_done i hlt).2.2 u hu
            have hu_Ok : (C_k i).disc.core u ∈ O_keep := hOk_sub (Or.inl (mem_iUnion.mpr ⟨⟨i, hlt⟩, ⟨u, rfl⟩, hu⟩))
            have hev : discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_k i).disc := by
              have h1 : discCoreMap4D (C_next i).disc = fun w => Φ (discCoreMap4D (C_k i).disc w) := by
                funext w; change Φ (discCoreMap4D (C_mid i).disc w) = _; rw [hCmid_ne i hne]
              rw [h1]; exact p1bStep2_diffeo_ev_eq_at (C_k i) Φ hOk_open hΦ_Ok hu_Ok
            refine ⟨huO, fun v hv => huniq v (by rwa [hFix_core v, hFix_core u] at hv),
              x, hx_reg, hx_eq.trans (hFix_core u).symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hev]
        · have hi_eq : i = i₀ := Fin.ext heq; subst hi_eq
          have hCoreEq : discCoreMap4D (C_next i₀).disc = discCoreMap4D C_pd.disc := by
            funext u; change Φ (discCoreMap4D (C_mid i₀).disc u) = _; rw [hCmid_eq0, hCpd_pt u]
          have hCorePt (u : ClosedD2) : (C_next i₀).disc.core u = C_pd.disc.core u := by
            rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core, hCoreEq]
          have hRangeEq : range (C_next i₀).disc.core = range C_pd.disc.core := by ext y; simp [hCorePt]
          refine ⟨hRangeEq ▸ hCpd_disjAbove, ?_, fun u hu => ?_⟩
          · have hSetEq : {u : ClosedD2 | (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image} =
                {u : ClosedD2 | C_pd.disc.core u ∈ Φ_emb '' r₃.surface.image} := by ext u; simp [hCorePt]
            rw [hSetEq]; exact hCpd_goodS.1
          · rw [hCorePt u] at hu
            obtain ⟨huO, huniq, x, hx_reg, hx_eq, hx_sgn⟩ := hCpd_goodS.2 u hu
            refine ⟨huO, fun v hv => huniq v (by rwa [hCorePt v, hCorePt u] at hv),
              x, hx_reg, hx_eq.trans (hCorePt u).symm, ?_⟩
            rwa [hCoreEq]
  obtain ⟨C_pd, hCpd_inj, hCpd_pw, hCpd_out, hCpd_in, _, hCpd_Z, hCpd_done⟩ := hPushLoop n le_rfl
  -- STAGE B: Slide all finitely many `r₃`-hits of `C_pd` into `F_patch` inside `U_in`, preserving `hOut`, `hIn`, `hZ_prot`!
  let z_g : Fin 1 → ℂ := fun _ => z_g0
  have hBg_rem34 (q : Fin 1) : closedBall (z_g q) r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) :=
    hBg_sub.trans (inter_subset_inter_right _ (fplus06c2_rem2_sub_rem34 r₃.surface.sites))
  have hBg_pw : Pairwise fun q₁ q₂ : Fin 1 => Disjoint (closedBall (z_g q₁) r_g) (closedBall (z_g q₂) r_g) :=
    fun q₁ q₂ hne => (hne (Subsingleton.elim q₁ q₂)).elim
  have hZ_disj_pl' : Disjoint (closure Z_prot)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin 1, closedBall (z_g q) r_g)))) := by
    have hEq : (⋃ q : Fin 1, closedBall (z_g q) r_g) = closedBall z_g0 r_g := by
      ext z; simp [z_g]
    rw [hEq]; exact hZ_disj_pl
  have hCpd_disj_Bg (i : Fin n) (q : Fin 1) :
      Disjoint (range (C_pd i).disc.core)
        (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall (z_g q) r_g))) :=
    disjoint_left.mpr fun y hyC hyB =>
      disjoint_left.mp (hC_disj_Bg i) (hCpd_Z i y (hBg_Z hyB) ((C_pd i).disc.range_core_subset hyC)) hyB
  have hF_in_S (x : ClosedD2) : F_patch.core x ∈ Φ_emb '' r₃.surface.image := by
    rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((r₃.surface.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  let AllHits : Set (Fin n × ClosedD2) := {p | (C_pd p.1).disc.core p.2 ∈ Φ_emb '' r₃.surface.image}
  have hAllHits_fin : AllHits.Finite := by
    have hEq : AllHits = ⋃ i : Fin n, (fun u : ClosedD2 => (i, u)) ''
        {u : ClosedD2 | (C_pd i).disc.core u ∈ Φ_emb '' r₃.surface.image} := by ext ⟨i, u⟩; simp [AllHits]
    rw [hEq]; exact Set.finite_iUnion fun i => (hCpd_done i i.2).2.1.image _
  let m : ℕ := hAllHits_fin.toFinset.card
  let eHits : Fin m ≃ hAllHits_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [m])).symm
  let own : Fin m → Fin n := fun k => (eHits k).1.1
  let x_s : Fin m → ClosedD2 := fun k => (eHits k).1.2
  have hHit_inj : Injective (fun k : Fin m => (own k, x_s k)) := fun _ _ hEq => eHits.injective (Subtype.ext hEq)
  have hHit_mem (k : Fin m) : (C_pd (own k)).disc.core (x_s k) ∈ Φ_emb '' r₃.surface.image :=
    hAllHits_fin.mem_toFinset.mp (eHits k).2
  -- Pick `m` distinct clean target points `x_t k ∈ OpenD2` on `F_patch` outside `closedBall z_g0 r_g` and existing hits!
  have hxt_ex : ∃ x_t : Fin m → ClosedD2,
      Injective x_t ∧ (∀ k : Fin m, (x_t k : Euc 2) ∈ OpenD2) ∧
      (∀ k : Fin m, ∀ q : Fin 1, z_patch (x_t k) ∉ closedBall (z_g q) r_g) ∧
      (∀ k : Fin m, ∀ i : Fin n, F_patch.core (x_t k) ∉ range (C_pd i).disc.core) := by
    have hO_xs : IsOpen ({u : ClosedD2 | (u : Euc 2) ∈ OpenD2} ∩ z_patch ⁻¹' (closedBall z_g0 r_g)ᶜ) :=
      (isOpen_ball.preimage continuous_subtype_val).inter (isClosed_closedBall.isOpen_compl.preimage hz_cont)
    obtain ⟨δ_s, hδs_pos, hBδs⟩ := Metric.isOpen_iff.mp hO_xs ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
      ⟨hxsafe_open, hxsafe_nBg⟩
    let S_pts : Set ClosedD2 := {u : ClosedD2 | dist u.1 x_safe < δ_s}
    have hSpts_inf : S_pts.Infinite := by
      let r_l : ℝ := min (δ_s / 2) ((1 - ‖x_safe‖) / 2)
      have hrl_pos : 0 < r_l := lt_min (by positivity) (by have := mem_ball_zero_iff.mp hxsafe_open; linarith)
      let g_l : Ioo (0 : ℝ) r_l → ClosedD2 := fun t => ⟨x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0],
        mem_closedBall_zero_iff.mpr (by
          have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
          calc ‖x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]‖ ≤ ‖x_safe‖ + t.1 * 1 := by
                simpa [norm_smul, Real.norm_of_nonneg t.2.1.le, hn1] using norm_add_le x_safe (t.1 • WithLp.toLp 2 ![(1 : ℝ), 0])
            _ ≤ 1 := by have := min_le_right (δ_s / 2) ((1 - ‖x_safe‖) / 2); linarith [t.2.2, mem_ball_zero_iff.mp hxsafe_open])⟩
      have hgl_inj : Injective g_l := fun _ _ hEq => Subtype.ext (by
        simpa [g_l] using congrArg (fun u : ClosedD2 => (u.1 - x_safe) 0) hEq)
      have _ : Infinite (Ioo (0 : ℝ) r_l) := (Ioo_infinite hrl_pos).to_subtype
      exact (Set.infinite_range_of_injective hgl_inj).mono (by
        rintro _ ⟨t, rfl⟩; change dist (x_safe + t.1 • WithLp.toLp 2 ![(1 : ℝ), 0]) x_safe < δ_s
        have hn1 : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1.le, hn1, mul_one]
        exact t.2.2.trans_le ((min_le_left _ _).trans (by linarith)))
    let Bad_u : Set ClosedD2 := F_patch.core ⁻¹' (⋃ i : Fin n, range (C_pd i).disc.core ∩ Φ_emb '' r₃.surface.image)
    have hBad_fin : Bad_u.Finite := by
      have hFc_inj : Injective F_patch.core := fun _ _ hEq => (Prod.mk.inj (hF_inj hEq)).1
      exact (Set.finite_iUnion fun i => ((hCpd_done i i.2).2.1.image (C_pd i).disc.core).subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hFc_inj.injOn
    obtain ⟨T_fin, hT_sub, hT_card⟩ := (hSpts_inf.sdiff hBad_fin).exists_subset_card_eq m
    let eT : Fin m ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
    exact ⟨fun k => (eT k).1, fun _ _ h => eT.injective (Subtype.ext h),
      fun k => (hBδs (hT_sub (eT k).2).1).1,
      fun k _ => (hBδs (hT_sub (eT k).2).1).2,
      fun k i hm => (hT_sub (eT k).2).2 (mem_iUnion.mpr ⟨i, hm, hF_in_S (eT k).1⟩)⟩
  obtain ⟨x_t, hxt_inj, hxt_open, hxt_nBg, hxt_nC⟩ := hxt_ex
  -- Protect `Φ_emb '' p1bStep2_towerAboveRoot T` inside `Z_prot'` during Stage B so cores NEVER return above `r₃`!
  let K_abv : Set M := Φ_emb '' p1bStep2_towerAboveRoot T
  have hKabv_cpt : IsCompact K_abv :=
    (p1bStep2_towerAboveRoot_compact T).image_of_continuousOn
      (hΦ_cd.continuousOn.mono (hAbv_sub_T.trans hT_sub))
  let Z_prot2 : Set M := Z_prot ∪ K_abv
  have hKabv_disj_reg : Disjoint K_abv (Φ_emb '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) :=
    hReg_disj_above.symm
  have hZ2_disj_pl : Disjoint (closure Z_prot2)
      (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin 1, closedBall (z_g q) r_g)))) := by
    rw [closure_union, hKabv_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_pl', hKabv_disj_reg.mono_right ?_⟩
    rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩, rfl⟩
    have hsrc := fplus06c2_rem34_sub_chart r₃.surface.sites hz.2
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((r₃.surface.sites.planeInclusion_regularInterior hsrc).mpr (mem_ball_zero_iff.mp hz.1)))
  have hZ2_disj_tor (p : ScaledDisk) (hp : p ∈ r₃.surface.sites.sites) :
      Disjoint (closure Z_prot2)
        (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.torusInclusion p ''
          (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
    rw [closure_union, hKabv_cpt.isClosed.closure_eq, disjoint_union_left]
    refine ⟨hZ_disj_tor p hp, hKabv_disj_reg.mono_right ?_⟩
    rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hsrc : torusParam w ∈ torusChartSource := fun ⟨a, ha, hEq⟩ => hw.2 ⟨a, ha, torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num)))) hw.1 hEq⟩
    have hax : torusParam w ∉ axes := by
      have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
    exact mem_image_of_mem _ (mem_image_of_mem _ ((r₃.surface.sites.torusInclusion_regularInterior hp hsrc).mpr hax))
  -- Slide hits `0, ..., m - 1` inside `U_in` fixing `Z_prot2`!
  have hSlideLoop : ∀ s : ℕ, s ≤ m →
      ∃ C_s : ∀ i : Fin n, SmoothCap4D (b_C i),
        (∀ i, Injective (C_s i).disc.framing) ∧
        Pairwise (fun i₁ i₂ => Disjoint (range (C_s i₁).disc.framing) (range (C_s i₂).disc.framing)) ∧
        (∀ i (p : StandardHandle), (C i).disc.framing p ∉ U_h → (C_s i).disc.framing p = (C i).disc.framing p) ∧
        (∀ i (p : StandardHandle), (C i).disc.framing p ∈ U_h → (C_s i).disc.framing p ∈ U_h) ∧
        (∀ i, ∀ x ∈ Z_prot, x ∈ range (C_s i).disc.framing → x ∈ range (C i).disc.framing) ∧
        (∀ i, Disjoint (range (C_s i).disc.core) K_abv) ∧
        (∀ i, P1BStep2GoodSurfaceHits orient (C_s i) r₃.surface Φ_emb) ∧
        (∀ i (q : Fin 1), Disjoint (range (C_s i).disc.core)
          (Φ_emb '' (r₃.surface.parametrization '' (r₃.surface.sites.planeInclusion '' closedBall (z_g q) r_g)))) ∧
        (∀ (i : Fin n) (u : ClosedD2), (C_s i).disc.core u ∈ Φ_emb '' r₃.surface.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k) ∧
        (∀ k : Fin m, k.1 < s →
          (C_s (own k)).disc.core (x_s k) = F_patch.core (x_t k) ∧
          manifoldTransverseSign4D orient (discCoreMap4D (C_s (own k)).disc) (discCoreMap4D F_patch)
            (x_s k).1 (x_t k).1 ≠ 0) ∧
        (∀ k : Fin m, s ≤ k.1 → ∀ i : Fin n, F_patch.core (x_t k) ∉ range (C_s i).disc.core) := by
    intro s; induction s with
    | zero =>
      intro _
      refine ⟨C_pd, hCpd_inj, hCpd_pw, hCpd_out, hCpd_in, hCpd_Z,
        fun i => (hCpd_done i i.2).1, fun i => (hCpd_done i i.2).2, hCpd_disj_Bg,
        fun i u => ⟨fun hu => ?_, fun ⟨k, h1, h2⟩ => h1 ▸ h2 ▸ hHit_mem k⟩,
        fun _ hk => (Nat.not_lt_zero _ hk).elim, fun k _ i => hxt_nC k i⟩
      · let k : Fin m := eHits.symm ⟨(i, u), hAllHits_fin.mem_toFinset.mpr hu⟩
        exact ⟨k, by simp [k, own], by simp [k, x_s]⟩
    | succ s ih =>
      intro hsle
      obtain ⟨C_s, hCs_inj, hCs_pw, hCs_out, hCs_in, hCs_Z, hCs_abv, hCs_good, hCs_Bg, hCs_hits, hCs_done, hCs_free⟩ :=
        ih (Nat.le_of_succ_le hsle)
      let k₀ : Fin m := ⟨s, hsle⟩
      let i₀ : Fin n := own k₀
      let p_pt : M := (C_s i₀).disc.core (x_s k₀)
      let q_pt : M := F_patch.core (x_t k₀)
      have hp_S : p_pt ∈ Φ_emb '' r₃.surface.image := (hCs_hits i₀ (x_s k₀)).mpr ⟨k₀, rfl, rfl⟩
      obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := (hCs_good i₀).2 (x_s k₀) hp_S
      have hq_eq : q_pt = Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion (z_patch (x_t k₀)))) :=
        (hz_props (x_t k₀)).2
      let K_other : Set M := ⋃ j : {j : Fin n // j ≠ i₀}, range (C_s j.1).disc.core
      have hKoth_cpt : IsCompact K_other := isCompact_iUnion fun j => isCompact_range (C_s j.1).disc.core.continuous
      let X_forb : Set M := (⋃ j : Fin n, range (C_s j).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt}
      have hXforb_fin : X_forb.Finite :=
        (Set.finite_iUnion fun j => ((hCs_good j).1.image (C_s j).disc.core).subset (by
          rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hKoth_S : K_other ∩ Φ_emb '' r₃.surface.image ⊆ X_forb := by
        rintro y ⟨hyK, hyS⟩; rcases mem_iUnion.mp hyK with ⟨⟨j, hjne⟩, hyC⟩
        exact ⟨mem_iUnion.mpr ⟨j, hyC, hyS⟩, fun hEq => disjoint_left.mp (hCs_pw hjne)
          ((C_s j).disc.range_core_subset hyC) ((C_s i₀).disc.range_core_subset (hEq ▸ ⟨x_s k₀, rfl⟩))⟩
      have hOther_X : (range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt} ⊆ X_forb :=
        fun _ ⟨hy, hne⟩ => ⟨mem_iUnion.mpr ⟨i₀, hy⟩, hne⟩
      have hp_nX : p_pt ∉ X_forb := fun h => h.2 rfl
      have hq_nX : q_pt ∉ X_forb := fun h => by
        rcases mem_iUnion.mp h.1 with ⟨j, hjC, _⟩; exact hCs_free k₀ le_rfl j hjC
      have hGen_i0 : P1BStep2GenericCap orient (C_s i₀) := fplus06c2_genericCap_of_injective orient (C_s i₀) (hCs_inj i₀)
      have hC_pt : discCoreMap4D (C_s i₀).disc (x_s k₀).1 = p_pt := discCoreMap4D_eq_core _ _
      have hStep_ex : ∃ (Φ : SmoothDiffeo4D M) (O_X O_other : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧ IsOpen O_other ∧ K_other ⊆ O_other ∧
          (∀ x ∉ U_in, Φ x = x) ∧ (∀ x ∈ Z_prot2, Φ x = x) ∧
          (∀ x ∈ O_X, Φ x = x) ∧ (∀ x ∈ O_other, Φ x = x) ∧
          Φ p_pt = q_pt ∧
          (Φ '' range (C_s i₀).disc.core) ∩ Φ_emb '' r₃.surface.image =
            ((range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt}) ∪ {q_pt} ∧
          p1bStep2_surfaceOrientedSign4D orient r₃.surface Φ_emb (fun u => Φ (discCoreMap4D (C_s i₀).disc u))
            (x_s k₀).1 (r₃.surface.sites.planeInclusion (z_patch (x_t k₀))) ≠ 0 := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)),
            r₃.surface.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          have hz₀_nBg : ∀ q : Fin 1, z₀ ∉ closedBall (z_g q) r_g := fun q hm =>
            disjoint_left.mp (hCs_Bg i₀ q) ⟨x_s k₀, rfl⟩
              ⟨r₃.surface.parametrization x₀, ⟨r₃.surface.sites.planeInclusion z₀, ⟨z₀, hm, rfl⟩, hz₀_eq.symm ▸ rfl⟩, hx₀_eq⟩
          have hp_z0 : Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z₀)) = p_pt := by rw [hz₀_eq, hx₀_eq]
          obtain ⟨Φ, C_1, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
              hΦp, hCo_eq, hCo_pt, hHit, hsign⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient (C_s i₀) r₃.surface hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hz₀_b (hz_props (x_t k₀)).1.1 hz₀_r
              (fplus06c2_rem2_sub_rem34 _ (hz_props (x_t k₀)).1.2) hz₀_nBg (hxt_nBg k₀)
              hUin_open hImg_Uin hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
              (hK_Z.trans subset_union_left) hXforb_fin hKoth_cpt hKoth_S
              hZ2_disj_pl (hp_z0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩) (hp_z0.symm ▸ hOther_X)
              (hp_z0.symm ▸ hp_nX) (hq_eq ▸ hq_nX) hGen_i0
          refine ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z, hΦ_OX, hΦ_Ooth,
            by rwa [hp_z0, ← hq_eq] at hΦp, by rw [← hCo_eq, hHit, hp_z0, ← hq_eq], ?_⟩
          have hs := hsign (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_z0.symm)
          rw [show (fun u => Φ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C_1.disc from (funext hCo_pt).symm,
            hs, hz₀_eq]; exact hx₀_sgn
        · have htor : ∃ p ∈ r₃.surface.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              r₃.surface.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases r₃.surface.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (r₃.surface.sites.planeInclusion_mem_interior_iff (r₃.surface.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [r₃.surface.sites.remainingPlane_iff]; intro q hq hm
                linarith [r₃.surface.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes := (r₃.surface.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              obtain ⟨w₀, hw₀, rfl⟩ := (puncturedTorus_openUnitSquare.symm ▸ ⟨ht, ht_nax⟩ : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk))
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
          have hp_w0 : Φ_emb (r₃.surface.parametrization (r₃.surface.sites.torusInclusion p (torusParam w₀))) = p_pt := by rw [hw₀_eq, hx₀_eq]
          have hpq_ne : p_pt ≠ q_pt := fun hEq => hCs_free k₀ le_rfl i₀ (by change q_pt ∈ _; rw [← hEq]; exact ⟨x_s k₀, rfl⟩)
          obtain ⟨θ₀, Φ₁, C₁, O_X1, O_o1, hθ₀_u, hmid_nX1, hOX1_o, hX1_OX1, hOo1_o, hKo1_O,
              hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁_Oo1, hΦ₁p, hCo₁, hCo₁_pt, hHit₁, hsign₁⟩ :=
            fplus06c2_slide_torus_to_seam_avoiding_compact orient (C_s i₀) r₃.surface hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              hp hw₀.1 hw₀.2 hUin_open hImg_Uin hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
              (hK_Z.trans subset_union_left) (hXforb_fin.union (finite_singleton q_pt)) hKoth_cpt
              (hKoth_S.trans subset_union_left) (hZ2_disj_tor p hp)
              (hp_w0.symm ▸ ⟨⟨x_s k₀, rfl⟩, hp_S⟩) (hp_w0.symm ▸ hOther_X.trans subset_union_left)
              (hp_w0.symm ▸ fun h => h.elim hp_nX hpq_ne) hGen_i0
          let z_mid : ℂ := p.parametrize θ₀
          let mid_pt : M := Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_mid))
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (r₃.surface.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_u)))
          have hzmid_r : z_mid ∈ r₃.surface.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := r₃.surface.sites.circle_mem_puncturedDisk hp hθ₀_u
            rw [r₃.surface.sites.remainingPlane_iff]; intro q hq hm
            linarith [r₃.surface.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          have hzmid_nBg : ∀ q : Fin 1, z_mid ∉ closedBall (z_g q) r_g := fun q hm =>
            r₃.surface.sites.remainingPlane_iff.mp (hBg_sub hm).2 p hp (by
              rw [ScaledDisk.op_parametrize]; exact closedDisk_mem.mpr (by rw [mem_unitCircleSet.mp hθ₀_u]; norm_num))
          have hOther₁ : (range C₁.disc.core ∩ Φ_emb '' r₃.surface.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩; exact hOther_X (hp_w0 ▸ hy); exact (hne rfl).elim
          have hGen₁ : P1BStep2GenericCap orient C₁ := by
            have hC1_core_inj : Injective C₁.disc.core := fun u v hEq => by
              have hpt (a : ClosedD2) : C₁.disc.core a = Φ₁ ((C_s i₀).disc.core a) := by
                rw [← discCoreMap4D_eq_core C₁.disc a, hCo₁_pt a.1, discCoreMap4D_eq_core]
              have hEq' : Φ₁ ((C_s i₀).disc.core u) = Φ₁ ((C_s i₀).disc.core v) := by
                rw [← hpt u, ← hpt v]; exact hEq
              exact congrArg Prod.fst (hCs_inj i₀ (Φ₁.injective hEq'))
            refine ⟨fun u hu v hv hne hEq => ?_, fun u hu v hv hne hEq => ?_, fun u hu v hv _ _ h12 _ => ?_, ?_⟩
            · exfalso
              exact hne (congrArg Subtype.val (hC1_core_inj
                (show C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ by
                  rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)))
            · exfalso
              exact hne (congrArg Subtype.val (hC1_core_inj
                (show C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ by
                  rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq)))
            · left
              exact congrArg Subtype.val (hC1_core_inj
                (show C₁.disc.core ⟨u, hu⟩ = C₁.disc.core ⟨v, hv⟩ by
                  rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h12))
            · suffices hE : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2} = ∅ by rw [hE]; exact finite_empty
              ext q; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]; intro hne hEq; exact hne (hC1_core_inj hEq)
          obtain ⟨Φ₂, C₂, O_X2, O_o2, hOX2_o, hX2_OX2, hOo2_o, hKo2_O,
              hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂_Oo2, hΦ₂p, hCo₂, hCo₂_pt, hHit₂, hsign₂⟩ :=
            fplus06c2_slide_plane_avoiding_compact_and_balls orient C₁ r₃.surface hW_open hΦ_cd hΦ_inj hΦ_reg hImg_sub
              z_g hrg_pos hBg_rem34 hBg_pw hzmid_b (hz_props (x_t k₀)).1.1 hzmid_r
              (fplus06c2_rem2_sub_rem34 _ (hz_props (x_t k₀)).1.2) hzmid_nBg (hxt_nBg k₀)
              hUin_open hImg_Uin hObdy_open (hObdy_sub i₀) (hObdy_Z.trans subset_union_left)
              (hK_Z.trans subset_union_left) hXforb_fin hKoth_cpt hKoth_S
              hZ2_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hq_eq ▸ hq_nX) hGen₁
          refine ⟨Φ₁.trans Φ₂, O_X1 ∩ O_X2, O_o1 ∩ O_o2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX2_OX2, hOo1_o.inter hOo2_o, subset_inter hKo1_O hKo2_O,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Oo1 x hx.1, hΦ₂_Oo2 x hx.2],
            by change Φ₂ (Φ₁ p_pt) = q_pt; rw [← hp_w0, hΦ₁p, hΦ₂p, ← hq_eq], ?_, ?_⟩
          · have hIm : (Φ₁.trans Φ₂) '' range (C_s i₀).disc.core = range C₂.disc.core := by rw [hCo₂, hCo₁, ← image_comp]; rfl
            rw [hIm, hHit₂, hHit₁, hp_w0, ← hq_eq]
            ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl); exact Or.inl ⟨hy, hnp⟩; exact (hnm rfl).elim; exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · exact Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (h ▸ hOther_X ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · have hC2_eq : (fun u => (Φ₁.trans Φ₂) (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc := by
              funext u; change Φ₂ (Φ₁ (discCoreMap4D (C_s i₀).disc u)) = discCoreMap4D C₂.disc u; rw [hCo₂_pt u, hCo₁_pt u]
            have hC1_pt : discCoreMap4D C₁.disc (x_s k₀).1 = mid_pt := by rw [hCo₁_pt, hC_pt, ← hp_w0, hΦ₁p]
            rw [hC2_eq, hsign₂ (x_s k₀).1 (x_s k₀).2 hC1_pt, hsign₁ (x_s k₀).1 (x_s k₀).2 (hC_pt.trans hp_w0.symm), hw₀_eq]
            exact hx₀_sgn
      obtain ⟨Φ, O_X, O_other, hOX_o, hX_OX, hOoth_o, hKoth_O, hΦ_out, hΦ_Z2, hΦ_OX, hΦ_Ooth,
          hΦp, hHit_i0, hSgn_i0⟩ := hStep_ex
      have hΦ_Z : ∀ x ∈ Z_prot, Φ x = x := fun x hx => hΦ_Z2 x (Or.inl hx)
      have hΦ_abv : ∀ x ∈ K_abv, Φ x = x := fun x hx => hΦ_Z2 x (Or.inr hx)
      have hΦ_fix_all (i : Fin n) (p : attachingRegion) : Φ ((b_C i).map p) = (b_C i).map p :=
        hΦ_Z _ (hObdy_Z (hObdy_sub i ⟨p, rfl⟩))
      have hΦ_K_all (i : Fin n) : Disjoint (Φ '' range (C_s i).disc.framing) K_obs := by
        rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ hK
        exact disjoint_left.mp (C_s i).disc.disjoint_K hx ((Φ.injective (hΦ_Z (Φ x) (hK_Z hK))) ▸ hK)
      let C_next : ∀ i : Fin n, SmoothCap4D (b_C i) := fun i => (C_s i).mapDiffeoRel Φ (hΦ_K_all i) (hΦ_fix_all i)
      have hCnext_fr (i : Fin n) : range (C_next i).disc.framing = Φ '' range (C_s i).disc.framing :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).1
      have hCnext_core (i : Fin n) : range (C_next i).disc.core = Φ '' range (C_s i).disc.core :=
        ((C_s i).mapDiffeoRel_image_eq Φ (hΦ_K_all i) (hΦ_fix_all i)).2
      have hCnext_other_core (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          (C_next i).disc.core u = (C_s i).disc.core u :=
        hΦ_Ooth _ (hKoth_O (mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_other_ev (i : Fin n) (hne : i ≠ i₀) (u : ClosedD2) :
          discCoreMap4D (C_next i).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i).disc :=
        p1bStep2_diffeo_ev_eq_at (C_s i) Φ hOoth_o hΦ_Ooth (hKoth_O (mem_iUnion.mpr ⟨⟨i, hne⟩, ⟨u, rfl⟩⟩))
      have hCnext_i0_other_pt (u : ClosedD2) (hu_ne : u ≠ x_s k₀) (huS : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image) :
          (C_next i₀).disc.core u = (C_s i₀).disc.core u ∧
          discCoreMap4D (C_next i₀).disc =ᶠ[𝓝 u.1] discCoreMap4D (C_s i₀).disc := by
        have hne_pt : (C_s i₀).disc.core u ≠ p_pt := fun hEq => hu_ne (congrArg Prod.fst (hCs_inj i₀ hEq))
        have hmemX : (C_s i₀).disc.core u ∈ O_X := hX_OX (hOther_X ⟨⟨⟨u, rfl⟩, huS⟩, hne_pt⟩)
        exact ⟨hΦ_OX _ hmemX, p1bStep2_diffeo_ev_eq_at (C_s i₀) Φ hOX_o hΦ_OX hmemX⟩
      have hCnext_hits : ∀ (i : Fin n) (u : ClosedD2),
          (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image ↔ ∃ k : Fin m, own k = i ∧ u = x_s k := by
        intro i u; by_cases hi : i = i₀
        · subst hi; constructor
          · intro huS
            have hm : (C_next i₀).disc.core u ∈ ((range (C_s i₀).disc.core ∩ Φ_emb '' r₃.surface.image) \ {p_pt}) ∪ {q_pt} := by
              rw [← hHit_i0, ← hCnext_core i₀]; exact ⟨⟨u, rfl⟩, huS⟩
            rcases hm with ⟨⟨⟨v, hvEq⟩, hvS⟩, hv_ne⟩ | hEq_q
            · have hvS' : (C_s i₀).disc.core v ∈ Φ_emb '' r₃.surface.image := hvEq.symm ▸ hvS
              have hv_eq : Φ ((C_s i₀).disc.core v) = (C_s i₀).disc.core v :=
                hΦ_OX _ (hX_OX (hOther_X ⟨⟨⟨v, rfl⟩, hvS'⟩, hvEq.symm ▸ hv_ne⟩))
              have huv : u = v := congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hvEq.symm.trans hv_eq.symm)))
              exact (hCs_hits i₀ u).mp (huv ▸ hvS')
            · exact ⟨k₀, rfl, congrArg Prod.fst (hCs_inj i₀ (Φ.injective (hEq_q.trans hΦp.symm)))⟩
          · rintro ⟨k, hk_own, rfl⟩
            by_cases hk : k = k₀
            · subst hk; change Φ ((C_s i₀).disc.core (x_s k₀)) ∈ _; rw [hΦp]; exact hF_in_S (x_t k₀)
            · have hu_ne : x_s k ≠ x_s k₀ := fun h => hk (hHit_inj (Prod.ext hk_own h))
              have huS : (C_s i₀).disc.core (x_s k) ∈ Φ_emb '' r₃.surface.image := (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
              rw [(hCnext_i0_other_pt (x_s k) hu_ne huS).1]; exact huS
        · rw [hCnext_other_core i hi u]; exact hCs_hits i u
      have hΦ_maps_Uh (x : M) (hx : x ∈ U_h) : Φ x ∈ U_h := by
        by_cases h1 : x ∈ U_in
        · by_contra hnout
          exact hnout (hUin_sub_Uh ((Φ.injective (hΦ_out (Φ x) fun hm => hnout (hUin_sub_Uh hm))).symm ▸ h1))
        · rw [hΦ_out x h1]; exact hx
      refine ⟨C_next, fun i => fplus06c2_mapDiffeoRel_injective (C_s i) (hCs_inj i) Φ _ _,
        fun i₁ i₂ hne => by
          dsimp only; rw [hCnext_fr i₁, hCnext_fr i₂, disjoint_left]
          rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hEq⟩; exact disjoint_left.mp (hCs_pw hne) ha (Φ.injective hEq ▸ hb),
        fun i p hp => by
          change Φ ((C_s i).disc.framing p) = (C i).disc.framing p
          rw [hCs_out i p hp]; exact hΦ_out _ fun hm => hp (hUin_sub_Uh hm),
        fun i p hp => hΦ_maps_Uh _ (hCs_in i p hp),
        fun i x hxZ hxN => by
          rw [hCnext_fr i] at hxN; rcases hxN with ⟨y, hy, hyEq⟩
          exact hCs_Z i x hxZ ((Φ.injective (hyEq.trans (hΦ_Z x hxZ).symm)) ▸ hy),
        fun i => by
          rw [hCnext_core i, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyA
          exact disjoint_left.mp (hCs_abv i) hyC ((Φ.injective (hΦ_abv (Φ y) hyA)) ▸ hyA),
        fun i => ?_, fun i q => ?_, hCnext_hits, fun k hk => ?_, fun k hk i hmem => ?_⟩
      · have hFin : {u : ClosedD2 | (C_next i).disc.core u ∈ Φ_emb '' r₃.surface.image}.Finite :=
          (Set.finite_range x_s).subset fun u hu => by rcases (hCnext_hits i u).mp hu with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
        refine ⟨hFin, fun u hu => ?_⟩
        by_cases hi : i = i₀
        · subst hi; by_cases hu0 : u = x_s k₀
          · subst hu0
            have hzt_reg : r₃.surface.sites.planeInclusion (z_patch (x_t k₀)) ∈ r₃.surface.sites.regularInterior := by
              have hz := (hz_props (x_t k₀)).1
              exact (r₃.surface.sites.planeInclusion_regularInterior
                (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz.2))).mpr (mem_ball_zero_iff.mp hz.1)
            refine ⟨((hCs_good i₀).2 (x_s k₀) hp_S).1, fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)),
              r₃.surface.sites.planeInclusion (z_patch (x_t k₀)), hzt_reg, hq_eq.symm.trans hΦp.symm, hSgn_i0⟩
          · have huS : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp hu with ⟨k, hk_own, rfl⟩; exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i₀).2 u huS
            have hloc := hCnext_i0_other_pt u hu0 huS
            refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i₀ (Φ.injective hv)), x, hx_reg, hx_eq.trans hloc.1.symm, ?_⟩
            rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x hloc.2]
        · have huS : (C_s i).disc.core u ∈ Φ_emb '' r₃.surface.image := by rwa [← hCnext_other_core i hi u]
          obtain ⟨huO, _, x, hx_reg, hx_eq, hx_sgn⟩ := (hCs_good i).2 u huS
          refine ⟨huO, fun v hv => congrArg Prod.fst (hCs_inj i (Φ.injective hv)),
            x, hx_reg, hx_eq.trans (hCnext_other_core i hi u).symm, ?_⟩
          rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen orient r₃.surface Φ_emb x (hCnext_other_ev i hi u)]
      · rw [disjoint_left]; rintro _ ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        by_cases hi : i = i₀
        · subst hi
          have hz_surf : r₃.surface.sites.planeInclusion z ∈ r₃.surface.sites.surface :=
            (r₃.surface.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart _ (hBg_rem34 q hzB).2)).mpr
              (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (hBg_sub hzB).1).le)
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := hEq ▸ mem_image_of_mem _ (mem_image_of_mem _ hz_surf)
          by_cases hu0 : u = x_s k₀
          · subst hu0
            have hEq' : (C_next i₀).disc.core (x_s k₀) =
                Φ_emb (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z)) := hEq.symm
            change Φ ((C_s i₀).disc.core (x_s k₀)) = _ at hEq'; rw [hΦp, hq_eq] at hEq'
            have hz_t := (hz_props (x_t k₀)).1
            have hzt_s : r₃.surface.sites.planeInclusion (z_patch (x_t k₀)) ∈ r₃.surface.sites.surface :=
              (r₃.surface.sites.planeInclusion_mem_surface_iff (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz_t.2))).mpr
                (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz_t.1).le)
            have hzz := r₃.surface.sites.diffeoOn_planeInclusion.injOn
              (fplus06c2_rem34_sub_chart _ (hBg_rem34 q hzB).2)
              (fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ hz_t.2))
              (r₃.surface.embeddingOn_parametrization.injOn hz_surf hzt_s
                (hΦ_inj (hImg_sub (mem_image_of_mem _ hz_surf)) (hImg_sub (mem_image_of_mem _ hzt_s)) hEq'.symm))
            exact hxt_nBg k₀ q (hzz ▸ hzB)
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k, hk_own, rfl⟩; exact (hCs_hits i₀ (x_s k)).mpr ⟨k, hk_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at hEq
            exact disjoint_left.mp (hCs_Bg i₀ q) ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
        · rw [hCnext_other_core i hi u] at hEq
          exact disjoint_left.mp (hCs_Bg i q) ⟨u, rfl⟩ ⟨_, ⟨_, ⟨z, hzB, rfl⟩, rfl⟩, hEq⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val h)
          obtain ⟨hOld_eq, hOld_sgn⟩ := hCs_done k hlt
          by_cases hown : own k = i₀
          · have hxs_ne : x_s k ≠ x_s k₀ := fun h => hk_ne (hHit_inj (Prod.ext hown h))
            have hloc := hCnext_i0_other_pt (x_s k) hxs_ne (by rw [← hown]; exact (hCs_hits (own k) (x_s k)).mpr ⟨k, rfl, rfl⟩)
            refine ⟨by rw [hown, hloc.1, ← hown]; exact hOld_eq, ?_⟩
            have hEqSign : manifoldTransverseSign4D orient (discCoreMap4D (C_next (own k)).disc)
                (discCoreMap4D F_patch) (x_s k).1 (x_t k).1 =
                manifoldTransverseSign4D orient (discCoreMap4D (C_s (own k)).disc)
                  (discCoreMap4D F_patch) (x_s k).1 (x_t k).1 := by
              rw [hown]
              exact p1bStep2_manifoldTransverseSign4D_congr_nhds orient hloc.2 EventuallyEq.rfl
            rw [hEqSign]
            exact hOld_sgn
          · refine ⟨by rw [hCnext_other_core (own k) hown (x_s k)]; exact hOld_eq, ?_⟩
            rw [p1bStep2_manifoldTransverseSign4D_congr_nhds orient (hCnext_other_ev (own k) hown (x_s k)) EventuallyEq.rfl]
            exact hOld_sgn
        · have hk_eq : k = k₀ := Fin.ext heq; subst hk_eq
          have hEq_k0 : (C_next i₀).disc.core (x_s k₀) = q_pt := hΦp
          have hEq_map : discCoreMap4D (C_next i₀).disc (x_s k₀).1 = discCoreMap4D F_patch (x_t k₀).1 := by
            rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_k0
          refine ⟨hEq_k0, hF_transv_of_plane (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 (x_t k₀).1 (hxt_open k₀) hEq_map ?_⟩
          have hsrc := fplus06c2_rem34_sub_chart _ (fplus06c2_rem2_sub_rem34 _ (hz_props (x_t k₀)).1.2)
          rw [← p1bStep2_surfaceOrientedSign4D_plane orient r₃.surface Φ_emb (discCoreMap4D (C_next i₀).disc) (x_s k₀).1 hsrc]
          exact hSgn_i0
      · have hk_ne : k ≠ k₀ := fun h => (Nat.ne_of_lt hk) (congrArg Fin.val h.symm)
        rcases hmem with ⟨u, huEq⟩
        by_cases hi : i = i₀
        · subst hi
          have huS : (C_next i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := huEq.symm ▸ hF_in_S (x_t k)
          by_cases hu0 : u = x_s k₀
          · subst hu0; change Φ ((C_s i₀).disc.core (x_s k₀)) = _ at huEq; rw [hΦp] at huEq
            exact hk_ne (hxt_inj (congrArg Prod.fst (hF_inj huEq.symm)))
          · have huS_old : (C_s i₀).disc.core u ∈ Φ_emb '' r₃.surface.image := by
              rcases (hCnext_hits i₀ u).mp huS with ⟨k', hk'_own, rfl⟩; exact (hCs_hits i₀ (x_s k')).mpr ⟨k', hk'_own, rfl⟩
            rw [(hCnext_i0_other_pt u hu0 huS_old).1] at huEq
            exact hCs_free k (Nat.le_of_succ_le hk) i₀ ⟨u, huEq⟩
        · rw [hCnext_other_core i hi u] at huEq; exact hCs_free k (Nat.le_of_succ_le hk) i ⟨u, huEq⟩
  obtain ⟨C_loc, hCloc_inj, hCloc_pw, hCloc_out, hCloc_in, hCloc_Z, hCloc_abv, hCloc_good, _, hCloc_hits, hCloc_done, _⟩ :=
    hSlideLoop m le_rfl
  refine ⟨C_loc, hCloc_inj, hCloc_pw, hCloc_out, hCloc_in, hCloc_Z, hCloc_abv, hCloc_good,
    fun i x hx => ?_, fun i x u hu hEq => ?_⟩
  · rcases (hCloc_hits i x).mp hx with ⟨k, rfl, rfl⟩
    exact ⟨(x_t k).1, hxt_open k, (discCoreMap4D_eq_core F_patch (x_t k)).trans (hCloc_done k k.2).1.symm⟩
  · let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
    have hEq' : discCoreMap4D (C_loc i).disc x.1 = discCoreMap4D F_patch uC.1 := hEq
    have hxS : (C_loc i).disc.core x ∈ Φ_emb '' r₃.surface.image := by
      have h1 : (C_loc i).disc.core x = F_patch.core uC := by
        rw [← discCoreMap4D_eq_core (C_loc i).disc x, hEq', discCoreMap4D_eq_core F_patch uC]
      rw [h1]; exact hF_in_S uC
    rcases (hCloc_hits i x).mp hxS with ⟨k, rfl, rfl⟩
    have hu_eq : u = (x_t k).1 := by
      have h1 : F_patch.core uC = F_patch.core (x_t k) := by
        rw [← discCoreMap4D_eq_core F_patch uC, ← hEq', discCoreMap4D_eq_core (C_loc (own k)).disc (x_s k)]
        exact (hCloc_done k k.2).1
      exact congrArg Subtype.val (congrArg Prod.fst (hF_inj h1))
    subst hu_eq
    have hEq_map : discCoreMap4D (C_loc (own k)).disc (x_s k).1 = discCoreMap4D F_patch (x_t k).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hCloc_done k k.2).1
    exact ((manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq_map).mp (hCloc_done k k.2).2) hEq

end SingleHandleLocalPushAndSlide

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.m2_04d1a_build_handlePrep
#print axioms Poincare4DModern.Core.m2_04d1a_embeddedCap_genPos_in_open
#print axioms Poincare4DModern.Core.m2_04d1a_singleHandle_pushDown_and_slide
