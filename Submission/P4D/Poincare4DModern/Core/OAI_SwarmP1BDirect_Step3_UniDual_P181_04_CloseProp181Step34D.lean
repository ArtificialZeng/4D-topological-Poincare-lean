import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B2_HandleDualFactory4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_03A1_PushDownToStage34D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_03A2_Stage3ClearWithSlots4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_03B_NegGenPosAndRooms4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 (Prop. 18.1 Step 3) — Part 4: End-to-End Closure
(`OAI_SwarmP1BDirect_Step3_UniDual_P181_04_CloseProp181Step34D`)

Unconditionally proves **literal BKKPR Proposition 18.1 Step 3**
(`P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate` in
`OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D`):

Given `P2 : P1BStep3Prop181Step2Data D H5`:
1. Calls `p1bStep3_p181_prepare_negGenPos_and_handleRooms P2` (`03B`) to obtain boundary-shrunk
   `(+)`-side height-2 gropes `G7_pos_sh`, globally transverse triple-point-free `(-)`-side caps
   `G7_neg_gp` inside `(12, 40)`, globally pairwise-disjoint open handle rooms `Ω_pkg h ⊆ (3, 10)`
   avoiding `OG.obstacleWExt`, foreign `baseCarrier`, `p181OtherMinusH2 P2 h`, and ALL `G7_neg_gp`,
   an injective enumeration `enum : P181NegIdx P2 → ℕ`, and exact per-handle colliding-pair counts
   `M_h h` with bijections `ePair h`.
2. For each handle `h : P181HandleIdx P2`, invokes `p1bStep3_p181_build_handle_Fplus_and_slots`
   (`02B2`) with `Z_bad := ∅` and `M_slots := M_h h`, yielding:
   - globally pairwise core-disjoint balanced `(+)`-side Level-7 caps `F7_pos` inside `(3, 10)`,
     disjoint from `T6₂.baseCarrier`, `OG.obstacleWExt`, ALL `G7_neg_gp`, and ALL dual slots;
   - `M_h h` strictly pairwise-disjoint height-2 dual slots `slots₀ h` inside `Ω_pkg h` with
     distinct Stage-3 planar centers.
3. Executes ONE deterministic `Nat.rec` single pass over `n : ℕ`, maintaining `(F_neg, slots)` with
   zero sequential hop blowup (`(36, 120) ≤ (48, 499)`): at `n = enum a`, clears `F_neg a` off each
   colliding `b` (`enum a < enum b`) via `p1bStep3_p181_pushOff_and_pushDown_to_stage3` (`03A1`)
   followed by `p1bStep3_p181_stage3_clear_hits_with_slots` (`03A2`) using the unique private slot
   `ePair h_b (a, b)` while shrinking all remaining live slots on `h_b` in place!
4. Merges `F7_pos` (`(3, 10)`) and stabilized `F7_neg` (`(36, 120)`) on `T6' := P2.T6₂` to emit
   `P1BStep3Prop181Step3Data D H5` and close `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate`!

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

/-! ## Section 1 — Compact Complement of Stage-3 Regular Interior Inside `T6.baseCarrier` -/

section BaseMinusRegInt

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Closed subset of `T6.baseCarrier` covering `T6.baseCarrier \ T6.Φ '' (r₃.parametrization '' r₃.regularInterior)`
while remaining 100% disjoint from `T6.Φ '' (r₃.parametrization '' r₃.regularInterior)` AND from every
height-2 handle slot on `(i₁, i₂)`! -/
private def p181BaseMinusRegInt {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set M :=
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  let r₃ := dec.r₃ i₁ i₂
  uniDual_baseRest T6 dec i₁ i₂ ∪
  T6.Φ '' (dec.h₂ i₁ i₂d).support ∪
  T6.Φ '' (dec.r₂ i₁).surface.image ∪
  T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)

private lemma p181BaseMinusRegInt_props {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hColL : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support)) :
    let r₃ := dec.r₃ i₁ i₂
    IsClosed (p181BaseMinusRegInt T6 dec i₁ i₂) ∧
    T6.baseCarrier \ T6.Φ '' r₃.surface.image ⊆ p181BaseMinusRegInt T6 dec i₁ i₂ ∧
    Disjoint (p181BaseMinusRegInt T6 dec i₁ i₂)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
  intro r₃
  let i₂d := p1bStep3_dualStage2Outlet dec i₂
  have hi₂_ne : i₂d ≠ i₂ := fun h =>
    p1bStep3_swapFactor_ne i₂.1.2 (congrArg (fun o : (dec.r₂ i₁).Outlet => o.1.2) h)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach r₃ (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  have hh1_sub : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  have hh1_W : (dec.h₁ i₁).support ⊆ T6.W := hh1_sub.trans (subset_union_left.trans T6.base_sub)
  have hh2d_sub : (dec.h₂ i₁ i₂d).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂d
  have hh2_sub : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset (dec.h₂ i₁) i₂
  have hr₂_sub : (dec.r₂ i₁).surface.image ⊆ (dec.h₁ i₁).support :=
    (dec.r₂ i₁).body.trans (congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.stage _)
  have hr₃_sub_h2 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
  have hax_sub : r₃.surface.parametrization '' r₃.surface.sites.axisCircles ⊆ r₃.surface.image :=
    image_mono (r₃.surface.sites.axisCircles_subset_interior.trans fun _ h => h.1)
  obtain ⟨hRest_cl, _, _, hBase_part⟩ := uniDual_baseRest_props T6 dec i₁ i₂ hColL
  -- Closedness:
  have hCl : IsClosed (p181BaseMinusRegInt T6 dec i₁ i₂) := by
    have h1 : IsClosed (T6.Φ '' (dec.h₂ i₁ i₂d).support) :=
      ((dec.h₂ i₁ i₂d).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono (hh2d_sub.trans hh1_W))).isClosed
    have h2 : IsClosed (T6.Φ '' (dec.r₂ i₁).surface.image) :=
      ((dec.r₂ i₁).surface.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono (hr₂_sub.trans hh1_W))).isClosed
    have h3 : IsClosed (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)) := by
      have hc : IsCompact (r₃.surface.parametrization '' r₃.surface.sites.axisCircles) :=
        r₃.surface.sites.isCompact_axisCircles.image_of_continuousOn
          (r₃.surface.continuousOn_parametrization.mono
            (r₃.surface.sites.axisCircles_subset_interior.trans fun _ h => h.1))
      exact (hc.image_of_continuousOn (T6.smooth.continuousOn.mono ((hax_sub.trans hr₃_sub_h2).trans hh2_sub |>.trans hh1_W))).isClosed
    exact ((hRest_cl.union h1).union h2).union h3
  -- Cover `T6.baseCarrier \ T6.Φ '' r₃.surface.image`:
  have hCov : T6.baseCarrier \ T6.Φ '' r₃.surface.image ⊆ p181BaseMinusRegInt T6 dec i₁ i₂ := by
    intro y ⟨hyB, hyn3⟩
    rcases hBase_part hyB with ((hR | h2d) | hr2) | hr3
    · exact Or.inl (Or.inl (Or.inl hR))
    · exact Or.inl (Or.inl (Or.inr h2d))
    · exact Or.inl (Or.inr hr2)
    · exact (hyn3 hr3).elim
  -- Disjointness from `T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)`:
  have hReg_int3 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ r₃.interiorSupport := by
    rintro _ ⟨s, hs, rfl⟩
    refine Or.inl ⟨⟨s, hs.1.1, rfl⟩, fun hb => ?_⟩
    rcases hb with ⟨w, hw, hEq⟩
    rcases attachingCircle_iff.mp hw with ⟨hw1, hw2⟩
    have hEq' : r₃.surface.parametrization (r₃.surface.sites.planeInclusion w.1) = r₃.surface.parametrization s := by
      have h0 : r₃.surface.chart (r₃.surface.sites.planeInclusion w.1, w.2) = _ := hEq; rwa [hw2] at h0
    have hw_s : w.1 ∈ r₃.surface.sites.puncturedDisk :=
      ⟨mem_closedUnitDisk_iff.mpr hw1.le, by
        rw [HandleSites.puncturedPlane, r₃.surface.sites.remainingPlane_iff]
        intro q hq hmem
        have hdd : w.1 ∈ q.doubleDisk :=
          ScaledDisk.mem_image_iff.mpr (closedDisk_mem.mpr (by linarith [mem_ball_zero_iff.mp hmem]))
        linarith [r₃.surface.sites.norm_lt_one_on_doubleDisk hq hdd]⟩
    have hs_eq := r₃.surface.embeddingOn_parametrization.injOn
      (r₃.surface.sites.plane_mem_surface hw_s) hs.1.1 hEq'
    rw [← hs_eq] at hs
    have hlt := (r₃.surface.sites.planeInclusion_mem_interior_iff
      (r₃.surface.sites.puncturedDisk_subset_chart hw_s)).mp hs.1
    linarith
  have hReg_int2 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ (dec.h₂ i₁ i₂).interiorSupport := by
    rw [dec.eq₃ i₁ i₂]; exact hReg_int3.trans (Tower.stageInterior_subset _)
  have hReg_int1 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ (dec.h₁ i₁).interiorSupport := by
    intro x hx
    rw [dec.eq₂ i₁]
    refine ⟨Tower.child_subset (dec.h₂ i₁) i₂ (hReg_int2 hx).1, fun hb => ?_⟩
    exact (hReg_int2 hx).2 ((ha₂.contact i₂) ▸ ⟨subset_union_left ((dec.r₂ i₁).surface.attachingBoundary_subset_image hb), (hReg_int2 hx).1⟩)
  have hReg_sub_r3 : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ r₃.surface.image :=
    image_mono (by exact fun _ hs => hs.1.1)
  have hReg_W : r₃.surface.parametrization '' r₃.surface.sites.regularInterior ⊆ T6.W :=
    ((hReg_sub_r3.trans hr₃_sub_h2).trans hh2_sub).trans hh1_W
  have hDisj : Disjoint (p181BaseMinusRegInt T6 dec i₁ i₂)
      (T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior)) := by
    refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_) ?_
    · -- `uniDual_baseRest`
      refine Disjoint.union_left ?_ ?_
      · exact (hColL.mono_left (fun _ h => h.elim Or.inr Or.inl)).mono_right
          (image_mono ((hReg_sub_r3.trans hr₃_sub_h2).trans hh2_sub))
      · rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
        have hxW : x ∈ T6.W := by
          refine T6.base_sub (Or.inl ?_)
          rw [dec.eq₁]
          rcases hx with ((hr1 | hh1) | hh2) | hh3
          · exact Tower.stage _ hr1
          · rcases mem_iUnion₂.mp hh1 with ⟨i₁', _, h⟩; exact Tower.child_subset _ i₁' h
          · rcases mem_iUnion₂.mp hh2 with ⟨i₂', _, h⟩
            exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset _ i₂' h)
          · rcases mem_iUnion.mp hh3 with ⟨i₃, h⟩
            exact Tower.child_subset dec.h₁ i₁ (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂ (dec.eq₃ i₁ i₂ ▸ Tower.child_subset _ i₃ h))
        have hxy : x = y := T6.injective hxW (hReg_W hy) hEq.symm
        subst hxy
        rcases hx with ((hr1 | hh1) | hh2) | hh3
        · exact Set.disjoint_left.mp (ha₁.interior_disjoint i₁) (hReg_int1 hy) hr1
        · rcases mem_iUnion₂.mp hh1 with ⟨i₁', hne1, h⟩
          exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hne1.symm) (hReg_int1 hy) h
        · rcases mem_iUnion₂.mp hh2 with ⟨i₂', ⟨hne2, _⟩, h⟩
          exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hne2.symm) (hReg_int2 hy) h
        · rcases mem_iUnion.mp hh3 with ⟨i₃, hi₃⟩
          by_cases hbd : x ∈ (dec.h₃ i₁ i₂ i₃).attachingBoundary.support
          · rw [(ha₃.entry i₃).framedCircle_image_eq, TowerStage.outletCircle,
              FramedCircle.image_eq_range_circle, r₃.surface.circle_outgoingBoundary] at hbd
            rcases hbd with ⟨u, hu⟩
            rcases hy with ⟨s, hs, hEqs⟩
            have hs_eq := r₃.surface.embeddingOn_parametrization.injOn
              (r₃.surface.sites.axisCircles_subset_interior (r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 u)).1
              hs.1.1 (hu.trans hEqs.symm)
            exact hs.2 (hs_eq ▸ r₃.surface.sites.generatingCircle_axisCircles i₃.1.1.2 i₃.1.2 u)
          · exact Set.disjoint_left.mp (ha₃.interior_disjoint i₃) ⟨hi₃, hbd⟩ (r₃.body (hReg_sub_r3 hy))
    · -- `T6.Φ '' (dec.h₂ i₁ i₂d).support`
      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      have hxy : x = y := T6.injective (hh2d_sub.trans hh1_W hx) (hReg_W hy) hEq.symm
      subst hxy
      exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint hi₂_ne.symm) (hReg_int2 hy) hx
    · -- `T6.Φ '' (dec.r₂ i₁).surface.image`
      rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
      have hxy : x = y := T6.injective (hr₂_sub.trans hh1_W hx) (hReg_W hy) hEq.symm
      subst hxy
      exact Set.disjoint_left.mp (ha₂.interior_disjoint i₂) (hReg_int2 hy) ((dec.r₂ i₁).body hx)
    · -- `T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.axisCircles)`
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩ ⟨_, ⟨s₂, hs₂, rfl⟩, hEq⟩
      have hxy := T6.injective
        (((hax_sub.trans hr₃_sub_h2).trans hh2_sub |>.trans hh1_W) ⟨s₁, hs₁, rfl⟩)
        (hReg_W ⟨s₂, hs₂, rfl⟩) hEq.symm
      have hs_eq := r₃.surface.embeddingOn_parametrization.injOn
        (r₃.surface.sites.axisCircles_subset_interior hs₁).1
        hs₂.1.1 hxy
      exact hs₂.2 (hs_eq ▸ hs₁)
  exact ⟨hCl, hCov, hDisj⟩

/-- Every terminal boundary circle of `T6` lies in `Stage-6` (hence disjoint from Stage-3 `r₃.surface.image`!). -/
private lemma p181_terminalBoundary_disj_stage3 {l : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U l) (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) (u : T6.tower.Terminal) :
    Disjoint (T6.Φ '' (T6.tower.terminalBoundary u).support) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image) := by
  let σ := dec.terminalToSigma u
  let j₁ := σ.1.1; let j₂ := σ.1.2.1; let j₃ := σ.1.2.2.1; let j₄ := σ.1.2.2.2.1; let j₅ := σ.1.2.2.2.2
  let o := σ.2; let r₆ := dec.stage6 σ.1
  have hu_eq : dec.terminalToSigma.symm σ = u := dec.terminalToSigma.symm_apply_apply u
  have hg_eq : T6.tower.terminalBoundary u = (dec.h₆ j₁ j₂ j₃ j₄ j₅ o).attachingBoundary := by
    rw [← hu_eq, dec.terminalBoundary_symm]
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ j₁) (dec.h₂ j₁)).Admissible := dec.eq₂ j₁ ▸ ha₁.sub j₁
  have ha₃ : (Tower.attach (dec.r₃ j₁ j₂) (dec.h₃ j₁ j₂)).Admissible := dec.eq₃ j₁ j₂ ▸ ha₂.sub j₂
  have ha₄ : (Tower.attach (dec.r₄ j₁ j₂ j₃) (dec.h₄ j₁ j₂ j₃)).Admissible := dec.eq₄ j₁ j₂ j₃ ▸ ha₃.sub j₃
  have ha₅ : (Tower.attach (dec.r₅ j₁ j₂ j₃ j₄) (dec.h₅ j₁ j₂ j₃ j₄)).Admissible := dec.eq₅ j₁ j₂ j₃ j₄ ▸ ha₄.sub j₄
  have ha₆ : (Tower.attach r₆ (dec.h₆ j₁ j₂ j₃ j₄ j₅)).Admissible := dec.eq₆ j₁ j₂ j₃ j₄ j₅ ▸ ha₅.sub j₅
  have hchild_int : ∀ {m : StageType} {r_p : TowerStage m} {h_p : r_p.Outlet → Tower},
      (Tower.attach r_p h_p).Admissible → ∀ o' : r_p.Outlet,
      (h_p o').interiorSupport ⊆ (Tower.attach r_p h_p).interiorSupport := fun {m r_p h_p} ha o' x hx =>
    ⟨Tower.child_subset _ o' hx.1, fun hb => hx.2 ((ha.contact o') ▸ ⟨subset_union_left (r_p.surface.attachingBoundary_subset_image hb), hx.1⟩)⟩
  have hg_int6 : (T6.tower.terminalBoundary u).support ⊆ r₆.interiorSupport := by
    rw [hg_eq, (ha₆.entry o).framedCircle_image_eq]
    exact fun _ hx => Or.inl (r₆.surface.outgoingBoundary_subset_interior o.1 hx)
  have hg_int5 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₅ j₁ j₂ j₃ j₄ j₅).interiorSupport := by
    rw [dec.eq₆]; exact hg_int6.trans (Tower.stageInterior_subset _)
  have hg_int4 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₄ j₁ j₂ j₃ j₄).interiorSupport := by
    rw [dec.eq₅]; exact hg_int5.trans (hchild_int ha₅ j₅)
  have hg_int3 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₃ j₁ j₂ j₃).interiorSupport := by
    rw [dec.eq₄]; exact hg_int4.trans (hchild_int ha₄ j₄)
  have hg_int2 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₂ j₁ j₂).interiorSupport := by
    rw [dec.eq₃]; exact hg_int3.trans (hchild_int ha₃ j₃)
  have hg_int1 : (T6.tower.terminalBoundary u).support ⊆ (dec.h₁ j₁).interiorSupport := by
    rw [dec.eq₂]; exact hg_int2.trans (hchild_int ha₂ j₂)
  have hg_W : (T6.tower.terminalBoundary u).support ⊆ T6.W :=
    (T6.tower.outlet_subset u).trans (subset_union_left.trans T6.base_sub)
  have hr₃_W : (dec.r₃ i₁ i₂).surface.image ⊆ T6.W :=
    (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)).trans
      ((dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂).trans
        (congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁))).trans
      (subset_union_left.trans T6.base_sub)
  rw [Set.disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hEq⟩
  have hxy : x = y := T6.injective (hg_W hx) (hr₃_W hy) hEq.symm
  subst hxy
  by_cases h1 : j₁ = i₁
  · subst h1
    by_cases h2 : j₂ = i₂
    · subst h2
      exact Set.disjoint_left.mp (ha₃.interior_disjoint j₃) (hg_int3 hx) ((dec.r₃ j₁ j₂).body hy)
    · exact Set.disjoint_left.mp (ha₂.sibling_interior_disjoint h2) (hg_int2 hx)
        ((dec.r₃ j₁ i₂).body.trans (dec.eq₃ j₁ i₂ ▸ Tower.stage _) hy)
  · exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint h1) (hg_int1 hx)
      (((dec.r₃ i₁ i₂).body.trans (dec.eq₃ i₁ i₂ ▸ Tower.stage _)).trans
        (dec.eq₂ i₁ ▸ Tower.child_subset (dec.h₂ i₁) i₂) hy)

/-- Any `SwarmLevel4OutletDisk` with `open_own` and `foreign_base` is completely core-disjoint from
EVERY Stage-3 surface `T6_l.Φ '' r₃(i₁, i₂).surface.image`! -/
private lemma p181_outletDisk_core_disj_stage3
    (T6_all : ∀ m, P1BDirectRerootedSixLevel D H5.U m) (dec : ∀ m, SixLevelTowerDecomp (T6_all m).tower)
    {k : OG.κ} {u : (T6_all k).tower.Terminal}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((T6_all k).tower.terminalBoundary u) (T6_all k).Φ ((T6_all k).D_o u) ((T6_all k).U_mod u))
    (hOpen : ∀ x : Euc2, ‖x‖ < 1 → C.disc.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ (T6_all k).baseCarrier)
    (hFor : ∀ m, m ≠ k → Disjoint (range C.disc.disc.core) (T6_all m).baseCarrier)
    {l : OG.κ} (i₁ : (dec l).r₁.Outlet) (i₂ : ((dec l).r₂ i₁).Outlet) :
    Disjoint (range C.disc.disc.core) ((T6_all l).Φ '' ((dec l).r₃ i₁ i₂).surface.image) := by
  have hr₃_base : (T6_all l).Φ '' ((dec l).r₃ i₁ i₂).surface.image ⊆ (T6_all l).baseCarrier :=
    (image_mono ((((dec l).r₃ i₁ i₂).body.trans ((dec l).eq₃ i₁ i₂ ▸ Tower.stage _)).trans
      (((dec l).eq₂ i₁ ▸ Tower.child_subset ((dec l).h₂ i₁) i₂).trans
        (congrArg Tower.support (dec l).eq₁ ▸ Tower.child_subset (dec l).h₁ i₁)) |>.trans subset_union_left)).trans subset_union_left
  by_cases hkl : k = l
  · subst hkl
    rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ hr3
    by_cases hv : ‖(v : Euc2)‖ < 1
    · have hEq : C.disc.disc.core v = C.disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
        (C.disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
      exact hOpen v.1 hv (hEq ▸ hr₃_base hr3)
    · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
      let p : complexTwoSpace := (complexToEuc2CLE_A8.symm v.1, 0)
      have hp_att : p ∈ attachingCircle :=
        attachingCircle_iff.mpr ⟨by simp only [p, complexToEuc2CLE_A8_symm_norm]; exact hv1, rfl⟩
      have hcol := C.collar.self_of_nhdsSet hp_att
      have hp4 : complexTwoToEuc4CLE_A8 p = handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
      change (T6_all k).Φ (((T6_all k).tower.terminalBoundary u).chart p) =
        C.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
      rw [hp4, C.disc.disc.extMap_eq] at hcol
      exact Set.disjoint_left.mp (p181_terminalBoundary_disj_stage3 (T6_all k) (dec k) i₁ i₂ u)
        ⟨_, ⟨p, hp_att, rfl⟩, hcol⟩ hr3
  · exact (hFor l (Ne.symm hkl)).mono_right hr₃_base

end BaseMinusRegInt

/-! ## Section 2 — Inner Finite Clearing Step & Outer `Nat.rec` Single-Pass Separation -/

section CloseProp181Step3

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p181_04_lf_inter_compact {α : Type*} {f : α → Set M}
    (hlf : LocallyFinite f) {C : Set M} (hC : IsCompact C) :
    {i : α | (f i ∩ C).Nonempty}.Finite := by
  have hopen : ∀ x ∈ C, IsOpen (interior (hlf x).choose) := fun _ _ => isOpen_interior
  obtain ⟨t, _, ht_fin, ht_cov⟩ := hC.elim_finite_subcover_image hopen (fun x hx =>
    Set.mem_iUnion₂.mpr ⟨x, hx, mem_interior_iff_mem_nhds.mpr (hlf x).choose_spec.1⟩)
  refine (ht_fin.biUnion fun x _ => (hlf x).choose_spec.2).subset ?_
  rintro i ⟨y, hyf, hyC⟩
  obtain ⟨x, hxt, hyU⟩ := Set.mem_iUnion₂.mp (ht_cov hyC)
  exact Set.mem_iUnion₂.mpr ⟨x, hxt, ⟨y, hyf, interior_subset hyU⟩⟩

omit [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma p181_04_slots_iUnion_isClosed {ι_h : Type*} {M_h : ι_h → ℕ}
    {F_big : ι_h → Set M} (hlf : LocallyFinite F_big)
    (P_sub : ∀ h, Fin (M_h h) → Prop)
    (S_sl : ∀ h, Fin (M_h h) → Set M)
    (hCpt : ∀ h q, IsCompact (S_sl h q))
    (hSub : ∀ h q, P_sub h q → S_sl h q ⊆ F_big h) :
    IsClosed (⋃ h : ι_h, ⋃ q : {q : Fin (M_h h) // P_sub h q}, S_sl h q.1) := by
  have hlf' : LocallyFinite (fun h : ι_h => ⋃ q : {q : Fin (M_h h) // P_sub h q}, S_sl h q.1) :=
    hlf.subset fun h => iUnion_subset fun q => hSub h q.1 q.2
  exact hlf'.isClosed_iUnion fun h => by
    have _ : Finite {q : Fin (M_h h) // P_sub h q} := Subtype.finite
    exact (isCompact_iUnion fun q : {q : Fin (M_h h) // P_sub h q} => hCpt h q.1).isClosed

private lemma p181_inter_eq_left {α : Type*} {A B C : Set α} {x : α}
    (h : A ∩ C = B ∩ C) (hA : x ∈ A) (hC : x ∈ C) : x ∈ B :=
  ((Set.ext_iff.mp h x).mp ⟨hA, hC⟩).1

private def p181CastPosDisk (P2 : P1BStep3Prop181Step2Data D H5)
    {p q : P181PosIdx P2} (heq : p = q)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ p.1).tower.terminalBoundary p.2.1) (P2.T6₂ p.1).Φ ((P2.T6₂ p.1).D_o p.2.1) ((P2.T6₂ p.1).U_mod p.2.1)) :
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ q.1).tower.terminalBoundary q.2.1) (P2.T6₂ q.1).Φ ((P2.T6₂ q.1).D_o q.2.1) ((P2.T6₂ q.1).U_mod q.2.1) := by
  cases heq; exact F

private lemma p181CastPosDisk_core_eq (P2 : P1BStep3Prop181Step2Data D H5)
    {p q : P181PosIdx P2} (heq : p = q)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ p.1).tower.terminalBoundary p.2.1) (P2.T6₂ p.1).Φ ((P2.T6₂ p.1).D_o p.2.1) ((P2.T6₂ p.1).U_mod p.2.1))
    (u : ClosedD2) :
    (p181CastPosDisk P2 heq F).disc.disc.core u = F.disc.disc.core u := by
  cases heq; rfl

private lemma p181CastPosDisk_extMap_eq (P2 : P1BStep3Prop181Step2Data D H5)
    {p q : P181PosIdx P2} (heq : p = q)
    (F : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ p.1).tower.terminalBoundary p.2.1) (P2.T6₂ p.1).Φ ((P2.T6₂ p.1).D_o p.2.1) ((P2.T6₂ p.1).U_mod p.2.1))
    (z : Euc4) :
    (p181CastPosDisk P2 heq F).disc.disc.extMap z = F.disc.disc.extMap z := by
  cases heq; rfl

/-- Outer state of the deterministic `Nat.rec` single-pass separation of `G₇⁻ → F₇⁻`. -/
private structure P181SepState
    (P2 : P1BStep3Prop181Step2Data D H5)
    (G7_neg_gp : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = false}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (F7_pos : ∀ k (t : {t : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal t = true}),
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t.1) ((P2.T6₂ k).U_mod t.1))
    (Ω_pkg : P181HandleIdx P2 → Set M)
    (env : ∀ h : P181HandleIdx P2, P1BStep3P181HandleDualEnv (P2.T6₂ h.1) (P2.dec₂ h.1) h.2.1 h.2.2.1 (Ω_pkg h))
    (enum : P181NegIdx P2 → ℕ)
    (M_h : P181HandleIdx P2 → ℕ)
    (ePair : ∀ h, p181HandleCollidingPairs P2 G7_neg_gp enum h ≃ Fin (M_h h))
    (slots₀ : ∀ h : P181HandleIdx P2, Fin (M_h h) → P1BStep3P181HandleSlot (env h))
    (n : ℕ) where
  F_neg : ∀ a : P181NegIdx P2,
    SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1)
  slot : ∀ h : P181HandleIdx P2, Fin (M_h h) → P1BStep3P181HandleSlot (env h)
  slot_α : ∀ h q, (slot h q).α_slot = (slots₀ h q).α_slot
  slot_sub : ∀ h q, (slot h q).closedCarrier ⊆ (slots₀ h q).closedCarrier
  untouched : ∀ a, n ≤ enum a → F_neg a = G7_neg_gp a.1 a.2
  fin_dp : ∀ a, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (F_neg a).disc.disc.core p.1 = (F_neg a).disc.disc.core p.2}.Finite
  open_own : ∀ a (u : Euc2), ‖u‖ < 1 →
    (F_neg a).disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier
  foreign_base : ∀ a m, m ≠ a.1 → Disjoint (range (F_neg a).disc.disc.core) (P2.T6₂ m).baseCarrier
  obs_clear : ∀ a, Disjoint (range (F_neg a).disc.disc.core) OG.obstacleWExt
  mixed : ∀ a, range (F_neg a).disc.disc.core ⊆ p181MixedRoom (P2.T6₂ a.1) 36 120
  disj_Fpos : ∀ (a : P181NegIdx P2) (p : P181PosIdx P2), Disjoint (range (F_neg a).disc.disc.core) (range (F7_pos p.1 p.2).disc.disc.core)
  disj_done : ∀ a b, enum a < n → a ≠ b → Disjoint (range (F_neg a).disc.disc.core) (range (F_neg b).disc.disc.core)
  disj_liveSlot : ∀ a h q, n ≤ enum ((ePair h).symm q).1.1 →
    Disjoint (range (F_neg a).disc.disc.core) (slot h q).closedCarrier

set_option maxHeartbeats 6400000 in
/-- **Unconditional Proof of Literal BKKPR Proposition 18.1 Step 3
(`p1bStep3_uniDual_prop181_step3_uncond`)**:
Closes `P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate` with zero `sorry`, zero custom axioms,
and mixed-chain radius `(36, 120) ≤ (48, 499)`! -/
theorem p1bStep3_uniDual_prop181_step3_uncond :
    P1BStep3Prop181_Step3_Half2DualFMinusAndSeparate := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 P2
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  -- Step 1: Global `G₇⁻` general position, boundary-shrunk `Σ₇⁺`, pairwise-disjoint open rooms `Ω_pkg`, and slot counts!
  obtain ⟨G7_pos_sh, G7_neg_gp, Ω_pkg, enum, M_h, ePair,
      hGpos_pw_same, _, hGpos_open_own, hGpos_sub_Ω,
      hGneg_open_own, hGneg_foreign, hGneg_obs, hGneg_mixed, hGneg_tr, hGneg_fin, hGneg_no3,
      hΩ_open, hΩ_obs, hΩ_pw, hΩ_mixed, hΩ_foreign, hΩ_other_h2, hΩ_disj_neg, hΩ_core, henum_inj⟩ :=
    p1bStep3_p181_prepare_negGenPos_and_handleRooms P2
  -- Step 2: Run the per-handle dual factory `02B2` on EVERY handle `h : P181HandleIdx P2`!
  have hHandle_ex : ∀ h : P181HandleIdx P2,
      let T6 := P2.T6₂ h.1; let dec := P2.dec₂ h.1
      let i₁ := h.2.1; let i₂ := h.2.2.1; let i₂d := p1bStep3_dualStage2Outlet dec i₂
      ∃ (env : P1BStep3P181HandleDualEnv T6 dec i₁ i₂ (Ω_pkg h))
        (slots : Fin (M_h h) → P1BStep3P181HandleSlot env)
        (b_F : P1BStep3P181H2TermIdx dec i₁ i₂d → FramedDiskBoundary M OG.obstacleWExt)
        (F_cap : ∀ t : P1BStep3P181H2TermIdx dec i₁ i₂d, SmoothCap4D (b_F t)),
        (∀ q, Disjoint (slots q).closedCarrier
          (uniDual_baseRest T6 dec i₁ i₂ ∪ T6.Φ '' (dec.h₂ i₁ i₂d).support ∪ T6.Φ '' (dec.r₂ i₁).surface.image)) ∧
        (∀ q, Disjoint (slots q).closedCarrier
          (T6.Φ '' (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support) ∪
            T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles))) ∧
        Pairwise (fun q₁ q₂ : Fin (M_h h) => Disjoint (slots q₁).closedCarrier (slots q₂).closedCarrier) ∧
        Function.Injective (fun q : Fin (M_h h) => (slots q).zCenter) ∧
        (∀ t, (F_cap t).disc.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ⊆ Ω_pkg h \ (∅ ∪ T6.baseCarrier)) ∧
        (∀ t, range (F_cap t).disc.core ⊆ Ω_pkg h \ ∅) ∧
        (∀ t q, Disjoint (range (F_cap t).disc.core) (slots q).closedCarrier) ∧
        (∀ t, (T6.Φ ∘ ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart) =ᶠ[𝓝ˢ attachingCircle]
          ((F_cap t).disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Pairwise (fun t₁ t₂ => Disjoint (range (F_cap t₁).disc.core) (range (F_cap t₂).disc.core)) ∧
        (∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
          IsManifoldTransverseAt 4 (discCoreMap4D (F_cap t).disc) (discCoreMap4D (F_cap t).disc) u v) ∧
        (∀ t, ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc v →
          discCoreMap4D (F_cap t).disc u = discCoreMap4D (F_cap t).disc w → u = v ∨ u = w ∨ v = w) ∧
        (∀ t, discSelfInterSignSum P.orient (F_cap t).disc = 0) := by
    intro h T6 dec i₁ i₂ i₂d
    have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
    have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
    have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
    have hEntry6 (t : P1BStep3P181H2TermIdx dec i₁ i₂d) :
        SameBoundaryGerm
          ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2).chart
          (T6.tower.terminalBoundary (p181PosTermOfH2 P2 h t).1).chart := by
      have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d t.1) (dec.h₄ i₁ i₂d t.1)).Admissible := dec.eq₄ i₁ i₂d t.1 ▸ ha₃.sub t.1
      have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d t.1 t.2.1) (dec.h₅ i₁ i₂d t.1 t.2.1)).Admissible :=
        dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ ha₄.sub t.2.1
      have ha₆ : (Tower.attach (dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1) (dec.h₆ i₁ i₂d t.1 t.2.1 t.2.2.1)).Admissible :=
        dec.eq₆ i₁ i₂d t.1 t.2.1 t.2.2.1 ▸ ha₅.sub t.2.2.1
      have htb : T6.tower.terminalBoundary (p181PosTermOfH2 P2 h t).1 =
          (dec.h₆ i₁ i₂d t.1 t.2.1 t.2.2.1 t.2.2.2).attachingBoundary := by
        dsimp only [p181PosTermOfH2]; exact dec.terminalBoundary_symm ⟨i₁, i₂d, t.1, t.2.1, t.2.2.1⟩ t.2.2.2
      rw [htb]; exact (ha₆.entry t.2.2.2).symm
    let G_out (t : P1BStep3P181H2TermIdx dec i₁ i₂d) :
        P1BStep3OutletHeight2Grope P.orient OG.obstacleWExt
          ((dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1).outletCircle t.2.2.2) T6.Φ :=
      (G7_pos_sh h.1 (p181PosTermOfH2 P2 h t)).retag (hEntry6 t) Filter.EventuallyEq.rfl
    have hGout_pw : Pairwise fun t₁ t₂ => Disjoint (G_out t₁).grope.carrier (G_out t₂).grope.carrier := by
      intro t₁ t₂ hne
      refine hGpos_pw_same h.1 fun hEq => hne ?_
      have hEqP : (p181PosEquiv P2) ⟨h, t₁⟩ = (p181PosEquiv P2) ⟨h, t₂⟩ := by
        change (⟨h.1, p181PosTermOfH2 P2 h t₁⟩ : P181PosIdx P2) = ⟨h.1, p181PosTermOfH2 P2 h t₂⟩
        rw [hEq]
      have hS := (p181PosEquiv P2).injective hEqP
      exact eq_of_heq (Sigma.mk.inj hS).2
    obtain ⟨env, slots, b_F, F_cap, _, hS_rest, hS_h3ax, hS_pw, hS_z, hF_o, hF_r, hF_d, hF_g, hF_pw,
        hF_dp, hF_tr, _, hF_nt, hF_bal⟩ :=
      p1bStep3_p181_build_handle_Fplus_and_slots T6 dec i₁ i₂ (P2.collar_L_shrunk₂ h.1 dec i₁)
        G_out hGout_pw (fun t => hGpos_open_own h.1 (p181PosTermOfH2 P2 h t))
        (hΩ_open h) (hΩ_obs h) isClosed_empty
        (fun y hy => ⟨hΩ_core h (image_mono subset_union_right hy), id⟩)
        (fun y hy => ⟨hΩ_core h (image_mono (subset_union_right.trans subset_union_left) hy), id⟩)
        (fun t y hy => ⟨hGpos_sub_Ω h t hy.1, id⟩) (M_h h)
    exact ⟨env, slots, b_F, F_cap, hS_rest, hS_h3ax, hS_pw, hS_z, hF_o, hF_r, hF_d, hF_g, hF_pw,
      fun t u hu v hv => hF_dp t u v hu hv,
      fun t u hu v hv => hF_tr t u v hu hv,
      fun t u hu v hv w hw => hF_nt t u v w hu hv hw,
      hF_bal⟩
  choose env slots₀ b_F F_cap hSlot_rest hSlot_h3ax hSlot_pw hSlot_z_inj hF_open hF_rng hF_disj_slots
    hF_germ hF_pw hF_dp hF_tr hF_nt hF_bal using hHandle_ex
  -- Step 3: Package `F_cap h t` into `F7_pos k u` for EVERY `(+)`-terminal `(k, u)`!
  let F7_pos_ht (h : P181HandleIdx P2)
      (t : P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ h.1).tower.terminalBoundary (p181PosTermOfH2 P2 h t).1)
        (P2.T6₂ h.1).Φ ((P2.T6₂ h.1).D_o (p181PosTermOfH2 P2 h t).1) ((P2.T6₂ h.1).U_mod (p181PosTermOfH2 P2 h t).1) :=
    { b := b_F h t
      disc := F_cap h t
      dp_open := hF_dp h t
      transverse := hF_tr h t
      no_triple := hF_nt h t
      balanced := hF_bal h t
      collar := by
        let T6 := P2.T6₂ h.1; let dec := P2.dec₂ h.1
        let i₁ := h.2.1; let i₂d := p1bStep3_dualStage2Outlet dec h.2.2.1
        have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
        have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
        have ha₃ : (Tower.attach (dec.r₃ i₁ i₂d) (dec.h₃ i₁ i₂d)).Admissible := dec.eq₃ i₁ i₂d ▸ ha₂.sub i₂d
        have ha₄ : (Tower.attach (dec.r₄ i₁ i₂d t.1) (dec.h₄ i₁ i₂d t.1)).Admissible := dec.eq₄ i₁ i₂d t.1 ▸ ha₃.sub t.1
        have ha₅ : (Tower.attach (dec.r₅ i₁ i₂d t.1 t.2.1) (dec.h₅ i₁ i₂d t.1 t.2.1)).Admissible :=
          dec.eq₅ i₁ i₂d t.1 t.2.1 ▸ ha₄.sub t.2.1
        have ha₆ : (Tower.attach (dec.r₆ i₁ i₂d t.1 t.2.1 t.2.2.1) (dec.h₆ i₁ i₂d t.1 t.2.1 t.2.2.1)).Admissible :=
          dec.eq₆ i₁ i₂d t.1 t.2.1 t.2.2.1 ▸ ha₅.sub t.2.2.1
        have htb : T6.tower.terminalBoundary (p181PosTermOfH2 P2 h t).1 =
            (dec.h₆ i₁ i₂d t.1 t.2.1 t.2.2.1 t.2.2.2).attachingBoundary := by
          dsimp only [p181PosTermOfH2]; exact dec.terminalBoundary_symm ⟨i₁, i₂d, t.1, t.2.1, t.2.2.1⟩ t.2.2.2
        rw [htb]
        exact ((ha₆.entry t.2.2.2).fun_comp T6.Φ).trans (hF_germ h t)
      D_diffeo := (P2.T6₂ h.1).D_diffeo (p181PosTermOfH2 P2 h t).1
      D_germ := (P2.T6₂ h.1).D_germ (p181PosTermOfH2 P2 h t).1
      model_open := (P2.T6₂ h.1).model_open (p181PosTermOfH2 P2 h t).1
      model_disk := (P2.T6₂ h.1).model_disk (p181PosTermOfH2 P2 h t).1 }
  let F7_pos (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary u.1) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o u.1) ((P2.T6₂ k).U_mod u.1) :=
    let ht := (p181PosEquiv P2).symm ⟨k, u⟩
    let heq : (⟨ht.1.1, p181PosTermOfH2 P2 ht.1 ht.2⟩ : P181PosIdx P2) = ⟨k, u⟩ :=
      (p181PosEquiv P2).apply_symm_apply ⟨k, u⟩
    p181CastPosDisk P2 heq (F7_pos_ht ht.1 ht.2)
  have hF7pos_core_eq (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}) (v : ClosedD2) :
      (F7_pos k u).disc.disc.core v =
        (F_cap ((p181PosEquiv P2).symm ⟨k, u⟩).1 ((p181PosEquiv P2).symm ⟨k, u⟩).2).disc.core v := by
    dsimp only [F7_pos]
    let ht := (p181PosEquiv P2).symm ⟨k, u⟩
    exact p181CastPosDisk_core_eq P2 (p := ⟨ht.1.1, p181PosTermOfH2 P2 ht.1 ht.2⟩)
      ((p181PosEquiv P2).apply_symm_apply ⟨k, u⟩) (F7_pos_ht ht.1 ht.2) v
  have hF7pos_extMap_eq (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}) (z : Euc4) :
      (F7_pos k u).disc.disc.extMap z =
        (F_cap ((p181PosEquiv P2).symm ⟨k, u⟩).1 ((p181PosEquiv P2).symm ⟨k, u⟩).2).disc.extMap z := by
    dsimp only [F7_pos]
    let ht := (p181PosEquiv P2).symm ⟨k, u⟩
    exact p181CastPosDisk_extMap_eq P2 (p := ⟨ht.1.1, p181PosTermOfH2 P2 ht.1 ht.2⟩)
      ((p181PosEquiv P2).apply_symm_apply ⟨k, u⟩) (F7_pos_ht ht.1 ht.2) z
  have hF7pos_core_sub_Ω : ∀ (p : P181PosIdx P2),
      range (F7_pos p.1 p.2).disc.disc.core ⊆ Ω_pkg ((p181PosEquiv P2).symm p).1 := by
    intro p; rintro _ ⟨v, rfl⟩
    rw [hF7pos_core_eq]
    exact (hF_rng ((p181PosEquiv P2).symm p).1 ((p181PosEquiv P2).symm p).2 ⟨v, rfl⟩).1
  have hF7pos_open_own : ∀ (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true})
      (x : Euc2), ‖x‖ < 1 → (F7_pos k u).disc.disc.extMap (euc2ProdToEuc4 (x, 0)) ∉ (P2.T6₂ k).baseCarrier := by
    intro k u x hx
    set ht := (p181PosEquiv P2).symm ⟨k, u⟩
    have heq : (⟨ht.1.1, p181PosTermOfH2 P2 ht.1 ht.2⟩ : P181PosIdx P2) = ⟨k, u⟩ :=
      (p181PosEquiv P2).apply_symm_apply ⟨k, u⟩
    have hk : ht.1.1 = k := congrArg Sigma.fst heq
    rw [hF7pos_extMap_eq]
    let v : ClosedD2 := ⟨x, mem_closedBall_zero_iff.mpr hx.le⟩
    change (F_cap ht.1 ht.2).disc.extMap (handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ (P2.T6₂ k).baseCarrier
    rw [(F_cap ht.1 ht.2).disc.extMap_eq]
    have hmem := hF_open ht.1 ht.2 ⟨v, mem_ball_zero_iff.mpr hx, rfl⟩
    rw [← hk]; exact fun hB => hmem.2 (Or.inr hB)
  have hF7pos_foreign : ∀ (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true})
      (l : OG.κ), k ≠ l → Disjoint (range (F7_pos k u).disc.disc.core) (P2.T6₂ l).baseCarrier := by
    intro k u l hkl
    set ht := (p181PosEquiv P2).symm ⟨k, u⟩
    have hk : ht.1.1 = k := congrArg Sigma.fst ((p181PosEquiv P2).apply_symm_apply ⟨k, u⟩)
    exact (hΩ_foreign ht.1 l (hk ▸ hkl.symm)).mono_left (hF7pos_core_sub_Ω ⟨k, u⟩)
  have hF7pos_obs : ∀ (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}),
      Disjoint (range (F7_pos k u).disc.disc.core) OG.obstacleWExt := fun k u =>
    (hΩ_obs ((p181PosEquiv P2).symm ⟨k, u⟩).1).mono_left (hF7pos_core_sub_Ω ⟨k, u⟩)
  have hF7pos_mixed : ∀ (k : OG.κ) (u : {u : (P2.T6₂ k).tower.Terminal // (P2.dec₂ k).isPlusTerminal u = true}),
      range (F7_pos k u).disc.disc.core ⊆ p181MixedRoom (P2.T6₂ k) 3 10 := by
    intro k u
    set ht := (p181PosEquiv P2).symm ⟨k, u⟩
    have hk : ht.1.1 = k := congrArg Sigma.fst ((p181PosEquiv P2).apply_symm_apply ⟨k, u⟩)
    have hm := hΩ_mixed ht.1
    rw [hk] at hm
    exact (hF7pos_core_sub_Ω ⟨k, u⟩).trans hm
  have hF7pos_pw : ∀ (p₁ p₂ : P181PosIdx P2), p₁ ≠ p₂ →
      Disjoint (range (F7_pos p₁.1 p₁.2).disc.disc.core) (range (F7_pos p₂.1 p₂.2).disc.disc.core) := by
    intro p₁ p₂ hne
    rcases hht₁ : (p181PosEquiv P2).symm p₁ with ⟨h₁, t₁⟩
    rcases hht₂ : (p181PosEquiv P2).symm p₂ with ⟨h₂, t₂⟩
    have hht_ne : (⟨h₁, t₁⟩ : Σ h : P181HandleIdx P2,
        P1BStep3P181H2TermIdx (P2.dec₂ h.1) h.2.1 (p1bStep3_dualStage2Outlet (P2.dec₂ h.1) h.2.2.1)) ≠ ⟨h₂, t₂⟩ :=
      fun h => hne ((p181PosEquiv P2).symm.injective (hht₁.trans (h.trans hht₂.symm)))
    by_cases hh : h₁ = h₂
    · subst hh
      have ht_ne : t₁ ≠ t₂ := fun h => hht_ne (by rw [h])
      rw [Set.disjoint_left]; rintro _ ⟨v₁, rfl⟩ ⟨v₂, hEq⟩
      rw [hF7pos_core_eq, hF7pos_core_eq] at hEq
      have h1 : (p181PosEquiv P2).symm ⟨p₁.1, p₁.2⟩ = ⟨h₁, t₁⟩ := hht₁
      have h2 : (p181PosEquiv P2).symm ⟨p₂.1, p₂.2⟩ = ⟨h₁, t₂⟩ := hht₂
      rw [h1, h2] at hEq
      exact Set.disjoint_left.mp (hF_pw h₁ ht_ne) ⟨v₁, rfl⟩ ⟨v₂, hEq⟩
    · exact (hΩ_pw hh).mono
        ((hF7pos_core_sub_Ω p₁).trans (by rw [hht₁]))
        ((hF7pos_core_sub_Ω p₂).trans (by rw [hht₂]))
  have hF7pos_disj_slots₀ : ∀ (p : P181PosIdx P2) (h : P181HandleIdx P2) (q : Fin (M_h h)),
      Disjoint (range (F7_pos p.1 p.2).disc.disc.core) (slots₀ h q).closedCarrier := by
    intro p h q
    rcases hht : (p181PosEquiv P2).symm p with ⟨h', t'⟩
    by_cases hh : h' = h
    · subst hh
      rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ hS
      rw [hF7pos_core_eq] at hS
      have h1 : (p181PosEquiv P2).symm ⟨p.1, p.2⟩ = ⟨h', t'⟩ := hht
      rw [h1] at hS
      exact Set.disjoint_left.mp (hF_disj_slots h' t' q) ⟨v, rfl⟩ hS
    · exact (hΩ_pw hh).mono ((hF7pos_core_sub_Ω p).trans (by rw [hht])) (slots₀ h q).closedCarrier_subset_Ω
  have hF7pos_lf : LocallyFinite (fun p : P181PosIdx P2 => range (F7_pos p.1 p.2).disc.disc.core) :=
    p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 3) (m_del := 10) (by norm_num) (by norm_num)
      (fun k u => range (F7_pos k u).disc.disc.core) (fun k u _ hx => hF7pos_mixed k u hx)
  have hF7posU_cl : IsClosed (⋃ p : P181PosIdx P2, range (F7_pos p.1 p.2).disc.disc.core) :=
    hF7pos_lf.isClosed_iUnion fun p => (isCompact_range (F7_pos p.1 p.2).disc.disc.core.continuous).isClosed
  have hFor_cl (l : OG.κ) : IsClosed (⋃ m : {m : OG.κ // m ≠ l}, (P2.T6₂ m.1).baseCarrier) :=
    ((p1bStep3_t6_baseCarrier_locallyFinite P2.T6₂).comp_injective Subtype.val_injective).isClosed_iUnion
      fun m => (p1bStep3_t6_baseCarrier_isCompact (P2.T6₂ m.1)).isClosed
  have hSlots_lf : LocallyFinite (fun h : P181HandleIdx P2 => ⋃ q : Fin (M_h h), (slots₀ h q).closedCarrier) := by
    let I (l : OG.κ) := Σ i₁ : (P2.dec₂ l).r₁.Outlet,
      {i₂ : ((P2.dec₂ l).r₂ i₁).Outlet // (P2.dec₂ l).isPlus2 i₂ = false}
    have : ∀ l, Finite (I l) := fun l => by
      have : Finite (P2.dec₂ l).r₁.Outlet := inferInstance
      have : ∀ i₁, Finite ((P2.dec₂ l).r₂ i₁).Outlet := fun _ => inferInstance
      infer_instance
    exact p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (I := I) (m_eps := 3) (m_del := 10)
      (by norm_num) (by norm_num) (fun l j => ⋃ q : Fin (M_h ⟨l, j.1, j.2⟩), (slots₀ ⟨l, j.1, j.2⟩ q).closedCarrier)
      (fun l j x hx => by
        rcases mem_iUnion.mp hx with ⟨q, hq⟩
        exact hΩ_mixed ⟨l, j.1, j.2⟩ ((slots₀ ⟨l, j.1, j.2⟩ q).closedCarrier_subset_Ω hq))
  -- Step 4: Deterministic `Nat.rec` single-pass separation of `G₇⁻ → F₇⁻` inside `(36, 120)`!
  let st₀ : P181SepState P2 G7_neg_gp F7_pos Ω_pkg env enum M_h ePair slots₀ 0 := {
    F_neg := fun a => G7_neg_gp a.1 a.2
    slot := slots₀
    slot_α := fun _ _ => rfl
    slot_sub := fun _ _ => Subset.rfl
    untouched := fun _ _ => rfl
    fin_dp := fun a => (hGneg_fin a a).subset fun p hp => ⟨fun h => hp.1 (by simpa using h), hp.2⟩
    open_own := fun a => hGneg_open_own a.1 a.2
    foreign_base := fun a l hlk => hGneg_foreign a.1 a.2 l hlk.symm
    obs_clear := fun a => hGneg_obs a.1 a.2
    mixed := fun a x hx => p1bStep3_mixedChain_mono (by norm_num) (by norm_num) (hGneg_mixed a.1 a.2 hx)
    disj_Fpos := fun a p => (hΩ_disj_neg ((p181PosEquiv P2).symm p).1 a).symm.mono_right (hF7pos_core_sub_Ω p)
    disj_done := fun _ _ h => absurd h (Nat.not_lt_zero _)
    disj_liveSlot := fun a h q _ => (hΩ_disj_neg h a).symm.mono_right (slots₀ h q).closedCarrier_subset_Ω }
  have hStepEx : ∀ (n : ℕ) (st : P181SepState P2 G7_neg_gp F7_pos Ω_pkg env enum M_h ePair slots₀ n),
      ∃ st' : P181SepState P2 G7_neg_gp F7_pos Ω_pkg env enum M_h ePair slots₀ (n + 1),
        ∀ c, enum c ≠ n → st'.F_neg c = st.F_neg c := by
    intro n st
    by_cases hex : ∃ a : P181NegIdx P2, enum a = n
    · obtain ⟨a, ha_enum⟩ := hex
      have ha_eq0 : st.F_neg a = G7_neg_gp a.1 a.2 := st.untouched a ha_enum.symm.le
      have hNeg_lf : LocallyFinite (fun c : P181NegIdx P2 => range (st.F_neg c).disc.disc.core) :=
        p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 36) (m_del := 120) (by norm_num) (by norm_num)
          (fun k t => range (st.F_neg ⟨k, t⟩).disc.disc.core) (fun k t _ hx => st.mixed ⟨k, t⟩ hx)
      let hitSet : Set (P181NegIdx P2) :=
        {b | enum a < enum b ∧ (range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core).Nonempty}
      have hhit_fin : hitSet.Finite := by
        have hGgp_lf : LocallyFinite (fun b : P181NegIdx P2 => range (G7_neg_gp b.1 b.2).disc.disc.core) :=
          p1bStep3_mixedRad_finitePerK_locallyFinite P2.T6₂ (m_eps := 12) (m_del := 40) (by norm_num) (by norm_num)
            (fun k t => range (G7_neg_gp k t).disc.disc.core) (fun k t _ hx => hGneg_mixed k t hx)
        exact (p181_04_lf_inter_compact hGgp_lf (isCompact_range (G7_neg_gp a.1 a.2).disc.disc.core.continuous)).subset
          fun b hb => let ⟨z, hza, hzb⟩ := hb.2; ⟨z, hzb, hza⟩
      let S_hit : Finset (P181NegIdx P2) := hhit_fin.toFinset
      -- Inner loop over `rem ⊆ S_hit`: clears `C` off every `b ∈ rem`, updating `slot` monotonically!
      let isLive (rem : Finset (P181NegIdx P2)) (h : P181HandleIdx P2) (q : Fin (M_h h)) : Prop :=
        n < enum ((ePair h).symm q).1.1 ∨ (enum ((ePair h).symm q).1.1 = n ∧ ((ePair h).symm q).1.2 ∈ rem)
      have hLive_init : ∀ h q, isLive S_hit h q ↔ n ≤ enum ((ePair h).symm q).1.1 := fun h q => by
        constructor
        · rintro (hgt | ⟨heq, _⟩)
          · omega
          · omega
        · intro hle
          rcases Nat.lt_or_eq_of_le hle with hgt | heq
          · exact Or.inl hgt
          · right; refine ⟨heq.symm, hhit_fin.mem_toFinset.mpr ?_⟩
            obtain ⟨_, hp1, hp2⟩ := ((ePair h).symm q).2
            have ha1 : ((ePair h).symm q).1.1 = a := henum_inj (heq.symm.trans ha_enum.symm)
            rw [ha1] at hp1 hp2; exact ⟨hp1, hp2⟩
      have hInner : ∀ (rem : Finset (P181NegIdx P2)), rem ⊆ S_hit →
          ∀ (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
              ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
            (sl : ∀ h : P181HandleIdx P2, Fin (M_h h) → P1BStep3P181HandleSlot (env h)),
            (∀ h q, (sl h q).α_slot = (slots₀ h q).α_slot) →
            (∀ h q, (sl h q).closedCarrier ⊆ (st.slot h q).closedCarrier) →
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite →
            (∀ u : Euc2, ‖u‖ < 1 → C.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier) →
            (∀ m, m ≠ a.1 → Disjoint (range C.disc.disc.core) (P2.T6₂ m).baseCarrier) →
            Disjoint (range C.disc.disc.core) OG.obstacleWExt →
            range C.disc.disc.core ⊆ p181MixedRoom (P2.T6₂ a.1) 36 120 →
            (∀ p : P181PosIdx P2, Disjoint (range C.disc.disc.core) (range (F7_pos p.1 p.2).disc.disc.core)) →
            (∀ c, c ≠ a → c ∉ rem → Disjoint (range C.disc.disc.core) (range (st.F_neg c).disc.disc.core)) →
            (∀ h q, isLive rem h q → Disjoint (range C.disc.disc.core) (sl h q).closedCarrier) →
            (∀ b ∈ rem,
              range C.disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core =
                range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core ∧
              (∀ u : ClosedD2, (C.disc.disc.core u ∈ range (G7_neg_gp b.1 b.2).disc.disc.core ∨
                  (G7_neg_gp a.1 a.2).disc.disc.core u ∈ range (G7_neg_gp b.1 b.2).disc.disc.core) →
                C.disc.disc.core u = (G7_neg_gp a.1 a.2).disc.disc.core u ∧
                discCoreMap4D C.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc)) →
            ∃ (C_end : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
                ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1))
              (sl_end : ∀ h : P181HandleIdx P2, Fin (M_h h) → P1BStep3P181HandleSlot (env h)),
              (∀ h q, (sl_end h q).α_slot = (slots₀ h q).α_slot) ∧
              (∀ h q, (sl_end h q).closedCarrier ⊆ (st.slot h q).closedCarrier) ∧
              {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_end.disc.disc.core p.1 = C_end.disc.disc.core p.2}.Finite ∧
              (∀ u : Euc2, ‖u‖ < 1 → C_end.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier) ∧
              (∀ m, m ≠ a.1 → Disjoint (range C_end.disc.disc.core) (P2.T6₂ m).baseCarrier) ∧
              Disjoint (range C_end.disc.disc.core) OG.obstacleWExt ∧
              range C_end.disc.disc.core ⊆ p181MixedRoom (P2.T6₂ a.1) 36 120 ∧
              (∀ p : P181PosIdx P2, Disjoint (range C_end.disc.disc.core) (range (F7_pos p.1 p.2).disc.disc.core)) ∧
              (∀ c, c ≠ a → Disjoint (range C_end.disc.disc.core) (range (st.F_neg c).disc.disc.core)) ∧
              (∀ h q, n + 1 ≤ enum ((ePair h).symm q).1.1 → Disjoint (range C_end.disc.disc.core) (sl_end h q).closedCarrier) := by
        intro rem
        induction rem using Finset.induction_on with
        | empty =>
            intro _ C sl hsl_α hsl_sub hC_fin hC_open hC_for hC_obs hC_mix hC_pos hC_disj hC_slot _
            exact ⟨C, sl, hsl_α, hsl_sub, hC_fin, hC_open, hC_for, hC_obs, hC_mix, hC_pos,
              fun c hc => hC_disj c hc (Finset.notMem_empty c),
              fun h q hle => hC_slot h q (Or.inl (by omega))⟩
        | @insert b rem' hb_nrem ih =>
            intro hsub_S C sl hsl_α hsl_sub hC_fin hC_open hC_for hC_obs hC_mix hC_pos hC_disj hC_slot hC_rem
            have hb_S : b ∈ S_hit := hsub_S (Finset.mem_insert_self b rem')
            have hb_hit : enum a < enum b ∧
                (range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core).Nonempty :=
              hhit_fin.mem_toFinset.mp hb_S
            have hba_ne : b ≠ a := fun h => Nat.lt_irrefl _ (h ▸ hb_hit.1)
            have hab_ne_sig : (⟨a.1, a.2.1⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨b.1, b.2.1⟩ := by
              intro hEq; apply hba_ne.symm
              rcases a with ⟨ka, ⟨ta, hta⟩⟩; rcases b with ⟨kb, ⟨tb, htb⟩⟩
              dsimp only at hEq; cases hEq; rfl
            have hb_unt : st.F_neg b = G7_neg_gp b.1 b.2 := st.untouched b (by omega)
            let h_b : P181HandleIdx P2 := p181NegHandleOf P2 b
            have hPair_ab : (a, b) ∈ p181HandleCollidingPairs P2 G7_neg_gp enum h_b := ⟨rfl, hb_hit.1, hb_hit.2⟩
            let q_use : Fin (M_h h_b) := ePair h_b ⟨(a, b), hPair_ab⟩
            have hq_use_symm : ((ePair h_b).symm q_use).1 = (a, b) := by
              change ((ePair h_b).symm (ePair h_b ⟨(a, b), hPair_ab⟩)).1 = (a, b)
              rw [Equiv.symm_apply_apply]
            have hq_use_live : isLive (insert b rem') h_b q_use :=
              Or.inr ⟨by rw [hq_use_symm]; exact ha_enum, by rw [hq_use_symm]; exact Finset.mem_insert_self b rem'⟩
            have hq_use_not_rem' : ¬ isLive rem' h_b q_use := by
              rintro (hgt | ⟨_, hmem⟩)
              · rw [hq_use_symm] at hgt; dsimp only at hgt; omega
              · rw [hq_use_symm] at hmem; exact hb_nrem hmem
            have hLive_rem'_imp : ∀ h q, isLive rem' h q → isLive (insert b rem') h q := fun h q hL =>
              hL.elim Or.inl fun ⟨heq, hmem⟩ => Or.inr ⟨heq, Finset.mem_insert_of_mem hmem⟩
            -- Room budget: `anchor b.1` is within `(24, 80)` of `anchor a.1`, so `G_b`, `H5.U b.1`, `Ω_pkg h_b` all lie in `B_{36, 120}(anchor a.1)`!
            obtain ⟨z_ab, hza_ab, hzb_ab⟩ := hb_hit.2
            have hAnch_ab : P1BStep3MixedChain r ε 24 80
                ((P2.T6₂ b.1).collar.collarMap p1bStep3_t6_anchorCollarPt)
                ((P2.T6₂ a.1).collar.collarMap p1bStep3_t6_anchorCollarPt) :=
              p1bStep3_mixedChain_trans
                (p1bStep3_mixedChain_symm (hGneg_mixed b.1 b.2 hzb_ab))
                (hGneg_mixed a.1 a.2 hza_ab)
            let Ω_room : Set M := p181MixedRoom (P2.T6₂ a.1) 36 120
            have hΩr_open : IsOpen Ω_room := p181MixedRoom_isOpen (P2.T6₂ a.1) (Or.inl (by norm_num))
            have hGb_Ω : range (G7_neg_gp b.1 b.2).disc.disc.core ⊆ Ω_room := fun x hx =>
              p1bStep3_mixedChain_trans (hGneg_mixed b.1 b.2 hx) hAnch_ab
            have hUb_Ω : H5.U b.1 ⊆ Ω_room := fun x hx =>
              p1bStep3_mixedChain_mono (by norm_num) (by norm_num)
                (p1bStep3_mixedChain_trans (p1bStep3_mixedChain_of_mem_H5U (P2.T6₂ b.1) hx) hAnch_ab)
            have hΩhb_Ω : Ω_pkg h_b ⊆ Ω_room := fun x hx =>
              p1bStep3_mixedChain_mono (by norm_num) (by norm_num)
                (p1bStep3_mixedChain_trans (hΩ_mixed h_b hx) hAnch_ab)
            -- Build `K_prot` (closed, avoiding `h₃ ∪ r₃.axisCircles`, finite on `G_b`, disjoint from `C ∩ G_b`) and `X_keep`!
            let K_other_neg : Set M := ⋃ c : {c : P181NegIdx P2 // c ≠ a ∧ c ≠ b}, range (st.F_neg c.1).disc.disc.core
            have hKoth_neg_cl : IsClosed K_other_neg :=
              (hNeg_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun c =>
                (isCompact_range (st.F_neg c.1).disc.disc.core.continuous).isClosed
            let K_live_slots : Set M := ⋃ h : P181HandleIdx P2, ⋃ q : {q : Fin (M_h h) // isLive (insert b rem') h q}, (sl h q.1).closedCarrier
            have hKlive_cl : IsClosed K_live_slots :=
              p181_04_slots_iUnion_isClosed hSlots_lf (isLive (insert b rem')) (fun h q => (sl h q).closedCarrier)
                (fun h q => (sl h q).isCompact_closedCarrier)
                (fun h q _ => ((hsl_sub h q).trans (st.slot_sub h q)).trans
                  (subset_iUnion (fun q' => (slots₀ h q').closedCarrier) q))
            let K_prot : Set M :=
              OG.obstacleWExt ∪ (⋃ p : P181PosIdx P2, range (F7_pos p.1 p.2).disc.disc.core) ∪
              K_other_neg ∪ K_live_slots
            have hKprot_cl : IsClosed K_prot :=
              ((OG.isClosed_obstacleWExt.union hF7posU_cl).union hKoth_neg_cl).union hKlive_cl
            let σ_b := (P2.dec₂ b.1).terminalToSigma b.2.1
            have hKprot_base : Disjoint K_prot
                (((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₃ σ_b.1.1 σ_b.1.2.1 σ_b.1.2.2.1).support ∪
                  (P2.T6₂ b.1).Φ '' (((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).surface.parametrization ''
                    ((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).surface.sites.axisCircles)) \
                  (P2.T6₂ b.1).Φ '' (⋃ (u : (P2.T6₂ b.1).tower.Terminal) (_ : u ≠ b.2.1),
                    ((P2.T6₂ b.1).tower.terminalBoundary u).support)) := by
              have hTgt_sub_h2 : ((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₃ σ_b.1.1 σ_b.1.2.1 σ_b.1.2.2.1).support ∪
                  (P2.T6₂ b.1).Φ '' (((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).surface.parametrization ''
                    ((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).surface.sites.axisCircles)) ⊆
                  (P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ σ_b.1.1 σ_b.1.2.1).support := by
                refine union_subset (image_mono ((P2.dec₂ b.1).eq₃ σ_b.1.1 σ_b.1.2.1 ▸ Tower.child_subset _ σ_b.1.2.2.1))
                  (image_mono ((image_mono (((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).surface.sites.axisCircles_subset_interior.trans
                    fun _ h => h.1)).trans
                    (((P2.dec₂ b.1).r₃ σ_b.1.1 σ_b.1.2.1).body.trans ((P2.dec₂ b.1).eq₃ σ_b.1.1 σ_b.1.2.1 ▸ Tower.stage _))))
              have hTgt_sub_base : ((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ σ_b.1.1 σ_b.1.2.1).support) ⊆ (P2.T6₂ b.1).baseCarrier :=
                (image_mono ((((P2.dec₂ b.1).eq₂ σ_b.1.1 ▸ Tower.child_subset _ σ_b.1.2.1).trans
                  (congrArg Tower.support (P2.dec₂ b.1).eq₁ ▸ Tower.child_subset (P2.dec₂ b.1).h₁ σ_b.1.1)).trans
                  subset_union_left)).trans subset_union_left
              have hTgt_obs : Disjoint OG.obstacleWExt ((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ σ_b.1.1 σ_b.1.2.1).support) := by
                rw [Set.disjoint_left]; rintro _ hO ⟨x, hx, rfl⟩
                exact H5.U_sub_ext b.1 ((P2.T6₂ b.1).image_sub ⟨x, (P2.T6₂ b.1).base_sub (Or.inl
                  ((((P2.dec₂ b.1).eq₂ σ_b.1.1 ▸ Tower.child_subset _ σ_b.1.2.1).trans
                    (congrArg Tower.support (P2.dec₂ b.1).eq₁ ▸ Tower.child_subset (P2.dec₂ b.1).h₁ σ_b.1.1)) hx)), rfl⟩) hO
              have hDisj_Ω_other : ∀ h : P181HandleIdx P2, h ≠ h_b →
                  Disjoint (Ω_pkg h) ((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ σ_b.1.1 σ_b.1.2.1).support) := fun h hh => by
                by_cases hk : h.1 = b.1
                · exact (hΩ_other_h2 h).mono_right (p181OtherMinusH2_contains_other_h2 P2 hk.symm hh.symm)
                · exact (hΩ_foreign h b.1 (Ne.symm hk)).mono_right hTgt_sub_base
              refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
                (hTgt_obs.mono_right (sdiff_subset.trans hTgt_sub_h2)) ?_) ?_) ?_
              · -- `⋃ p, range (F7_pos p).core`
                refine disjoint_iUnion_left.mpr fun p => ?_
                by_cases hpk : p.1 = b.1
                · rcases p with ⟨kp, ⟨up, hup⟩⟩; dsimp only at hpk; subst hpk
                  rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨hTgt, hNotBdy⟩
                  by_cases hv : ‖(v : Euc2)‖ < 1
                  · have hEq : (F7_pos b.1 ⟨up, hup⟩).disc.disc.core v =
                        (F7_pos b.1 ⟨up, hup⟩).disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
                      ((F7_pos b.1 ⟨up, hup⟩).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
                    exact hF7pos_open_own b.1 ⟨up, hup⟩ v.1 hv (hEq ▸ hTgt_sub_base (hTgt_sub_h2 hTgt))
                  · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
                    have hmem_bdy : (F7_pos b.1 ⟨up, hup⟩).disc.disc.core v ∈
                        (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary up).support :=
                      (p1bStep3_outletDisk_core_bdy_eq (F7_pos b.1 ⟨up, hup⟩)) ▸ ⟨v, hv1, rfl⟩
                    rcases hmem_bdy with ⟨z, hz, hEq⟩
                    have hne_u : up ≠ b.2.1 := fun h => by
                      have h1 : (P2.dec₂ b.1).isPlusTerminal up = true := hup
                      have h2 : (P2.dec₂ b.1).isPlusTerminal b.2.1 = false := b.2.2
                      rw [h, h2] at h1; cases h1
                    exact hNotBdy ⟨z, mem_iUnion₂.mpr ⟨up, hne_u, hz⟩, hEq⟩
                · exact (hF7pos_foreign p.1 p.2 b.1 hpk).mono_right (sdiff_subset.trans (hTgt_sub_h2.trans hTgt_sub_base))
              · -- `K_other_neg` (`c ≠ a, b`)
                refine disjoint_iUnion_left.mpr fun ⟨c, _, hcb⟩ => ?_
                by_cases hck : c.1 = b.1
                · rcases c with ⟨kc, ⟨uc, huc⟩⟩; dsimp only at hck; subst hck
                  rw [Set.disjoint_left]; rintro _ ⟨v, rfl⟩ ⟨hTgt, hNotBdy⟩
                  by_cases hv : ‖(v : Euc2)‖ < 1
                  · have hEq : (st.F_neg ⟨b.1, ⟨uc, huc⟩⟩).disc.disc.core v =
                        (st.F_neg ⟨b.1, ⟨uc, huc⟩⟩).disc.disc.extMap (euc2ProdToEuc4 (v.1, 0)) :=
                      ((st.F_neg ⟨b.1, ⟨uc, huc⟩⟩).disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
                    exact st.open_own ⟨b.1, ⟨uc, huc⟩⟩ v.1 hv (hEq ▸ hTgt_sub_base (hTgt_sub_h2 hTgt))
                  · have hv1 : ‖(v : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp hv)
                    have hmem_bdy : (st.F_neg ⟨b.1, ⟨uc, huc⟩⟩).disc.disc.core v ∈
                        (P2.T6₂ b.1).Φ '' ((P2.T6₂ b.1).tower.terminalBoundary uc).support :=
                      (p1bStep3_outletDisk_core_bdy_eq (st.F_neg ⟨b.1, ⟨uc, huc⟩⟩)) ▸ ⟨v, hv1, rfl⟩
                    rcases hmem_bdy with ⟨z, hz, hEq⟩
                    have hne_u : uc ≠ b.2.1 := fun h => hcb (Sigma.ext rfl (heq_of_eq (Subtype.ext h)))
                    exact hNotBdy ⟨z, mem_iUnion₂.mpr ⟨uc, hne_u, hz⟩, hEq⟩
                · exact (st.foreign_base c b.1 (Ne.symm hck)).mono_right (sdiff_subset.trans (hTgt_sub_h2.trans hTgt_sub_base))
              · -- `K_live_slots`
                refine disjoint_iUnion_left.mpr fun h => disjoint_iUnion_left.mpr fun q => ?_
                by_cases hh : h = h_b
                · subst hh
                  exact (hSlot_h3ax h_b q.1).mono ((hsl_sub h_b q.1).trans (st.slot_sub h_b q.1))
                    (sdiff_subset.trans (union_subset_union
                      (image_mono (subset_iUnion (fun i₃ => ((P2.dec₂ b.1).h₃ σ_b.1.1 σ_b.1.2.1 i₃).support) σ_b.1.2.2.1))
                      Subset.rfl))
                · exact (hDisj_Ω_other h hh).mono
                    (((hsl_sub h q.1).trans (st.slot_sub h q.1)).trans (slots₀ h q.1).closedCarrier_subset_Ω)
                    (sdiff_subset.trans hTgt_sub_h2)
            have hKprot_G_fin : {u : ClosedD2 | (G7_neg_gp b.1 b.2).disc.disc.core u ∈ K_prot}.Finite := by
              let T_c : Set (P181NegIdx P2) :=
                {c | (range (st.F_neg c).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core).Nonempty}
              have hTc_fin : T_c.Finite :=
                p181_04_lf_inter_compact hNeg_lf (isCompact_range (G7_neg_gp b.1 b.2).disc.disc.core.continuous)
              refine (hTc_fin.biUnion fun c _ => ((hGneg_fin c b).image Prod.snd)).subset ?_
              rintro u (((hO | hFp) | hNeg) | hSl)
              · exact (Set.disjoint_left.mp (hGneg_obs b.1 b.2) (mem_range_self u) hO).elim
              · rcases mem_iUnion.mp hFp with ⟨p, hp⟩
                exact (Set.disjoint_left.mp (hΩ_disj_neg ((p181PosEquiv P2).symm p).1 b)
                  (hF7pos_core_sub_Ω p hp) (mem_range_self u)).elim
              · rcases mem_iUnion.mp hNeg with ⟨⟨c, hca, hcb⟩, hc_mem⟩
                have hc_Tc : c ∈ T_c := ⟨(G7_neg_gp b.1 b.2).disc.disc.core u, hc_mem, mem_range_self u⟩
                have hle_c : n ≤ enum c := by
                  by_contra hlt; push Not at hlt
                  exact Set.disjoint_left.mp (st.disj_done c b hlt hcb) hc_mem (hb_unt ▸ mem_range_self u)
                rw [st.untouched c hle_c] at hc_mem
                rcases hc_mem with ⟨v, hv⟩
                exact mem_biUnion hc_Tc ⟨(v, u), ⟨fun h => hcb (congrArg Prod.fst h), hv⟩, rfl⟩
              · rcases mem_iUnion.mp hSl with ⟨h, hq_mem⟩
                rcases mem_iUnion.mp hq_mem with ⟨q, hq⟩
                exact (Set.disjoint_left.mp (hΩ_disj_neg h b)
                  ((slots₀ h q.1).closedCarrier_subset_Ω (st.slot_sub h q.1 (hsl_sub h q.1 hq)))
                  (mem_range_self u)).elim
            have hC_rem_b := hC_rem b (Finset.mem_insert_self b rem')
            have hKprot_disj_CG : Disjoint (range C.disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core) K_prot := by
              rw [Set.disjoint_left]
              rintro x ⟨hxC, hxG⟩ (((hO | hFp) | hNeg) | hSl)
              · exact Set.disjoint_left.mp (hGneg_obs b.1 b.2) hxG hO
              · rcases mem_iUnion.mp hFp with ⟨p, hp⟩
                exact Set.disjoint_left.mp (hΩ_disj_neg ((p181PosEquiv P2).symm p).1 b)
                  (hF7pos_core_sub_Ω p hp) hxG
              · rcases mem_iUnion.mp hNeg with ⟨⟨c, hca, hcb⟩, hc_mem⟩
                have hle_c : n ≤ enum c := by
                  by_contra hlt; push Not at hlt
                  exact Set.disjoint_left.mp (st.disj_done c b hlt hcb) hc_mem (hb_unt ▸ hxG)
                rw [st.untouched c hle_c] at hc_mem
                have hxGa : x ∈ range (G7_neg_gp a.1 a.2).disc.disc.core := p181_inter_eq_left hC_rem_b.1 hxC hxG
                rcases hxGa with ⟨ua, hua⟩; rcases hxG with ⟨ub, hub⟩; rcases hc_mem with ⟨uc, huc⟩
                exact hGneg_no3 a b c ua ub uc
                  (fun h => hba_ne (congrArg Prod.fst h).symm)
                  (fun h => hca (congrArg Prod.fst h).symm)
                  (fun h => hcb (congrArg Prod.fst h).symm)
                  (hua.trans hub.symm) (hua.trans huc.symm)
              · rcases mem_iUnion.mp hSl with ⟨h, hq_mem⟩
                rcases mem_iUnion.mp hq_mem with ⟨q, hq⟩
                exact Set.disjoint_left.mp (hΩ_disj_neg h b)
                  ((slots₀ h q.1).closedCarrier_subset_Ω (st.slot_sub h q.1 (hsl_sub h q.1 hq))) hxG
            have hCG_fin : {p : ClosedD2 × ClosedD2 | C.disc.disc.core p.1 = (G7_neg_gp b.1 b.2).disc.disc.core p.2}.Finite :=
              (hGneg_fin a b).subset fun p hp => by
                have hloc := (hC_rem_b.2 p.1 (Or.inl ⟨p.2, hp.symm⟩)).1
                exact ⟨fun h => hba_ne (congrArg Prod.fst h).symm, hloc.symm.trans hp⟩
            have hCG_transv : ∀ x y : ClosedD2, C.disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
                ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 ∧
                manifoldTransverseSign4D P.orient
                  (discCoreMap4D C.disc.disc) (discCoreMap4D (G7_neg_gp b.1 b.2).disc.disc) x.1 y.1 ≠ 0 := by
              intro x y hxy
              obtain ⟨hEqx, hev⟩ := hC_rem_b.2 x (Or.inl ⟨y, hxy.symm⟩)
              obtain ⟨hx1, hy1, hsgn, _⟩ := hGneg_tr a b x y
                (fun h => hba_ne (congrArg Prod.fst h).symm) (hEqx.symm.trans hxy)
              refine ⟨hx1, hy1, ?_⟩
              rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hev Filter.EventuallyEq.rfl]
              exact hsgn
            have hCG_simple_C : ∀ x y : ClosedD2, C.disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
                ∀ v : ClosedD2, C.disc.disc.core v = C.disc.disc.core x → v = x := by
              intro x y hxy v hv
              by_contra hvx
              have hEqx := (hC_rem_b.2 x (Or.inl ⟨y, hxy.symm⟩)).1
              have hEqv := (hC_rem_b.2 v (Or.inl ⟨y, (hv.trans hxy).symm⟩)).1
              exact hGneg_no3 a a b v x y
                (fun h => hvx (congrArg Prod.snd h))
                (fun h => hba_ne (congrArg Prod.fst h).symm)
                (fun h => hba_ne (congrArg Prod.fst h).symm)
                (hEqv.symm.trans (hv.trans hEqx)) (hEqv.symm.trans (hv.trans hxy))
            have hCG_simple_G : ∀ x y : ClosedD2, C.disc.disc.core x = (G7_neg_gp b.1 b.2).disc.disc.core y →
                ∀ w : ClosedD2, (G7_neg_gp b.1 b.2).disc.disc.core w = (G7_neg_gp b.1 b.2).disc.disc.core y → w = y := by
              intro x y hxy w hw
              by_contra hwy
              have hEqx := (hC_rem_b.2 x (Or.inl ⟨y, hxy.symm⟩)).1
              exact hGneg_no3 a b b x y w
                (fun h => hba_ne (congrArg Prod.fst h).symm)
                (fun h => hba_ne (congrArg Prod.fst h).symm)
                (fun h => hwy (congrArg Prod.snd h).symm)
                (hEqx.symm.trans hxy) (hEqx.symm.trans (hxy.trans hw.symm))
            let X_keep : Set M :=
              range C.disc.disc.core ∩ ⋃ b' ∈ rem', range (G7_neg_gp b'.1 b'.2).disc.disc.core
            have hX_fin : X_keep.Finite := by
              refine (rem'.finite_toSet.biUnion fun b' _ =>
                (hGneg_fin a b').image (fun p => (G7_neg_gp a.1 a.2).disc.disc.core p.1)).subset ?_
              rintro x ⟨hxC, hxU⟩
              obtain ⟨b', hb'_rem', hxb'⟩ := mem_iUnion₂.mp hxU
              have hEq_b' := (hC_rem b' (Finset.mem_insert_of_mem hb'_rem')).1
              have hmem_ab' : x ∈ range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b'.1 b'.2).disc.disc.core :=
                hEq_b' ▸ ⟨hxC, hxb'⟩
              have hb'_S : b' ∈ S_hit := hsub_S (Finset.mem_insert_of_mem hb'_rem')
              have hab'_ne : a ≠ b' := fun h => Nat.lt_irrefl _ (h ▸ (hhit_fin.mem_toFinset.mp hb'_S).1)
              rcases hmem_ab' with ⟨⟨ua, hua⟩, ⟨ub', hub'⟩⟩
              exact mem_biUnion hb'_rem' ⟨(ua, ub'), ⟨fun h => hab'_ne (congrArg Prod.fst h), hua.trans hub'.symm⟩, hua⟩
            have hX_disj_G : Disjoint X_keep (range (G7_neg_gp b.1 b.2).disc.disc.core) := by
              rw [Set.disjoint_left]; rintro x ⟨hxC, hxU⟩ ⟨ub, hub⟩
              obtain ⟨b', hb'_rem', hxb'⟩ := mem_iUnion₂.mp hxU
              have hbb'_ne : b ≠ b' := fun h => hb_nrem (h ▸ hb'_rem')
              have hb'_S : b' ∈ S_hit := hsub_S (Finset.mem_insert_of_mem hb'_rem')
              have hab'_ne : a ≠ b' := fun h => Nat.lt_irrefl _ (h ▸ (hhit_fin.mem_toFinset.mp hb'_S).1)
              have hxGa : x ∈ range (G7_neg_gp a.1 a.2).disc.disc.core :=
                p181_inter_eq_left (hC_rem b' (Finset.mem_insert_of_mem hb'_rem')).1 hxC hxb'
              rcases hxGa with ⟨ua, hua⟩; rcases hxb' with ⟨ub', hub'⟩
              exact hGneg_no3 a b b' ua ub ub'
                (fun h => hba_ne (congrArg Prod.fst h).symm)
                (fun h => hab'_ne (congrArg Prod.fst h))
                (fun h => hbb'_ne (congrArg Prod.fst h))
                (hua.trans hub.symm) (hua.trans hub'.symm)
            have hX_disj_base : Disjoint X_keep (P2.T6₂ b.1).baseCarrier := by
              rw [Set.disjoint_left]; rintro x ⟨hxC, hxU⟩ hxB
              obtain ⟨b', hb'_rem', hxb'⟩ := mem_iUnion₂.mp hxU
              have hb'_S : b' ∈ S_hit := hsub_S (Finset.mem_insert_of_mem hb'_rem')
              have hab'_ne : a ≠ b' := fun h => Nat.lt_irrefl _ (h ▸ (hhit_fin.mem_toFinset.mp hb'_S).1)
              have hxGa : x ∈ range (G7_neg_gp a.1 a.2).disc.disc.core :=
                p181_inter_eq_left (hC_rem b' (Finset.mem_insert_of_mem hb'_rem')).1 hxC hxb'
              rcases hxGa with ⟨ua, hua⟩; rcases hxb' with ⟨ub', hub'⟩
              have hua_lt : ‖ua.1‖ < 1 :=
                (hGneg_tr a b' ua ub' (fun h => hab'_ne (congrArg Prod.fst h)) (hua.trans hub'.symm)).1
              by_cases hab1 : a.1 = b.1
              · have hEq_ext : (G7_neg_gp a.1 a.2).disc.disc.core ua =
                    (G7_neg_gp a.1 a.2).disc.disc.extMap (euc2ProdToEuc4 (ua.1, 0)) :=
                  ((G7_neg_gp a.1 a.2).disc.disc.extMap_eq (ua, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
                exact hGneg_open_own a.1 a.2 ua.1 hua_lt (hEq_ext ▸ hua ▸ hab1 ▸ hxB)
              · exact Set.disjoint_left.mp (hGneg_foreign a.1 a.2 b.1 hab1) ⟨ua, hua⟩ hxB
            -- **Stage A (`03A1`)**: Push `C` off `G_b` and push Stage 6→5→4→3, fixing `K_prot` pointwise and `O_X1 ⊇ X_keep`!
            obtain ⟨C₂, O_X1, hC₂_disj_G, hC₂_fin, hC₂_hits, hC₂_open, hC₂_for, hC₂_obs,
                hC₂_sub, hC₂_Kprot_eq, hC₂_Kprot_pt, _, hX_OX1, hOX1_pt, hOX1_ev⟩ :=
              p1bStep3_p181_pushOff_and_pushDown_to_stage3 P2.T6₂ P2.collar_L_shrunk₂ P2.dec₂
                C hC_fin hC_open hC_for hC_obs (G7_neg_gp b.1 b.2) hab_ne_sig
                ((hGneg_fin b b).subset fun p hp => ⟨fun h => hp.1 (by simpa using h), hp.2⟩)
                (hGneg_open_own b.1 b.2) (fun m hm => hGneg_foreign b.1 b.2 m hm.symm) (hGneg_obs b.1 b.2)
                hCG_fin hCG_transv hCG_simple_C hCG_simple_G
                hΩr_open hGb_Ω hUb_Ω hKprot_cl hKprot_base hKprot_G_fin hKprot_disj_CG
                hX_fin hX_disj_G hX_disj_base
            -- **Stage B (`03A2`)**: Clear all Stage-3 hits of `C₂` on `r₃(h_b)` using private slot `q_use`, shrinking other live slots on `h_b`!
            let I_oth := {q : Fin (M_h h_b) // isLive rem' h_b q}
            let M_oth : ℕ := Fintype.card I_oth
            let eOth : Fin M_oth ≃ I_oth := (Fintype.equivFin I_oth).symm
            let S_use : P1BStep3P181HandleSlot (env h_b) := sl h_b q_use
            let S_oth : Fin M_oth → P1BStep3P181HandleSlot (env h_b) := fun r => sl h_b (eOth r).1
            let K_other_slots : Set M :=
              ⋃ h' : {h' : P181HandleIdx P2 // h' ≠ h_b},
                ⋃ q : {q : Fin (M_h h'.1) // isLive rem' h'.1 q}, (sl h'.1 q.1).closedCarrier
            have hKoth_slots_cl : IsClosed K_other_slots :=
              p181_04_slots_iUnion_isClosed (hSlots_lf.comp_injective Subtype.val_injective)
                (fun h' q => isLive rem' h'.1 q) (fun h' q => (sl h'.1 q).closedCarrier)
                (fun h' q => (sl h'.1 q).isCompact_closedCarrier)
                (fun h' q _ => ((hsl_sub h'.1 q).trans (st.slot_sub h'.1 q)).trans
                  (subset_iUnion (fun q' => (slots₀ h'.1 q').closedCarrier) q))
            obtain ⟨hBM_cl, hBM_cov, hBM_disj_reg⟩ :=
              p181BaseMinusRegInt_props (P2.T6₂ b.1) (P2.dec₂ b.1) h_b.2.1 h_b.2.2.1
                (P2.collar_L_shrunk₂ b.1 (P2.dec₂ b.1) h_b.2.1)
            let K_other : Set M :=
              OG.obstacleWExt ∪
              (⋃ m : {m : OG.κ // m ≠ b.1}, (P2.T6₂ m.1).baseCarrier) ∪
              p181BaseMinusRegInt (P2.T6₂ b.1) (P2.dec₂ b.1) h_b.2.1 h_b.2.2.1 ∪
              (⋃ p : P181PosIdx P2, range (F7_pos p.1 p.2).disc.disc.core) ∪
              range (G7_neg_gp b.1 b.2).disc.disc.core ∪
              K_other_neg ∪
              K_other_slots
            have hKother_cl : IsClosed K_other :=
              ((((((OG.isClosed_obstacleWExt.union (hFor_cl b.1)).union hBM_cl).union hF7posU_cl).union
                (isCompact_range (G7_neg_gp b.1 b.2).disc.disc.core.continuous).isClosed).union hKoth_neg_cl).union hKoth_slots_cl)
            let S3_b := ((P2.dec₂ b.1).r₃ h_b.2.1 h_b.2.2.1).surface
            have hReg_sub_S3 : (P2.T6₂ b.1).Φ '' (S3_b.parametrization '' S3_b.sites.regularInterior) ⊆
                (P2.T6₂ b.1).Φ '' S3_b.image :=
              image_mono (image_mono (by exact fun _ hs => hs.1.1))
            have hS3_sub_h2 : (P2.T6₂ b.1).Φ '' S3_b.image ⊆ (P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ h_b.2.1 h_b.2.2.1).support :=
              image_mono (((P2.dec₂ b.1).r₃ h_b.2.1 h_b.2.2.1).body.trans ((P2.dec₂ b.1).eq₃ h_b.2.1 h_b.2.2.1 ▸ Tower.stage _))
            have hS3_sub_base : (P2.T6₂ b.1).Φ '' S3_b.image ⊆ (P2.T6₂ b.1).baseCarrier :=
              hS3_sub_h2.trans (image_mono ((((P2.dec₂ b.1).eq₂ h_b.2.1 ▸ Tower.child_subset _ h_b.2.2.1).trans
                (congrArg Tower.support (P2.dec₂ b.1).eq₁ ▸ Tower.child_subset (P2.dec₂ b.1).h₁ h_b.2.1)).trans
                subset_union_left) |>.trans subset_union_left)
            have hKother_disj_reg : Disjoint K_other
                ((P2.T6₂ b.1).Φ '' (S3_b.parametrization '' S3_b.sites.regularInterior)) := by
              refine ((((((Disjoint.union_left ?_ ?_).union_left ?_).union_left ?_).union_left ?_).union_left ?_).union_left ?_)
              · rw [Set.disjoint_left]; rintro _ hO ⟨_, ⟨s, hs, rfl⟩, rfl⟩
                exact H5.U_sub_ext b.1 ((P2.T6₂ b.1).image_sub ⟨_, (env h_b).hr₃_W (mem_image_of_mem _ hs.1.1), rfl⟩) hO
              · refine disjoint_iUnion_left.mpr fun ⟨m, hm⟩ =>
                  (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hm).mono_right (hReg_sub_S3.trans hS3_sub_base)
              · exact hBM_disj_reg
              · exact disjoint_iUnion_left.mpr fun p =>
                  (p181_outletDisk_core_disj_stage3 P2.T6₂ P2.dec₂ (F7_pos p.1 p.2)
                    (hF7pos_open_own p.1 p.2) (fun m hm => hF7pos_foreign p.1 p.2 m hm.symm) h_b.2.1 h_b.2.2.1).mono_right hReg_sub_S3
              · exact (p181_outletDisk_core_disj_stage3 P2.T6₂ P2.dec₂ (G7_neg_gp b.1 b.2)
                  (hGneg_open_own b.1 b.2) (fun m hm => hGneg_foreign b.1 b.2 m hm.symm) h_b.2.1 h_b.2.2.1).mono_right hReg_sub_S3
              · exact disjoint_iUnion_left.mpr fun ⟨c, _, _⟩ =>
                  (p181_outletDisk_core_disj_stage3 P2.T6₂ P2.dec₂ (st.F_neg c)
                    (st.open_own c) (st.foreign_base c) h_b.2.1 h_b.2.2.1).mono_right hReg_sub_S3
              · refine disjoint_iUnion_left.mpr fun ⟨h', hh'⟩ => disjoint_iUnion_left.mpr fun q => ?_
                have hΩ_d : Disjoint (Ω_pkg h') ((P2.T6₂ b.1).Φ '' ((P2.dec₂ b.1).h₂ h_b.2.1 h_b.2.2.1).support) := by
                  by_cases hk : h'.1 = b.1
                  · exact (hΩ_other_h2 h').mono_right (p181OtherMinusH2_contains_other_h2 P2 hk.symm hh'.symm)
                  · exact (hΩ_foreign h' b.1 (Ne.symm hk)).mono_right
                      (image_mono ((((P2.dec₂ b.1).eq₂ h_b.2.1 ▸ Tower.child_subset _ h_b.2.2.1).trans
                        (congrArg Tower.support (P2.dec₂ b.1).eq₁ ▸ Tower.child_subset (P2.dec₂ b.1).h₁ h_b.2.1)).trans
                        subset_union_left) |>.trans subset_union_left)
                exact hΩ_d.mono (((hsl_sub h' q.1).trans (st.slot_sub h' q.1)).trans (slots₀ h' q.1).closedCarrier_subset_Ω)
                  (hReg_sub_S3.trans hS3_sub_h2)
            have hX_sub_K : X_keep ⊆ K_other := by
              rintro x ⟨_, hxU⟩
              obtain ⟨b', hb'_rem', hxb'⟩ := mem_iUnion₂.mp hxU
              have hb'_S : b' ∈ S_hit := hsub_S (Finset.mem_insert_of_mem hb'_rem')
              have hb'a : b' ≠ a := fun h => Nat.lt_irrefl _ (h ▸ (hhit_fin.mem_toFinset.mp hb'_S).1)
              have hb'b : b' ≠ b := fun h => hb_nrem (h ▸ hb'_rem')
              have hb'_unt : st.F_neg b' = G7_neg_gp b'.1 b'.2 :=
                st.untouched b' (by have := (hhit_fin.mem_toFinset.mp hb'_S).1; omega)
              exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b', hb'a, hb'b⟩, hb'_unt ▸ hxb'⟩))
            have hSuse_sub_sl0 : S_use.closedCarrier ⊆ (slots₀ h_b q_use).closedCarrier :=
              (hsl_sub h_b q_use).trans (st.slot_sub h_b q_use)
            have hSuse_sub_Ω : S_use.closedCarrier ⊆ Ω_pkg h_b :=
              hSuse_sub_sl0.trans (slots₀ h_b q_use).closedCarrier_subset_Ω
            have hSuse_disj_K : Disjoint S_use.closedCarrier K_other := by
              refine ((((((Disjoint.union_right ?_ ?_).union_right ?_).union_right ?_).union_right ?_).union_right ?_).union_right ?_)
              · exact (hΩ_obs h_b).mono_left hSuse_sub_Ω
              · exact disjoint_iUnion_right.mpr fun ⟨m, hm⟩ => (hΩ_foreign h_b m hm).mono_left hSuse_sub_Ω
              · refine Disjoint.union_right ((hSlot_rest h_b q_use).mono_left hSuse_sub_sl0)
                  ((hSlot_h3ax h_b q_use).mono hSuse_sub_sl0 subset_union_right)
              · exact disjoint_iUnion_right.mpr fun p => (hF7pos_disj_slots₀ p h_b q_use).symm.mono_left hSuse_sub_sl0
              · exact (hΩ_disj_neg h_b b).mono_left hSuse_sub_Ω
              · refine disjoint_iUnion_right.mpr fun ⟨c, _, _⟩ =>
                  (st.disj_liveSlot c h_b q_use (by rw [hq_use_symm]; dsimp only; omega)).symm.mono_left (hsl_sub h_b q_use)
              · exact disjoint_iUnion_right.mpr fun ⟨h', hh'⟩ => disjoint_iUnion_right.mpr fun q =>
                  (hΩ_pw hh'.symm).mono hSuse_sub_Ω
                    (((hsl_sub h' q.1).trans (st.slot_sub h' q.1)).trans (slots₀ h' q.1).closedCarrier_subset_Ω)
            have hSuse_sub_Kprot : S_use.closedCarrier ⊆ K_prot :=
              fun _ hx => Or.inr (mem_iUnion.mpr ⟨h_b, mem_iUnion.mpr ⟨⟨q_use, hq_use_live⟩, hx⟩⟩)
            have hSuse_disj_C₂ : Disjoint S_use.closedCarrier (range C₂.disc.disc.core) := by
              rw [Set.disjoint_left]; intro x hxS hxC₂
              have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ (hSuse_sub_Kprot hxS)
              exact Set.disjoint_left.mp (hC_slot h_b q_use hq_use_live) hxC hxS
            have hSoth_disj_Suse : ∀ r : Fin M_oth, Disjoint (S_oth r).closedCarrier S_use.closedCarrier := fun r => by
              have hne : (eOth r).1 ≠ q_use := fun h => hq_use_not_rem' (h ▸ (eOth r).2)
              exact (hSlot_pw h_b hne).mono ((hsl_sub h_b (eOth r).1).trans (st.slot_sub h_b (eOth r).1)) hSuse_sub_sl0
            have hSoth_pw : Pairwise fun r₁ r₂ : Fin M_oth => Disjoint (S_oth r₁).closedCarrier (S_oth r₂).closedCarrier := by
              intro r₁ r₂ hne
              have hne' : (eOth r₁).1 ≠ (eOth r₂).1 := fun h => hne (eOth.injective (Subtype.ext h))
              exact (hSlot_pw h_b hne').mono ((hsl_sub h_b (eOth r₁).1).trans (st.slot_sub h_b (eOth r₁).1))
                ((hsl_sub h_b (eOth r₂).1).trans (st.slot_sub h_b (eOth r₂).1))
            have hSoth_disj_C₂ : ∀ r : Fin M_oth, Disjoint (S_oth r).closedCarrier (range C₂.disc.disc.core) := fun r => by
              have hL : isLive (insert b rem') h_b (eOth r).1 := hLive_rem'_imp h_b (eOth r).1 (eOth r).2
              rw [Set.disjoint_left]; intro x hxS hxC₂
              have hxK : x ∈ K_prot := Or.inr (mem_iUnion.mpr ⟨h_b, mem_iUnion.mpr ⟨⟨(eOth r).1, hL⟩, hxS⟩⟩)
              have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ hxK
              exact Set.disjoint_left.mp (hC_slot h_b (eOth r).1 hL) hxC hxS
            have hSoth_z_inj : Function.Injective fun r : Fin M_oth => (S_oth r).zCenter := by
              intro r₁ r₂ hEq
              have hEq0 : (slots₀ h_b (eOth r₁).1).zCenter = (slots₀ h_b (eOth r₂).1).zCenter := by
                simpa only [P1BStep3P181HandleSlot.zCenter, S_oth, hsl_α h_b (eOth r₁).1, hsl_α h_b (eOth r₂).1] using hEq
              exact eOth.injective (Subtype.ext (hSlot_z_inj h_b hEq0))
            obtain ⟨C', S_oth', O_X2, hSoth'_α, hSoth'_sub, hC'_disj_S3, hC'_disj_Soth', hC'_fin,
                hC'_obs, hC'_sub, hC'_Koth_eq, hC'_Koth_pt, _, hX_OX2, hOX2_pt, hOX2_ev⟩ :=
              p1bStep3_p181_stage3_clear_hits_with_slots (env := env h_b) C₂ hC₂_fin hC₂_hits
                hKother_cl hKother_disj_reg hX_fin hX_sub_K
                S_use S_oth hSuse_disj_K hSuse_disj_C₂ hSoth_disj_Suse hSoth_pw hSoth_disj_C₂ hSoth_z_inj
            -- Update `sl` on `h_b` for live slots in `rem'`:
            let sl'_hb (q : Fin (M_h h_b)) : P1BStep3P181HandleSlot (env h_b) :=
              if hq : isLive rem' h_b q then S_oth' (eOth.symm ⟨q, hq⟩) else sl h_b q
            let sl' (h : P181HandleIdx P2) : Fin (M_h h) → P1BStep3P181HandleSlot (env h) :=
              if hh : h = h_b then hh ▸ sl'_hb else sl h
            have hsl'_at_hb (q : Fin (M_h h_b)) : sl' h_b q = sl'_hb q := by simp only [sl', dite_eq_left rfl]
            have hsl'_ne_hb {h : P181HandleIdx P2} (hh : h ≠ h_b) (q : Fin (M_h h)) : sl' h q = sl h q := by
              simp only [sl', dite_eq_right hh]
            have hsl'_α : ∀ h q, (sl' h q).α_slot = (slots₀ h q).α_slot := fun h q => by
              by_cases hh : h = h_b
              · subst hh; rw [hsl'_at_hb]; dsimp only [sl'_hb]
                by_cases hq : isLive rem' h_b q
                · rw [dite_eq_left hq, hSoth'_α]; dsimp only [S_oth]; rw [eOth.apply_symm_apply]; exact hsl_α h_b q
                · rw [dite_eq_right hq]; exact hsl_α h_b q
              · rw [hsl'_ne_hb hh]; exact hsl_α h q
            have hsl'_sub : ∀ h q, (sl' h q).closedCarrier ⊆ (st.slot h q).closedCarrier := fun h q => by
              by_cases hh : h = h_b
              · subst hh; rw [hsl'_at_hb]; dsimp only [sl'_hb]
                by_cases hq : isLive rem' h_b q
                · rw [dite_eq_left hq]
                  refine (hSoth'_sub _).trans ?_
                  dsimp only [S_oth]; rw [eOth.apply_symm_apply]; exact hsl_sub h_b q
                · rw [dite_eq_right hq]; exact hsl_sub h_b q
              · rw [hsl'_ne_hb hh]; exact hsl_sub h q
            have hC'_open : ∀ u : Euc2, ‖u‖ < 1 →
                C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ a.1).baseCarrier := by
              intro u hu hB
              let v : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr hu.le⟩
              have hcv : C'.disc.disc.core v = C'.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
                (C'.disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              have hcv2 : C₂.disc.disc.core v = C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) :=
                (C₂.disc.disc.extMap_eq (v, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
              by_cases hab1 : a.1 = b.1
              · by_cases hS3 : C'.disc.disc.core v ∈ (P2.T6₂ b.1).Φ '' S3_b.image
                · exact Set.disjoint_left.mp hC'_disj_S3 (mem_range_self v) hS3
                · have hK : C'.disc.disc.core v ∈ K_other :=
                    Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hBM_cov ⟨hab1 ▸ hcv ▸ hB, hS3⟩)))))
                  have hEq := hC'_Koth_pt v (Or.inr hK)
                  exact hC₂_open u hu ⟨hcv2 ▸ hEq ▸ hcv ▸ hB, hcv2 ▸ hEq ▸ hS3⟩
              · have hK : C'.disc.disc.core v ∈ K_other :=
                  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a.1, hab1⟩, hcv ▸ hB⟩))))))
                have hEq := hC'_Koth_pt v (Or.inr hK)
                have hNotS3 : C₂.disc.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ (P2.T6₂ b.1).Φ '' S3_b.image := fun hS3 =>
                  Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hab1)
                    (hcv2 ▸ hEq ▸ hcv ▸ hB) (hS3_sub_base hS3)
                exact hC₂_open u hu ⟨hcv2 ▸ hEq ▸ hcv ▸ hB, hNotS3⟩
            have hC'_for : ∀ m, m ≠ a.1 → Disjoint (range C'.disc.disc.core) (P2.T6₂ m).baseCarrier := fun m hm => by
              rw [Set.disjoint_left]; rintro x hxC' hxB
              by_cases hmb : m = b.1
              · subst hmb
                by_cases hS3 : x ∈ (P2.T6₂ b.1).Φ '' S3_b.image
                · exact Set.disjoint_left.mp hC'_disj_S3 hxC' hS3
                · have hK : x ∈ K_other := Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (hBM_cov ⟨hxB, hS3⟩)))))
                  have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hK
                  exact Set.disjoint_left.mp (hC₂_for b.1 hm) hxC₂ ⟨hxB, hS3⟩
              · have hK : x ∈ K_other :=
                  Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨m, hmb⟩, hxB⟩))))))
                have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hK
                have hNotS3 : x ∉ (P2.T6₂ b.1).Φ '' S3_b.image := fun hS3 =>
                  Set.disjoint_left.mp (p1bStep3_t6_baseCarrier_pairwise_disjoint P2.T6₂ hmb) hxB (hS3_sub_base hS3)
                exact Set.disjoint_left.mp (hC₂_for m hm) hxC₂ ⟨hxB, hNotS3⟩
            have hC'_mix : range C'.disc.disc.core ⊆ Ω_room := by
              intro x hxC'
              rcases hC'_sub hxC' with hxC₂ | ⟨hW | hΩ, _⟩
              · rcases hC₂_sub hxC₂ with hxC | ⟨hxΩ, _⟩
                · exact hC_mix hxC
                · exact hxΩ
              · exact hUb_Ω ((P2.T6₂ b.1).image_sub hW)
              · exact hΩhb_Ω hΩ
            have hC'_pos : ∀ p : P181PosIdx P2, Disjoint (range C'.disc.disc.core) (range (F7_pos p.1 p.2).disc.disc.core) := fun p => by
              rw [Set.disjoint_left]; intro x hxC' hxP
              have hxK : x ∈ K_other := Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hxP⟩))))
              have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hxK
              have hxKp : x ∈ K_prot := Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hxP⟩)))
              have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ hxKp
              exact Set.disjoint_left.mp (hC_pos p) hxC hxP
            have hC'_disj : ∀ c, c ≠ a → c ∉ rem' → Disjoint (range C'.disc.disc.core) (range (st.F_neg c).disc.disc.core) := by
              intro c hca hc_nrem'
              rw [Set.disjoint_left]; intro x hxC' hxFc
              by_cases hcb : c = b
              · subst hcb; rw [hb_unt] at hxFc
                have hxK : x ∈ K_other := Or.inl (Or.inl (Or.inr hxFc))
                have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hxK
                exact Set.disjoint_left.mp hC₂_disj_G hxC₂ hxFc
              · have hxK : x ∈ K_other := Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, hxFc⟩))
                have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hxK
                have hxKp : x ∈ K_prot := Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨c, hca, hcb⟩, hxFc⟩))
                have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ hxKp
                exact Set.disjoint_left.mp (hC_disj c hca (by simpa [Finset.mem_insert, hcb] using hc_nrem')) hxC hxFc
            have hC'_slot : ∀ h q, isLive rem' h q → Disjoint (range C'.disc.disc.core) (sl' h q).closedCarrier := by
              intro h q hL
              by_cases hh : h = h_b
              · subst hh; rw [hsl'_at_hb]; dsimp only [sl'_hb]; rw [dite_eq_left hL]
                exact hC'_disj_Soth' (eOth.symm ⟨q, hL⟩)
              · rw [hsl'_ne_hb hh]
                rw [Set.disjoint_left]; intro x hxC' hxS
                have hxK : x ∈ K_other := Or.inr (mem_iUnion.mpr ⟨⟨h, hh⟩, mem_iUnion.mpr ⟨⟨q, hL⟩, hxS⟩⟩)
                have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' hxK
                have hL' : isLive (insert b rem') h q := hLive_rem'_imp h q hL
                have hxKp : x ∈ K_prot := Or.inr (mem_iUnion.mpr ⟨h, mem_iUnion.mpr ⟨⟨q, hL'⟩, hxS⟩⟩)
                have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ hxKp
                exact Set.disjoint_left.mp (hC_slot h q hL') hxC hxS
            have hC'_rem : ∀ b' ∈ rem',
                range C'.disc.disc.core ∩ range (G7_neg_gp b'.1 b'.2).disc.disc.core =
                  range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b'.1 b'.2).disc.disc.core ∧
                (∀ u : ClosedD2, (C'.disc.disc.core u ∈ range (G7_neg_gp b'.1 b'.2).disc.disc.core ∨
                    (G7_neg_gp a.1 a.2).disc.disc.core u ∈ range (G7_neg_gp b'.1 b'.2).disc.disc.core) →
                  C'.disc.disc.core u = (G7_neg_gp a.1 a.2).disc.disc.core u ∧
                  discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc) := by
              intro b' hb'_rem'
              have hb'_S : b' ∈ S_hit := hsub_S (Finset.mem_insert_of_mem hb'_rem')
              have hb'a : b' ≠ a := fun h => Nat.lt_irrefl _ (h ▸ (hhit_fin.mem_toFinset.mp hb'_S).1)
              have hb'b : b' ≠ b := fun h => hb_nrem (h ▸ hb'_rem')
              have hb'_unt : st.F_neg b' = G7_neg_gp b'.1 b'.2 :=
                st.untouched b' (by have := (hhit_fin.mem_toFinset.mp hb'_S).1; omega)
              have hGb'_sub_K : range (G7_neg_gp b'.1 b'.2).disc.disc.core ⊆ K_other := fun _ hx =>
                Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b', hb'a, hb'b⟩, hb'_unt ▸ hx⟩))
              have hGb'_sub_Kp : range (G7_neg_gp b'.1 b'.2).disc.disc.core ⊆ K_prot := fun _ hx =>
                Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨b', hb'a, hb'b⟩, hb'_unt ▸ hx⟩))
              have hRem_b' := hC_rem b' (Finset.mem_insert_of_mem hb'_rem')
              refine ⟨?_, ?_⟩
              · ext x; constructor
                · rintro ⟨hxC', hxb'⟩
                  have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC'_Koth_eq hxC' (hGb'_sub_K hxb')
                  have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq hxC₂ (hGb'_sub_Kp hxb')
                  exact ⟨p181_inter_eq_left hRem_b'.1 hxC hxb', hxb'⟩
                · rintro ⟨hxGa, hxb'⟩
                  have hxC : x ∈ range C.disc.disc.core := p181_inter_eq_left hRem_b'.1.symm hxGa hxb'
                  have hxC₂ : x ∈ range C₂.disc.disc.core := p181_inter_eq_left hC₂_Kprot_eq.symm hxC (hGb'_sub_Kp hxb')
                  exact ⟨p181_inter_eq_left hC'_Koth_eq.symm hxC₂ (hGb'_sub_K hxb'), hxb'⟩
              · intro u hu
                have hu_X : C.disc.disc.core u ∈ X_keep := by
                  rcases hu with h1 | h2
                  · have hEq2 := hC'_Koth_pt u (Or.inr (hGb'_sub_K h1))
                    have hEq1 := hC₂_Kprot_pt u (hEq2 ▸ hGb'_sub_Kp h1)
                    exact ⟨mem_range_self u, mem_iUnion₂.mpr ⟨b', hb'_rem', hEq1 ▸ hEq2 ▸ h1⟩⟩
                  · have hEq0 := (hRem_b'.2 u (Or.inr h2)).1
                    exact ⟨mem_range_self u, mem_iUnion₂.mpr ⟨b', hb'_rem', hEq0 ▸ h2⟩⟩
                have hEq1 : C₂.disc.disc.core u = C.disc.disc.core u := hOX1_pt u (Or.inl (hX_OX1 hu_X))
                have hev1 : discCoreMap4D C₂.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc := hOX1_ev u (hX_OX1 hu_X)
                have hEq2 : C'.disc.disc.core u = C₂.disc.disc.core u := hOX2_pt u (Or.inl (hX_OX2 (hEq1 ▸ hu_X)))
                have hev2 : discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C₂.disc.disc := hOX2_ev u (hX_OX2 (hEq1 ▸ hu_X))
                have hCu_b' : C.disc.disc.core u ∈ range (G7_neg_gp b'.1 b'.2).disc.disc.core := by
                  rcases hu with h1 | h2
                  · exact hEq1 ▸ hEq2 ▸ h1
                  · exact (hRem_b'.2 u (Or.inr h2)).1 ▸ h2
                obtain ⟨hEq0, hev0⟩ := hRem_b'.2 u (Or.inl hCu_b')
                exact ⟨(hEq2.trans hEq1).trans hEq0, (hev2.trans hev1).trans hev0⟩
            exact ih (fun x hx => hsub_S (Finset.mem_insert_of_mem hx)) C' sl' hsl'_α hsl'_sub
              hC'_fin hC'_open hC'_for hC'_obs hC'_mix hC'_pos hC'_disj hC'_slot hC'_rem
      -- Invoke `hInner` on `S_hit` starting from `(st.F_neg a, st.slot)`!
      have hInit_disj : ∀ c, c ≠ a → c ∉ S_hit →
          Disjoint (range (st.F_neg a).disc.disc.core) (range (st.F_neg c).disc.disc.core) := by
        intro c hca hc_nS
        by_cases hlt : enum c < n
        · exact (st.disj_done c a hlt hca).symm
        · have hle : n ≤ enum c := not_lt.mp hlt
          have hne_e : enum a ≠ enum c := fun h => hca (henum_inj h).symm
          have hgt : enum a < enum c := lt_of_le_of_ne (ha_enum ▸ hle) hne_e
          rw [ha_eq0, st.untouched c hle, Set.disjoint_left]
          intro x hxa hxc
          exact hc_nS (hhit_fin.mem_toFinset.mpr ⟨hgt, ⟨x, hxa, hxc⟩⟩)
      have hInit_rem : ∀ b ∈ S_hit,
          range (st.F_neg a).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core =
            range (G7_neg_gp a.1 a.2).disc.disc.core ∩ range (G7_neg_gp b.1 b.2).disc.disc.core ∧
          (∀ u : ClosedD2, ((st.F_neg a).disc.disc.core u ∈ range (G7_neg_gp b.1 b.2).disc.disc.core ∨
              (G7_neg_gp a.1 a.2).disc.disc.core u ∈ range (G7_neg_gp b.1 b.2).disc.disc.core) →
            (st.F_neg a).disc.disc.core u = (G7_neg_gp a.1 a.2).disc.disc.core u ∧
            discCoreMap4D (st.F_neg a).disc.disc =ᶠ[𝓝 u.1] discCoreMap4D (G7_neg_gp a.1 a.2).disc.disc) := fun _ _ => by
        rw [ha_eq0]; exact ⟨rfl, fun _ _ => ⟨rfl, Filter.EventuallyEq.rfl⟩⟩
      obtain ⟨C_end, sl_end, hsl_end_α, hsl_end_sub, hCend_fin, hCend_open, hCend_for,
          hCend_obs, hCend_mix, hCend_pos, hCend_disj, hCend_slot⟩ :=
        hInner S_hit Subset.rfl (st.F_neg a) st.slot st.slot_α (fun _ _ => Subset.rfl)
          (st.fin_dp a) (st.open_own a) (st.foreign_base a) (st.obs_clear a) (st.mixed a)
          (st.disj_Fpos a) hInit_disj (fun h q hL => st.disj_liveSlot a h q ((hLive_init h q).mp hL)) hInit_rem
      let F_neg' (c : P181NegIdx P2) : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
          ((P2.T6₂ c.1).tower.terminalBoundary c.2.1) (P2.T6₂ c.1).Φ ((P2.T6₂ c.1).D_o c.2.1) ((P2.T6₂ c.1).U_mod c.2.1) :=
        if hc : c = a then hc ▸ C_end else st.F_neg c
      have hF'_a : F_neg' a = C_end := by simp only [F_neg', dite_eq_left rfl]
      have hF'_ne {c : P181NegIdx P2} (hc : c ≠ a) : F_neg' c = st.F_neg c := by simp only [F_neg', dite_eq_right hc]
      refine ⟨{
        F_neg := F_neg'
        slot := sl_end
        slot_α := hsl_end_α
        slot_sub := fun h q => (hsl_end_sub h q).trans (st.slot_sub h q)
        untouched := fun c hc => by
          have hca : c ≠ a := fun h => by rw [h, ha_enum] at hc; omega
          rw [hF'_ne hca]; exact st.untouched c (Nat.le_of_succ_le hc)
        fin_dp := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_fin
          · rw [hF'_ne hc]; exact st.fin_dp c
        open_own := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_open
          · rw [hF'_ne hc]; exact st.open_own c
        foreign_base := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_for
          · rw [hF'_ne hc]; exact st.foreign_base c
        obs_clear := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_obs
          · rw [hF'_ne hc]; exact st.obs_clear c
        mixed := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_mix
          · rw [hF'_ne hc]; exact st.mixed c
        disj_Fpos := fun c => by
          by_cases hc : c = a
          · subst hc; rw [hF'_a]; exact hCend_pos
          · rw [hF'_ne hc]; exact st.disj_Fpos c
        disj_done := fun c d hlt hcd => by
          by_cases hca : c = a
          · subst hca; rw [hF'_a, hF'_ne hcd.symm]; exact hCend_disj d hcd.symm
          · have hlt' : enum c < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun h => hca (henum_inj (h.trans ha_enum.symm)))
            by_cases hda : d = a
            · subst hda; rw [hF'_ne hca, hF'_a]; exact (hCend_disj c hca).symm
            · rw [hF'_ne hca, hF'_ne hda]; exact st.disj_done c d hlt' hcd
        disj_liveSlot := fun c h q hle => by
          by_cases hca : c = a
          · subst hca; rw [hF'_a]; exact hCend_slot h q hle
          · rw [hF'_ne hca]; exact (st.disj_liveSlot c h q (Nat.le_of_succ_le hle)).mono_right (hsl_end_sub h q) },
        fun c hc => hF'_ne fun h => hc (h ▸ ha_enum)⟩
    · -- No `a` with `enum a = n`: unchanged state!
      have hne_n : ∀ a : P181NegIdx P2, enum a ≠ n := fun a h => hex ⟨a, h⟩
      refine ⟨{
        F_neg := st.F_neg, slot := st.slot, slot_α := st.slot_α, slot_sub := st.slot_sub,
        untouched := fun a ha => st.untouched a (Nat.le_of_succ_le ha),
        fin_dp := st.fin_dp, open_own := st.open_own, foreign_base := st.foreign_base,
        obs_clear := st.obs_clear, mixed := st.mixed, disj_Fpos := st.disj_Fpos,
        disj_done := fun a b ha hne => st.disj_done a b (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) (hne_n a)) hne,
        disj_liveSlot := fun a h q hle => st.disj_liveSlot a h q (Nat.le_of_succ_le hle) }, fun _ _ => rfl⟩
  choose step hstep_eq using hStepEx
  let seq : ∀ n : ℕ, P181SepState P2 G7_neg_gp F7_pos Ω_pkg env enum M_h ePair slots₀ n :=
    Nat.rec st₀ step
  have hStab : ∀ (c : P181NegIdx P2) (n m : ℕ), enum c < n → n ≤ m → (seq m).F_neg c = (seq n).F_neg c := by
    intro c n m hlt hle
    induction hle with
    | refl => rfl
    | @step m' hnm' ih =>
        have hne : enum c ≠ m' := ne_of_lt (lt_of_lt_of_le hlt hnm')
        exact (hstep_eq m' (seq m') c hne).trans ih
  let F7_neg (a : P181NegIdx P2) : SwarmLevel4OutletDisk P.orient OG.obstacleWExt
      ((P2.T6₂ a.1).tower.terminalBoundary a.2.1) (P2.T6₂ a.1).Φ ((P2.T6₂ a.1).D_o a.2.1) ((P2.T6₂ a.1).U_mod a.2.1) :=
    (seq (enum a + 1)).F_neg a
  have hF7neg_pw : ∀ (a b : P181NegIdx P2), a ≠ b →
      Disjoint (range (F7_neg a).disc.disc.core) (range (F7_neg b).disc.disc.core) := by
    intro a b hab
    let N := max (enum a) (enum b) + 1
    have ha_eq : F7_neg a = (seq N).F_neg a := (hStab a (enum a + 1) N (Nat.lt_succ_self _) (by dsimp [N]; omega)).symm
    have hb_eq : F7_neg b = (seq N).F_neg b := (hStab b (enum b + 1) N (Nat.lt_succ_self _) (by dsimp [N]; omega)).symm
    rw [ha_eq, hb_eq]
    exact (seq N).disj_done a b (by dsimp [N]; omega) hab
  -- Step 5: Merge `F7_pos` (`(3, 10)`) and `F7_neg` (`(36, 120)`) into `P1BStep3Prop181Step3Data D H5`!
  let F7 (k : OG.κ) (t : (P2.T6₂ k).tower.Terminal) :
      SwarmLevel4OutletDisk P.orient OG.obstacleWExt
        ((P2.T6₂ k).tower.terminalBoundary t) (P2.T6₂ k).Φ ((P2.T6₂ k).D_o t) ((P2.T6₂ k).U_mod t) :=
    if ht : (P2.dec₂ k).isPlusTerminal t = true then F7_pos k ⟨t, ht⟩
    else F7_neg ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩
  have hF7_pos {k : OG.κ} {t : (P2.T6₂ k).tower.Terminal} (ht : (P2.dec₂ k).isPlusTerminal t = true) :
      F7 k t = F7_pos k ⟨t, ht⟩ := dite_eq_left ht
  have hF7_neg {k : OG.κ} {t : (P2.T6₂ k).tower.Terminal} (ht : (P2.dec₂ k).isPlusTerminal t ≠ true) :
      F7 k t = F7_neg ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ := dite_eq_right ht
  have hF7_pair : ∀ (k l : OG.κ) (t : (P2.T6₂ k).tower.Terminal) (s : (P2.T6₂ l).tower.Terminal),
      (⟨k, t⟩ : Σ m, (P2.T6₂ m).tower.Terminal) ≠ ⟨l, s⟩ →
      Disjoint (range (F7 k t).disc.disc.core) (range (F7 l s).disc.disc.core) := by
    intro k l t s hne
    by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
    · by_cases hs : (P2.dec₂ l).isPlusTerminal s = true
      · rw [hF7_pos ht, hF7_pos hs]
        exact hF7pos_pw ⟨k, ⟨t, ht⟩⟩ ⟨l, ⟨s, hs⟩⟩ (fun h => hne (by
          have h1 : k = l := congrArg Sigma.fst h
          cases h1; congr 1
          exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)))
      · rw [hF7_pos ht, hF7_neg hs]
        exact ((seq (enum ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩ + 1)).disj_Fpos
          ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩ ⟨k, ⟨t, ht⟩⟩).symm
    · by_cases hs : (P2.dec₂ l).isPlusTerminal s = true
      · rw [hF7_neg ht, hF7_pos hs]
        exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ + 1)).disj_Fpos
          ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ ⟨l, ⟨s, hs⟩⟩
      · rw [hF7_neg ht, hF7_neg hs]
        exact hF7neg_pw ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ ⟨l, ⟨s, Bool.eq_false_iff.mpr hs⟩⟩ (fun h => hne (by
          have h1 : k = l := congrArg Sigma.fst h
          cases h1; congr 1
          exact congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)))
  exact ⟨{
    T6' := P2.T6₂
    F7 := F7
    open_own := fun k t u hu => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos ht]; exact hF7pos_open_own k ⟨t, ht⟩ u hu
      · rw [hF7_neg ht]; exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ + 1)).open_own ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ u hu
    foreign_base := fun k t l hkl => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos ht]; exact hF7pos_foreign k ⟨t, ht⟩ l hkl
      · rw [hF7_neg ht]; exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ + 1)).foreign_base ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ l hkl.symm
    obs_clear := fun k t => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos ht]; exact hF7pos_obs k ⟨t, ht⟩
      · rw [hF7_neg ht]; exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ + 1)).obs_clear ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩
    pair_same := fun k t s hts => hF7_pair k k t s (fun h => hts (eq_of_heq (Sigma.mk.inj h).2))
    pair_cross := fun k l hkl t s => hF7_pair k l t s (fun h => hkl (congrArg Sigma.fst h))
    m_eps := 36
    m_del := 120
    hm_eps := by norm_num
    hm_del := by norm_num
    F7_mixed := fun k t x hx => by
      by_cases ht : (P2.dec₂ k).isPlusTerminal t = true
      · rw [hF7_pos ht] at hx; exact p1bStep3_mixedChain_mono (by norm_num) (by norm_num) (hF7pos_mixed k ⟨t, ht⟩ hx)
      · rw [hF7_neg ht] at hx; exact (seq (enum ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ + 1)).mixed ⟨k, ⟨t, Bool.eq_false_iff.mpr ht⟩⟩ hx }⟩

end CloseProp181Step3

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_uniDual_prop181_step3_uncond
