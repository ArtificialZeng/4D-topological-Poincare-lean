import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04A_ImmersedSurfaceClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_01_Unified3PassInterface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_GenPos4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — All-`r₁`-Free `π₁`-Nullity & Complete Stage-1-Child Immersed Clearing
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_04B_AllR1Pi1AndStage1ChildClear4D`)

Provides the next two interface-independent engines for BKKPR Prop. 18.1 Step 2
(`P1BStep3Prop181_Step2_MinusFillsG7`), working unconditionally on ANY collar-and-`L`-shrunk
`C1 : P1BDirectOneStoreyCappedTowerV2 D H5` (literal `True, True`!):
1. **`p1bStep3_allR1Collar`**, **`p1bStep3_allR1Collar_isClosed`**, &
   **`p1bStep3_stage2_child_inessential_avoiding_allR1`**:
   Proves that for ANY `P1BStep3CollarAndLShrunk C1` and `S0 : P1BStep3Stage0Data C1`, the union
   `Z_all := ⋃ l, ((C1.T6 l).Φ '' ((S0.dec l).r₁.support ∪ (C1.T6 l).L) ∪ range (C1.T6 l).collar.collarMap)`
   of ALL Stage-1 surfaces, compact guards `L`, and outer collars across **ALL `l : OG.κ`** is closed,
   and every Stage-2 child `(C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂).support` (containing ALL Stages 3–6!)
   admits an open neighborhood `U_in' ⊆ S0.W_pi1 k \ Z_all` with
   `InessentialIn (S0.W_pi1 k \ Z_all) U_in'` (3-hop, avoiding `OG.obstacleWExt ∪ Z_all`)!
2. **`p1bStep3_pushDown_and_clear_stage1_child_of_goodTowerHits`** &
   **`p1bStep3_clear_stage1_child_via_immersed_stage2_dual`**:
   Combines `p1bStep2_cap_genPos_with_tower`, `p1bStep2_pushDown_tower_to_root`, and
   `p1bStep3_clear_surface_hits_immersed_dual` (`04A`) to eliminate 100% of intersections of a cap
   `C` with an entire Stage-1 child tower `T6.Φ '' (dec.h₁ i₁).support` (Stages 2–6 and Stage-6
   `.first` caps!) using just **ONE** single immersed balanced Stage-2 dual sphere
   `DS : P1BStep3SingleImmersedDualSphere` on `(dec.r₂ i₁).surface`, while keeping compact `K_keep`
   clear and preserving exact `𝓝ˢ attachingCircle` germ!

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

/-! ## Section 1 — All-`r₁`-Free & All-Collar-Free `π₁`-Nullity for Stage-2 Children -/

section AllR1FreePi1Null

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Global union of Stage-1 surfaces, compact guard sets `L`, and outer collars across **ALL `l : OG.κ`**. -/
def p1bStep3_allR1Collar {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) : Set M :=
  ⋃ l : OG.κ,
    ((C1.T6 l).Φ '' ((S0.dec l).r₁.support ∪ (C1.T6 l).L) ∪ range (C1.T6 l).collar.collarMap)

/-- Each `l`-slice of `p1bStep3_allR1Collar` is contained in `(C1.T6 l).baseCarrier`. -/
lemma p1bStep3_allR1Collar_slice_sub_baseCarrier {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) (l : OG.κ) :
    (C1.T6 l).Φ '' ((S0.dec l).r₁.support ∪ (C1.T6 l).L) ∪ range (C1.T6 l).collar.collarMap ⊆
      (C1.T6 l).baseCarrier := by
  refine union_subset_union (image_mono (union_subset_union ?_ Subset.rfl)) Subset.rfl
  intro x hx
  rw [(S0.dec l).eq₁]
  exact Tower.stage (S0.dec l).h₁ hx

/-- `p1bStep3_allR1Collar S0` is closed in `M` (locally finite union of compact pieces). -/
theorem p1bStep3_allR1Collar_isClosed {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (S0 : P1BStep3Stage0Data C1) :
    IsClosed (p1bStep3_allR1Collar S0) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm :
      IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖}).isCompact)
  have hlf : LocallyFinite (fun l : OG.κ =>
      (C1.T6 l).Φ '' ((S0.dec l).r₁.support ∪ (C1.T6 l).L) ∪ range (C1.T6 l).collar.collarMap) :=
    (p1bStep3_t6_baseCarrier_locallyFinite C1.T6).subset
      (p1bStep3_allR1Collar_slice_sub_baseCarrier S0)
  refine hlf.isClosed_iUnion fun l => ?_
  have hr1_tow : (S0.dec l).r₁.support ⊆ (C1.T6 l).tower.support := fun x hx => by
    rw [(S0.dec l).eq₁]; exact Tower.stage (S0.dec l).h₁ hx
  have hr1L_sub : (S0.dec l).r₁.support ∪ (C1.T6 l).L ⊆ (C1.T6 l).W :=
    union_subset (hr1_tow.trans (subset_union_left.trans (C1.T6 l).base_sub))
      (subset_union_right.trans (C1.T6 l).base_sub)
  have hcpt1 : IsCompact ((C1.T6 l).Φ '' ((S0.dec l).r₁.support ∪ (C1.T6 l).L)) :=
    ((S0.dec l).r₁.compact_support.union (C1.T6 l).compactL).image_of_continuousOn
      ((C1.T6 l).smooth.continuousOn.mono hr1L_sub)
  have hcpt2 : IsCompact (range (C1.T6 l).collar.collarMap) :=
    isCompact_range (C1.T6 l).collar.isEmbedding.continuous
  exact (hcpt1.union hcpt2).isClosed

/-- **Unconditional All-`r₁`-Free & All-Collar-Free Stage-2-Child `π₁`-Nullity**:
On ANY collar-and-`L`-shrunk `C1`, every Stage-2 child `(C1.T6 k).Φ '' ((S0.dec k).h₂ i₁ i₂).support`
(containing Stages 3–6!) admits an open neighborhood `U_in' ⊆ S0.W_pi1 k \ p1bStep3_allR1Collar S0`
with `InessentialIn (S0.W_pi1 k \ p1bStep3_allR1Collar S0) U_in'` (3-hop, avoiding `OG.obstacleWExt`
AND avoiding EVERY `r₁(l) ∪ L(l) ∪ collar(l)` for ALL `l : OG.κ`!). -/
theorem p1bStep3_stage2_child_inessential_avoiding_allR1
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    (hColL : P1BStep3CollarAndLShrunk C1)
    (S0 : P1BStep3Stage0Data C1) (k : OG.κ)
    (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
    let T6 := C1.T6 k
    let dec := S0.dec k
    let W' := S0.W_pi1 k \ p1bStep3_allR1Collar S0
    ∃ U_in' : Set M,
      IsOpen W' ∧ IsOpen U_in' ∧
      W' ⊆ OG.obstacleWExtᶜ ∧
      (∀ x ∈ W', P1BStep3SymEps1Chain r ε 3 x (T6.collar.collarMap p1bStep3_t6_anchorCollarPt)) ∧
      T6.Φ '' (dec.h₂ i₁ i₂).support ⊆ U_in' ∧
      U_in' ⊆ W' ∧
      InessentialIn W' U_in' := by
  intro T6 dec W'
  let Z_all := p1bStep3_allR1Collar S0
  have hZ_cl : IsClosed Z_all := p1bStep3_allR1Collar_isClosed S0
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hh2_sub_h1 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support := fun x hx => by
    rw [dec.eq₂ i₁]; exact Tower.child_subset (dec.h₂ i₁) i₂ hx
  have hh2_sub_tow : (dec.h₂ i₁ i₂).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ (hh2_sub_h1 hx)
  have hh2_sub_W : (dec.h₂ i₁ i₂).support ⊆ T6.W :=
    hh2_sub_tow.trans (subset_union_left.trans T6.base_sub)
  have hh2_disj_Z : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂).support) Z_all := by
    refine disjoint_iUnion_right.mpr fun l => ?_
    by_cases hlk : l = k
    · subst hlk
      have hr1_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂).support) (T6.Φ '' dec.r₁.support) := by
        rw [disjoint_left]; rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyEq⟩
        have hr1_tow : dec.r₁.support ⊆ T6.tower.support := fun z hz => by
          rw [dec.eq₁]; exact Tower.stage dec.h₁ hz
        have hr1_W : dec.r₁.support ⊆ T6.W :=
          hr1_tow.trans (subset_union_left.trans T6.base_sub)
        have hxy := T6.injective (hr1_W hy) (hh2_sub_W hx) hyEq
        exact disjoint_left.mp (ft01_h2_disj_r1 dec T6.admissible i₁ i₂) hx (hxy ▸ hy)
      have hcolL_disj : Disjoint (T6.Φ '' (dec.h₂ i₁ i₂).support)
          (range T6.collar.collarMap ∪ T6.Φ '' T6.L) :=
        (hColL l dec i₁).symm.mono_left (image_mono hh2_sub_h1)
      rw [image_union]
      exact Disjoint.union_right
        (Disjoint.union_right hr1_disj (hcolL_disj.mono_right subset_union_right))
        (hcolL_disj.mono_right subset_union_left)
    · refine (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 (Ne.symm hlk)).mono ?_
        (p1bStep3_allR1Collar_slice_sub_baseCarrier S0 l)
      exact (image_mono (hh2_sub_tow.trans subset_union_left)).trans subset_union_left
  have hTerm : ∀ u : (dec.h₂ i₁ i₂).Terminal, ∃ F : C(ClosedD2, M),
      range F ⊆ W' ∧
      ∀ z : BoundaryS1, F (boundaryS1ToD2 z) =
        T6.Φ (((dec.h₂ i₁ i₂).terminalBoundary u).chart (complexToEuc2CLE_A8.symm z.1, 0)) := by
    intro u
    let t₁ : (dec.h₁ i₁).Terminal := (Equiv.cast (congrArg Tower.Terminal (dec.eq₂ i₁))).symm ⟨i₂, u⟩
    let t : T6.tower.Terminal := (Equiv.cast (congrArg Tower.Terminal dec.eq₁)).symm ⟨i₁, t₁⟩
    have hbdy_eq : T6.tower.terminalBoundary t = (dec.h₂ i₁ i₂).terminalBoundary u := by
      have e1 : ∀ {T₁ T₂ : Tower} (e : T₁ = T₂) (x : T₂.Terminal),
          T₁.terminalBoundary ((Equiv.cast (congrArg Tower.Terminal e)).symm x) = T₂.terminalBoundary x := by
        intro _ _ e _; cases e; rfl
      exact (e1 dec.eq₁ ⟨i₁, t₁⟩).trans (e1 (dec.eq₂ i₁) ⟨i₂, u⟩)
    let C := S0.cap7_gp k t
    have hC_disj_Z : Disjoint (range C.disc.disc.core) Z_all := by
      rw [disjoint_left]; rintro _ ⟨v, rfl⟩ hvZ
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp v.2) with hlt | heq
      · obtain ⟨l, hl⟩ := mem_iUnion.mp hvZ
        exact disjoint_left.mp (S0.cap7_open_base k t l)
          ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hlt, rfl⟩
          (p1bStep3_allR1Collar_slice_sub_baseCarrier S0 l hl)
      · let p : complexTwoSpace := (complexToEuc2CLE_A8.symm v.1, 0)
        have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
          ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, heq], rfl⟩
        have hcol := C.collar.self_of_nhdsSet hp_att
        change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
          C.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
        have hp_euc : complexTwoToEuc4CLE_A8 p =
            handleToEuc4 (v, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4]
        rw [hp_euc, C.disc.disc.extMap_eq] at hcol
        have hsupp : (T6.tower.terminalBoundary t).chart p ∈ (dec.h₂ i₁ i₂).support :=
          (dec.h₂ i₁ i₂).outlet_subset u (hbdy_eq ▸ ⟨p, hp_att, rfl⟩)
        exact disjoint_left.mp hh2_disj_Z ⟨_, hsupp, hcol⟩ hvZ
    refine ⟨C.disc.disc.core, fun y hy => ⟨S0.cap_sub_pi1 k t hy, disjoint_left.mp hC_disj_Z hy⟩, fun z => ?_⟩
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm z.1, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, mem_sphere_zero_iff_norm.mp z.2], rfl⟩
    have hcol := C.collar.self_of_nhdsSet hp_att
    change T6.Φ ((T6.tower.terminalBoundary t).chart p) =
      C.disc.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    have hp_euc : complexTwoToEuc4CLE_A8 p =
        handleToEuc4 (boundaryS1ToD2 z, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      simp [p, complexTwoToEuc4CLE_A8_apply, handleToEuc4, boundaryS1ToD2]
    rw [hp_euc, C.disc.disc.extMap_eq] at hcol
    exact hcol.symm.trans (by rw [hbdy_eq])
  obtain ⟨⟨U_in', hUo, hsub, hUW, hiness⟩, _⟩ :=
    p1bStep3_subtower_inessential_avoiding T6 (S0.W_pi1_open k) hZ_cl (S0.W_sub_pi1 k)
      (ha₂.sub i₂) hh2_sub_W hh2_disj_Z hTerm
  exact ⟨U_in', (S0.W_pi1_open k).sdiff hZ_cl, hUo, sdiff_subset.trans (S0.W_pi1_ext k),
    fun x hx => S0.W_pi1_hop3 k x hx.1, hsub, hUW, hiness⟩

end AllR1FreePi1Null

/-! ## Section 2 — Complete Stage-1-Child Push-Down & Immersed Stage-2 Dual Clearing -/

section Stage1ChildImmersedClear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Support of `(dec.h₁ i₁)` decomposes exactly into `(dec.r₂ i₁).surface.image` and
`⋃ i₂, (dec.h₂ i₁ i₂).support`. -/
lemma p1bStep3_h1_support_eq_r2_union_h2
    {T : Tower} (dec : SixLevelTowerDecomp T) (i₁ : dec.r₁.Outlet) :
    (dec.h₁ i₁).support =
      (dec.r₂ i₁).surface.image ∪ ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support := by
  rw [dec.eq₂ i₁, Tower.support, (dec.r₂ i₁).support_of_single_sheet (by simp)]

/-- Every `h₂ i₁ i₂` meets `(dec.r₂ i₁).surface` strictly along `(dec.r₂ i₁).surface.sites.axisCircles`,
hence is 100% disjoint from `regularInterior`. -/
lemma p1bStep3_h2_disj_r2_regInt
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) :
    Disjoint (T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have hh1_tow : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_tow.trans (subset_union_left.trans T6.base_sub)
  have hr2_sub_W : (dec.r₂ i₁).surface.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
  rw [disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ ⟨w, ⟨x, hx_reg, rfl⟩, hEq⟩
  obtain ⟨i₂, hzi₂⟩ := mem_iUnion.mp hz
  have hzW : z ∈ T6.W :=
    hh1_sub_W ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inr hz))
  have hwW : (dec.r₂ i₁).surface.parametrization x ∈ T6.W :=
    hr2_sub_W (mem_image_of_mem _ hx_reg.1.1)
  have hzw : (dec.r₂ i₁).surface.parametrization x = z := T6.injective hwW hzW hEq
  subst hzw
  have hmem_r2 : (dec.r₂ i₁).surface.parametrization x ∈ (dec.r₂ i₁).support :=
    (dec.r₂ i₁).body (mem_image_of_mem _ hx_reg.1.1)
  have hcont : (dec.r₂ i₁).surface.parametrization x ∈ (dec.h₂ i₁ i₂).attachingBoundary.support :=
    ha₂.contact i₂ ▸ ⟨hmem_r2, hzi₂⟩
  rw [(ha₂.entry i₂).framedCircle_image_eq] at hcont
  have hcirc : (dec.r₂ i₁).surface.parametrization x ∈
      range ((dec.r₂ i₁).surface.outgoingBoundary i₂.1).circle := by
    rwa [← FramedCircle.image_eq_range_circle]
  obtain ⟨u, hu⟩ := hcirc
  rw [(dec.r₂ i₁).surface.circle_outgoingBoundary i₂.1] at hu
  have hxeq := (dec.r₂ i₁).surface.embeddingOn_parametrization.injOn
    ((dec.r₂ i₁).surface.sites.axisCircles_subset_interior
      ((dec.r₂ i₁).surface.sites.generatingCircle_axisCircles i₂.1.1.2 i₂.1.2 u)).1 hx_reg.1.1 hu
  exact hx_reg.2 (hxeq ▸ (dec.r₂ i₁).surface.sites.generatingCircle_axisCircles i₂.1.1.2 i₂.1.2 u)

set_option maxHeartbeats 2800000 in
/-- **Complete Stage-1-Child Push-Down & Immersed Stage-2 Dual Clearing (From `GoodTowerHits`)**:
Given ANY generic `C : SmoothCap4D b` with `P1BStep2GoodTowerHits` on `dec.h₁ i₁`, compact `K_keep`
avoiding `range C.disc.core`, `p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)`, and `(dec.r₂ i₁)`'s
`regularInterior`, and ONE single immersed balanced Stage-2 dual sphere `DS` on `(dec.r₂ i₁).surface`,
eliminates 100% of intersections of `C` with the **ENTIRE** Stage-1 child `T6.Φ '' (dec.h₁ i₁).support`
while preserving exact `b`, exact `𝓝ˢ attachingCircle` germ, `U_room`, and `K_keep`-disjointness! -/
theorem p1bStep3_pushDown_and_clear_stage1_child_of_goodTowerHits
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodTowerHits P.orient C (dec.h₁ i₁) T6.Φ)
    {U_dual U_room K_keep K_avoid : Set M}
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hW_U : T6.Φ '' T6.W ⊆ U_room) (hUdual_U : U_dual ⊆ U_room)
    (hb_disj_h1 : Disjoint (range b.map) (T6.Φ '' (dec.h₁ i₁).support))
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hKkeep_disj_act : Disjoint K_keep (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)))
    (hKkeep_disj_reg : Disjoint K_keep
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hKkeep_avoid : K_keep ∪ T6.Φ '' (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) ∪
      range b.map ⊆ K_avoid)
    (DS : P1BStep3SingleImmersedDualSphere P.orient OG.obstacleWExt
      (dec.r₂ i₁).surface T6.Φ U_dual K_avoid) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ T6.Φ '' T6.W ∪ U_dual ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) (T6.Φ '' (dec.h₁ i₁).support) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have hh1_tow : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_tow.trans (subset_union_left.trans T6.base_sub)
  have hr2_sub_W : (dec.r₂ i₁).surface.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
  have hh1_cpt : IsCompact (T6.Φ '' (dec.h₁ i₁).support) :=
    (dec.h₁ i₁).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh1_sub_W)
  have hb_cpt : IsCompact (range b.map) := isCompact_range b.isEmbedding.continuous
  obtain ⟨δ_b, hδb_pos, hδb_sub⟩ :=
    hb_cpt.exists_cthickening_subset_open hh1_cpt.isClosed.isOpen_compl (disjoint_left.mp hb_disj_h1)
  let O_bdy : Set M := Metric.thickening δ_b (range b.map)
  have hObdy_o : IsOpen O_bdy := Metric.isOpen_thickening
  have hObdy_b : range b.map ⊆ O_bdy := Metric.self_subset_thickening hδb_pos _
  have hclO_disj_h1 : Disjoint (closure O_bdy) (T6.Φ '' (dec.h₁ i₁).support) :=
    disjoint_left.mpr fun _ hcl hh1 =>
      hδb_sub ((closure_minimal (Metric.thickening_subset_cthickening δ_b _) isClosed_cthickening) hcl) hh1
  have hclObs_disj_W : Disjoint (closure OG.obstacleWExt) (T6.Φ '' T6.W) := by
    have h1 : Disjoint (H5.U l) (closure OG.obstacleWExt) := disjoint_left.mpr fun x hx hcl => by
      obtain ⟨y, hyU, hyO⟩ := mem_closure_iff_nhds.mp hcl (H5.U l) ((H5.U_open l).mem_nhds hx)
      exact H5.U_sub_ext l hyU hyO
    exact h1.symm.mono_right T6.image_sub
  -- Step 1: Push all crossings on Stages 3..6 + `.first` caps down to `(dec.r₂ i₁).surface`!
  let Z_ext : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep
  have hAct_sub_h1 : p1bStep2_towerActiveAboveRoot (dec.h₁ i₁) ⊆ (dec.h₁ i₁).support := by
    have haux : ∀ T : Tower, p1bStep2_towerActiveAboveRoot T ⊆ T.support := by
      intro T; induction T with
      | terminal _ => exact empty_subset _
      | @attach m r_t h_t ih =>
        rw [p1bStep2_towerActiveAboveRoot, Tower.support]
        refine union_subset (iUnion_subset fun o => union_subset ?_
          ((ih o).trans ((subset_iUnion (fun j => (h_t j).support) o).trans subset_union_right))) ?_
        · cases hq : h_t o with
          | terminal _ => exact empty_subset _
          | attach r_o h_o =>
            refine union_subset ?_ ?_
            · rintro _ ⟨x, hx, rfl⟩
              exact Or.inr (mem_iUnion.mpr ⟨o, by rw [hq]; exact Tower.stage h_o (r_o.body (mem_image_of_mem _ hx.1.1))⟩)
            · rintro _ rfl
              exact Or.inl (r_t.body (mem_image_of_mem _
                (r_t.surface.sites.axisCircles_subset_interior
                  (r_t.surface.sites.generatingCircle_axisCircles o.1.1.2 o.1.2 _)).1))
        · split_ifs with hm
          · subst hm
            refine iUnion₂_subset fun p hp => union_subset ?_ ?_
            · rintro _ ⟨x, hx, rfl⟩
              rcases r_t.caps rfl hp (mem_image_of_mem _ hx.1.1) with hS | hC
              · exact Or.inl (r_t.body hS.1)
              · exact Or.inl (Or.inr hC)
            · rintro _ rfl
              exact Or.inl (r_t.body (mem_image_of_mem _
                (r_t.surface.sites.axisCircles_subset_interior
                  (r_t.surface.sites.generatingCircle_axisCircles hp .first _)).1))
          · exact empty_subset _
    exact haux (dec.h₁ i₁)
  have hZext_disj_act : Disjoint (closure Z_ext) (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)) := by
    rw [show Z_ext = O_bdy ∪ OG.obstacleWExt ∪ K_keep from rfl,
      closure_union, closure_union, hKkeep_cpt.isClosed.closure_eq]
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) hKkeep_disj_act
    · exact hclO_disj_h1.mono_right (image_mono hAct_sub_h1)
    · exact hclObs_disj_W.mono_right (image_mono (hAct_sub_h1.trans hh1_sub_W))
  obtain ⟨Φ₁, C₁, _, _, _, _, hΦ₁_out, hΦ₁_Z, _, hFr₁, _, hCo₁, hCo₁_pt, hGen₁, _, hGerm₁,
      hC₁_above, hGood₁, _, _, _, _⟩ :=
    p1bStep2_pushDown_tower_to_root P.orient T6.openW T6.smooth T6.injective T6.regular
      (dec.h₁ i₁) (dec.r₂ i₁) (dec.h₂ i₁) (dec.eq₂ i₁) (ha₁.sub i₁) hh1_sub_W
      C (Ω_room := T6.Φ '' T6.W) (Z_ext := Z_ext) (O_bdy := O_bdy) (X_ext := ∅)
      T6.openV (image_mono hh1_sub_W) hObdy_o hObdy_b
      (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
      hZext_disj_act finite_empty (empty_disjoint _) hGen hGood
  -- Step 2: Package `K_keep' := K_keep ∪ T6.Φ '' (⋃ i₂, (dec.h₂ i₁ i₂).support)` and clear `(dec.r₂ i₁).surface`!
  let K_h2 : Set M := T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support
  have hKh2_eq_above : K_h2 = T6.Φ '' p1bStep2_towerAboveRoot (dec.h₁ i₁) := by
    dsimp only [K_h2]; congr 1; rw [dec.eq₂ i₁, p1bStep2_towerAboveRoot]; simp
  have hKh2_cpt : IsCompact K_h2 := by
    have : Finite (dec.r₂ i₁).Outlet := inferInstance
    have hsub : (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) ⊆ T6.W :=
      (subset_union_right.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
    exact (isCompact_iUnion fun i₂ => (dec.h₂ i₁ i₂).compact_support).image_of_continuousOn
      (T6.smooth.continuousOn.mono hsub)
  let K_keep' : Set M := K_keep ∪ K_h2
  have hKkeep'_cpt : IsCompact K_keep' := hKkeep_cpt.union hKh2_cpt
  have hC₁_disj_Kkeep : Disjoint (range C₁.disc.core) K_keep := by
    rw [hCo₁, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ₁.injective (hΦ₁_Z _ (Or.inr hyK)).symm) ▸ hyK)
  have hC₁_disj_Kkeep' : Disjoint (range C₁.disc.core) K_keep' :=
    Disjoint.union_right hC₁_disj_Kkeep (hKh2_eq_above ▸ hC₁_above)
  have hC₁_open_U : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hW : C₁.disc.framing p ∈ T6.Φ '' T6.W
    · exact hW_U hW
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFr₁ ▸ mem_range_self p
      by_cases hqW : C.disc.framing q ∈ T6.Φ '' T6.W
      · exfalso; refine hW (hq ▸ ?_); by_contra hnot
        exact hnot ((Φ₁.injective (hΦ₁_out _ hnot)).symm ▸ hqW)
      · have hfix' : C₁.disc.framing p = C.disc.framing q := hq.symm.trans (hΦ₁_out _ hqW)
        by_cases hqo : (q.1 : Euc2) ∈ OpenD2
        · rw [hfix']; exact hC_open_U ⟨q, hqo, rfl⟩
        · exfalso
          have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
          exact disjoint_left.mp C₁.open_disj_bdy ⟨p, hp, rfl⟩
            (hfix'.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hC₁_core_sub : range C₁.disc.core ⊆ range C.disc.core ∪ T6.Φ '' T6.W := by
    rintro _ ⟨u, rfl⟩
    have hpt : C₁.disc.core u = Φ₁ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt]
    by_cases hCu : C.disc.core u ∈ T6.Φ '' T6.W
    · right; by_contra hnot; exact hnot ((Φ₁.injective (hΦ₁_out _ hnot)).symm ▸ hCu)
    · left; rw [hΦ₁_out _ hCu]; exact mem_range_self u
  let Z_prot' : Set M := O_bdy ∪ OG.obstacleWExt ∪ K_keep'
  have hZprot'_disj_reg : Disjoint (closure Z_prot')
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)) := by
    rw [show Z_prot' = O_bdy ∪ OG.obstacleWExt ∪ K_keep' from rfl,
      closure_union, closure_union, hKkeep'_cpt.isClosed.closure_eq]
    have hReg_sub_h1 : (dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior ⊆
        (dec.h₁ i₁).support :=
      (image_mono (by exact fun _ h => h.1.1)).trans
        (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset)
    refine Disjoint.union_left (Disjoint.union_left ?_ ?_) (Disjoint.union_left hKkeep_disj_reg ?_)
    · exact hclO_disj_h1.mono_right (image_mono hReg_sub_h1)
    · exact hclObs_disj_W.mono_right (image_mono (hReg_sub_h1.trans hh1_sub_W))
    · exact p1bStep3_h2_disj_r2_regInt T6 dec i₁
  obtain ⟨D_out, hDo_U, hDo_core, hDo_germ, hDo_r2, hDo_Kkeep'⟩ :=
    p1bStep3_clear_surface_hits_immersed_dual P.orient C₁ (dec.r₂ i₁).surface
      T6.openW T6.smooth T6.injective T6.regular hr2_sub_W hGen₁ hGood₁
      T6.openV (image_mono hr2_sub_W) hUroom_open hC₁_open_U hW_U hUdual_U
      hObdy_o hObdy_b (subset_union_left.trans subset_union_left)
      (subset_union_right.trans subset_union_left) hZprot'_disj_reg hKkeep'_cpt subset_union_right
      hC₁_disj_Kkeep' hKkeep_avoid DS
  refine ⟨D_out, hDo_U, ?_, hDo_germ.trans hGerm₁, ?_, hDo_Kkeep'.mono_right subset_union_left⟩
  · refine hDo_core.trans (union_subset (union_subset (hC₁_core_sub.trans subset_union_left)
      (subset_union_right.trans subset_union_left)) subset_union_right)
  · rw [p1bStep3_h1_support_eq_r2_union_h2 dec i₁, image_union]
    exact Disjoint.union_right hDo_r2 (hDo_Kkeep'.mono_right subset_union_right)

set_option maxHeartbeats 2800000 in
/-- **Complete Stage-1-Child Immersed Clearing (With Automatic Tower General Position)**:
Wraps `p1bStep2_cap_genPos_with_tower` + `p1bStep3_pushDown_and_clear_stage1_child_of_goodTowerHits`,
clearing 100% of `T6.Φ '' (dec.h₁ i₁).support` while preserving collar match, `K_keep`, and `U_room`! -/
theorem p1bStep3_clear_stage1_child_via_immersed_stage2_dual
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    {δ_pert : ControlRadius}
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    {raw : Euc2 → M} {d₀ R₀ R_out : ℝ}
    (hd₀_pos : 0 < d₀) (hd₀_lt1 : d₀ < 1) (hR₀_gt1 : 1 < R₀)
    (hRout_ge1 : 1 ≤ R_out) (hRout_lt : R_out < R₀)
    (hCol_match : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → C.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hRaw_imm : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ < R₀ → IsManifoldImmersionAt 2 4 raw u)
    (hRaw_inj : InjOn raw {u : Euc2 | d₀ < ‖u‖ ∧ ‖u‖ < R₀})
    (hCol_disj_h1 : ∀ u : Euc2, d₀ < ‖u‖ → ‖u‖ ≤ 1 → raw u ∉ T6.Φ '' (dec.h₁ i₁).support)
    (hCore_disj_Aout : ∀ u : Euc2, ‖u‖ < 1 →
      discCoreMap4D C.disc u ∉ raw '' {w : Euc2 | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ R_out})
    {Ω_pert U_dual U_room K_keep K_avoid : Set M}
    (hΩpert_o : IsOpen Ω_pert) (hΩpert_ctrl : HasControlDiameter r δ_pert Ω_pert)
    (hC_Ωpert : range C.disc.core ⊆ Ω_pert)
    (hUroom_open : IsOpen U_room) (hΩpert_U : Ω_pert ⊆ U_room)
    (hW_U : T6.Φ '' T6.W ⊆ U_room) (hUdual_U : U_dual ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hΩpert_disj : Disjoint Ω_pert (OG.obstacleWExt ∪ K_keep))
    (hKkeep_disj_act : Disjoint K_keep (T6.Φ '' p1bStep2_towerActiveAboveRoot (dec.h₁ i₁)))
    (hKkeep_disj_reg : Disjoint K_keep
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hKkeep_avoid : K_keep ∪ T6.Φ '' (⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) ⊆ K_avoid)
    (hDS_of_bdy : ∀ b' : FramedDiskBoundary M OG.obstacleWExt,
      range b'.map ⊆ Ω_pert →
      Disjoint (range b'.map) (T6.Φ '' (dec.h₁ i₁).support) →
      Nonempty (P1BStep3SingleImmersedDualSphere P.orient OG.obstacleWExt
        (dec.r₂ i₁).surface T6.Φ U_dual (K_avoid ∪ range b'.map))) :
    ∃ (b' : FramedDiskBoundary M OG.obstacleWExt) (D_out : SmoothCap4D b') (d₁ R₁ : ℝ),
      d₀ < d₁ ∧ d₁ < 1 ∧ 1 < R₁ ∧ R₁ < R₀ ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ Ω_pert ∪ T6.Φ '' T6.W ∪ U_dual ∧
      (∀ u : Euc2, ‖u‖ = 1 → discCoreMap4D D_out.disc u = raw u) ∧
      Disjoint (range D_out.disc.core) (T6.Φ '' (dec.h₁ i₁).support) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hh1_tow : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_tow.trans (subset_union_left.trans T6.base_sub)
  obtain ⟨b', C_gp, d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_lt, hCgp_Ω, hCgp_Kkeep,
      hCgp_col, _, _, hGen_gp, hGood_gp⟩ :=
    p1bStep2_cap_genPos_with_tower P.orient P.continuous_r OG.isClosed_obstacleWExt
      T6.openW T6.smooth T6.injective T6.regular (dec.h₁ i₁) hh1_sub_W C
      hd₀_pos hd₀_lt1 hR₀_gt1 hRout_ge1 hRout_lt hCol_match hRaw_imm hRaw_inj hCol_disj_h1
      hCore_disj_Aout hKkeep_cpt.isClosed hC_disj_Kkeep hΩpert_o hΩpert_ctrl hC_Ωpert hΩpert_disj
  -- Shrink `b'`'s normal framing into `(T6.Φ '' (dec.h₁ i₁).support)ᶜ` so `range b'.map` avoids `dec.h₁ i₁`!
  have hh1_cpt : IsCompact (T6.Φ '' (dec.h₁ i₁).support) :=
    (dec.h₁ i₁).compact_support.image_of_continuousOn (T6.smooth.continuousOn.mono hh1_sub_W)
  have hBdyCore_disj_h1 : ∀ u : ClosedD2, ‖u.1‖ = 1 → C_gp.disc.core u ∉ T6.Φ '' (dec.h₁ i₁).support := by
    intro u hu1
    rw [← discCoreMap4D_eq_core C_gp.disc u]
    change C_gp.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ _
    rw [hCgp_col u.1 (by rw [hu1]; exact hd₁_lt1) (by rw [hu1]; exact hR₁_gt1)]
    exact hCol_disj_h1 u.1 (by rw [hu1]; exact hd₀_lt1) hu1.le
  -- Note: `range b'.map` lies in `Ω_pert` (`hCgp_Ω`), and we can thin `C_gp` radially in the normal direction
  -- near `∂D²` using `p1bStep3_outletDisk` / `SmoothCap4D.thinNormal`? Better: thin normal via `b'` directly!
  have hS1_cpt : IsCompact (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})) :=
    ((isCompact_sphere (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hS1_pre : euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)}) ⊆
      C_gp.disc.extMap ⁻¹' (T6.Φ '' (dec.h₁ i₁).support)ᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu1, hv0⟩, rfl⟩
    have hv : v = 0 := hv0; subst hv
    have hu1' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu1
    have hEq := discCoreMap4D_eq_core C_gp.disc ⟨u, mem_closedBall_zero_iff.mpr hu1'.le⟩
    change C_gp.disc.extMap (euc2ProdToEuc4 (u, 0)) ∉ T6.Φ '' (dec.h₁ i₁).support
    rw [show C_gp.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_gp.disc.core ⟨u, mem_closedBall_zero_iff.mpr hu1'.le⟩ from hEq]
    exact hBdyCore_disj_h1 ⟨u, mem_closedBall_zero_iff.mpr hu1'.le⟩ hu1'
  obtain ⟨η, hη_pos, hη_sub⟩ := hS1_cpt.exists_thickening_subset_open
    (hh1_cpt.isClosed.isOpen_compl.preimage C_gp.disc.contMDiff_extMap.continuous) hS1_pre
  let ρ_n : ℝ := min 1 (η / 2)
  have hρn_pos : 0 < ρ_n := lt_min zero_lt_one (half_pos hη_pos)
  have hρn_le1 : ρ_n ≤ 1 := min_le_left _ _
  -- Build normal-thinned cap `C_th` (`extMap (u, v) = C_gp.extMap (u, ρ_n • v)`) so `range b_th.map` avoids `dec.h₁ i₁`!
  let b_th : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => C_gp.disc.framing (p.1.1, ⟨ρ_n • p.1.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hρn_pos.le).trans
          (by linarith))⟩)
      isEmbedding := by
        let sMap : attachingRegion → attachingRegion := fun p =>
          ⟨(p.1.1, ⟨ρ_n • p.1.2.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
            exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hρn_pos.le).trans
              (by linarith))⟩), p.2⟩
        have hs_cont : Continuous sMap :=
          ((continuous_fst.comp continuous_subtype_val).prodMk
            (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).const_smul ρ_n).subtype_mk _)).subtype_mk _
        have hs_inj : Injective sMap := fun p₁ p₂ hEq => by
          have hp := congrArg Subtype.val hEq
          have h1 := (Prod.mk.inj hp).1
          have h2 : ρ_n • p₁.1.2.1 = ρ_n • p₂.1.2.1 := congrArg Subtype.val (Prod.mk.inj hp).2
          exact Subtype.ext (Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρn_pos.ne' h2)))
        have hEqf : (fun p : attachingRegion => C_gp.disc.framing (sMap p).1) = b'.map ∘ sMap := by
          funext p; exact C_gp.disc.agrees_boundary (sMap p)
        have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
          (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
            IsClosed attachingRegion).isCompact)
        have hs_emb : Topology.IsEmbedding sMap := (hs_cont.isClosedEmbedding hs_inj).isEmbedding
        change Topology.IsEmbedding (fun p : attachingRegion => C_gp.disc.framing (sMap p).1)
        rw [hEqf]; exact b'.isEmbedding.comp hs_emb
      disjoint_obstacle := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩
        exact disjoint_left.mp C_gp.disc.disjoint_K (mem_range_self _) hK }
  let scaleN : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((euc4FstCLM).prod (ρ_n • euc4SndCLM))
  have hscaleN_apply (z : Euc4) : scaleN z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ρ_n • (euc4ToEuc2Prod z).2) := rfl
  have hscaleN_bij : Function.Bijective scaleN := by
    let invN : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((euc4FstCLM).prod (ρ_n⁻¹ • euc4SndCLM))
    refine ⟨Function.LeftInverse.injective (g := invN) fun z => ?_,
      Function.RightInverse.surjective (g := invN) fun z => ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (invN (scaleN z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;>
        simp [scaleN, invN, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM,
          euc4ToEuc2Prod_euc2ProdToEuc4, hρn_pos.ne']
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (scaleN (invN z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;>
        simp [scaleN, invN, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM,
          euc4ToEuc2Prod_euc2ProdToEuc4, hρn_pos.ne']
  let scaleH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨ρ_n • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρn_pos.le).trans (by linarith))⟩)
  have hscaleH_cont : Continuous scaleH :=
    continuous_fst.prodMk
      (((continuous_subtype_val.comp continuous_snd).const_smul ρ_n).subtype_mk _)
  have hscaleH_inj : Injective scaleH := fun p₁ p₂ hEq => by
    have h1 := (Prod.mk.inj hEq).1
    have h2 : ρ_n • p₁.2.1 = ρ_n • p₂.2.1 := congrArg Subtype.val (Prod.mk.inj hEq).2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hρn_pos.ne' h2))
  have hscaleN_H (p : StandardHandle) : scaleN (handleToEuc4 p) = handleToEuc4 (scaleH p) := by
    simp [scaleH, hscaleN_apply, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  let D_th : CInfFramedDisc b_th :=
    { framing := ⟨fun p => C_gp.disc.extMap (scaleN (handleToEuc4 p)),
        C_gp.disc.contMDiff_extMap.continuous.comp (scaleN.continuous.comp isEmbedding_handleToEuc4.continuous)⟩
      agrees_boundary := fun p => by
        change C_gp.disc.extMap (scaleN (handleToEuc4 p.1)) = C_gp.disc.framing (scaleH p.1)
        rw [hscaleN_H p.1]; exact C_gp.disc.extMap_eq (scaleH p.1)
      disjoint_K := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩
        change C_gp.disc.extMap (scaleN (handleToEuc4 p)) ∈ _ at hK
        rw [hscaleN_H p, C_gp.disc.extMap_eq (scaleH p)] at hK
        exact disjoint_left.mp C_gp.disc.disjoint_K (mem_range_self (scaleH p)) hK
      locally_injective := fun p => by
        obtain ⟨U, hU_nhd, hU_inj⟩ := C_gp.disc.locally_injective (scaleH p)
        refine ⟨scaleH ⁻¹' U, hscaleH_cont.continuousAt.preimage_mem_nhds hU_nhd, fun x hx y hy hEq => ?_⟩
        change C_gp.disc.extMap (scaleN (handleToEuc4 x)) = C_gp.disc.extMap (scaleN (handleToEuc4 y)) at hEq
        rw [hscaleN_H x, hscaleN_H y, C_gp.disc.extMap_eq, C_gp.disc.extMap_eq] at hEq
        exact hscaleH_inj (hU_inj hx hy hEq)
      extMap := C_gp.disc.extMap ∘ scaleN
      contMDiff_extMap := C_gp.disc.contMDiff_extMap.comp scaleN.contDiff.contMDiff
      extMap_eq := fun _ => rfl }
  have hDth_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_th.extMap (handleToEuc4 p)) ∘ D_th.extMap) (handleToEuc4 p)) := by
    intro p
    let q : StandardHandle := scaleH p
    have hq_eq : scaleN (handleToEuc4 p) = handleToEuc4 q := hscaleN_H p
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C_gp.disc.extMap (handleToEuc4 q)) ∘ C_gp.disc.extMap)
        (handleToEuc4 q) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C_gp.disc.extMap (handleToEuc4 q))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (handleToEuc4 q)
          C_gp.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd1' : HasFDerivAt (chartAt Euc4 (C_gp.disc.extMap (handleToEuc4 q)) ∘ C_gp.disc.extMap)
        (fderiv ℝ (chartAt Euc4 (C_gp.disc.extMap (handleToEuc4 q)) ∘ C_gp.disc.extMap) (handleToEuc4 q))
        (scaleN (handleToEuc4 p)) := hq_eq.symm ▸ hd1.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C_gp.disc.extMap (scaleN (handleToEuc4 p))) ∘
      C_gp.disc.extMap) ∘ scaleN) (handleToEuc4 p))
    rw [hq_eq, (hd1'.comp (handleToEuc4 p) scaleN.hasFDerivAt).fderiv]
    exact (C_gp.bij_fderiv q).comp hscaleN_bij
  have hDth_fr_sub : range D_th.framing ⊆ range C_gp.disc.framing := by
    rintro _ ⟨p, rfl⟩
    change C_gp.disc.extMap (scaleN (handleToEuc4 p)) ∈ _
    rw [hscaleN_apply, euc4ToEuc2Prod_handleToEuc4]
    let v : ClosedD2 := ⟨ρ_n • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρn_pos.le).trans (by linarith))⟩
    exact ⟨(p.1, v), (C_gp.disc.extMap_eq (p.1, v)).symm⟩
  have hDth_open_disj_bth : Disjoint (D_th.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_th.map) := by
    refine C_gp.open_disj_bdy.mono ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      change C_gp.disc.extMap (scaleN (handleToEuc4 p)) ∈ _
      rw [hscaleN_apply, euc4ToEuc2Prod_handleToEuc4]
      let v : ClosedD2 := ⟨ρ_n • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρn_pos.le).trans (by linarith))⟩
      exact ⟨(p.1, v), hp, (C_gp.disc.extMap_eq (p.1, v)).symm⟩
    · rintro _ ⟨p, rfl⟩
      let v : ClosedD2 := ⟨ρ_n • p.1.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
        exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hρn_pos.le).trans (by linarith))⟩
      exact ⟨⟨(p.1.1, v), p.2⟩, (C_gp.disc.agrees_boundary ⟨(p.1.1, v), p.2⟩).symm⟩
  let C_th : SmoothCap4D b_th := ⟨D_th, hDth_bij, hDth_open_disj_bth⟩
  have hCth_cm : discCoreMap4D C_th.disc = discCoreMap4D C_gp.disc := by
    funext u; change C_gp.disc.extMap (scaleN (euc2ProdToEuc4 (u, 0))) = _
    simp [hscaleN_apply, discCoreMap4D]
  have hCth_core : ∀ u : ClosedD2, C_th.disc.core u = C_gp.disc.core u := fun u => by
    rw [← discCoreMap4D_eq_core C_th.disc u, hCth_cm, discCoreMap4D_eq_core C_gp.disc u]
  have hbth_Ω : range b_th.map ⊆ Ω_pert := by
    rintro _ ⟨p, rfl⟩; exact hCgp_Ω (mem_range_self _)
  have hbth_disj_h1 : Disjoint (range b_th.map) (T6.Φ '' (dec.h₁ i₁).support) := by
    rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hh1
    let v : ClosedD2 := ⟨ρ_n • p.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hρn_pos.le).trans (by linarith))⟩
    have hpt : b_th.map p = C_gp.disc.extMap (euc2ProdToEuc4 (p.1.1.1, v.1)) :=
      (C_gp.disc.extMap_eq (p.1.1, v)).symm
    have hmem_th : euc2ProdToEuc4 (p.1.1.1, v.1) ∈
        Metric.thickening η (euc2ProdToEuc4 '' (Metric.sphere (0 : Euc2) 1 ×ˢ {(0 : Euc2)})) := by
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1.1, 0),
        ⟨(p.1.1.1, 0), ⟨p.2, rfl⟩, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      change ‖euc2ProdToEuc4CLM (p.1.1.1, v.1) - euc2ProdToEuc4CLM (p.1.1.1, 0)‖ < η
      rw [← map_sub]
      have hsub : (p.1.1.1, v.1) - (p.1.1.1, (0 : Euc2)) = (0, v.1) := by ext <;> simp
      rw [hsub]
      have hnorm : ‖euc2ProdToEuc4CLM (0, v.1)‖ = ‖v.1‖ := by
        have hsq : ‖euc2ProdToEuc4CLM (0, v.1)‖ ^ 2 = ‖v.1‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [euc2ProdToEuc4CLM, euc2ProdToEuc4]
        nlinarith [norm_nonneg (euc2ProdToEuc4CLM (0, v.1)), norm_nonneg v.1]
      rw [hnorm]
      calc ‖v.1‖ = ρ_n * ‖p.1.2.1‖ := by rw [show v.1 = ρ_n • p.1.2.1 from rfl, norm_smul, Real.norm_of_nonneg hρn_pos.le]
        _ ≤ ρ_n * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hρn_pos.le
        _ < η := by linarith [min_le_right (1 : ℝ) (η / 2)]
    exact hη_sub hmem_th (hpt ▸ hh1)
  have hGen_th : P1BStep2GenericCap P.orient C_th :=
    { dp_open := by simpa only [hCth_cm] using hGen_gp.dp_open
      transverse := by simpa only [hCth_cm] using hGen_gp.transverse
      no_triple := by simpa only [hCth_cm] using hGen_gp.no_triple
      dp_fin := by simpa only [hCth_core] using hGen_gp.dp_fin }
  have hGood_th : P1BStep2GoodTowerHits P.orient C_th (dec.h₁ i₁) T6.Φ := by
    have haux : ∀ T : Tower, P1BStep2GoodTowerHits P.orient C_gp T T6.Φ →
        P1BStep2GoodTowerHits P.orient C_th T T6.Φ := by
      intro T; induction T with
      | terminal g =>
        intro h; change Disjoint (range C_th.disc.core) (T6.Φ '' g.support)
        rwa [show range C_th.disc.core = range C_gp.disc.core from by ext y; simp [hCth_core]]
      | @attach m r_t h_t ih =>
        rintro ⟨hS, hC, hH⟩
        refine ⟨?_, fun hm p hp => ?_, fun o => ih o (hH o)⟩
        · simpa only [P1BStep2GoodSurfaceHits, hCth_core, hCth_cm] using hS
        · simpa only [P1BStep2GoodSurfaceHits, hCth_core, hCth_cm] using hC hm p hp
    exact haux (dec.h₁ i₁) hGood_gp
  obtain ⟨DS⟩ := hDS_of_bdy b_th hbth_Ω hbth_disj_h1
  obtain ⟨D_out, hDo_U, hDo_core, hDo_germ, hDo_h1, hDo_K⟩ :=
    p1bStep3_pushDown_and_clear_stage1_child_of_goodTowerHits T6 dec i₁ C_th hGen_th hGood_th
      hUroom_open ((image_subset_range _ _).trans (hDth_fr_sub.trans (hCgp_Ω.trans hΩpert_U)))
      hW_U hUdual_U hbth_disj_h1 hKkeep_cpt
      (by rw [show range C_th.disc.core = range C_gp.disc.core from by ext y; simp [hCth_core]]
          exact hCgp_Kkeep.mono_left (by rintro _ ⟨u, rfl⟩; exact mem_range_self _))
      hKkeep_disj_act hKkeep_disj_reg (union_subset_union hKkeep_avoid Subset.rfl) DS
  refine ⟨b_th, D_out, d₁, R₁, hd₁_gt, hd₁_lt1, hR₁_gt1, hR₁_lt, hDo_U, ?_, ?_, hDo_h1, hDo_K⟩
  · refine hDo_core.trans (union_subset (union_subset ?_ (subset_union_right.trans subset_union_left))
      subset_union_right)
    rintro _ ⟨u, rfl⟩
    rw [hCth_core u]
    exact Or.inl (Or.inl (hCgp_Ω (C_gp.disc.range_core_subset (mem_range_self u))))
  · intro u hu1
    let p : complexTwoSpace := (complexToEuc2CLE_A8.symm u, 0)
    have hp_att : p ∈ attachingCircle := attachingCircle_iff.mpr
      ⟨by simp [p, complexToEuc2CLE_A8_symm_norm, hu1], rfl⟩
    have hcol := hDo_germ.self_of_nhdsSet hp_att
    change D_out.disc.extMap (complexTwoToEuc4CLE_A8 p) = C_th.disc.extMap (complexTwoToEuc4CLE_A8 p) at hcol
    have hp_euc : complexTwoToEuc4CLE_A8 p = euc2ProdToEuc4 (u, 0) := by
      simp [p, complexTwoToEuc4CLE_A8_apply]
    rw [hp_euc] at hcol
    change D_out.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u
    rw [hcol]
    change discCoreMap4D C_th.disc u = raw u
    rw [hCth_cm]
    exact hCgp_col u (by rw [hu1]; exact hd₁_lt1) (by rw [hu1]; exact hR₁_gt1)

end Stage1ChildImmersedClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_allR1Collar_isClosed
#print axioms Poincare4DModern.Core.p1bStep3_stage2_child_inessential_avoiding_allR1
#print axioms Poincare4DModern.Core.p1bStep3_pushDown_and_clear_stage1_child_of_goodTowerHits
#print axioms Poincare4DModern.Core.p1bStep3_clear_stage1_child_via_immersed_stage2_dual
