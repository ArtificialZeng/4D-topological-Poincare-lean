import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Local conversion lemmas for the rich Step 1 patch

An embedded planar patch that contains the footprint of the exterior
dual on the Stage-3 surface captures the full intersection with the
tower base carrier. These lemmas isolate the corresponding rich fields
without introducing a new geometric existence hypothesis.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private p181_F_transv_of_plane from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_P181_02B1_CollarRestoreAndPushContract4D

section RichPatch

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Transfer the transverse sign from the stage plane to the actual embedded patch. -/
theorem cdxUltra3A_patch_transv_of_plane
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {b_F : FramedDiskBoundary M OG.obstacleWExt} (F_patch : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (z_patch : ClosedD2 → ℂ) (hz_cont : Continuous z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))) :
    ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_patch x →
      manifoldTransverseSign4D P.orient α
        (fun u => p1bStep2_planeChartMap (dec.r₃ i₁ i₂).surface T6.Φ (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_patch ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D P.orient α (discCoreMap4D F_patch) y x ≠ 0 := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support :=
    congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ (dec.r₃ i₁ i₂).body.trans (Tower.stage _)
  have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
    congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
  have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
    congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
  exact p181_F_transv_of_plane P.orient F_patch hF_bij (dec.r₃ i₁ i₂).surface
    T6.openW T6.smooth T6.injective T6.regular
    ((h1.trans h2).trans (h3.trans (subset_union_left.trans T6.base_sub))) z_patch hz_cont hz_props

/-- The radial footprint of the exterior disc inside the patch implies exact
full-framing clearance off the patch, and a unique core hit on the whole base. -/
theorem cdxUltra3A_patch_clearance
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {b_F b_D : FramedDiskBoundary M OG.obstacleWExt}
    (F_patch : CInfFramedDisc b_F) (D_pos3 : SmoothCap4D b_D)
    (z_patch : ClosedD2 → ℂ) {z₀ : ℂ} {r_g : ℝ}
    (hz_core : ∀ x : ClosedD2,
      F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x))))
    (hBall_rg_sub : closedBall z₀ r_g ⊆ z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2})
    (hD_r3_in_rg : range D_pos3.disc.framing ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization ''
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion '' ball z₀ r_g)))
    (hD_disj_base_nonR3 : Disjoint (range D_pos3.disc.framing)
      (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    (hUniq : ∀ x : ClosedD2, D_pos3.disc.core x ∈ range F_patch.core →
      x = ⟨0, mem_closedBall_self zero_le_one⟩) :
    Disjoint (range D_pos3.disc.framing) (T6.baseCarrier \ range F_patch.core) ∧
      (∀ x : ClosedD2, D_pos3.disc.core x ∈ T6.baseCarrier →
        x = ⟨0, mem_closedBall_self zero_le_one⟩) := by
  have hCapture : range D_pos3.disc.framing ∩ T6.baseCarrier ⊆ range F_patch.core := by
    intro y ⟨hyD, hyB⟩
    have hyr3 : y ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image := by
      by_contra hn
      exact Set.disjoint_left.mp hD_disj_base_nonR3 hyD ⟨hyB, hn⟩
    rcases hD_r3_in_rg ⟨hyD, hyr3⟩ with ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    rcases hBall_rg_sub (ball_subset_closedBall hz) with ⟨u, _, rfl⟩
    exact ⟨u, hz_core u⟩
  refine ⟨Set.disjoint_left.mpr (fun _ hyD ⟨hyB, hyN⟩ => hyN (hCapture ⟨hyD, hyB⟩)), ?_⟩
  intro x hx
  exact hUniq x (hCapture ⟨D_pos3.disc.range_core_subset (mem_range_self x), hx⟩)

end RichPatch

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_patch_transv_of_plane
#print axioms Poincare4DModern.Core.cdxUltra3A_patch_clearance
