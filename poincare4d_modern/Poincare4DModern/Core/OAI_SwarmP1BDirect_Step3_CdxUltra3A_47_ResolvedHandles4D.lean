import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_43_ResolvedOutlets4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C2_ResolveSingleHandle4D

/-!
# Simultaneous full resolved handle packets

The concrete guarded lifts and canonically indexed source disks discharge
all hypotheses of the modular single-handle resolver, including the new
exterior meridian chart guard and the Stage-6 source protection.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}
  {P0 : P1BStep3Prop181Step0Data C1 S0}

abbrev CdxUltra3AResolvedHandle (R : CdxUltra3AGraftReadyLifts P0) (h : CdxUltra3AHandleIdx S0) :=
  RouteB07C2ResolvedHandlePkg (C1.T6 h.1) (S0.dec h.1) h.2.1 h.2.2.1
    (R.Q.R.U_room h) (cdxUltra3A_minusRoom R.Q.R h) (cdxUltra3A_Krest h)
    (cdxUltra3A_Zraw R.Q.P0_thin) (cdxUltra3A_localUpriv R h) (R.G h.1).K_priv

set_option maxHeartbeats 1800000 in
/-- Every guarded Stage-2 lift can be resolved into both Stage-6 replacement
charts and the linked exterior height-3 grope/meridian. -/
theorem cdxUltra3A_resolve_guarded_handles (R : CdxUltra3AGraftReadyLifts P0) :
    Nonempty (∀ h : CdxUltra3AHandleIdx S0, CdxUltra3AResolvedHandle R h) := by
  classical
  have hEach (h : CdxUltra3AHandleIdx S0) : Nonempty (CdxUltra3AResolvedHandle R h) := by
    refine routeB07C2_resolve_single_handle (R.B h) (R.Q.R.hRoom_open h)
      (disjoint_left.mpr fun _ hy hObs => H5.U_sub_ext h.1 (R.Q.R.hRoom_sub h (subset_closure hy)) hObs)
      (R.Q.H.hUminus_sub h) (R.Q.H.hUminus_h2d h) (R.Q.H.hKrest_cl h)
      (R.Q.H.hKtor_disj_Uminus h) R.Q.H.hZ_cl (R.Q.H.hZ_disj_Uminus h)
      (R.Q.H.hZ_disj_r3 h) (R.G h.1).hK_cpt (R.G h.1).hK_W
      (cdxUltra3A_localUpriv R h) (fun i₃ i₄ i₅ => (R.G h.1).hU_open _)
      (fun i₃ i₄ i₅ => cdxUltra3A_localUpriv_r45 R h ⟨i₃,i₄,i₅⟩) ?_
      (cdxUltra3A_localDparent h) (fun _ _ _ => S0.D_parent_dif h.1 _)
      (fun _ _ _ => S0.D_parent_germ h.1 _) (fun _ _ _ => (R.G h.1).hParent _)
    intro i₃ q q' hne
    exact cdxUltra3A_localUpriv_pw R h (fun he => hne (eq_of_heq (Sigma.mk.inj he).2))
  exact ⟨fun h => Classical.choice (hEach h)⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_resolve_guarded_handles
