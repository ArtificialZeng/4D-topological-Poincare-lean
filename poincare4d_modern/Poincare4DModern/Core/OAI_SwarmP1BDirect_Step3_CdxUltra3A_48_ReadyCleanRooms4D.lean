import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_38_GraftReadyLifts4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D

/-! Keep the chosen additional source guards when entering the existing
post-graft rich room/environment assembly. Unlike choosing a new lift
package, this gives the identical concrete lifts and private domains. -/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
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

def cdxUltra3A_cleanRooms_of_ready (L : CdxUltra3AGraftReadyLifts P0) :
    P181S3S1_03CleanRoomsPkg P0 := by
  let Q := L.Q
  let G_lift := L.G
  let B_lift := L.B
  let W_orig : CdxUltra3AHandleIdx S0 → Set M := fun h => Q.R.U_room h \ cdxUltra3A_Zraw Q.P0_thin
  refine {
    Q := Q
    G_lift := G_lift
    B_lift := B_lift
    W_orig := W_orig
    hWorig_eq := fun _ => rfl
    hWorig_open := fun h => (Q.R.hRoom_open h).sdiff Q.H.hZ_cl
    hWorig_cpt := fun h => (Q.R.hRoom_cpt h).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
    hWorig_sub_H5U := fun h => sdiff_subset.trans (subset_closure.trans (Q.R.hRoom_sub h))
    hWorig_pw := fun _ _ hne => (Q.R.hRoom_pw hne).mono
      (sdiff_subset.trans subset_closure) (sdiff_subset.trans subset_closure)
    hWorig_disj_Sraw := fun h l j₁ =>
      disjoint_left.mpr fun _ hx hS => hx.2 (mem_iUnion.mpr ⟨⟨l, j₁⟩, hS⟩)
    hWorig_disj_cap7 := fun h a =>
      (Q.R.hRoom_cap h a).mono_left (sdiff_subset.trans subset_closure)
    hWorig_disj_other_h2 := fun h₁ h₂ hne =>
      (Q.R.hRoom_other h₁ h₂ hne).mono_left (sdiff_subset.trans subset_closure)
    hWorig_contains_r3 := fun h =>
      subset_sdiff.mpr ⟨(image_mono (subset_union_left.trans subset_union_left)).trans (Q.R.hRoom_core h),
        (Q.H.hZ_disj_r3 h).symm⟩
    hWorig_contains_Uminus := fun h =>
      subset_sdiff.mpr ⟨Q.H.hUminus_sub h, (Q.H.hZ_disj_Uminus h).symm⟩
    hWorig_contains_farTor := fun h =>
      subset_sdiff.mpr ⟨?_, (Q.H.hZ_disj_farTor h).symm⟩ }
  exact (image_mono (image_mono (prod_mono_left (image_mono
    (compl_subset_compl.mpr (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)))))))).trans
    ((image_mono subset_union_right).trans (Q.R.hRoom_core h))

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_cleanRooms_of_ready
