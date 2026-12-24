import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Restrict a concrete exterior dual package to a clean handle room

Only the three room-valued conditions depend on the outer handle room.
The geometry, collar formulas, and derivative witnesses are retained
pointwise under this change of ambient room.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Restrict

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Restrict the ambient handle room, keeping the exterior dual data
definitionally unchanged. -/
def cdxUltra3A_restrictHandleTM
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U W K_tot K_body : Set M}
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U K_tot K_body)
    (hT : TM.T_ext.carrier ⊆ W)
    (hD : range TM.D_ext.disc.framing ⊆ W)
    (hSB : ∀ u : Euc2, 1 - TM.δ_B' < ‖u‖ → ‖u‖ < 1 →
      TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∈ W) :
    P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ W K_tot K_body :=
  { TM with
    hText_car_clean := fun _ hx => ⟨hT hx, (TM.hText_car_clean hx).2⟩
    hDext_clean := fun _ hx => ⟨⟨(TM.hDext_clean hx).1.1, hD hx⟩, (TM.hDext_clean hx).2⟩
    hSB_core_clean := fun u hlo hhi =>
      ⟨⟨(TM.hSB_core_clean u hlo hhi).1.1, hSB u hlo hhi⟩, (TM.hSB_core_clean u hlo hhi).2⟩ }

/-- Moving to the complement of a closed obstacle preserves the
whole dual package once the exterior carrier, framing, and supported
collar band avoid it. -/
def cdxUltra3A_removeHandleObstacle
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U Z K_tot K_body : Set M}
    (TM : P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ U K_tot K_body)
    (hT : Disjoint TM.T_ext.carrier Z)
    (hD : Disjoint (range TM.D_ext.disc.framing) Z)
    (hSB : ∀ u : Euc2, 1 - TM.δ_B' < ‖u‖ → ‖u‖ < 1 →
      TM.S_B.baseMap (euc2ProdToEuc4 (u, 0)) ∉ Z) :
    P1BStep3UniDualRoomTMinusPkg T6 dec i₁ i₂ (U \ Z) K_tot K_body :=
  cdxUltra3A_restrictHandleTM TM
    (fun _ hx => ⟨(TM.hText_car_clean hx).1, Set.disjoint_left.mp hT hx⟩)
    (fun _ hx => ⟨(TM.hDext_clean hx).1.2, Set.disjoint_left.mp hD hx⟩)
    (fun u hlo hhi => ⟨(TM.hSB_core_clean u hlo hhi).1.2, hSB u hlo hhi⟩)

end Restrict
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_restrictHandleTM
#print axioms Poincare4DModern.Core.cdxUltra3A_removeHandleObstacle
