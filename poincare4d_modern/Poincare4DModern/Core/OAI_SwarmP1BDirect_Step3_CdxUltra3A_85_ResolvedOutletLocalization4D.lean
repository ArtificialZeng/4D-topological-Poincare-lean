import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P1Graft_01A_Body5AndProjClear4D

/-!
# Resolved outlet carrier localization

Extracts the exact clean-room provenance of the two realized height-one
outlet replacements. These independent lemmas can be used in the modular
root sub-grope proof and its exterior-dual caller, without re-elaborating
the dependent shifted boundary and room case split inside either large
construction.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section LocalOutlets

attribute [local irreducible] SmoothModelGrope4D.subGrope SmoothModelGrope4D.subGropeRot
  SmoothModelGrope4D.shrinkOuterCollar

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}


set_option maxHeartbeats 1600000 in
theorem cdxUltra3A_resolved_outlets_sub_room
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    (x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus) :
      (O.out x).chNeg_h1.carrier ⊆ B.V_room x ∧ (O.out x).chPos_h1.carrier ⊆ B.V_room x := by
  let b_c := Sum.elim B.G_A.stage.toThickened.basisA B.G_A.stage.toThickened.basisB x
  let bN := b_c.subDisc (routeB07C1_αNeg_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let bP := b_c.subDisc (routeB07C1_αPos_16 x) routeB07C1_ρExt_pos routeB07C1_ρExt_le32
  let chN := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
    routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
  let chP := ((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
    routeB07C1_ρExt_pos routeB07C1_ρExt_le32).1
  constructor
  · intro y hy
    by_cases hyb : y ∈ Set.range bN.map
    · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αNeg_gb x)
        routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chN hyb)))
    · exact ((O.out x).hNeg_car ⟨hy, hyb⟩).1.1
  · intro y hy
    by_cases hyb : y ∈ Set.range bP.map
    · exact B.hVroom_child x (Or.inl (((uniEngStageChild B.G_A x).subGrope (routeB07C1_αPos_gb x)
        routeB07C1_ρExt_pos routeB07C1_ρExt_le32).2.1 (SmoothModelGrope4D.bdry_subset_bodyCarrier chP hyb)))
    · exact ((O.out x).hPos_car ⟨hy, hyb⟩).1.1

set_option maxHeartbeats 1600000 in
theorem cdxUltra3A_resolved_outlets_disj_Vraw
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    (x : Fin B.G_A.stage.toThickened.genus ⊕ Fin B.G_A.stage.toThickened.genus)
    (q : RouteB07C1MinusIdx dec i₁ i₂) :
      Disjoint (O.out x).chNeg_h1.carrier (O.V_priv_raw q) ∧
      Disjoint (O.out x).chPos_h1.carrier (O.V_priv_raw q) := by
  by_cases hq : B.e_out.symm q.1 = x
  · constructor
    · rw [Set.disjoint_left]; intro y hyN hyV
      have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inl (Or.inr hyN)))
    · rw [Set.disjoint_left]; intro y hyP hyV
      have hsub := ((O.hRaw_props q).2.1 hyV).2; rw [hq] at hsub; exact hsub (Or.inl (Or.inr hyP))
  · constructor
    · exact (B.hVroom_pw (Ne.symm hq)).mono (cdxUltra3A_resolved_outlets_sub_room B O x).1 ((O.hRaw_props q).2.1.trans sdiff_subset)
    · exact (B.hVroom_pw (Ne.symm hq)).mono (cdxUltra3A_resolved_outlets_sub_room B O x).2 ((O.hRaw_props q).2.1.trans sdiff_subset)

theorem cdxUltra3A_resolved_caps_sub_Uminus
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower}
    {i₁ : dec.r₁.Outlet} {i₂ : (dec.r₂ i₁).Outlet}
    {U_room U_minus K_avoid_tor Z_Sraw_core : Set M}
    {K_priv : Set complexTwoSpace}
    (B : UniEngStage2BaseLiftPkg T6 dec i₁ i₂ U_room U_minus K_avoid_tor Z_Sraw_core K_priv)
    {U_priv : ∀ (i₃ : (dec.r₃ i₁ (p1bStep3_dualStage2Outlet dec i₂)).Outlet)
      (i₄ : (dec.r₄ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃).Outlet),
      (dec.r₅ i₁ (p1bStep3_dualStage2Outlet dec i₂) i₃ i₄).Outlet → Set complexTwoSpace}
    (O : RouteB07C1OutletsPkg B U_priv)
    :
    (⋃ x, (O.out x).chNeg_h1.capsCarrier ∪ (O.out x).chPos_h1.capsCarrier) ⊆ U_minus := by
  intro y hy
  rcases mem_iUnion.mp hy with ⟨x,hn | hp⟩
  · exact (B.hVroom_sub x ((cdxUltra3A_resolved_outlets_sub_room B O x).1 (Or.inr hn))).1
  · exact (B.hVroom_sub x ((cdxUltra3A_resolved_outlets_sub_room B O x).2 (Or.inr hp))).1

end LocalOutlets
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_resolved_outlets_sub_room
#print axioms Poincare4DModern.Core.cdxUltra3A_resolved_outlets_disj_Vraw
#print axioms Poincare4DModern.Core.cdxUltra3A_resolved_caps_sub_Uminus
