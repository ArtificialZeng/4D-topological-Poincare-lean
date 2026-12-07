import Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroFiveClosure5D

/-! The adopted V2 target after actual elimination of extrema: only the
1/4 trading and same-level geometric inputs remain. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
theorem bkkpr20Step1BObligation5D_v2_of_w2TradesAndLevels
    (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D_v2 := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_in : ∀ t : HalfLine, δ t ≤ δ_in t := fun t => min_le_left _ _
  have hδ : ∀ t : HalfLine, δ t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S₁,C₁,hNo05,hvert₁,hend₁,htrack,htop⟩ :=
    exists_w2_no05_initial_topShellPaths_5d (hU:=hU) (eU:=eU) L₀ hL₀_proper hδ
  obtain ⟨S₂, C₂, hW₂, hr₂, hPure₂, hv₀₂, hv₁₂, hA₂⟩ :=
    (hTrade S₁ C₁ hδ hNo05 hend₁ hvert₁).realize
  have hend₂ := W2HasControlledEndPaths5D.congr_radius hend₁ hr₂
  have hvert₂ := W2CollarVertical5D.transfer hvert₁ hv₀₂ hv₁₂ hA₂
  obtain ⟨S₃, C₃, hW₃, _, ⟨hPure, hSame⟩, hv₀₃, hv₁₃, hA₃⟩ :=
    (hLevel S₂ C₂ hδ hPure₂ hend₂ hvert₂).realize
  have hvert₃ := W2CollarVertical5D.transfer hvert₂ hv₀₃ hv₁₃ hA₃
  let S23 := S₃.toPure23 hPure hSame
  let C23 := C₃.toPure23 hPure hSame
  let S_out := S23.weakenRadius hδ_in
  let C_out : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S_out :=
    { toBoundedSpreadPure23Collar5D := C23.weakenRadius hδ_in
      X_vertical := hvert₃ }
  have htop_out : HasControlledPaths (fun u : U => (S_out.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
    change HasControlledPaths (fun u : U => (S₃.Wctrl.r (cappedTop U u)).1) (1 / 2)
    rw [hW₃, hW₂]
    exact htop
  refine ⟨S_out, BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S_out C_out, ?_,
    BoundedSpreadAssembly.w2_middleShellPaths_of_verticalCollar_5d S_out C_out htop_out⟩
  intro x t
  change dist (S₃.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S₃.Wctrl.r (cappedBottom U x)) <
    δ_in (S₃.Wctrl.r (cappedBottom U (L₀ (t, x))))
  rw [hW₃, hW₂]
  exact lt_of_lt_of_le (htrack x t) (hδ_in _)


#print axioms bkkpr20Step1BObligation5D_v2_of_w2TradesAndLevels
end Poincare4DModern.Outer
