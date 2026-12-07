import Poincare4DModern.Outer.BKKPR20_Step1_W2TradeStatement5D
import Poincare4DModern.Outer.BKKPR20_Step1_A1_SameLevelStatement5D

/-! The direct strict-source consumer for the approved V2 obligation.
Exact control and collar data survive both geometric stages, and the
boundary collars are verticalized only at the end. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

theorem bkkpr20Step1BObligation5D_v2_of_wallTrappedTradesAndLevels
    (hTrade : W2WallTrappedOneFourTrade5D)
    (hLevel : W2WallTrappedSameLevel5D_A1) : BKKPR20Step1BObligation5D_v2 := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_in : ∀ t : HalfLine, δ t ≤ δ_in t := fun t => min_le_left _ _
  have hδ : ∀ t : HalfLine, δ t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S₁,C₁,hNo05,hcap,hd,hend,htrack,htop⟩ :=
    exists_w2_no05_capFree_wallTrapped_topShellPaths_5d (hU:=hU) (eU:=eU) L₀ hL₀_proper hδ
  obtain ⟨S₂,C₂,hW₂,_,_,_,hPure₂⟩ := hTrade S₁ C₁ hδ hNo05 hcap hd hend
  have hNo05₂ : W2No05 S₂.toBoundedSpread := by
    intro p hp
    have h := hPure₂ p hp
    change (S₂.critIdx p).1 = 2 ∨ (S₂.critIdx p).1 = 3 at h
    change (S₂.critIdx p).1 ≠ 0 ∧ (S₂.critIdx p).1 ≠ 5
    omega
  obtain ⟨S₃,C₃,hW₃,_,_,_,hIdx,hCrit,hSame₃⟩ := hLevel S₂ C₂ hNo05₂
  have hPure₃ : W2Pure23 S₃.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (S₃.F_self ∘ Subtype.val) p at hp
    change (S₃.critIdx p).1 = 2 ∨ (S₃.critIdx p).1 = 3
    rw [hIdx]
    exact hPure₂ p ((hCrit p).mp hp)
  obtain ⟨S,C,hW,_,hF,hI,_,_,hVert,_,_⟩ := exists_w2_verticalized_boundedSpread_5d S₃ C₃
  have hPure : W2Pure23 S := by
    intro p hp
    rw [hF] at hp
    rw [hI]
    exact hPure₃ p hp
  have hSame : W2SameLevel S := by
    intro p hp
    rw [hF] at hp
    rw [hF,hI]
    exact hSame₃ p hp
  let S23 := S.toPure23 hPure hSame
  let C23 := C.toPure23 hPure hSame
  let S_out := S23.weakenRadius hδ_in
  let C_out : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S_out :=
    { toBoundedSpreadPure23Collar5D := C23.weakenRadius hδ_in
      X_vertical := hVert }
  have htop_out : HasControlledPaths (fun u : U => (S_out.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
    change HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)
    rw [hW,hW₃,hW₂]
    exact htop
  refine ⟨S_out, BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S_out C_out, ?_,
    BoundedSpreadAssembly.w2_middleShellPaths_of_verticalCollar_5d S_out C_out htop_out⟩
  intro x t
  change dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
    δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))
  rw [hW,hW₃,hW₂]
  exact lt_of_lt_of_le (htrack x t) (hδ_in _)

#print axioms bkkpr20Step1BObligation5D_v2_of_wallTrappedTradesAndLevels
end Poincare4DModern.Outer
