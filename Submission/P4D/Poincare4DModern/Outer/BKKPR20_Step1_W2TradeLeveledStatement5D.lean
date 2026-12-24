import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2TradeStatement5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_A1_SameLevelStatement5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The fixed-wall obstruction is avoided by using exact same-leveling
before trading and allowing non-wall-trapped intermediate and final fields.
The original proper control witness and smoothed radius remain unchanged.
Only the flow-line spread and vertical boundary collars are required of
that final field, exactly as in the adopted V2 obligation. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Trade on the already leveled, extremum-free, cap-free strict source.
The output is the bounded-spread field, not necessarily a strict-wall
field on the same radial chambers. The earlier same-leveling leaves the
old middle criticals already at their required heights. -/
def W2PreparedLeveledTrade5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S.toBoundedSpread → W2CapFreeSlabs5D S →
    HasControlledEndPaths5D S.toBoundedSpread 1 → W2SameLevel S.toBoundedSpread →
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C

/-- If the leveled source already has pure middle index, the repaired
trade output follows from the actual verticalization theorem. -/
theorem w2_leveledTrade_of_already_pure23
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S)
    (hPure : W2Pure23 S.toBoundedSpread) (hSame : W2SameLevel S.toBoundedSpread) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (C' : BoundedSpreadBoundaryCollar5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ W2Pure23 T ∧ W2SameLevel T ∧ W2CollarVertical5D C' := by
  obtain ⟨T,C',hW,hr,hF,hIdx,_,_,hVert,_,_⟩ := exists_w2_verticalized_boundedSpread_5d S C
  refine ⟨T,C',hW,hr,?_,?_,hVert⟩
  · intro p hp
    rw [hF] at hp
    rw [hIdx]
    exact hPure p hp
  · intro p hp
    rw [hF] at hp
    rw [hF,hIdx]
    exact hSame p hp

/-- V2 reduction with equality of critical heights proved before the
handle trades. No same-level theorem for arbitrary edited fields is used. -/
theorem bkkpr20Step1BObligation5D_v2_of_leveledTrade
    (hTrade : W2PreparedLeveledTrade5D)
    (hLevel : W2WallTrappedSameLevel5D_A1) : BKKPR20Step1BObligation5D_v2 := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_in : ∀ t : HalfLine, δ t ≤ δ_in t := fun t => min_le_left _ _
  have hδ : ∀ t : HalfLine, δ t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S₁,C₁,hNo05,hcap,_,hend,htrack,htop⟩ :=
    exists_w2_no05_capFree_wallTrapped_topShellPaths_5d (hU:=hU) (eU:=eU) L₀ hL₀_proper hδ
  obtain ⟨S₂,C₂,hW₂,hr₂,hcut₂,_,hi₂,hcrit₂,hSame₂⟩ := hLevel S₁ C₁ hNo05
  have hNo05₂ : W2No05 S₂.toBoundedSpread := by
    intro p hp
    change IsCriticalPt 5 (S₂.F_self ∘ Subtype.val) p at hp
    change (S₂.critIdx p).1 ≠ 0 ∧ (S₂.critIdx p).1 ≠ 5
    rw [hi₂]
    exact hNo05 p ((hcrit₂ p).mp hp)
  have hcap₂ : W2CapFreeSlabs5D S₂ := by
    unfold W2CapFreeSlabs5D at hcap ⊢
    rw [hr₂,hcut₂]
    exact hcap
  have hend₂ : HasControlledEndPaths5D S₂.toBoundedSpread 1 :=
    W2HasControlledEndPaths5D.congr_radius hend hr₂
  obtain ⟨S,C,hW,_,hPure,hSame,hVert⟩ := hTrade S₂ C₂ hδ hNo05₂ hcap₂ hend₂ hSame₂
  let S23 := S.toPure23 hPure hSame
  let C23 := C.toPure23 hPure hSame
  let S_out := S23.weakenRadius hδ_in
  let C_out : BoundedSpreadAssembly.BoundedSpreadVerticalCollar5D S_out :=
    { toBoundedSpreadPure23Collar5D := C23.weakenRadius hδ_in
      X_vertical := hVert }
  have htop_out : HasControlledPaths (fun u : U => (S_out.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
    change HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2)
    rw [hW,hW₂]
    exact htop
  refine ⟨S_out, BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S_out C_out, ?_,
    BoundedSpreadAssembly.w2_middleShellPaths_of_verticalCollar_5d S_out C_out htop_out⟩
  intro x t
  change dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
    δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))
  rw [hW,hW₂]
  exact lt_of_lt_of_le (htrack x t) (hδ_in _)

#print axioms w2_leveledTrade_of_already_pure23
#print axioms bkkpr20Step1BObligation5D_v2_of_leveledTrade
end Poincare4DModern.Outer
