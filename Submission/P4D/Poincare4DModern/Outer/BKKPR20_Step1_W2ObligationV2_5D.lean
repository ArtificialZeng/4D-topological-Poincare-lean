import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2MiddleShellPaths5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2Reduction5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Step 1B strengthened output for the Step 2 prescribed-control-map shell
input. The geometric plan hypotheses are unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

section Initial
variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- Retain the absolute top shell property of the initial chosen control map
as well as the prepared initial structure, controlled ends and tracking. -/
theorem exists_w2_preparedInitial_topShellPaths_5d [ContractibleSpace P]
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (hL₀_proper : IsProperMap L₀) (hδ : ∀ t : HalfLine, δ t ≤ 1 / 8) :
    ∃ (S : BoundedSpreadMorseStructure5D hU D eU δ) (C : BoundedSpreadBoundaryCollar5D S),
      W2PreparedInitial5D S ∧ W2CollarVertical5D C ∧ HasControlledEndPaths5D S 1 ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      HasControlledPaths (fun u : U => (S.Wctrl.r (cappedTop U u)).1) (1 / 2) := by
  obtain ⟨Wctrl, htrack, htop⟩ :=
    exists_proper_control_map_cappedCylinder_with_L0_and_topPaths hU D eU L₀ hL₀_proper δ hδ
  obtain ⟨T₀, C₀, hW₀, hcap₀, hcapOdd, hcapEven⟩ :=
    exists_capFree_wallTrapped_selfIndexed_with_collar_5d hU D eU Wctrl hδ
  obtain ⟨T, C, φ, R, hW, hr, hcut, _, hF, hi, hsrc, hzero, hφ, hφs, hquad,
    hR, hcb, _, hmodel⟩ := exists_morseGrad2_adapted_structure_5d T₀ C₀
  have hcap : W2CapFreeSlabs5D T := by
    unfold W2CapFreeSlabs5D
    rw [hr, hcut]
    exact ⟨hcap₀, hcapOdd, hcapEven⟩
  have hadapt : W2AdaptedCriticalGerms5D T := by
    intro p hp
    let q : {p : CappedInterior U // IsCriticalPt 5 (T₀.F_self ∘ Subtype.val) p} :=
      ⟨p, by simpa only [hF] using hp⟩
    refine ⟨φ q, R q, hsrc q, hzero q, hφ q, hφs q, ?_, hR q, hcb q, ?_⟩
    · intro y hy
      simpa only [hF, hi, Function.comp_apply] using hquad q y hy
    · intro y hy
      simpa only [hi] using hmodel q y hy
  obtain ⟨S, C', hSW, hSr, hSF, hSi, _, _, hvert, _, hnear⟩ :=
    exists_w2_verticalized_boundedSpread_5d T C
  have hW_eq : S.Wctrl = Wctrl := hSW.trans (hW.trans hW₀)
  have htrackS : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) := by
    rw [hW_eq]
    exact htrack
  have htopS : ∀ (u₁ u₂ : U) (a b : ℝ),
      a ≤ (S.Wctrl.r (cappedTop U u₁)).1 → (S.Wctrl.r (cappedTop U u₁)).1 ≤ b →
      a ≤ (S.Wctrl.r (cappedTop U u₂)).1 → (S.Wctrl.r (cappedTop U u₂)).1 ≤ b →
      ∃ α : Path u₁ u₂, ∀ s : unitInterval,
        a - 1 / 2 ≤ (S.Wctrl.r (cappedTop U (α s))).1 ∧
        (S.Wctrl.r (cappedTop U (α s))).1 ≤ b + 1 / 2 := by
    rw [hW_eq]
    exact htop
  refine ⟨S, C', ⟨T, hcap, hadapt, hSW, hSr, hSF, hSi, hnear⟩, hvert,
    hasControlledEndPaths5D_of_L0_and_topPaths hδ L₀ S htrackS htopS, htrackS, ?_⟩
  intro x y
  obtain ⟨α, hα⟩ := htopS x y (min (S.Wctrl.r (cappedTop U x)).1 (S.Wctrl.r (cappedTop U y)).1)
    (max (S.Wctrl.r (cappedTop U x)).1 (S.Wctrl.r (cappedTop U y)).1)
    (min_le_left _ _) (le_max_left _ _) (min_le_right _ _) (le_max_right _ _)
  exact ⟨α, by rintro _ ⟨t, rfl⟩; exact hα t⟩

end Initial

/-- The authorized V2 target: the frozen output with the exact Step 2 shell
path property for the prescribed control map on the actual middle level. -/
def BKKPR20Step1BObligation5D_v2 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} (hU : IsOpen U) (D : CappedProperEndData U) (eU : U ≃ₜ Euc4)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_proper : IsProperMap L₀) (δ_in : ControlRadius),
    ∃ S : BoundedSpreadPure23Data5D hU D eU δ_in,
      Nonempty (BoundedSpreadCobordismPackage5D S) ∧
      (∀ (x : P) (t : unitInterval),
        dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
          δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))) ∧
      Step2MiddleShellPaths5D S

theorem step1B_of_v2 (h : BKKPR20Step1BObligation5D_v2) : BKKPR20Step1BObligation5D := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀ δ
  exact (h hU D eU L₀ hL₀ δ).imp (fun _ ht => ⟨ht.1, ht.2.1⟩)

/-- Realize the same three geometric plans with the strengthened V2 output. -/
theorem bkkpr20Step1BObligation5D_v2_of_w2Plans
    (hElim : W2ZeroFivePlanHyp5D) (hTrade : W2OneFourPlanHyp5D)
    (hLevel : W2SameLevelPlanHyp5D) : BKKPR20Step1BObligation5D_v2 := by
  intro P _ _ _ _ _ _ U hU D eU L₀ hL₀_proper δ_in
  let δ : ControlRadius :=
    { toFun := fun t => min (δ_in t) (1 / 8 : ℝ)
      continuous_toFun := δ_in.continuous_toFun.min continuous_const
      pos := fun t => lt_min (δ_in.pos t) (by norm_num) }
  have hδ_in : ∀ t : HalfLine, δ t ≤ δ_in t := fun t => min_le_left _ _
  have hδ : ∀ t : HalfLine, δ t ≤ 1 / 8 := fun t => min_le_right _ _
  obtain ⟨S₀, C₀, hprep, hvert₀, hend₀, htrack, htop⟩ :=
    exists_w2_preparedInitial_topShellPaths_5d (hU := hU) (eU := eU) L₀ hL₀_proper hδ
  obtain ⟨S₁, C₁, hW₁, hr₁, hNo05, hv₀₁, hv₁₁, hA₁⟩ :=
    (hElim S₀ C₀ hδ hprep hend₀ hvert₀).realize
  have hend₁ := W2HasControlledEndPaths5D.congr_radius hend₀ hr₁
  have hvert₁ := W2CollarVertical5D.transfer hvert₀ hv₀₁ hv₁₁ hA₁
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
    rw [hW₃, hW₂, hW₁]
    exact htop
  refine ⟨S_out, BoundedSpreadAssembly.exists_boundedSpreadCobordismPackage_of_verticalCollar_5d S_out C_out, ?_,
    BoundedSpreadAssembly.w2_middleShellPaths_of_verticalCollar_5d S_out C_out htop_out⟩
  intro x t
  change dist (S₃.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S₃.Wctrl.r (cappedBottom U x)) <
    δ_in (S₃.Wctrl.r (cappedBottom U (L₀ (t, x))))
  rw [hW₃, hW₂, hW₁]
  exact lt_of_lt_of_le (htrack x t) (hδ_in _)

#print axioms exists_w2_preparedInitial_topShellPaths_5d
#print axioms step1B_of_v2
#print axioms bkkpr20Step1BObligation5D_v2_of_w2Plans
end Poincare4DModern.Outer
