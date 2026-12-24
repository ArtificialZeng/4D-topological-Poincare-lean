import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_ActiveEndToEndBridge5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The V2 Step 2 interface retains the prescribed control map and adds
controlled shell paths in the actual regular middle level. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- Uniform shell paths on the actual regular middle level, for the prescribed
control map of the pure 2/3 data. This does not choose a new control map or
require any particular marking of an auxiliary upper collar. -/
def Step2MiddleShellPaths5D
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    HasControlledPaths (fun m : BKKPR20MiddleLevel5D S => (S.Wctrl.r m.1.1).1) C

/-- Authorized V2: precisely the frozen Step 2 obligation with
`Step2MiddleShellPaths5D S` added to its inputs. -/
def BKKPR20Step2Obligation5D_v2 : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} (S : BoundedSpreadPure23Data5D hU D eU δ_in)
    (_pkg : BoundedSpreadCobordismPackage5D S)
    (_hPaths : Step2MiddleShellPaths5D S)
    (_hδ_small : ∀ t : HalfLine, δ_in t ≤ 1 / 8)
    (L₀ : (D.r₀.comp (cappedBottom U)).Homotopy (ContinuousMap.id P))
    (_hL₀_track : ∀ (x : P) (t : unitInterval),
      dist (S.Wctrl.r (cappedBottom U (L₀ (t, x)))) (S.Wctrl.r (cappedBottom U x)) <
        δ_in (S.Wctrl.r (cappedBottom U (L₀ (t, x))))),
    letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    letI : IsManifold (𝓘(ℝ, Euc4)) ∞ (BKKPR20MiddleLevel5D S) :=
      (regular_level_is_smooth_4manifold S.F_self_smooth_int S.regular_level_five_halves).1
    ∀ orient : SmoothOrientation4D (BKKPR20MiddleLevel5D S),
      Nonempty (BKKPR20Step2Data5D hU S.Wctrl orient)

/-- The frozen stronger input-free obligation implies the V2 form. -/
theorem step2_v2_of_step2 (h : BKKPR20Step2Obligation5D) :
    BKKPR20Step2Obligation5D_v2 := by
  intro P _ _ _ _ _ _ U hU D eU δ S pkg _ hδ L₀ hL₀
  exact h S pkg hδ L₀ hL₀

/-- A uniform pointwise radius error E costs 2E in shell path control. -/
theorem HasControlledPaths.of_radius_error
    {X : Type*} [TopologicalSpace X] {r r' : X → ℝ} {C E : ℝ}
    (h : HasControlledPaths r C) (hE : ∀ x, |r' x - r x| ≤ E) :
    HasControlledPaths r' (C + 2 * E) := by
  intro x y
  obtain ⟨p, hp⟩ := h x y
  refine ⟨p, fun z hz => ?_⟩
  have hpr := hp hz
  change min (r x) (r y) - C ≤ r z ∧ r z ≤ max (r x) (r y) + C at hpr
  change min (r' x) (r' y) - (C + 2 * E) ≤ r' z ∧ r' z ≤ max (r' x) (r' y) + (C + 2 * E)
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hE x)
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hE y)
  obtain ⟨hz₁, hz₂⟩ := abs_le.mp (hE z)
  have hlo : min (r' x) (r' y) - E ≤ min (r x) (r y) :=
    le_min (by linarith [min_le_left (r' x) (r' y)]) (by linarith [min_le_right (r' x) (r' y)])
  have hhi : max (r x) (r y) ≤ max (r' x) (r' y) + E :=
    max_le (by linarith [le_max_left (r' x) (r' y)]) (by linarith [le_max_right (r' x) (r' y)])
  constructor <;> linarith [hpr.1, hpr.2]

/-- The actual middle level shell property supplies both seam-radius versions
for the package with the original control map. -/
theorem Step2MiddleShellPaths5D.seam_paths
    {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ_in : ControlRadius} {S : BoundedSpreadPure23Data5D hU D eU δ_in}
    (pkg : BoundedSpreadCobordismPackage5D S) (h : Step2MiddleShellPaths5D S) :
    letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
      regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
    ∃ C : ℝ, 0 ≤ C ∧
      HasControlledPaths (regular23UpperMiddleRadius (Wctrl := S.Wctrl) pkg.R) C ∧
      HasControlledPaths (fun m => (S.Wctrl.r (pkg.R.lo.topEmb m).1).1) (C + 2 * (pkg.ctrl.K : ℝ)) := by
  letI : ChartedSpace Euc4 (BKKPR20MiddleLevel5D S) :=
    regularLevelChartedSpace S.F_self_smooth_int S.regular_level_five_halves
  obtain ⟨C, hC, hp⟩ := h
  have hup (m : BKKPR20MiddleLevel5D S) :
      regular23UpperMiddleRadius (Wctrl := S.Wctrl) pkg.R m = (S.Wctrl.r m.1.1).1 := by
    unfold regular23UpperMiddleRadius
    rw [pkg.R.hi_bot_eq m, pkg.R.U_bot.uCol_zero_mem_collar m, pkg.hmid_emb m]
  refine ⟨C, hC, ?_, ?_⟩
  · rw [show regular23UpperMiddleRadius (Wctrl := S.Wctrl) pkg.R =
      (fun m : BKKPR20MiddleLevel5D S => (S.Wctrl.r m.1.1).1) from funext hup]
    exact hp
  · apply hp.of_radius_error
    intro m
    have hm := pkg.ctrl.collarMid_ctrl m 1
    rw [pkg.hmid_emb m, abs_sub_comm] at hm
    exact hm

#print axioms step2_v2_of_step2
#print axioms HasControlledPaths.of_radius_error
#print axioms Step2MiddleShellPaths5D.seam_paths

end Poincare4DModern.Outer
