import Poincare4D.TubeCoreCoordinates
import Poincare4D.TwoKinkCoreGraph

/-! The full local center arc has purely imaginary surviving coordinates
under the actual local axes retraction, for either kink sign. In the
negative middle phase both radii agree and the retraction is exactly zero. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkTubeGenerators
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open TwoKinkGeneratorTubes

theorem localCoordinates_zero_false (s : ℝ) :
    BoundaryPeriodicLocal.localCoordinates false (s,0,0)=(-s,Real.pi/2,Real.pi/2) := by
  ext <;> simp [BoundaryPeriodicLocal.localCoordinates,BoundaryPeriodicLocal.liftedBaseHomeomorph,
    BoundaryPeriodicLocal.baseHomeomorph,BoundaryPeriodicLocal.positiveBaseHomeomorph,
    BoundaryPeriodicLocal.angleHomeomorph,BoundaryPeriodicLocal.angleMap,
    BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant]
  ring

theorem localCoordinates_zero_true (s : ℝ) :
    BoundaryPeriodicLocal.localCoordinates true (s,0,0)=BoundaryLocalFlowbox.shear (s,0,0) := by
  ext <;> simp [BoundaryPeriodicLocal.localCoordinates,BoundaryPeriodicLocal.liftedBaseHomeomorph,
    BoundaryPeriodicLocal.baseHomeomorph,BoundaryPeriodicLocal.negativeBaseHomeomorph,
    BoundaryPeriodicLocal.negativeBaseMap,BoundaryPeriodicLocal.angleHomeomorph,
    BoundaryPeriodicLocal.angleMap,BoundaryPeriodicLocal.epsilon,BoundaryPeriodicLocal.phaseConstant,
    BoundaryLocalFlowbox.shear,BoundaryLocalFlowbox.shearMap]

theorem retraction_re_zero (C : ℝ) (p : KinkyPlumbing.Ambient)
    (h₁ : p.1.re=0) (h₂ : p.2.re=0) :
    (LocalPlumbingRetraction.retractionAmbient C p).1.re=0 ∧
      (LocalPlumbingRetraction.retractionAmbient C p).2.re=0 := by
  simp [LocalPlumbingRetraction.retractionAmbient,LocalPlumbingRetraction.scaled,
    Complex.real_smul,h₁,h₂]

theorem polar_equal_retraction_zero (s : ℝ) :
    LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
      (BoundaryPeriodicLocal.polarMap (0,s,s))=0 := by
  have hn : ‖(normalRadius • (Circle.exp s:Plane))‖=normalRadius := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤normalRadius),Circle.norm_coe,mul_one]
  have hc : LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C normalRadius normalRadius=0 :=
    LocalPlumbingRetraction.coefficient_eq_zero (by norm_num [GlobalPlumbingRetraction.C])
      (by norm_num) le_rfl
  have hp : BoundaryPeriodicLocal.polarMap (0,s,s)=
      (normalRadius • (Circle.exp s:Plane),normalRadius • (Circle.exp s:Plane)) := by
    simp [BoundaryPeriodicLocal.polarMap,LocalPlumbingBoundary.firstRadius,LocalPlumbingBoundary.secondRadius]
  rw [hp]
  change (LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C ‖normalRadius • (Circle.exp s:Plane)‖
      ‖normalRadius • (Circle.exp s:Plane)‖ • (normalRadius • (Circle.exp s:Plane)),
    LocalPlumbingRetraction.coefficient GlobalPlumbingRetraction.C ‖normalRadius • (Circle.exp s:Plane)‖
      ‖normalRadius • (Circle.exp s:Plane)‖ • (normalRadius • (Circle.exp s:Plane)))=0
  rw [hn,hc,zero_smul]
  rfl

theorem polar_half_pi_re_zero (a : ℝ) :
    (BoundaryPeriodicLocal.polarMap (a,Real.pi/2,Real.pi/2)).1.re=0 ∧
      (BoundaryPeriodicLocal.polarMap (a,Real.pi/2,Real.pi/2)).2.re=0 := by
  change (LocalPlumbingBoundary.firstRadius normalRadius a • (Circle.exp (Real.pi/2):Plane)).re=0 ∧
    (LocalPlumbingBoundary.secondRadius normalRadius a • (Circle.exp (Real.pi/2):Plane)).re=0
  rw [BoundaryLocalFlowbox.exp_half_pi]
  simp [Complex.real_smul]

theorem polar_three_half_pi_re_zero (a : ℝ) :
    (BoundaryPeriodicLocal.polarMap (a,3*Real.pi/2,3*Real.pi/2)).1.re=0 ∧
      (BoundaryPeriodicLocal.polarMap (a,3*Real.pi/2,3*Real.pi/2)).2.re=0 := by
  change (LocalPlumbingBoundary.firstRadius normalRadius a • (Circle.exp (3*Real.pi/2):Plane)).re=0 ∧
    (LocalPlumbingBoundary.secondRadius normalRadius a • (Circle.exp (3*Real.pi/2):Plane)).re=0
  rw [BoundaryLocalFlowbox.exp_three_half_pi]
  simp [Complex.real_smul]

theorem local_zero_retraction_re_zero (negative : Bool) (s : ℝ) :
    (LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
      (BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative (s,0,0)))).1.re=0 ∧
    (LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
      (BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative (s,0,0)))).2.re=0 := by
  cases negative
  · rw [localCoordinates_zero_false]
    exact retraction_re_zero _ _ (polar_half_pi_re_zero _).1 (polar_half_pi_re_zero _).2
  · rw [localCoordinates_zero_true]
    by_cases hl:s≤Real.pi/2
    · rw [BoundaryLocalFlowbox.shear_zero_left hl]
      exact retraction_re_zero _ _ (polar_half_pi_re_zero _).1 (polar_half_pi_re_zero _).2
    · by_cases hr:s≤3*Real.pi/2
      · rw [BoundaryLocalFlowbox.shear_zero_middle (le_of_not_ge hl) hr,polar_equal_retraction_zero]
        exact ⟨rfl,rfl⟩
      · rw [BoundaryLocalFlowbox.shear_zero_right (le_of_not_ge hr)]
        exact retraction_re_zero _ _ (polar_three_half_pi_re_zero _).1 (polar_three_half_pi_re_zero _).2

theorem localHomotopy_one_realization (negative : Bool) (p : LocalPatch negative) :
    KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
      (GlobalPlumbingRetraction.localHomotopy negative (1,p))=
    LocalPlumbingRetraction.retractionAmbient GlobalPlumbingRetraction.C
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p) := by
  unfold GlobalPlumbingRetraction.localHomotopy KinkyPlumbing.closedRealization
  rw [Homeomorph.apply_symm_apply]
  exact AffineMap.lineMap_apply_one _ _

theorem swapped_local_core_retraction_re_zero (negative : Bool) (t : I) :
    let p:=GlobalPlumbingRetraction.localHomotopy negative
      (1,LocalPlumbingPortSwap.localPortSwap negative (oldLocalCore negative t))
    (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).1.re=0 ∧
      (KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius) p).2.re=0 := by
  dsimp only
  rw [localHomotopy_one_realization,LocalPlumbingPortSwap.localPortSwap_realization,
    LocalPlumbingRetraction.retraction_signedSwap]
  have ho : KinkyPlumbing.closedRealization negative (by norm_num : normalRadius≤portRadius)
      (oldLocalCore negative t)=
    BoundaryPeriodicLocal.polarMap (BoundaryPeriodicLocal.localCoordinates negative
      (BoundaryPeriodicLocal.longitudinal negative t,0,0)) := by
    exact congrArg Subtype.val ((KinkyPlumbing.closedPlumbingHomeomorph negative
      (by norm_num : normalRadius≤portRadius)).apply_symm_apply _)
  rw [ho]
  have hh:=local_zero_retraction_re_zero negative (BoundaryPeriodicLocal.longitudinal negative t)
  cases negative <;> simpa [KinkyPlumbing.signedSwap_apply,KinkyPlumbing.planeTwist] using hh.symm

end Poincare4D.TwoKinkTubeGenerators
