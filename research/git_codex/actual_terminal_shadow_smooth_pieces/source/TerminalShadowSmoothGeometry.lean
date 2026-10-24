import TerminalShadowSmoothTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTerminalShadowSmoothPieces
open Set Metric Topology unitInterval GlobalSelfPlumbing
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualFiniteStageMappingCylinder ActualFiniteStageRays
open ActualTerminalAnnularShadows
open scoped ContDiff

def outsideExtension {n : ℕ} (negative : Bool) (k : Fin n) (p : E) : Ambient :=
  (FiniteKinkGeneratorTubes.translation k (BoundaryPeriodicOutside.gamma (1-p.1) 0),
    (p.2*normalRadius) • (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (1-p.1) 0 0) : Plane))

theorem outsideExtension_contDiff {n : ℕ} (negative : Bool) (k : Fin n) :
    ContDiff ℝ ∞ (outsideExtension negative k) := by
  have hg : ContDiff ℝ ∞ (fun p : E => BoundaryPeriodicOutside.gamma (1-p.1) 0) :=
    BoundaryPeriodicOutside.contDiff_gamma.comp
      ((contDiff_const.sub contDiff_fst).prodMk contDiff_const)
  have ha : ContDiff ℝ ∞ (fun p : E => BoundaryPeriodicFamily.normalAngle negative (1-p.1) 0 0) := by
    unfold BoundaryPeriodicFamily.normalAngle BoundaryPeriodicOutside.smoothstep
    fun_prop
  have he : ContDiff ℝ ∞ (fun p : E => (Circle.exp (BoundaryPeriodicFamily.normalAngle negative (1-p.1) 0 0) : Plane)) := by
    simp only [Circle.coe_exp]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp ha).mul contDiff_const)
  change ContDiff ℝ ∞ (fun p => outsideExtension negative k p)
  exact (contDiff_const.add hg).prodMk ((contDiff_snd.mul contDiff_const).smul he)

theorem outsideExtension_agrees {n : ℕ} (negative : Bool) (k : Fin n) (s t : I) :
    outsideExtension negative k (s,t) = outsidePhysicalRay negative k s t := by
  apply Prod.ext
  · rfl
  · change ((t:ℝ)*normalRadius) • (Circle.exp _ : Plane) =
      (1-(1-(t:ℝ))) • (normalRadius • (Circle.exp _ : Plane))
    rw [smul_smul]
    congr 1
    ring

theorem original_halves (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (s t : I) :
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle sign k (((s:ℝ)/2:ℝ):loopCircle)) =
        FiniteKinkPlumbing.localInclusion sign k (localRayPoint (sign k) s t) ∧
    FiniteKinkRetraction.homotopyFun sign
      (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle sign k (((1+(s:ℝ))/2:ℝ):loopCircle)) =
        FiniteKinkPlumbing.outsideInclusion sign (outsideRayPoint (sign k) k s t) := by
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]
  exact ⟨FiniteKinkGeneratorTubes.coreProjection_first_half sign k s (unitInterval.symm t),
    FiniteKinkGeneratorTubes.coreProjection_second_half sign k s (unitInterval.symm t)⟩

theorem original_stage_ray (T : LevelTree) (N : ℕ) (i : TerminalPort T N) (z : loopCircle) (t : I) :
    actualRay T N (originalCircle T N i z,t) =
      stageBlock T N N le_rfl i.1 (FiniteKinkRetraction.homotopyFun (T.sign N i.1)
        (unitInterval.symm t,ExplicitFiniteGeneratorTubes.coreCircle (T.sign N i.1) i.2 z)) := by
  let idx : BlockIndex T N := ⟨⟨N,by omega⟩,i.1⟩
  change actualRay T N (indexIn T N idx
    (ActualTerminalAttachingCirclesProof.localCircle T N i.1 i.2 z),t) = _
  rw [actualRay_local]
  simp only [blockRayIn,ContinuousMap.comp_apply,localRay,show ¬ N < N from lt_irrefl N,
    dite_false,ContinuousMap.coe_mk,positiveLift,ActualKinkyBlockMappingCylinder.blockRay,
    ActualTerminalAttachingCirclesProof.localCircle,idx]

end Poincare4D.ActualTerminalShadowSmoothPieces
