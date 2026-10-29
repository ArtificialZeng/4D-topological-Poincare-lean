import ActualFootPhysicalCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualNativeNormalLinearization
open Set Function Filter Metric Topology
open scoped ContDiff Manifold
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)
  (K : UniformNativeLinearization (actualAnnularCoordinate right e F.H) center
    E.room.base E.room.normalRadius (closedBall center r) (nativeFootCaller E))

omit [T2Space X] in
lemma physical_foot_complete_jet (t : ℝ) (ht : t∈K.time) {z : ℂ} (hz : z∈K.base) :
    mfderiv ICoord JFour (fun p => physicalFootInterpolation E (t,p)) (z,0)=
      mfderiv ICoord JFour F.H (z,0) := by
  let Phi := actualAnnularCoordinate right e F.H
  let fn : ℂ × ℂ → ℂ × ℂ := fun p => (outputNormalization right).symm (nativeInterpolation Phi center (t,p))
  let fo : ℂ × ℂ → ℂ × ℂ := fun p => (outputNormalization right).symm (Phi p)
  have hp : (z,(0:ℂ))∈K.base ×ˢ ball (0:ℂ) K.radius := ⟨hz,mem_ball_self K.radius_pos⟩
  have hb := K.base_old hz
  have hold : (z,(0:ℂ))∈E.room.base ×ˢ ball (0:ℂ) E.room.normalRadius :=
    ⟨hb,mem_ball_self E.room.normalRadius_pos⟩
  have hs : ContDiffOn ℝ ∞ (fun p => nativeInterpolation Phi center (t,p))
      (K.base ×ˢ ball (0:ℂ) K.radius) :=
    K.joint_smooth.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ h => ⟨ht,h⟩)
  have hd := ((hs.contDiffAt ((K.base_open.prod isOpen_ball).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  rw [K.complete_jet t ht z hz] at hd
  have hnew : HasFDerivAt fn ((outputNormalization right).symm.toContinuousLinearMap.comp
      (fderiv ℝ Phi (z,0))) (z,0) :=
    (outputNormalization right).symm.hasFDerivAt.comp (z,(0:ℂ)) hd
  have hphi := ((foot_coordinate_smooth E.room).contDiffAt
    ((E.room.base_open.prod isOpen_ball).mem_nhds hold)).differentiableAt (by simp)
  have holdD : HasFDerivAt fo ((outputNormalization right).symm.toContinuousLinearMap.comp
      (fderiv ℝ Phi (z,0))) (z,0) :=
    (outputNormalization right).symm.hasFDerivAt.comp (z,(0:ℂ)) hphi.hasFDerivAt
  have hv : fn (z,0)=fo (z,0) := by
    change (outputNormalization right).symm (nativeInterpolation Phi center (t,(z,0)))=
      (outputNormalization right).symm (Phi (z,0))
    rw [K.zero t ht z hz]
    exact congrArg (outputNormalization right).symm (foot_normalized_zero E.room z hb).symm
  have hfo : fo (z,0)=e (F.H (z,0)) := (outputNormalization right).symm_apply_apply _
  have hfoTarget : fo (z,0)∈e.target := hfo.symm ▸ e.map_source (E.room.image_chart hold)
  have hfnTarget : fn (z,0)∈e.target := hv.symm ▸ hfoTarget
  have hEnew := (e.symm.mdifferentiableAt (by simp) hfnTarget).hasMFDerivAt
  have hEold := (e.symm.mdifferentiableAt (by simp) hfoTarget).hasMFDerivAt
  have hn : HasMFDerivAt ICoord ICoord fn (z,0)
      ((outputNormalization right).symm.toContinuousLinearMap.comp (fderiv ℝ Phi (z,0))) := hnew.hasMFDerivAt
  have ho : HasMFDerivAt ICoord ICoord fo (z,0)
      ((outputNormalization right).symm.toContinuousLinearMap.comp (fderiv ℝ Phi (z,0))) := holdD.hasMFDerivAt
  have hchainNew := (hEnew.comp (z,(0:ℂ)) hn).mfderiv
  have hchainOld := (hEold.comp (z,(0:ℂ)) ho).mfderiv
  have hevent : (e.symm ∘ fo)=ᶠ[𝓝 (z,(0:ℂ))] F.H := by
    filter_upwards [(E.room.base_open.prod isOpen_ball).mem_nhds hold] with p hpp
    change e.symm ((outputNormalization right).symm ((outputNormalization right) (e (F.H p))))=F.H p
    rw [(outputNormalization right).symm_apply_apply]
    exact e.left_inv (E.room.image_chart hpp)
  change mfderiv ICoord JFour (e.symm ∘ fn) (z,0)=mfderiv ICoord JFour F.H (z,0)
  rw [hchainNew,hv,←hchainOld]
  exact hevent.mfderiv_eq

end Poincare4D.ActualNativeNormalLinearization
#print axioms Poincare4D.ActualNativeNormalLinearization.physical_foot_complete_jet
