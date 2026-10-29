import FootProductModelCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFootProduct
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualOriginalResidualNormalTubes ActualOriginalResidualPlumbingOverlap
open ActualOriginalAnnularNormalTransition ActualOriginalPlumbingNormalLoop
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ → X} {S : Set ℂ} {F : FullDiskNormalFamily d S}
  {e : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞}
  {N : Set X} {center : ℂ} {r coordRadius : ℝ} {right : Bool}
  (E : FullFootNormalData F e N center r coordRadius right)

/-- Full actual open image inverse; native smoothness follows from the actual
invertible derivative at each inverse point, not from a chosen inverse premise. -/
theorem produce_coordinate_inverse : Nonempty (FootCoordinateInverse E) := by
  let G := actualAnnularCoordinate right e F.H
  have hEmb := full_coordinate_open_embedding E
  have hInj : InjOn G (footDomain E) := injOn_iff_injective.mpr hEmb.injective
  let pe := hInj.toPartialEquiv G (footDomain E)
  have hSmooth : ContDiffOn ℝ ∞ G (footDomain E) := foot_coordinate_smooth E.room
  let phi : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    OpenPartialHomeomorph.ofContinuousOpenRestrict pe hSmooth.continuousOn hEmb.isOpenMap (footDomain_open E)
  have hSource : phi.source=footDomain E := rfl
  have hTarget : phi.target=G '' footDomain E := rfl
  have hForward : ∀ p,phi p=G p := fun _ => rfl
  have hInvSmooth : ContDiffOn ℝ ∞ phi.symm phi.target := by
    intro q hq
    have hp : phi.symm q∈footDomain E := phi.map_target hq
    let p : footDomain E := ⟨phi.symm q,hp⟩
    have hLocal := full_coordinate_local E p
    let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := hLocal.mfderivToContinuousLinearEquiv (by simp)
    have hL : L.toContinuousLinearMap=fderiv ℝ G p.val := by
      change (show (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) from mfderiv ICoord ICoord G p.val)=_
      rw [mfderiv_eq_fderiv];rfl
    have hs : ContDiffAt ℝ ∞ phi (phi.symm q) := hSmooth.contDiffAt ((footDomain_open E).mem_nhds hp)
    have hd : HasFDerivAt phi L.toContinuousLinearMap (phi.symm q) := by
      rw [hL]
      exact (hs.differentiableAt (by simp)).hasFDerivAt
    exact (phi.contDiffAt_symm hq hd hs).contDiffWithinAt
  let C : PartialDiffeomorph ICoord ICoord (ℂ × ℂ) (ℂ × ℂ) ∞ := {
    toPartialEquiv := phi.toPartialEquiv
    open_source := phi.open_source
    open_target := phi.open_target
    contMDiffOn_toFun := hSmooth.contMDiffOn
    contMDiffOn_invFun := hInvSmooth.contMDiffOn }
  exact ⟨{
    coordinates := C
    source_eq := hSource
    target_eq := hTarget
    forward_eq := hForward
    inverse_mem := fun _ hq => phi.map_target hq
    left_inverse := fun _ hp => phi.left_inv hp
    right_inverse := fun _ hq => phi.right_inv hq }⟩

theorem footCoordinateInverseTarget_holds : footCoordinateInverseTarget := by
  intro X _ _ _ _ d S F e N center r coordRadius right E
  exact produce_coordinate_inverse E

end Poincare4D.ActualOriginalFootProduct
#print axioms Poincare4D.ActualOriginalFootProduct.footCoordinateInverseTarget_holds
