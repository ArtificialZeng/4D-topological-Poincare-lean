import SameGNormalInverseDifferential

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGNormalInverseComparison
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualNativeNormalLinearization

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {β : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c β a}
  {R : MarkedBoundaryRefinement cap g C c β a S} {U : Set X}
  (Dov : SameGMarkedOverlap cap g C P G c β a S R U)
  {M : MarkedBoundaryFrame cap c β}
  (D : NormalizedMarkedComparison cap P G c β M)

theorem xi_horizontal (u : Circle) (w : ℂ) :
    fderiv ℝ Dov.coordinates ((u:ℂ),0) (w,0)=(w,0) := by
  have ht : ∀ z∈markedBoundaryAnnulus Dov.placed.placed.child.delta,
      Dov.coordinates (z,0)=nativeAxis 0 z := by
    intro z hz
    simpa [nativeAxis] using Dov.zero z hz
  have h := native_horizontal_jet isOpen_thickening Dov.placed.placed.child.radius_pos
    (actual_xi_smooth Dov) ht (actual_circle_in_base Dov u.property)
  exact congrArg (fun L : ℂ →L[ℝ] (ℂ × ℂ) => L w) h

include Dov D in
theorem comparison_horizontal (u : Circle) (w : ℂ) :
    fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) (w,0)=(w,0) := by
  have h := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L (w,0))
    (marked_inverse_native_composition Dov D u)
  change (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0))
    (fderiv ℝ Dov.coordinates ((u:ℂ),0) (w,0))=(w,0) at h
  rw [xi_horizontal Dov u w] at h
  exact h

include Dov in
/-- The SAME forward comparison is the complete lower derivative block;
its horizontal contribution vanishes by the actual open inverse identity. -/
theorem comparison_lower_block (u : Circle) (p : ℂ × ℂ) :
    (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0) p).2=
      D.transition u p.2 := by
  let L := fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0)
  have hs : L p=L (p.1,0)+L (0,p.2) := by
    rw [←map_add]
    congr 1
    simp
  have hh : L (p.1,0)=(p.1,0) := comparison_horizontal Dov D u p.1
  change (L p).2=_
  rw [hs,hh]
  simpa [L] using (D.actual_operator u p.2).symm

theorem actual_normal_inverse (u : Circle) (w : ℂ) :
    normalBlock Dov.coordinates (u:ℂ) w=(D.transition u).symm w := by
  have h := congrArg (fun L : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) => L (0,w))
    (marked_inverse_native_composition Dov D u)
  change (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G.H p)) ((u:ℂ),0))
    (fderiv ℝ Dov.coordinates ((u:ℂ),0) (0,w))=(0,w) at h
  have hs := congrArg Prod.snd h
  rw [comparison_lower_block Dov D u] at hs
  change D.transition u (normalBlock Dov.coordinates (u:ℂ) w)=w at hs
  apply (D.transition u).injective
  exact hs.trans ((D.transition u).apply_symm_apply w).symm

theorem actual_normal_inverse_clm (u : Circle) :
    normalBlock Dov.coordinates (u:ℂ)=(D.transition u).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro w
  exact actual_normal_inverse Dov D u w

theorem actual_normal_reading (u : Circle) :
    normalBlock Dov.coordinates (u:ℂ) 1=(D.reading u).val :=
  (actual_normal_inverse Dov D u 1).trans (D.reading_value u).symm

end Poincare4D.ActualSameGNormalInverseComparison
