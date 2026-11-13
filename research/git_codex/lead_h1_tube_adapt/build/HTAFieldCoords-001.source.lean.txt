import HTAField

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {X : Set (W U)} {N : NeatFrontier U X} {S : HandleSiteR2 X N .attach}
  {G : Set (W U)} (T : HAUnadaptedTube S G)

/-- Inverting the push-forward recovers the original radial coordinate vector. -/
theorem htaPushRadial_inv {w : W U} (hw : w ∈ T.tube '' modelOpen S.placement S.k) :
    mfderiv nativeModel 𝓘(ℝ, MS S.k) T.inv w (htaPushRadial T w) = ((T.inv w).1, 0) := by
  obtain ⟨u, hu, rfl⟩ := hw
  have hur := hta_modelOpen_subset _ _ hu
  have huq := (hta_modelRegion_uniqueDiff S.le_two S.placement S.placement_ne_mixed).uniqueMDiffOn
  have hi := (T.inv_smooth (T.tube u) ⟨u, hu, rfl⟩).contMDiffAt
    (T.isOpen_image.mem_nhds ⟨u, hu, rfl⟩)
  have hc := mfderivWithin_comp u
    ((hi.mdifferentiableAt (by simp)).mdifferentiableWithinAt (s := univ))
    (T.smooth.mdifferentiableOn (by simp) u hur) (mapsTo_univ _ _) (huq u hur)
  rw [mfderivWithin_univ] at hc
  have he : EqOn (T.inv ∘ T.tube) id (modelRegion S.placement S.k) := fun v hv => T.left_inv v hv
  rw [mfderivWithin_congr_of_mem he hur, mfderivWithin_id (huq u hur)] at hc
  have hv := congrArg (fun L : MS S.k →L[ℝ] MS S.k => L (u.1, 0)) hc
  dsimp only [htaPushRadial]
  rw [T.left_inv u hur]
  exact hv.symm

end Poincare4D.H1.Handle
