import HTP2RadialInChart
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Interior local radial supplier; every local patch avoids both physical ends. -/
theorem htp2_radial_interior {X : Set (W U)} {N : NeatFrontier U X}
    (S : HandleSiteR2 X N .attach) (hp : S.placement = .interior) : HTP2LocalRadial S := by
  rintro w ⟨a,ha,rfl⟩
  have hia : S.core a ∈ interiorStratum U := by
    have hs := S.in_stratum
    rw [hp] at hs
    exact hs ⟨a, by simpa only [hp] using ha, rfl⟩
  have hb := CappedBoundary.boundary_eq_ends (E := Euclidean4) U
  have hin : nativeModel.IsInteriorPoint (S.core a) := by
    apply (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint _).mpr
    intro h
    exact hia (hb ▸ h)
  obtain ⟨d,hda,hdint,_hd,_hdi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hin
  obtain ⟨O,hO,haO,hOd,V,hV,hVc⟩ := htp2_radial_in_chart S.core S.smooth
    (closedBall 0 1) (isCompact_closedBall _ _) (by
      rw [← htp2_coreDom S]; exact S.injOn) a (by rwa [← htp2_coreDom S])
    (S.immersion a ha) d hda
  refine ⟨O,hO,haO,V,hV,?_,hVc⟩
  intro y hy hye
  have hni := (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint y).mp (hdint (hOd hy))
  exfalso
  apply hni
  change y ∈ nativeModel.boundary (W U)
  rwa [hb]
end Poincare4D.H1.Handle
