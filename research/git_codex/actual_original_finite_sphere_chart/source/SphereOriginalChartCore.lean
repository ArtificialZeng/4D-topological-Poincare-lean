import SphereChartRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex

/-- The local-index formula now retains the ORIGINAL input c and its actual canonical factor. -/
theorem originalSphereChartTarget_holds : originalSphereChartTarget := by
  refine ⟨?_,?_⟩
  · intro c U p hp hu
    exact ⟨sphere_chart_homology_restrOpen c U p hp hu,
      sphere_chart_factor_restrOpen c U p hp hu,fun _ _=>rfl⟩
  · intro F y hZ p c d hpc hyd
    obtain ⟨U,hu,hsub,hmap,honly,hcont,hi,hdegree,hsign⟩ :=
      sphereChartLocalIndexTarget_holds.2.2 F y hZ p c d hpc hyd
    have hβ := sphere_chart_factor_restrOpen c U p.val hpc hu
    have hcoord : sphereCoordinateCentered F (c.restrOpen U U.isOpen) d p.val =
        sphereCoordinateCentered F c d p.val := rfl
    have hpoint : (c.restrOpen U U.isOpen) p.val=c p.val := rfl
    refine ⟨hi,?_,?_⟩
    · simpa only [hβ,hcoord,hpoint] using hdegree
    · intro hn hdet
      simpa only [hβ,hcoord,hpoint] using hsign hn hdet

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.originalSphereChartTarget_holds
