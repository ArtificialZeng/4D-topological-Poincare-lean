import CompactCrossDiskBridge
import CompactDiskSphereCoverCore
import CrossOpenFinite

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCrossPreparationOpenControl
open ManifoldRelativeImmersion ManifoldRelativeCompletion ActualImmersionSelfPairs
open ActualFixedSheetTransverseStep ActualFixedSheetFiniteCover ActualLocalTripleExclusion
open ActualFiniteTripleExclusion ActualFixedSheetProtectedPreparation ActualCompactDiskSphereCover
open CoreReembedding.WhitneyGeneralPosition DifferentialGeometry.Topology

open ActualCompactCrossDiskPreparation

/-- One actual replacement against every member of the original finite compact
plane-image family. Auxiliary smooth sphere maps are only parameter covers. -/
theorem compactCrossDiskOpenControlTarget_holds : compactCrossDiskOpenControlTarget := by
  classical
  intro X _ _ _ _ κ _ e K d he hK hd S C U A B O hS hC hCS hCU hU hA hAS
    himm hint htrans htriple hclean hB hO hdBO
  choose R q _hR _hq hqs hKq using fun i=>compactDiskSphereCoverTarget_holds (K i) (hK i)
  let g : κ → CellBoundary 3 → X := fun i=>e i ∘ q i
  have hg : ∀ i, ContMDiff SphereModel JFour ∞ (g i) := fun i=>(he i).comp (hqs i)
  obtain ⟨β,hβ,hr,hi,ht,hn,hb,hrel,hreg,hBO⟩ :=
    finiteFixedSheetsOpenControlTarget_holds X κ g d hg hd S C U A B O hS hC hCS hCU hU
      hA hAS himm hint htrans htriple hclean hB hO hdBO
  refine ⟨β,hβ,hr,hi,ht,hn,hb,hrel,?_,hBO⟩
  intro i
  exact finite_hits_of_sphere_cover β (e i) C (K i) (q i) (hKq i)
    (finite_original_mixed_coincidences β (g i) hβ (hg i) C hC (hreg i))

end Poincare4D.ActualCrossPreparationOpenControl
#print axioms Poincare4D.ActualCrossPreparationOpenControl.compactCrossDiskOpenControlTarget_holds
