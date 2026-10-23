import StageStarBoundary
import StageStarRawType

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageStarNeighborhood

theorem starNeighborhoodTarget_holds : starNeighborhoodTarget := by
  intro T N d hd v
  exact ⟨starMap T N d hd v,isClosedEmbedding_starMap T N d hd v,
    starMap_child T N d hd v,starMap_parent T N d hd v,
    isOpen_starOpenSet T N d v,open_subset_range T N d hd v,
    restrictedMap_openEmbedding T N d hd v,whole_seam_mem_open T N d hd v,
    boundary_iff_on_open T N d hd v⟩

theorem starNeighborhood_raw : rawTarget := starNeighborhoodTarget_holds

#print axioms starNeighborhoodTarget_holds
#print axioms starNeighborhood_raw
end Poincare4D.ActualStageStarNeighborhood
