import GenuineTorusModelCore
import TorusSourceTransferMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualUnitCapGenuineTorusPhysicalCount
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitPolarTwistPatch ActualUnitCapCurvedTorusIncidence ActualUnitCapGenuineTorusCount
open ActualUnitCapTorusSourceTransfer

/-- Same actual global delta and genuine physical source/image counts, including m=0. -/
theorem genuineTorusPhysicalCountTarget_holds : genuineTorusPhysicalCountTarget := by
  intro beta hnorm hre
  obtain ⟨delta,hdelta,hModel⟩ := genuineTorusModelCountTarget_holds beta hnorm hre
  refine ⟨delta,hdelta,?_⟩
  intro X _ _ _ _ cap c theta0 a U E m caller L hsmall
  have he : |L.P.epsilon|<delta := by rw [abs_of_pos L.P.positive]; exact hsmall
  have hm := hModel L.P.epsilon he m
  have hs := sources_eq_model L hnorm
  have hi := actual_unit_cap_torus_source_image X cap c theta0 beta a U E m caller L hnorm
  refine ⟨hs,?_,?_,?_,?_,?_⟩
  · exact hi.2.2.1.mpr hm.1
  · exact hi.2.2.2.2.1.trans hm.2.1
  · exact hi.2.2.2.1.mpr hm.1
  · exact hi.2.2.2.2.2.trans hm.2.1
  · intro q hq
    exact (hm.2.2 q (hs ▸ hq)).2.2.2.2

end Poincare4D.ActualUnitCapGenuineTorusPhysicalCount
#print axioms Poincare4D.ActualUnitCapGenuineTorusPhysicalCount.genuineTorusPhysicalCountTarget_holds
