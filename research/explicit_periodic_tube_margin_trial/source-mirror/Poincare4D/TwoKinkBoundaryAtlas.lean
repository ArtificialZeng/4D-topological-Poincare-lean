import Poincare4D.TwoKinkBoundaryOutside

/-! A complete atlas whose entire zero-normal slices coincide with the
literal physical boundary of the actual two-kink quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Manifold
namespace Poincare4D.TwoKinkBoundary
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction

theorem exists_chart (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
      x∈e.source ∧ Compatible e (boundarySet sign):=by
  classical
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p=>exact exists_compatible_chart_local sign p
    | inr p=>
      by_cases hp:p∈range TwoKinkPorts.outsidePort
      · obtain ⟨a,rfl⟩:=hp
        change ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
          adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
            (TwoKinkPorts.outsidePort a)∈e.source ∧ Compatible e (boundarySet sign)
        rw [←adjunction_coherence]
        exact exists_compatible_chart_local sign (TwoKinkPlumbing.localPorts sign a)
      · by_cases hn:‖(p.1:Plane)‖<3
        · exact exists_compatible_chart_outside_inner sign p hn hp
        · exact exists_compatible_chart_outside_outer sign p (by linarith [le_of_not_gt hn])

def chosenChart (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model:=Classical.choose (exists_chart sign x)

theorem chosenChart_mem_source (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    x∈(chosenChart sign x).source:=(Classical.choose_spec (exists_chart sign x)).1

theorem chosenChart_compatible (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    Compatible (chosenChart sign x) (boundarySet sign):=(Classical.choose_spec (exists_chart sign x)).2

@[instance_reducible]
def chartedSpace (sign:Bool→Bool):ChartedSpace Model (TwoKinkPlumbing.Space sign) where
  atlas:=range (chosenChart sign)
  chartAt:=chosenChart sign
  mem_chart_source:=chosenChart_mem_source sign
  chart_mem_atlas:=fun x=>mem_range_self x

theorem chosenChart_normal_zero_iff (sign:Bool→Bool) (x y:TwoKinkPlumbing.Space sign)
    (hy:y∈(chosenChart sign x).source):
    (chosenChart sign x y).val 0=0 ↔ y∈boundarySet sign:=chosenChart_compatible sign x y hy

theorem isBoundaryPoint_iff (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    letI:=chartedSpace sign
    (𝓡∂ 4).IsBoundaryPoint x ↔ x∈boundarySet sign:=by
  let :ChartedSpace Model (TwoKinkPlumbing.Space sign):=chartedSpace sign
  change (chosenChart sign x x).val∈frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(chosenChart sign x x).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_normal_zero_iff sign x x (chosenChart_mem_source sign x)

theorem manifoldBoundary_eq (sign:Bool→Bool):
    letI:=chartedSpace sign
    (𝓡∂ 4).boundary (TwoKinkPlumbing.Space sign)=boundarySet sign:=by
  let :ChartedSpace Model (TwoKinkPlumbing.Space sign):=chartedSpace sign
  ext x
  exact isBoundaryPoint_iff sign x

theorem manifoldInterior_eq (sign:Bool→Bool):
    letI:=chartedSpace sign
    (𝓡∂ 4).interior (TwoKinkPlumbing.Space sign)=(boundarySet sign)ᶜ:=by
  let :ChartedSpace Model (TwoKinkPlumbing.Space sign):=chartedSpace sign
  ext x
  change (𝓡∂ 4).IsInteriorPoint x ↔ x∉boundarySet sign
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]

theorem isManifold_zero (sign:Bool→Bool):
    letI:=chartedSpace sign
    IsManifold (𝓡∂ 4) 0 (TwoKinkPlumbing.Space sign):=by infer_instance
end Poincare4D.TwoKinkBoundary
