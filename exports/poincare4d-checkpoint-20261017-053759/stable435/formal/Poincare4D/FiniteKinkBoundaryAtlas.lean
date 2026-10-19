import Poincare4D.FiniteKinkBoundaryOutside

/-! A complete atlas whose entire zero-normal slices coincide with the
literal physical boundary of the actual finite-kink quotient, including zero kinks. -/
noncomputable section
set_option autoImplicit false
open scoped Manifold
namespace Poincare4D.FiniteKinkBoundary
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
open HalfSpaceBoundaryRestriction
variable {n:ℕ}

theorem exists_chart (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
      x∈e.source ∧ Compatible e (boundarySet sign):=by
  classical
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p=>exact exists_compatible_chart_local sign p
    | inr p=>
      by_cases hp:p∈range FiniteKinkPorts.outsidePort
      · obtain ⟨a,rfl⟩:=hp
        change ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
          adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
            (FiniteKinkPorts.outsidePort a)∈e.source ∧ Compatible e (boundarySet sign)
        rw [←adjunction_coherence]
        exact exists_compatible_chart_local sign (FiniteKinkPlumbing.localPorts sign a)
      · by_cases hn:‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n
        · exact exists_compatible_chart_outside_inner sign p hn hp
        · exact exists_compatible_chart_outside_outer sign p (by
            have hle:=le_of_not_gt hn
            dsimp [FiniteKinkPorts.bandRadius]
            linarith)

def chosenChart (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model:=Classical.choose (exists_chart sign x)

theorem chosenChart_mem_source (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    x∈(chosenChart sign x).source:=(Classical.choose_spec (exists_chart sign x)).1

theorem chosenChart_compatible (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    Compatible (chosenChart sign x) (boundarySet sign):=(Classical.choose_spec (exists_chart sign x)).2

@[instance_reducible]
def chartedSpace (sign:Fin n→Bool):ChartedSpace Model (FiniteKinkPlumbing.Space sign) where
  atlas:=range (chosenChart sign)
  chartAt:=chosenChart sign
  mem_chart_source:=chosenChart_mem_source sign
  chart_mem_atlas:=fun x=>mem_range_self x

theorem chosenChart_normal_zero_iff (sign:Fin n→Bool) (x y:FiniteKinkPlumbing.Space sign)
    (hy:y∈(chosenChart sign x).source):
    (chosenChart sign x y).val 0=0 ↔ y∈boundarySet sign:=chosenChart_compatible sign x y hy

theorem isBoundaryPoint_iff (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    letI:=chartedSpace sign
    (𝓡∂ 4).IsBoundaryPoint x ↔ x∈boundarySet sign:=by
  let :ChartedSpace Model (FiniteKinkPlumbing.Space sign):=chartedSpace sign
  change (chosenChart sign x x).val∈frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0=(chosenChart sign x x).val 0 ↔ _
  simpa only [eq_comm] using chosenChart_normal_zero_iff sign x x (chosenChart_mem_source sign x)

theorem manifoldBoundary_eq (sign:Fin n→Bool):
    letI:=chartedSpace sign
    (𝓡∂ 4).boundary (FiniteKinkPlumbing.Space sign)=boundarySet sign:=by
  let :ChartedSpace Model (FiniteKinkPlumbing.Space sign):=chartedSpace sign
  ext x
  exact isBoundaryPoint_iff sign x

theorem manifoldInterior_eq (sign:Fin n→Bool):
    letI:=chartedSpace sign
    (𝓡∂ 4).interior (FiniteKinkPlumbing.Space sign)=(boundarySet sign)ᶜ:=by
  let :ChartedSpace Model (FiniteKinkPlumbing.Space sign):=chartedSpace sign
  ext x
  change (𝓡∂ 4).IsInteriorPoint x ↔ x∉boundarySet sign
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,isBoundaryPoint_iff]

theorem isManifold_zero (sign:Fin n→Bool):
    letI:=chartedSpace sign
    IsManifold (𝓡∂ 4) 0 (FiniteKinkPlumbing.Space sign):=by infer_instance
end Poincare4D.FiniteKinkBoundary
