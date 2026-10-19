import Poincare4D.TwoKinkOutsideAtlas

/-! A complete topological four-manifold-with-boundary atlas on the literal
quotient of one four-holed outside piece and two signed local plumbing pieces.
Every chart is transported through proved actual open embeddings. -/
noncomputable section
open scoped Manifold
set_option autoImplicit false
namespace Poincare4D.TwoKinkAtlas
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing

theorem exists_chart (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,x∈e.source:=by
  classical
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p => exact exists_chart_local sign p
    | inr p =>
      by_cases hp:p∈range TwoKinkPorts.outsidePort
      · obtain ⟨a,rfl⟩:=hp
        change ∃e:OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model,
          adjunctionLower (i:=TwoKinkPlumbing.localPorts sign) TwoKinkPorts.outsidePort
            (TwoKinkPorts.outsidePort a)∈e.source
        rw [←adjunction_coherence]
        exact exists_chart_local sign (TwoKinkPlumbing.localPorts sign a)
      · by_cases hn:‖(p.1:Plane)‖<3
        · exact exists_chart_outside_inner sign p hn hp
        · exact exists_chart_outside_outer sign p (by linarith [le_of_not_gt hn])

def chosenChart (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    OpenPartialHomeomorph (TwoKinkPlumbing.Space sign) Model:=Classical.choose (exists_chart sign x)

theorem chosenChart_mem_source (sign:Bool→Bool) (x:TwoKinkPlumbing.Space sign):
    x∈(chosenChart sign x).source:=Classical.choose_spec (exists_chart sign x)

@[instance_reducible]
def chartedSpace (sign:Bool→Bool):ChartedSpace Model (TwoKinkPlumbing.Space sign) where
  atlas:=range (chosenChart sign)
  chartAt:=chosenChart sign
  mem_chart_source:=chosenChart_mem_source sign
  chart_mem_atlas:=fun x=>mem_range_self x

theorem secondCountableSpace (sign:Bool→Bool):SecondCountableTopology (TwoKinkPlumbing.Space sign):=by
  let :ChartedSpace Model (TwoKinkPlumbing.Space sign):=chartedSpace sign
  let :SecondCountableTopology Model:=by
    change SecondCountableTopology {x:EuclideanSpace ℝ (Fin 4)//0≤x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (TwoKinkPlumbing.Space sign)

theorem isManifold_zero (sign:Bool→Bool):
    letI:=chartedSpace sign
    IsManifold (𝓡∂ 4) 0 (TwoKinkPlumbing.Space sign):=by
  infer_instance
end Poincare4D.TwoKinkAtlas
