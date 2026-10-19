import Poincare4D.FiniteKinkOutsideAtlas

/-! A complete topological four-manifold-with-boundary atlas on the literal
quotient of one 2*n-holed outside piece and n signed local plumbing pieces,
including n=0. Every chart uses proved actual open embeddings. -/
noncomputable section
open scoped Manifold
set_option autoImplicit false
namespace Poincare4D.FiniteKinkAtlas
open Set Topology Function DifferentialGeometry.Topology GlobalSelfPlumbing
variable {n:ℕ}

theorem exists_chart (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,x∈e.source:=by
  classical
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl p => exact exists_chart_local sign p
    | inr p =>
      by_cases hp:p∈range FiniteKinkPorts.outsidePort
      · obtain ⟨a,rfl⟩:=hp
        change ∃e:OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model,
          adjunctionLower (i:=FiniteKinkPlumbing.localPorts sign) FiniteKinkPorts.outsidePort
            (FiniteKinkPorts.outsidePort a)∈e.source
        rw [←adjunction_coherence]
        exact exists_chart_local sign (FiniteKinkPlumbing.localPorts sign a)
      · by_cases hn:‖(p.1:Plane)‖<FiniteKinkPorts.outerRadius n
        · exact exists_chart_outside_inner sign p hn hp
        · exact exists_chart_outside_outer sign p (by
            have hle:=le_of_not_gt hn
            dsimp [FiniteKinkPorts.bandRadius]
            linarith)

def chosenChart (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model:=Classical.choose (exists_chart sign x)

theorem chosenChart_mem_source (sign:Fin n→Bool) (x:FiniteKinkPlumbing.Space sign):
    x∈(chosenChart sign x).source:=Classical.choose_spec (exists_chart sign x)

@[instance_reducible]
def chartedSpace (sign:Fin n→Bool):ChartedSpace Model (FiniteKinkPlumbing.Space sign) where
  atlas:=range (chosenChart sign)
  chartAt:=chosenChart sign
  mem_chart_source:=chosenChart_mem_source sign
  chart_mem_atlas:=fun x=>mem_range_self x

theorem secondCountableSpace (sign:Fin n→Bool):SecondCountableTopology (FiniteKinkPlumbing.Space sign):=by
  let :ChartedSpace Model (FiniteKinkPlumbing.Space sign):=chartedSpace sign
  let :SecondCountableTopology Model:=by
    change SecondCountableTopology {x:EuclideanSpace ℝ (Fin 4)//0≤x 0}
    infer_instance
  exact ChartedSpace.secondCountable_of_sigmaCompact Model (FiniteKinkPlumbing.Space sign)

theorem isManifold_zero (sign:Fin n→Bool):
    letI:=chartedSpace sign
    IsManifold (𝓡∂ 4) 0 (FiniteKinkPlumbing.Space sign):=by
  infer_instance
end Poincare4D.FiniteKinkAtlas
