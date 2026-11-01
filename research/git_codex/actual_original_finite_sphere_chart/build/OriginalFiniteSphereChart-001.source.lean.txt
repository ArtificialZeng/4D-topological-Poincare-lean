import OriginalFiniteTargetChartTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalFiniteSphereChart
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree DifferentialGeometry.Topology
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex ActualSmoothMorseNormalProducts
open ManifoldRelativeImmersion NormalTubeParallelTransversality ActualOriginalNormalTubeCollapse
open ActualWhitneyMeetingEndpointSignComparison ActualTransverseSphereCornerChart
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {s : ℝ}

/-- Actual finite inclusion followed by SAME e, with all normal values retained. -/
def finiteSphereInclusionChart (e : OnePoint (NormalBall s) ≃ₜ Sphere) (b₀ : NormalBall s) :
    OpenPartialHomeomorph (NormalBall s) Sphere := by
  letI : Nonempty (NormalBall s) := ⟨b₀⟩
  exact (e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe).toOpenPartialHomeomorph
    (fun v=>e (v : OnePoint (NormalBall s)))

def normalBallValueChart (b₀ : NormalBall s) : OpenPartialHomeomorph (NormalBall s) E := by
  letI : Nonempty (NormalBall s) := ⟨b₀⟩
  exact (normalBallOpen s).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : NormalBall s→E)

/-- One genuine target chart BEFORE ALL f and all finite normal values; e is only topological. -/
def actualFiniteSphereChart (e : OnePoint (NormalBall s) ≃ₜ Sphere) (b₀ : NormalBall s) :
    OpenPartialHomeomorph Sphere E :=
  (finiteSphereInclusionChart e b₀).symm.trans (normalBallValueChart b₀)

theorem finiteSphereInclusionChart_source (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ : NormalBall s) : (finiteSphereInclusionChart e b₀).source=univ := rfl

theorem finiteSphereInclusionChart_target (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ : NormalBall s) : (finiteSphereInclusionChart e b₀).target=
      range (fun v : NormalBall s=>e (v : OnePoint (NormalBall s))) := by
  simp only [finiteSphereInclusionChart,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem finiteSphereInclusionChart_apply (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ v : NormalBall s) : finiteSphereInclusionChart e b₀ v=e (v : OnePoint (NormalBall s)) := by
  simp only [finiteSphereInclusionChart,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]

theorem normalBallValueChart_source (b₀ : NormalBall s) : (normalBallValueChart b₀).source=univ := rfl

theorem normalBallValueChart_target (b₀ : NormalBall s) :
    (normalBallValueChart b₀).target=range (Subtype.val : NormalBall s→E) := by
  simp only [normalBallValueChart,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem normalBallValueChart_apply (b₀ v : NormalBall s) : normalBallValueChart b₀ v=v.val := by
  simp only [normalBallValueChart,Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply]

theorem actualFiniteSphereChart_source (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ : NormalBall s) : (actualFiniteSphereChart e b₀).source=
      range (fun v : NormalBall s=>e (v : OnePoint (NormalBall s))) := by
  change (finiteSphereInclusionChart e b₀).target ∩
    (finiteSphereInclusionChart e b₀).symm ⁻¹' (normalBallValueChart b₀).source=_
  rw [normalBallValueChart_source,preimage_univ,inter_univ,finiteSphereInclusionChart_target]

theorem actualFiniteSphereChart_target (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ : NormalBall s) : (actualFiniteSphereChart e b₀).target=range (Subtype.val : NormalBall s→E) := by
  change (normalBallValueChart b₀).target ∩
    (normalBallValueChart b₀).symm ⁻¹' (finiteSphereInclusionChart e b₀).source=_
  rw [finiteSphereInclusionChart_source,preimage_univ,inter_univ,normalBallValueChart_target]

theorem actualFiniteSphereChart_value (e : OnePoint (NormalBall s) ≃ₜ Sphere)
    (b₀ v : NormalBall s) : actualFiniteSphereChart e b₀ (e (v : OnePoint (NormalBall s)))=v.val := by
  change normalBallValueChart b₀ ((finiteSphereInclusionChart e b₀).symm
    (e (v : OnePoint (NormalBall s))))=v.val
  rw [←finiteSphereInclusionChart_apply e b₀ v,
    (finiteSphereInclusionChart e b₀).left_inv (by rw [finiteSphereInclusionChart_source]; trivial),
    normalBallValueChart_apply]

end Poincare4D.ActualOriginalFiniteSphereChart
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_source
#print axioms Poincare4D.ActualOriginalFiniteSphereChart.actualFiniteSphereChart_value
