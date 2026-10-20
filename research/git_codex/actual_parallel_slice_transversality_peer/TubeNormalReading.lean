import ActualBandSphereMeetings
import DifferentialGeometry.Topology.Manifold.Sard

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.NormalTubeParallelTransversality
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {r : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (f : CellBoundary 3→X) (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)

/-- Literal source preimage of the ORIGINAL open tube. -/
def normalDomain : Opens (CellBoundary 3) := ⟨f ⁻¹' O,O.isOpen.preimage hf.continuous⟩

/-- The original map valued in the original tube; no changed sphere. -/
def normalLift (v : normalDomain O f hf) : O := ⟨f v.val,v.property⟩

/-- The genuine two-dimensional normal coordinate of the original f. -/
def normalReading (v : normalDomain O f hf) : E2 :=
  (T.symm (normalLift O f hf v)).1.val

theorem normalLift_smooth :
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (normalLift O f hf) := by
  apply (ContMDiff.subtypeVal_comp_iff O (normalLift O f hf)).mp
  exact hf.comp (contMDiff_subtype_val (I:=𝓘(ℝ,E2)) (U:=normalDomain O f hf))

theorem normalReading_smooth : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ (normalReading O T f hf) := by
  have h := T.symm.contMDiff.comp (normalLift_smooth O f hf)
  exact (normalBall_val_smooth r).comp (contMDiff_fst.comp h)

/-- The actual old tube on the original normal product. -/
def wholeTube (w : NormalSphereProduct r) : X := (T w).val

theorem wholeTube_continuous : Continuous (wholeTube O T) :=
  continuous_subtype_val.comp T.continuous

/-- Literal parallel normal slice; a is an actual point of the old ball. -/
def normalSlice (a : NormalBall r) (u : CellBoundary 3) : X := wholeTube O T (a,u)

theorem normalSlice_smooth (a : NormalBall r) :
    ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (normalSlice O T a) :=
  ((contMDiff_subtype_val (I:=𝓡∂ 4) (U:=O)).comp T.contMDiff).comp
    (contMDiff_const.prodMk contMDiff_id)

end Poincare4D.NormalTubeParallelTransversality
