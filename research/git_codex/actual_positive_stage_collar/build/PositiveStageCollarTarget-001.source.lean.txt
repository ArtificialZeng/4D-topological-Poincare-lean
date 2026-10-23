import StageBoundaryLayersMain
import Mathlib.Topology.LocalAtTarget

/-! The actual positive-time collar of the original finite Stage.
This supplies the ambient open product needed for original annular neighbourhoods;
it is not a smooth or prescribed-framing assertion. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualPositiveStageCollar
open Set Topology ContinuousMap unitInterval
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageConnectingSpine
open ActualFiniteStageMappingCylinder ActualFiniteStageRays ActualStageBoundaryLayers

abbrev PositiveTime := {t : I // t ≠ 0}

def positiveRay (T : LevelTree) (N : ℕ) :
    C(PositiveBoundary T N × PositiveTime, Stage T N) :=
  ⟨fun p => actualRay T N (p.1,p.2.val),
    (actualRay T N).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩

def positiveStageCollarTarget : Prop :=
  ∀ (T : LevelTree) (N : ℕ),
    IsOpenEmbedding (positiveRay T N) ∧
    range (positiveRay T N) = (connectingSpine T N)ᶜ ∧
    (∀ a, positiveRay T N (a,⟨1,by norm_num⟩) = a.val) ∧
    (∀ p, positiveRay T N p ∈ negativeFace T N ↔ p.1 ∈ edge T N)

end Poincare4D.ActualPositiveStageCollar
#print axioms Poincare4D.ActualPositiveStageCollar.positiveStageCollarTarget
