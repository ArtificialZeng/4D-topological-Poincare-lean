import R10FFrameR41

/-! Chosen and returned charts carry corrected-stage provenance, with the
same flow, radius, original levels and ambient support equations. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open OriginalCountableMorseDecomposition Section10Skeleton
open GlobalSelfPlumbing (normalRadius)
open ThreadingContract (OpenHandle OpenCollar CompactHandle compactInOpen compactInOpen_injective)

open R10F.Corrected (FramedTower Request RelativeOpenStandard ChosenHandle chosenHandleOfRelative)

section Actual

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : Request R S₀ S₁ Q}

structure Threaded (ρ : Request R S₀ S₁ Q) where
  hQ : CoreCassonTarget.NoTerminalVertices Q
  source : SourceChoice Q hQ
  markedStage : Corrected.MarkedStageChoice ρ.sourceFrame.framed
  lift : CollarLift markedStage.collar source.source
  standard : RelativeOpenStandard (placementOf markedStage source.source lift)

def Threaded.chosen (T : Threaded ρ) :
    ChosenHandle ρ.sourceFrame.framed ρ.radius ρ.radius_ok :=
  chosenHandleOfRelative T.standard ρ.radius ρ.radius_ok

theorem threading_of_leaves {hQ : CoreCassonTarget.NoTerminalVertices Q}
    (L : Leaves ρ.sourceFrame.framed hQ) : Nonempty (Threaded ρ) :=
  (relativeStandard_on_leaves L).elim fun s => ⟨⟨hQ, L.source, L.markedStage, L.lift, s⟩⟩


end Actual
end Poincare4D.R10F.R41
