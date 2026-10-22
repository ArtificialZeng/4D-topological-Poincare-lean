import SeamNullityTarget
import ImmersedCapTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSeamAtlasNullityDispatch
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas

example : ManifoldRelativeImmersion.JFour = 𝓡∂ 4 := rfl
example : ManifoldRelativeImmersion.ICoord = 𝓘(ℝ, Ambient) := rfl
example (ε : ℝ) : NativeImmersedCap.annulus ε = ThreeStageSmoothAtlas.annulus ε := rfl
example (T : LevelTree) (v : Vertex T 1) : T2Space (saSet T v) := inferInstance

/-- This definition checks the exact native consumer type on the existing atlas.
It does not supply or assert the missing nullhomotopy. -/
def nativeCutNullityGoal : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (saFamily T v)
    letI := lIsManifold (saFamily T v)
    ∀ j : Fin (T.kinkCount 1 v),
      ∃ hsrc : NativeImmersedCap.annulus (TorusNeighborhood.collarWidth / 2) ⊆
          (saMarkedChart T v hT j).source,
        ∀ β : Circle,
          (NativeImmersedCap.cutLoop (⊤ : TopologicalSpace.Opens (saSet T v))
            (saMarkedChart T v hT j) (by norm_num [TorusNeighborhood.collarWidth])
            hsrc (fun _ _ => Set.mem_univ _) β).Nullhomotopic
end Poincare4D.ActualSeamAtlasNullityDispatch
#print Poincare4D.ActualSeamAtlasNullityDispatch.nativeCutNullityGoal
