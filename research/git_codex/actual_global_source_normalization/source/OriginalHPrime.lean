import NormalizedNativeMap
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {d : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket d S}
  {G : CompatiblePlumbingData d S P} {ε : ℝ}
  {N : ∀ k : BranchLabel P, SourceNormalization (branchChange G k) (originalRoom G) ε}

def finalMap (Z : GlobalNormalization G ε N) : Ambient → X := movedMap G Z.K 1

theorem finalMap_eq (Z : GlobalNormalization G ε N) (p : Ambient) :
    finalMap Z p = G.H (Z.K 1 p) := rfl

theorem finalMap_smooth (Z : GlobalNormalization G ε N) :
    ContMDiffOn (IPlane.prod IPlane) JFour ∞ (finalMap Z) (originalDomain G) :=
  Z.moved_smooth 1

theorem finalMap_rank (Z : GlobalNormalization G ε N) (p : Ambient)
    (hp : p ∈ originalDomain G) : Injective (mfderiv (IPlane.prod IPlane) JFour (finalMap Z) p) :=
  Z.moved_rank 1 p hp

theorem finalMap_axis (Z : GlobalNormalization G ε N) (z : ℂ) (hz : z ∈ G.Omega) :
    finalMap Z (z,0) = d z := Z.moved_axis 1 z hz

theorem finalMap_frontier (Z : GlobalNormalization G ε N) (z : ℂ) (hz : z ∈ frontier S) (w : ℂ) :
    finalMap Z (z,w) = G.H (z,w) := Z.moved_frontier 1 z hz w
end Poincare4D.ActualGlobalSourceNormalization
