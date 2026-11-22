import R10FThreadingR41

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R41

open FiniteBranchingPlumbingTower (LevelTree)
open OriginalCountableMorseDecomposition Section10Skeleton
open R10F.Corrected (Request TowerTube ReturnedChart)

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace Euclidean4 X]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ X] {U : Opens X} {R : OriginalRealization U}
  {S₀ S₁ : Set (W U)} {Q : LevelTree} {ρ : Request R S₀ S₁ Q}

structure ReturnedRequest (ρ : Request R S₀ S₁ Q) (Z : Set S₀) where
  threaded : Threaded ρ
  towerTube : TowerTube ρ
  extra : Z ⊆ towerTube.tube.source

def ReturnedRequest.chart {Z : Set S₀} (A : ReturnedRequest ρ Z) : ReturnedChart ρ :=
  ⟨A.threaded.chosen, A.towerTube.tube, A.towerTube.returned A.threaded.chosen⟩

def Produced (A : ReturnedChart ρ) : Prop :=
  ∃ T : Threaded ρ, A.chosen = T.chosen

theorem ReturnedRequest.produced {Z : Set S₀} (A : ReturnedRequest ρ Z) : Produced A.chart :=
  ⟨A.threaded, rfl⟩

theorem returnedRequest_of {Z : Set S₀} (ht : Nonempty (Threaded ρ))
    (hτ : ∃ τ : TowerTube ρ, Z ⊆ τ.tube.source) : Nonempty (ReturnedRequest ρ Z) := by
  obtain ⟨T⟩ := ht
  obtain ⟨τ, hZ⟩ := hτ
  exact ⟨⟨T, τ, hZ⟩⟩

end Poincare4D.R10F.R41
