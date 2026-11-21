import H67RootedPastingR3
import H67WindowSupportR3

/-! The named H2 physical read is enough for bottom ownership in the oriented system. -/
noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped ContDiff Manifold
namespace Poincare4D.H67.R3

open OriginalCountableMorseDecomposition Section10Skeleton Section10H6 ProperCobordism
open H1.Handle.H1F H2F H7S

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
  {O : AnchoredOutput seed} {w : Windows O}

theorem bottomRead_of_H2_marks (S : ChunkSystem U) (selection : E1SelectionR2 w)
    (marks : ∀ i, ZFaceSideOrientationR3 w i (S.Z i)) :
    BottomReadLeaf (H7S.R3.flowSystem S) := by
  intro i x hc hb
  have hr : x ∈ (S.Z i).carrier :=
    oriented_carrier H7S.R3.flipEven i (S.Z i) ▸ hc
  have hp := first_parity_of_e1R2 selection i
  change x ∈ (orientedTriad H7S.R3.flipEven i (S.Z i)).lower
  by_cases he : i % 2 = 0
  · have hl : x ∈ (S.Z i).lower ∩ cylinderBoundary U := by
      rw [(marks i).lower_physical]
      exact ⟨hr, by simpa [Windows.lowerEnd, hp, he, bottomFace] using hb⟩
    simpa only [orientedTriad, if_neg (H7S.R3.even_unflipped i he)] using hl.1
  · have ho : i % 2 = 1 := by omega
    have hu : x ∈ (S.Z i).upper ∩ cylinderBoundary U := by
      rw [(marks i).upper_physical]
      exact ⟨hr, by simpa [Windows.upperEnd, hp, ho, bottomFace] using hb⟩
    simpa only [orientedTriad, if_pos (H7S.R3.odd_flipped i he), flipTriad] using hu.1

end Poincare4D.H67.R3
