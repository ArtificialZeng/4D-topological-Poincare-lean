import OriginalSourceCollarMain

/-! Original C3 source gluing (Freedman1982 pp385,388). The literal child
closed disk plus its original attachment cylinder, truncated at 1/4, is glued
along time zero to an actual larger closed disk. The descended map must agree
with BOTH original formulas, not only have an equal image. No global smoothness
or immersion of the descended map is asserted. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁ ThirdCircle)
open ThreeStageSmoothAtlas.Incoming (ieSet)

abbrev OriginalExpandedDisk (T : LevelTree) (w : Vertex T 2) :=
  closedBall (0 : ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))

def originalDiskGluing (T : LevelTree) (w : Vertex T 2) :
    TruncatedC3Source T w t₁ → OriginalExpandedDisk T w
  | Sum.inl x => ⟨x, mem_closedBall_zero_iff.mpr (by
      have hR := FiniteKinkPorts.outerRadius_pos (T.kinkCount 2 w)
      have hx := mem_closedBall_zero_iff.mp x.2
      dsimp [t₁]
      nlinarith)⟩
  | Sum.inr p => ⟨(1+(p.1.1:ℝ)) • (p.1.2:ℂ), mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by have := p.1.1.2.1; linarith),
        mem_sphere_zero_iff_norm.mp p.1.2.2]
      exact mul_le_mul_of_nonneg_right (by linarith [p.2])
        (le_of_lt (FiniteKinkPorts.outerRadius_pos _)))⟩

/-- Raw target: quotient source, same parameterized map and image, and exactly
one source for the original retained crossing (away from the glued seam). -/
def originalDiskSourceTarget : Prop :=
  ∀ (T : LevelTree) (w : Vertex T 2),
    IsQuotientMap (originalDiskGluing T w) ∧
    (∀ x y, originalDiskGluing T w x = originalDiskGluing T w y →
      truncC3Map T w x = truncC3Map T w y) ∧
    (∀ y, originalDiskGluing T w y = originalDiskGluing T w (originalHit T w) ↔
      y = originalHit T w) ∧
    ∃ f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1,
      Continuous f ∧
      (∀ x, f (originalDiskGluing T w x) = truncC3Map T w x) ∧
      range f = range (truncC3Map T w)

end Poincare4D.ActualOriginalC3TransverseAssembly
#print Poincare4D.ActualOriginalC3TransverseAssembly.originalDiskSourceTarget
