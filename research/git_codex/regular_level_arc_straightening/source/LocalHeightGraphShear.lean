import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
set_option autoImplicit false
open Set
open scoped Manifold ContDiff

namespace Poincare4D.RegularLevelArcStraightening

abbrev TransverseSpace := EuclideanSpace ℝ (Fin 3)
abbrev HeightFootModel := (𝓘(ℝ, ℝ)).prod (𝓡 3)

/-- A genuine local smooth shear. The graph is smooth only on the given
actual open height domain; no global smoothness of its total extension is used. -/
def localHeightGraphShear (S : Set ℝ) (hS : IsOpen S) (g : ℝ → TransverseSpace)
    (hg : ContDiffOn ℝ ∞ g S) :
    PartialDiffeomorph HeightFootModel HeightFootModel
      (ℝ × TransverseSpace) (ℝ × TransverseSpace) ∞ where
  toFun q := (q.1, q.2 - g q.1)
  invFun q := (q.1, q.2 + g q.1)
  source := S ×ˢ univ
  target := S ×ˢ univ
  map_source' q hq := ⟨hq.1, mem_univ _⟩
  map_target' q hq := ⟨hq.1, mem_univ _⟩
  left_inv' q _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv' q _ := Prod.ext rfl (add_sub_cancel_right _ _)
  open_source := hS.prod isOpen_univ
  open_target := hS.prod isOpen_univ
  contMDiffOn_toFun := by
    dsimp only [HeightFootModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiffOn_fst.prodMk (contDiffOn_snd.sub
      (hg.comp contDiffOn_fst (fun q hq => hq.1)))).contMDiffOn
  contMDiffOn_invFun := by
    dsimp only [HeightFootModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiffOn_fst.prodMk (contDiffOn_snd.add
      (hg.comp contDiffOn_fst (fun q hq => hq.1)))).contMDiffOn

/-- Global translation of the scalar height, retaining the original foot coordinates. -/
def translateHeight (a : ℝ) :
    Diffeomorph HeightFootModel HeightFootModel
      (ℝ × TransverseSpace) (ℝ × TransverseSpace) ∞ where
  toEquiv :=
    { toFun q := (q.1 - a, q.2)
      invFun q := (a + q.1, q.2)
      left_inv q := Prod.ext (by dsimp; ring) rfl
      right_inv q := Prod.ext (by dsimp; ring) rfl }
  contMDiff_toFun := by
    dsimp only [HeightFootModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
  contMDiff_invFun := by
    dsimp only [HeightFootModel]
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact ((contDiff_const.add contDiff_fst).prodMk contDiff_snd).contMDiff

end Poincare4D.RegularLevelArcStraightening
