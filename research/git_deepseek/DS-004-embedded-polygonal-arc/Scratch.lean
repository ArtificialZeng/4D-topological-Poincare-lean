import EmbeddedPolygonalArc

open Set
open scoped Convex unitInterval

namespace Freedman4D

noncomputable section

example (p q : E4) (hp : p 0 = 2) (hq : q 0 = 2)
    {y : E4} (hy : y ∈ segment ℝ p q) : y 0 = 2 := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, -, rfl⟩ := hy
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hp, hq]
  ring

example : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E4) 0 = 1 := by
  simp [PiLp.single_apply]

example : (EuclideanSpace.single (0 : Fin 4) (1 : ℝ) : E4) 1 = 0 := by
  simp [PiLp.single_apply]

end

end Freedman4D
