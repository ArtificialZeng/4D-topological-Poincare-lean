import R3CB4WhitneyDisk

noncomputable section
set_option autoImplicit false
open Set Function Topology
namespace Poincare4D.Row34R3
open Thm51Rows34.R2 (Plane)

private def parabola (x y : Plane) (c : ℝ) (t : ℝ) : Plane :=
  x + (⟨t,c*t*(1-t)⟩ : ℂ) * (y-x)

private theorem parabola_coordinates {x y : Plane} (hxy : x ≠ y) (c t : ℝ) :
    (parabola x y c t - x) / (y-x) = (⟨t,c*t*(1-t)⟩ : ℂ) := by
  simp [parabola,sub_ne_zero.mpr hxy.symm]

/-- An embedded path in a plane joining two distinct points and avoiding a
specified finite set, with no general-position hypothesis. Its affine real
coordinate is the path parameter. -/
theorem exists_planar_arc_avoiding_finite {x y : Plane} (hxy : x ≠ y)
    {F : Set Plane} (hF : F.Finite) (hx : x ∉ F) (hy : y ∉ F) :
    ∃ p : Path x y, Function.Injective p ∧ ∀ t, p t ∉ F := by
  let read (z : Plane) := (z-x) / (y-x)
  let bad (z : Plane) := (read z).im / ((read z).re * (1-(read z).re))
  obtain ⟨c,hc⟩ := (hF.image bad).exists_notMem
  have h₀ : parabola x y c 0 = x := by
    simp [parabola,show (⟨0,0⟩ : ℂ) = 0 from rfl]
  have h₁ : parabola x y c 1 = y := by
    simp [parabola,show (⟨1,0⟩ : ℂ) = 1 from rfl]
  have hcont : Continuous (parabola x y c) := by
    have he : (fun t : ℝ => (⟨t,c*t*(1-t)⟩ : ℂ)) =
        fun t : ℝ => (t : ℂ) + (↑(c*t*(1-t)) : ℂ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp
    unfold parabola
    rw [show (fun t : ℝ => x + (⟨t,c*t*(1-t)⟩ : ℂ) * (y-x)) =
      (fun z : ℂ => x + z * (y-x)) ∘ (fun t : ℝ => (⟨t,c*t*(1-t)⟩ : ℂ)) from rfl,he]
    fun_prop
  let p : Path x y :=
    { toFun := fun t => parabola x y c t.val
      continuous_toFun := hcont.comp continuous_subtype_val
      source' := h₀
      target' := h₁ }
  have hcoord (t : unitInterval) :
      read (p t) = (⟨t.val,c*t.val*(1-t.val)⟩ : ℂ) :=
    parabola_coordinates hxy c t.val
  refine ⟨p,fun t u h => Subtype.ext ?_,fun t ht => ?_⟩
  · exact (congrArg Complex.re (hcoord t).symm).trans
      ((congrArg (Complex.re ∘ read) h).trans (congrArg Complex.re (hcoord u)))
  · have ht₀ : t ≠ 0 := fun he => hx (by simpa [he] using ht)
    have ht₁ : t ≠ 1 := fun he => hy (by simpa [he] using ht)
    have hden : t.val * (1 - t.val) ≠ 0 := mul_ne_zero
      (fun h => ht₀ (Subtype.ext h))
      (fun h => ht₁ (Subtype.ext (sub_eq_zero.mp h).symm))
    apply hc
    refine ⟨p t,ht,?_⟩
    change (read (p t)).im / ((read (p t)).re*(1-(read (p t)).re)) = c
    rw [hcoord]
    apply (div_eq_iff hden).mpr
    change c*t.val*(1-t.val) = c*(t.val*(1-t.val))
    ring

end Poincare4D.Row34R3
