import Poincare4D.BoundaryPhaseCoordinates
import Poincare4D.GlobalSelfPlumbing

/-! Genuine open normal coordinates with the actual reciprocal long radius.
The whole short argument interval and the positive long coordinate vary;
the normal radius is not replaced by its endpoint value. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamNormalCoordinates
open Set Metric Topology
open GlobalSelfPlumbing BoundaryPhaseCoordinates

def normalRadiusCoordinate (L : Ioi portRadius) : Ioi (0 : ℝ) :=
  ⟨normalRadius / (L : ℝ),div_pos (by norm_num : 0 < normalRadius)
    ((by norm_num : (0 : ℝ) < portRadius).trans L.property)⟩

theorem isOpenEmbedding_normalRadiusCoordinate : IsOpenEmbedding normalRadiusCoordinate := by
  let nz : Ioi portRadius → {x : ℝ // x ≠ 0} := fun L =>
    ⟨L.val,((by norm_num : (0 : ℝ) < portRadius).trans L.property).ne'⟩
  have hnz : IsOpenEmbedding nz :=
    .of_comp _ (isOpen_ne : IsOpen {x : ℝ | x ≠ 0}).isOpenEmbedding_subtypeVal
      isOpen_Ioi.isOpenEmbedding_subtypeVal
  have h : IsOpenEmbedding (fun L : Ioi portRadius => normalRadius / (L : ℝ)) := by
    have hc := (Homeomorph.mulLeft₀ normalRadius (by norm_num)).isOpenEmbedding.comp
        ((isOpen_ne : IsOpen {x : ℝ | x ≠ 0}).isOpenEmbedding_subtypeVal.comp
          ((Homeomorph.inv₀ (G₀ := ℝ)).isOpenEmbedding.comp hnz))
    change IsOpenEmbedding (fun L : Ioi portRadius => normalRadius * (L : ℝ)⁻¹) at hc
    simpa only [div_eq_mul_inv] using hc
  exact .of_comp _ isOpen_Ioi.isOpenEmbedding_subtypeVal h

/-- Polar coordinates on a genuine open subset of the complex normal plane. -/
def normalWindow (c : ℝ) (p : Ioi portRadius × AngleWindow) : ℂ :=
  (normalRadius / (p.1 : ℝ)) • (phaseWindow c p.2 : ℂ)

theorem isOpenEmbedding_normalWindow (c : ℝ) : IsOpenEmbedding (normalWindow c) := by
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      (((isOpenEmbedding_phaseWindow c).prodMap isOpenEmbedding_normalRadiusCoordinate).comp
        (Homeomorph.prodComm (Ioi portRadius) AngleWindow).isOpenEmbedding))

theorem norm_normalWindow (c : ℝ) (p : Ioi portRadius × AngleWindow) :
    ‖normalWindow c p‖ = normalRadius / (p.1 : ℝ) := by
  have hr : 0 < normalRadius / (p.1 : ℝ) := (normalRadiusCoordinate p.1).property
  rw [normalWindow,norm_smul,Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp (phaseWindow c p.2).property,mul_one]

theorem recover_length (c : ℝ) (p : Ioi portRadius × AngleWindow) :
    normalRadius / ‖normalWindow c p‖ = (p.1 : ℝ) := by
  rw [norm_normalWindow,div_div_cancel₀ (by norm_num : normalRadius ≠ 0)]

theorem normalWindow_apply (c : ℝ) (p : Ioi portRadius × AngleWindow) :
    normalWindow c p = (normalRadius / (p.1 : ℝ)) •
      (Circle.exp (c + (p.2 : ℝ)) : ℂ) := rfl

/-- Add the unchanged real height coordinate of the actual hemisphere. -/
def spatialWindow (c : ℝ) (p : ℝ × (Ioi portRadius × AngleWindow)) : ℝ × ℂ :=
  (p.1,normalWindow c p.2)

theorem isOpenEmbedding_spatialWindow (c : ℝ) : IsOpenEmbedding (spatialWindow c) :=
  IsOpenEmbedding.id.prodMap (isOpenEmbedding_normalWindow c)

end Poincare4D.CutSeamNormalCoordinates
