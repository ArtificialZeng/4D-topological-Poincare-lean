import Poincare4D.BoundaryPortFlowbox
import Poincare4D.PlumbingRadialWindow

/-! Actual local coordinates flattening the union of a longitudinal
half-space and a round transverse disk. This is the seam parameter model;
identification with the whole embedded dumbbell is a separate consumer. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamCornerFlat
open Set Metric Topology
open BoundaryPhaseCoordinates

def flatten : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  BoundaryPortFlowbox.cornerHomeomorph.symm.trans
    ((Homeomorph.refl ℝ).prodCongr (Homeomorph.mulLeft₀ (-1/2:ℝ) (by norm_num)))

theorem flatten_apply (p : ℝ × ℝ) :
    flatten p = (p.1+p.2,max (-p.1) p.2) := by
  apply Prod.ext
  · rfl
  · change (-1/2:ℝ)*(p.1-p.2-|p.1+p.2|) = max (-p.1) p.2
    by_cases h : 0 ≤ p.1+p.2
    · rw [abs_of_nonneg h,max_eq_right (by linarith)]
      ring
    · rw [abs_of_neg (lt_of_not_ge h),max_eq_left (by linarith)]
      ring

theorem flatten_nonneg_iff (p : ℝ × ℝ) :
    0 ≤ (flatten p).2 ↔ p.1 ≤ 0 ∨ 0 ≤ p.2 := by
  rw [flatten_apply]
  simp only [le_max_iff,le_neg_iff_add_nonpos_right,zero_add]

def deficitRadius (δ : ℝ) : Iio δ ≃ₜ Ioi (0:ℝ) where
  toFun κ := ⟨δ-(κ:ℝ),by change 0 < δ-(κ:ℝ); exact sub_pos.mpr κ.property⟩
  invFun ρ := ⟨δ-(ρ:ℝ),by change δ-(ρ:ℝ) < δ; exact sub_lt_self δ ρ.property⟩
  left_inv κ := by apply Subtype.ext; dsimp; ring
  right_inv ρ := by apply Subtype.ext; dsimp; ring
  continuous_toFun := (continuous_const.sub continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_const.sub continuous_subtype_val).subtype_mk _

abbrev Source (δ : ℝ) := (ℝ × Iio δ) × AngleWindow
abbrev Spatial := (ℝ × ℝ) × ℝ

def radialMap (δ c : ℝ) (p : Iio δ × AngleWindow) : ℂ :=
  (δ-(p.1:ℝ)) • (phaseWindow c p.2 : ℂ)

theorem isOpenEmbedding_radialMap (δ c : ℝ) : IsOpenEmbedding (radialMap δ c) := by
  exact isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp
    ((homeomorphUnitSphereProd ℂ).symm.isOpenEmbedding.comp
      (((isOpenEmbedding_phaseWindow c).prodMap (deficitRadius δ).isOpenEmbedding).comp
        (Homeomorph.prodComm (Iio δ) AngleWindow).isOpenEmbedding))

theorem norm_radialMap (δ c : ℝ) (p : Iio δ × AngleWindow) :
    ‖radialMap δ c p‖ = δ-(p.1:ℝ) := by
  rw [radialMap,norm_smul,Real.norm_of_nonneg (sub_pos.mpr p.1.property).le,
    mem_sphere_zero_iff_norm.mp (phaseWindow c p.2).property,mul_one]

def longitudinal : ℝ ≃ₜ ℝ where
  toFun τ := 1/2-2*τ
  invFun s := (1/2-s)/2
  left_inv τ := by dsimp; ring
  right_inv s := by dsimp; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def splitComplex : (ℝ × ℂ) ≃ₜ Spatial where
  toFun p := ((p.1,p.2.re),p.2.im)
  invFun p := (p.1.1,(p.1.2:ℂ)+Complex.I*(p.2:ℂ))
  left_inv p := by apply Prod.ext; rfl; apply Complex.ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def parameterMap (δ c : ℝ) : Source δ → Spatial :=
  splitComplex ∘ Prod.map longitudinal (radialMap δ c) ∘
    Homeomorph.prodAssoc ℝ (Iio δ) AngleWindow

theorem isOpenEmbedding_parameterMap (δ c : ℝ) :
    IsOpenEmbedding (parameterMap δ c) :=
  splitComplex.isOpenEmbedding.comp
    ((longitudinal.isOpenEmbedding.prodMap (isOpenEmbedding_radialMap δ c)).comp
      (Homeomorph.prodAssoc ℝ (Iio δ) AngleWindow).isOpenEmbedding)

def flatMap (δ : ℝ) (p : Source δ) : Spatial :=
  (flatten (p.1.1,(p.1.2:ℝ)),(p.2:ℝ))

theorem isOpenEmbedding_flatMap (δ : ℝ) : IsOpenEmbedding (flatMap δ) :=
  (flatten.isOpenEmbedding.comp
    (IsOpenEmbedding.id.prodMap isOpen_Iio.isOpenEmbedding_subtypeVal)).prodMap
      isOpen_Ioo.isOpenEmbedding_subtypeVal

/-- Exact membership for the complete round-disk/half-space union.
No restriction to the zero phase or to a central transverse line is made. -/
theorem flatMap_nonneg_iff (δ c : ℝ) (p : Source δ) :
    0 ≤ (flatMap δ p).1.2 ↔
      (1/2:ℝ) ≤ (parameterMap δ c p).1.1 ∨
        ‖((parameterMap δ c p).1.2:ℂ)+Complex.I*((parameterMap δ c p).2:ℂ)‖ ≤ δ := by
  change 0 ≤ (flatten (p.1.1,(p.1.2:ℝ))).2 ↔
    (1/2:ℝ) ≤ 1/2-2*p.1.1 ∨
      ‖((radialMap δ c (p.1.2,p.2)).re:ℂ)+Complex.I*
        ((radialMap δ c (p.1.2,p.2)).im:ℂ)‖ ≤ δ
  have hz : ((radialMap δ c (p.1.2,p.2)).re:ℂ)+Complex.I*
      ((radialMap δ c (p.1.2,p.2)).im:ℂ) = radialMap δ c (p.1.2,p.2) := by
    apply Complex.ext <;> simp
  rw [flatten_nonneg_iff,hz,norm_radialMap]
  have hτ : p.1.1 ≤ 0 ↔ (1/2:ℝ) ≤ 1/2-2*p.1.1 := by constructor <;> intro h <;> linarith
  have hκ : 0 ≤ (p.1.2:ℝ) ↔ δ-(p.1.2:ℝ) ≤ δ := by constructor <;> intro h <;> linarith
  exact or_congr hτ hκ

def center (δ : ℝ) (hδ : 0 < δ) : Source δ := ((0,⟨0,hδ⟩),zeroAngle)

theorem flatMap_center (δ : ℝ) (hδ : 0 < δ) : flatMap δ (center δ hδ) = ((0,0),0) := by
  change (flatten (0,0),(0:ℝ)) = _
  rw [flatten_apply]
  norm_num

theorem parameterMap_center (δ c : ℝ) (hδ : 0 < δ) :
    parameterMap δ c (center δ hδ) =
      ((1/2,(δ • (Circle.exp c:ℂ)).re),(δ • (Circle.exp c:ℂ)).im) := by
  have hr : radialMap δ c (⟨0,hδ⟩,zeroAngle) = δ • (Circle.exp c:ℂ) := by
    rw [radialMap]
    simp only [sub_zero,phaseWindow_zero]
  change splitComplex (longitudinal (0:ℝ),radialMap δ c (⟨0,hδ⟩,zeroAngle)) = _
  rw [hr]
  change (((1/2:ℝ)-2*0,(δ • (Circle.exp c:ℂ)).re),(δ • (Circle.exp c:ℂ)).im) = _
  simp only [mul_zero,sub_zero]


/-- Every point of the original transverse parameter circle is a center
of one of these genuine open coordinate maps. -/
theorem exists_parameterMap_center (δ : ℝ) (hδ : 0 < δ) (w : sphere (0:ℂ) δ) :
    ∃ c : ℝ, parameterMap δ c (center δ hδ) = ((1/2,(w:ℂ).re),(w:ℂ).im) := by
  obtain ⟨c,hc⟩ := PlumbingCorner.exists_radiusWindow_center δ hδ w
  refine ⟨c,?_⟩
  rw [parameterMap_center]
  have he : δ • (Circle.exp c:ℂ) = (w:ℂ) := by
    simpa only [radiusWindow_zero] using congrArg (fun z : sphere (0:ℂ) δ => (z:ℂ)) hc
  rw [he]

end Poincare4D.CutSeamCornerFlat
