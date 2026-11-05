import ResidualMeridianLatitudeLiteral

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped Classical

namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open DifferentialGeometry.Topology (CellBoundary)
open ActualSmoothMorseNormalProducts (E3)
open ActualRoundedCompressionSource (ambientCoordinatesCL sphereCoordinates sphereCoordinates_eq)
open ActualCapCoordHemisphereIdentification
  (disk lowerCap upperCap lowerHomeomorph upperHomeomorph
    lowerHomeomorph_forward upperHomeomorph_forward)

private theorem latitude_unit_norm (α : Circle) (h : Icc (-1 : ℝ) 1) :
    ‖ambientCoordinatesCL.symm (Real.sqrt (1-h.val^2) • (α:ℂ),h.val)‖=1 := by
  have hprod := mul_nonneg (sub_nonneg.mpr h.property.2)
    (show 0 ≤ 1+h.val by linarith [h.property.1])
  have hrad : 0 ≤ 1-h.val^2 := by nlinarith [hprod]
  let z : ℂ := Real.sqrt (1-h.val^2) • (α:ℂ)
  have hz : ‖z‖ = Real.sqrt (1-h.val^2) := by
    change ‖(Real.sqrt (1-h.val^2):ℝ) • (α:ℂ)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Circle.norm_coe, mul_one]
  have hnorm := Complex.sq_norm z
  rw [hz, Real.sq_sqrt hrad, Complex.normSq_apply] at hnorm
  apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change ‖z.re‖^2+‖z.im‖^2+‖h.val‖^2=1
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hnorm]

/-- The literal latitude in the existing ambient coordinates of the actual sphere. -/
def residualLatitude (α : Circle) (h : Icc (-1 : ℝ) 1) : CellBoundary 3 :=
  ⟨ambientCoordinatesCL.symm (Real.sqrt (1-h.val^2) • (α:ℂ),h.val),latitude_unit_norm α h⟩

theorem continuous_residualLatitude (α : Circle) : Continuous (residualLatitude α) := by
  have hh : Continuous (fun h : Icc (-1 : ℝ) 1 => h.val) := continuous_subtype_val
  have hz : Continuous (fun h : Icc (-1 : ℝ) 1 => Real.sqrt (1-h.val^2) • (α:ℂ)) :=
    (Real.continuous_sqrt.comp (continuous_const.sub (hh.pow 2))).smul continuous_const
  exact (ambientCoordinatesCL.symm.continuous.comp (hz.prodMk hh)).subtype_mk
    (latitude_unit_norm α)

theorem residualLatitude_coordinates (α : Circle) (h : Icc (-1 : ℝ) 1) :
    CompressionSphere.sh (residualLatitude α h)=h.val ∧
      CompressionSphere.sxy (residualLatitude α h)=Real.sqrt (1-h.val^2) • (α:ℂ) := by
  have he : sphereCoordinates (residualLatitude α h) =
      (Real.sqrt (1-h.val^2) • (α:ℂ),h.val) := by
    rw [sphereCoordinates_eq]
    exact ambientCoordinatesCL.apply_symm_apply _
  exact ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩

theorem lowerHemisphere_eq_inverse_of_capCoord (p : CellBoundary 3)
    (hp : CompressionSphere.sh p ≤ -(1/2:ℝ)) (z : disk)
    (hz : CompressionSphere.capCoord p=z.val) :
    p=(lowerHomeomorph.symm z).val := by
  have he : (⟨p,hp⟩ : lowerCap)=lowerHomeomorph.symm z := by
    apply lowerHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [lowerHomeomorph_forward]
    exact hz
  exact congrArg Subtype.val he

theorem upperHemisphere_eq_inverse_of_capCoord (p : CellBoundary 3)
    (hp : (1/2:ℝ) ≤ CompressionSphere.sh p) (z : disk)
    (hz : CompressionSphere.capCoord p=z.val) :
    p=(upperHomeomorph.symm z).val := by
  have he : (⟨p,hp⟩ : upperCap)=upperHomeomorph.symm z := by
    apply upperHomeomorph.injective
    rw [Homeomorph.apply_symm_apply]
    apply Subtype.ext
    rw [upperHomeomorph_forward]
    exact hz
  exact congrArg Subtype.val he

def residualLatitudeAffineHeight (h0 h1 : Icc (-1 : ℝ) 1)
    (t : unitInterval) : Icc (-1 : ℝ) 1 :=
  ⟨(1-(t:ℝ))*h0.val+(t:ℝ)*h1.val,by
    have hh := (convex_Icc (𝕜:=ℝ) (-1:ℝ) 1).segment_subset h0.property h1.property
      (lineMap_mem_segment ℝ h0.val h1.val t.property)
    simpa only [AffineMap.lineMap_apply_ring] using hh⟩

private theorem continuous_residualLatitudeAffineHeight (h0 h1 : Icc (-1 : ℝ) 1) :
    Continuous (residualLatitudeAffineHeight h0 h1) := by
  have ht : Continuous (fun t : unitInterval => (t:ℝ)) := continuous_subtype_val
  exact (((continuous_const.sub ht).mul continuous_const).add
    (ht.mul continuous_const)).subtype_mk
      (fun t => (residualLatitudeAffineHeight h0 h1 t).property)

def residualLatitudePath (lat : Icc (-1 : ℝ) 1 → CellBoundary 3) (hlat : Continuous lat)
    (h0 h1 : Icc (-1 : ℝ) 1) : Path (lat h0) (lat h1) where
  toFun t := lat (residualLatitudeAffineHeight h0 h1 t)
  continuous_toFun := hlat.comp (continuous_residualLatitudeAffineHeight h0 h1)
  source' := congrArg lat (Subtype.ext (by simp [residualLatitudeAffineHeight]))
  target' := congrArg lat (Subtype.ext (by simp [residualLatitudeAffineHeight]))

theorem residualLatitudePath_apply (lat : Icc (-1 : ℝ) 1 → CellBoundary 3)
    (hlat : Continuous lat) (h0 h1 : Icc (-1 : ℝ) 1) (t : unitInterval) :
    residualLatitudePath lat hlat h0 h1 t=lat (residualLatitudeAffineHeight h0 h1 t) := rfl

theorem actual_residual_meridian_latitude : residualMeridianLatitudeTarget := by
  intro α
  refine ⟨residualLatitude α,continuous_residualLatitude α,residualLatitude_coordinates α,?_⟩
  intro κ hκ hκsmall
  let r : ℝ := 1-κ/2
  let ρ : ℝ := (Real.sqrt 3/2)*r
  let hstar : ℝ := Real.sqrt (1-ρ^2)
  have hr : 0<r := by dsimp [r]; linarith
  have hr1 : r<1 := by dsimp [r]; linarith
  have h3 : 0<Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hρ : 0<ρ := mul_pos (div_pos h3 (by norm_num)) hr
  have hrSq : r^2<1^2 := (sq_lt_sq₀ hr.le zero_le_one).mpr hr1
  have hρSq : ρ^2=(3/4)*r^2 := by
    calc
      ρ^2=(Real.sqrt 3)^2*r^2/4 := by dsimp [ρ]; ring
      _=(3/4)*r^2 := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]; ring
  have hrad : 0≤1-ρ^2 := by nlinarith [hρSq,hrSq]
  have hLow : 1/2<hstar := by
    apply (Real.lt_sqrt (by norm_num : (0:ℝ)≤1/2)).mpr
    nlinarith [hρSq,hrSq]
  have hHigh : hstar<1 :=
    (Real.sqrt_lt hrad zero_le_one).mpr (by nlinarith [sq_pos_of_pos hρ])
  have hstarSq : hstar^2=1-ρ^2 := Real.sq_sqrt hrad
  have hcut : Real.sqrt (1-hstar^2)=ρ := by
    rw [hstarSq,show 1-(1-ρ^2)=ρ^2 by ring,Real.sqrt_sq hρ.le]
  have hscale : (2/Real.sqrt 3)*ρ=r := by
    dsimp [ρ]
    field_simp [ne_of_gt h3]
  let z : disk := ⟨r • (α:ℂ),by
    change r • (α:ℂ)∈closedBall (0:ℂ) 1
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg hr.le,Circle.norm_coe,mul_one]
    exact hr1.le⟩
  let lo : Icc (-1 : ℝ) 1 := ⟨-hstar,by constructor <;> linarith⟩
  let hi : Icc (-1 : ℝ) 1 := ⟨hstar,by constructor <;> linarith⟩
  have hCoord (h : Icc (-1 : ℝ) 1) (hh : Real.sqrt (1-h.val^2)=ρ) :
      CompressionSphere.capCoord (residualLatitude α h)=z.val := by
    change (2/Real.sqrt 3:ℝ) • CompressionSphere.sxy (residualLatitude α h)=r • (α:ℂ)
    rw [(residualLatitude_coordinates α h).2,hh,smul_smul,hscale]
  have hL : residualLatitude α lo=(lowerHomeomorph.symm z).val := by
    refine lowerHemisphere_eq_inverse_of_capCoord _ ?_ z ?_
    · rw [(residualLatitude_coordinates α lo).1]
      exact neg_le_neg hLow.le
    · apply hCoord
      change Real.sqrt (1-(-hstar)^2)=ρ
      rw [neg_sq,hcut]
  have hU : residualLatitude α hi=(upperHomeomorph.symm z).val := by
    refine upperHemisphere_eq_inverse_of_capCoord _ ?_ z ?_
    · rw [(residualLatitude_coordinates α hi).1]
      exact hLow.le
    · exact hCoord hi hcut
  let P := (residualLatitudePath (residualLatitude α) (continuous_residualLatitude α) lo hi).cast
    hL.symm hU.symm
  refine ⟨hLow,hHigh,z,rfl,hL,hU,P,?_⟩
  intro t
  let ht := residualLatitudeAffineHeight lo hi t
  exact ⟨ht.property,rfl,(residualLatitude_coordinates α ht).1,
    (residualLatitude_coordinates α ht).2⟩

theorem actual_residual_meridian_latitude_literal :
∀ α : Circle, ∃ lat : Icc (-1 : ℝ) 1 → CellBoundary 3,
    Continuous lat ∧
    (∀ h : Icc (-1 : ℝ) 1,
      CompressionSphere.sh (lat h) = h.val ∧
      CompressionSphere.sxy (lat h) = Real.sqrt (1-h.val^2) • (α : ℂ)) ∧
    ∀ κ : ℝ, 0 < κ → κ < 1/4 →
      let r := 1-κ/2
      let hstar := Real.sqrt (1-((Real.sqrt 3/2)*r)^2)
      ∃ (_hLow : 1/2 < hstar) (_hHigh : hstar < 1) (z : disk),
        z.val = r • (α : ℂ) ∧
        lat ⟨-hstar, by constructor <;> linarith⟩ = (lowerHomeomorph.symm z).val ∧
        lat ⟨hstar, by constructor <;> linarith⟩ = (upperHomeomorph.symm z).val ∧
        ∃ P : Path (lowerHomeomorph.symm z).val (upperHomeomorph.symm z).val,
          ∀ t : unitInterval,
            let h := (1-(t:ℝ))*(-hstar)+(t:ℝ)*hstar
            ∃ hh : h ∈ Icc (-1 : ℝ) 1,
              P t = lat ⟨h,hh⟩ ∧
              CompressionSphere.sh (P t) = h ∧
              CompressionSphere.sxy (P t) = Real.sqrt (1-h^2) • (α : ℂ) :=
  residualMeridianLatitudeTarget_iff_literal.mp actual_residual_meridian_latitude

#print axioms continuous_residualLatitude
#print axioms residualLatitude_coordinates
#print axioms lowerHemisphere_eq_inverse_of_capCoord
#print axioms upperHemisphere_eq_inverse_of_capCoord
#print axioms residualLatitudePath_apply
#print axioms actual_residual_meridian_latitude
#print axioms actual_residual_meridian_latitude_literal
end Poincare4D.ActualOriginalResidualWhiskerLabels
