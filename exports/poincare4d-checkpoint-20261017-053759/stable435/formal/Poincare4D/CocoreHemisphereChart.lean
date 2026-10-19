import Poincare4D.HemisphereCoordinates
import Poincare4D.CutCocoreCoordinates

/-! The actual signed co-core chart occupies a full open hemisphere in the
same canonical sphere coordinates. Its restriction is the literal frozen
sphereCocore, including all closed-product edges. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreSphereChart
open Set Metric Topology
abbrev E4 := StandardKirbyReference.E4
abbrev S3 := sphere (0 : E4) 1

/-- Precisely the original signed coordinate interchange on the right. -/
def signedSphere (negative b : Bool) : Sphere ≃ₜ Sphere where
  toFun p := ⟨if b then KinkyPlumbing.signedSwap negative p.val else p.val,by
    cases b
    · exact p.property
    · change ‖KinkyPlumbing.planeTwist negative p.val.2‖^2+
        ‖KinkyPlumbing.planeTwist negative p.val.1‖^2=1
      rw [KinkyPlumbing.norm_planeTwist,KinkyPlumbing.norm_planeTwist,add_comm]
      exact p.property⟩
  invFun p := ⟨if b then KinkyPlumbing.signedSwap negative p.val else p.val,by
    cases b
    · exact p.property
    · change ‖KinkyPlumbing.planeTwist negative p.val.2‖^2+
        ‖KinkyPlumbing.planeTwist negative p.val.1‖^2=1
      rw [KinkyPlumbing.norm_planeTwist,KinkyPlumbing.norm_planeTwist,add_comm]
      exact p.property⟩
  left_inv p := by
    apply Subtype.ext
    cases b
    · rfl
    · exact KinkyPlumbing.signedSwap_involutive negative p.val
  right_inv p := by
    apply Subtype.ext
    cases b
    · rfl
    · exact KinkyPlumbing.signedSwap_involutive negative p.val
  continuous_toFun := by
    apply Continuous.subtype_mk
    cases b
    · exact continuous_subtype_val
    · exact (KinkyPlumbing.signedSwap negative).continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    cases b
    · exact continuous_subtype_val
    · exact (KinkyPlumbing.signedSwap negative).continuous.comp continuous_subtype_val

def targetHemisphere (negative b : Bool) : Set S3 :=
  (fun p => (signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p)) ⁻¹'
    hemisphere b

theorem isOpen_targetHemisphere (negative b : Bool) : IsOpen (targetHemisphere negative b) :=
  (isOpen_hemisphere b).preimage ((signedSphere negative b).symm.continuous.comp
    StandardKirbyReference.sphereHomeomorph.symm.continuous)

def hemisphereTransfer (negative b : Bool) : hemisphere b ≃ₜ targetHemisphere negative b where
  toFun p := ⟨StandardKirbyReference.sphereHomeomorph (signedSphere negative b p.val),by
    change (signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm
      (StandardKirbyReference.sphereHomeomorph (signedSphere negative b p.val))) ∈ hemisphere b
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact p.property⟩
  invFun p := ⟨(signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p.val),p.property⟩
  left_inv p := by
    apply Subtype.ext
    change (signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm
      (StandardKirbyReference.sphereHomeomorph (signedSphere negative b p.val))) = p.val
    rw [Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
  right_inv p := by
    apply Subtype.ext
    change StandardKirbyReference.sphereHomeomorph ((signedSphere negative b)
      ((signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p.val))) = p.val
    rw [Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
  continuous_toFun := (StandardKirbyReference.sphereHomeomorph.continuous.comp
    ((signedSphere negative b).continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun := ((signedSphere negative b).symm.continuous.comp
    (StandardKirbyReference.sphereHomeomorph.symm.continuous.comp continuous_subtype_val)).subtype_mk _

def chartHomeomorph (negative b : Bool) : (ℝ × Plane) ≃ₜ targetHemisphere negative b :=
  (hemisphereHomeomorph b).trans (hemisphereTransfer negative b)

def chart (negative b : Bool) (p : ℝ × Plane) : S3 := chartHomeomorph negative b p

theorem isOpenEmbedding_chart (negative b : Bool) : IsOpenEmbedding (chart negative b) :=
  (isOpen_targetHemisphere negative b).isOpenEmbedding_subtypeVal.comp
    (chartHomeomorph negative b).isOpenEmbedding

theorem range_chart (negative b : Bool) : range (chart negative b) = targetHemisphere negative b := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact (chartHomeomorph negative b q).property
  · intro hp
    exact ⟨(chartHomeomorph negative b).symm ⟨p,hp⟩,
      congrArg Subtype.val ((chartHomeomorph negative b).apply_symm_apply ⟨p,hp⟩)⟩

theorem chartHomeomorph_inverse (negative b : Bool) (p : targetHemisphere negative b) :
    (chartHomeomorph negative b).symm p =
      (centerSign b*((signedSphere negative b).symm
        (StandardKirbyReference.sphereHomeomorph.symm p.val)).val.1.im /
        ((signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p.val)).val.1.re,
        ‖((signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p.val)).val.1‖⁻¹ •
          ((signedSphere negative b).symm (StandardKirbyReference.sphereHomeomorph.symm p.val)).val.2) := rfl

theorem chart_coordinates (negative b : Bool) (p : ℝ × Plane) :
    (chart negative b p : E4) = ClosedCrossBall.coordinates
      (if b then KinkyPlumbing.signedSwap negative
        ((normalRadius p.2)⁻¹ • direction b p.1,(normalRadius p.2)⁻¹ • p.2)
       else ((normalRadius p.2)⁻¹ • direction b p.1,(normalRadius p.2)⁻¹ • p.2)) := rfl

theorem scaled_cocoreDirection (b : Bool) (y : Icc (-3:ℝ) 3) :
    (4:ℝ) • (CutParentCocore.cocoreDirection b y : Plane) = direction b y := by
  rw [CutParentCocore.cocoreDirection_formula]
  have hv : ActualParentKirbyBridge.imaginaryPoint y-GlobalSelfPlumbing.center b = rawDirection b y := by
    cases b <;> simp [ActualParentKirbyBridge.imaginaryPoint,GlobalSelfPlumbing.center,
      rawDirection,centerSign] <;> ring
  rw [hv,norm_rawDirection,direction,smul_smul]
  congr 1
  norm_num [GlobalSelfPlumbing.portRadius,div_eq_mul_inv]
  ring

/-- Equality with the same actual sphereCocore, not an existence wrapper. -/
theorem chart_restrict_cocore (negative b : Bool) (p : ActualParentKirbyBridge.Cocore) :
    chart negative b ((p.1:ℝ),(p.2:Plane)) = CutParentCocore.sphereCocore negative b p := by
  apply Subtype.ext
  change (chart negative b ((p.1:ℝ),(p.2:Plane)) : E4) =
    (CutParentBall.ballCocore negative b p : E4)
  rw [chart_coordinates,CutParentCocore.ballCocore_formula_sqrt,← ClosedCrossBall.coordinates_smul]
  congr 1
  cases b
  · change ((normalRadius (p.2:Plane))⁻¹ • direction false p.1,
      (normalRadius (p.2:Plane))⁻¹ • (p.2:Plane)) =
        (Real.sqrt (1+‖(p.2:Plane)‖^2))⁻¹ •
          ((4:ℝ) • (CutParentCocore.cocoreDirection false p.1:Plane),(p.2:Plane))
    rw [scaled_cocoreDirection]
    rfl
  · change KinkyPlumbing.signedSwap negative
        ((normalRadius (p.2:Plane))⁻¹ • direction true p.1,
          (normalRadius (p.2:Plane))⁻¹ • (p.2:Plane)) =
      (Real.sqrt (1+‖(p.2:Plane)‖^2))⁻¹ •
        KinkyPlumbing.signedSwap negative
          ((4:ℝ) • (CutParentCocore.cocoreDirection true p.1:Plane),(p.2:Plane))
    rw [scaled_cocoreDirection]
    exact (map_smul (KinkyPlumbing.signedSwap negative)
      ((normalRadius (p.2:Plane))⁻¹) (direction true p.1,(p.2:Plane)))

def cocoreBox : Set (ℝ × Plane) := Icc (-3:ℝ) 3 ×ˢ closedBall (0:Plane) GlobalSelfPlumbing.normalRadius

/-- Exact chart-coordinate set of the complete actual foot. -/
theorem chart_mem_cocore_iff (negative b : Bool) (p : ℝ × Plane) :
    chart negative b p ∈ range (CutParentCocore.sphereCocore negative b) ↔ p ∈ cocoreBox := by
  constructor
  · rintro ⟨q,hq⟩
    have he := (isOpenEmbedding_chart negative b).injective ((chart_restrict_cocore negative b q).trans hq)
    rw [← he]
    exact ⟨q.1.property,q.2.property⟩
  · intro hp
    let q : ActualParentKirbyBridge.Cocore := (⟨p.1,hp.1⟩,⟨p.2,hp.2⟩)
    exact ⟨q,(chart_restrict_cocore negative b q).symm⟩

theorem chart_image_cocoreBox (negative b : Bool) :
    chart negative b '' cocoreBox = range (CutParentCocore.sphereCocore negative b) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact (chart_mem_cocore_iff negative b q).mpr hq
  · rintro ⟨q,rfl⟩
    exact ⟨((q.1:ℝ),(q.2:Plane)),⟨q.1.property,q.2.property⟩,chart_restrict_cocore negative b q⟩

end Poincare4D.CocoreSphereChart
