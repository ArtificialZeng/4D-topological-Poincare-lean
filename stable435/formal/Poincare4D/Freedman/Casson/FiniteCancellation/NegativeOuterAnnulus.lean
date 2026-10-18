import Poincare4D.Freedman.Casson.FiniteCancellation.OuterBoundaryHalfPlane

/-! The actual negative-normal annulus, with its exact old-disk intersection.
This is consumed by an enlarged disk, not declared to be a normal product. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonDiskExtension
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorSeifertSurface GeneratorCompressionSphere
open GeneratorFiniteSpanningDisk GeneratorWholeCompressionDisk
open Round7FiniteOuterDiskRead Round7PageChartFromCoordinates

abbrev NegativeSource := GeneratorOutsideSurface.OuterCircle × unitInterval

def depth : ℝ := normalRadius/8

theorem depth_pos : 0<depth := by norm_num [depth,normalRadius]

def negativeNormal (negative : Bool) (p : NegativeSource) : closedBall (0:Plane) normalRadius :=
  ⟨(-(p.2:ℝ)*depth) • (GeneratorOutsideSurface.surfacePhase negative
    (GeneratorOutsideSurface.outerBase p.1):Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,Circle.norm_coe,mul_one,
      Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg p.2.property.1,abs_of_pos depth_pos]
    have h := p.2.property.2
    norm_num [depth,normalRadius] at *
    linarith⟩

private theorem continuous_negativeNormal (negative : Bool) : Continuous (negativeNormal negative) := by
  have hbase : Continuous GeneratorOutsideSurface.outerBase :=
    (continuous_outerMarkOutside.comp (continuous_id.prodMk continuous_const)).fst
  apply Continuous.subtype_mk
  exact (by fun_prop : Continuous (fun p : NegativeSource => -(p.2:ℝ)*depth)).smul
    (continuous_subtype_val.comp ((GeneratorOutsideSurface.surfacePhase negative).continuous.comp
      (hbase.comp continuous_fst)))

def negativeAnnulus (sign : Fin 1→Bool) : C(NegativeSource,S3) :=
  (finiteOuter sign).comp
    ⟨fun p => (p.1,negativeNormal (sign 0) p),continuous_fst.prodMk (continuous_negativeNormal (sign 0))⟩

theorem negativeNormal_norm (negative : Bool) (p : NegativeSource) :
    ‖(negativeNormal negative p:Plane)‖=(p.2:ℝ)*depth := by
  simp only [negativeNormal,norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,
    abs_mul,abs_neg,abs_of_nonneg p.2.property.1,abs_of_pos depth_pos]

theorem isClosedEmbedding_negativeAnnulus (sign : Fin 1→Bool) :
    IsClosedEmbedding (negativeAnnulus sign) := by
  apply (negativeAnnulus sign).continuous.isClosedEmbedding
  intro p q h
  have he := (isEmbedding_finiteOuter sign).injective h
  change (p.1,negativeNormal (sign 0) p)=(q.1,negativeNormal (sign 0) q) at he
  have hz : p.1=q.1 := congrArg (fun a : OuterTorus => a.1) he
  have hn := congrArg (fun a : OuterTorus => ‖(a.2:Plane)‖) he
  change ‖(negativeNormal (sign 0) p:Plane)‖=‖(negativeNormal (sign 0) q:Plane)‖ at hn
  rw [negativeNormal_norm,negativeNormal_norm] at hn
  exact Prod.ext hz (Subtype.ext (mul_right_cancel₀ depth_pos.ne' hn))

theorem negativeAnnulus_zero (sign : Fin 1→Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    negativeAnnulus sign (z,0)=finiteOuter sign (z,GlobalPlumbingCore.normalZero) := by
  apply congrArg (finiteOuter sign)
  change (z,negativeNormal (sign 0) (z,0))=(z,GlobalPlumbingCore.normalZero)
  exact Prod.ext rfl (Subtype.ext (by simp [negativeNormal,GlobalPlumbingCore.normalZero]))

/-- The EXACT old disk boundary parameter equals the zero end of the new
annulus, in the same old cancelled sphere coordinates. -/
theorem disk_boundary_eq_outer (sign : Fin 1→Bool) (z : GeneratorOutsideSurface.OuterCircle) :
    finiteSpanningDisk sign (originalCircleParameter z)=
      finiteOuter sign (z,GlobalPlumbingCore.normalZero) := by
  change spanningDisk (sign 0) (radius_pos sign) (smallRadius_lt_pi sign)
    (radius_protected sign) (radius_strip sign) (originalCircleParameter z)=_
  rw [spanningDisk_originalCircle]
  apply Subtype.ext
  change (cancellationBall (sign 0) (radius_pos sign) (radius_protected sign)
    (GeneratorCompression.compressionMap (sign 0) (radius_protected sign) (radius_pos sign)
      (radius_strip sign) (originalOuterBoundary (sign 0) (radius_pos sign)
        (radius_protected sign) (radius_strip sign) z)):StandardKirbyReference.E4)=_
  rw [compressionMap_originalOuterBoundary]
  rfl

/-- The entire negative annulus meets the ENTIRE original disk only at its
zero-normal boundary. This uses the whole closed-torus disk read. -/
theorem negativeAnnulus_mem_old_disk_iff (sign : Fin 1→Bool) (p : NegativeSource) :
    negativeAnnulus sign p∈range (finiteSpanningDisk sign) ↔ p.2=0 := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := (finiteOuter_mem_disk_iff sign (p.1,negativeNormal (sign 0) p)).mp h
    change (-(p.2:ℝ)*depth) • (GeneratorOutsideSurface.surfacePhase (sign 0)
      (GeneratorOutsideSurface.outerBase p.1):Plane)=
      (t:ℝ) • (normalRadius • (GeneratorOutsideSurface.surfacePhase (sign 0)
      (GeneratorOutsideSurface.outerBase p.1):Plane)) at ht
    rw [smul_smul,Complex.real_smul,Complex.real_smul] at ht
    have he := congrArg Complex.re (mul_right_cancel₀
      (Circle.coe_ne_zero (GeneratorOutsideSurface.surfacePhase (sign 0)
        (GeneratorOutsideSurface.outerBase p.1))) ht)
    simp only [Complex.ofReal_re] at he
    apply Subtype.ext
    change (p.2:ℝ)=0
    have hp := p.2.property.1
    have ht0 := t.property.1
    norm_num [depth,normalRadius] at he
    linarith
  · intro hp
    rw [show p=(p.1,0) from Prod.ext rfl hp,negativeAnnulus_zero]
    exact ⟨originalCircleParameter p.1,disk_boundary_eq_outer sign p.1⟩

/-- Full old-disk/annulus CROSS FIBERS, retaining every closed parameter. -/
theorem disk_eq_negativeAnnulus_iff (sign : Fin 1→Bool) (d : HandleDisk) (p : NegativeSource) :
    finiteSpanningDisk sign d=negativeAnnulus sign p ↔
      p.2=0 ∧ d=originalCircleParameter p.1 := by
  constructor
  · intro h
    have ht := (negativeAnnulus_mem_old_disk_iff sign p).mp ⟨d,h⟩
    refine ⟨ht,(isClosedEmbedding_finiteSpanningDisk sign).injective ?_⟩
    rw [h,show p=(p.1,0) from Prod.ext rfl ht,negativeAnnulus_zero,disk_boundary_eq_outer]
  · rintro ⟨ht,rfl⟩
    rw [show p=(p.1,0) from Prod.ext rfl ht,negativeAnnulus_zero,disk_boundary_eq_outer]

/-- Literal intrinsic parameter of the ENTIRE old positive annulus. -/
def oldAnnulusBase (p : NegativeSource) : HandleDisk :=
  ⟨((1-(p.2:ℝ)/4)/3:ℝ) • (p.1:Plane),by
    rw [mem_closedBall_zero_iff,norm_smul,
      Real.norm_of_nonneg (by have h := p.2.property.2; linarith : (0:ℝ)≤(1-(p.2:ℝ)/4)/3),
      mem_sphere_zero_iff_norm.mp p.1.property]
    linarith [p.2.property.1]⟩

/-- The old recognized disk retains the WHOLE positive radial-normal
annulus pointwise, in its exact intrinsic disk coordinates. -/
theorem finiteSpanningDisk_oldAnnulus (sign : Fin 1→Bool) (p : NegativeSource) :
    finiteSpanningDisk sign (oldAnnulusBase p)=
      finiteOuter sign (p.1,⟨(p.2:ℝ) • (normalRadius •
        (GeneratorOutsideSurface.surfacePhase (sign 0)
          (GeneratorOutsideSurface.outerBase p.1):Plane)),by
        rw [mem_closedBall_zero_iff,norm_smul,norm_smul,Circle.norm_coe,mul_one,
          Real.norm_of_nonneg p.2.property.1,Real.norm_of_nonneg (by norm_num [normalRadius] : (0:ℝ)≤normalRadius)]
        nlinarith [p.2.property.2,show 0<normalRadius by norm_num [normalRadius]]⟩) := by
  let c := GeneratorCompressionOuterPieces.outerMap (sign 0) (radius_pos sign)
    (radius_protected sign) (radius_strip sign) p
  have hc : finiteCompressionHomeomorph sign c=oldAnnulusBase p := by
    apply Subtype.ext
    change (1/4:ℝ) • diskPlane (sign 0) (radius_pos sign) (smallRadius_lt_pi sign)
      (radius_protected sign) (radius_strip sign)
      (GeneratorCompressionDiskRecognition.originalPieces (sign 0) (radius_pos sign)
        (radius_protected sign) (radius_strip sign) (Sum.inr (Sum.inr p)))=_
    rw [diskPlane_originalPieces]
    change (1/4:ℝ) • (((4-(p.2:ℝ))/3) • (p.1:Plane))=_
    rw [smul_smul]
    congr 1
    ring
  change finiteSphereCompression sign ((finiteCompressionHomeomorph sign).symm (oldAnnulusBase p))=_
  rw [←hc,Homeomorph.symm_apply_apply]
  rfl

end Poincare4D.CassonDiskExtension
