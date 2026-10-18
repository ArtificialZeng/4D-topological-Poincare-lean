import Poincare4D.Freedman.Casson.FiniteCancellation.MarkedNormalTorus
import Poincare4D.Freedman.Casson.FiniteCancellation.ActualOuterShrink

/-! The SAME finite corrected marking, with its entire closed normal disk,
is read in the SAME actual normal product. There is no assumption of a
preferred framing or of an ambient comparison. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompressionSphere GeneratorFiniteSpanningDisk
open GeneratorOutsideSurface Round7FiniteOuterDiskRead Round7PageChartFromCoordinates CassonDiskExtension

private theorem correction_one (sign : Fin 1→Bool) :
    FiniteCorrectedOuterMark.correction sign=if sign 0 then (2:ℤ) else -2 := by
  simp only [FiniteCorrectedOuterMark.correction,Fin.sum_univ_one]
  cases sign 0 <;> norm_num

private theorem phase_finite (p : FiniteKinkPorts.OuterTorus 1) :
    FramingInvariant.phase ((FiniteSingleCancellation.outerCoordinates p).1:Plane)
      (by
        intro he
        have h:=mem_sphere_zero_iff_norm.mp (FiniteSingleCancellation.outerCoordinates p).1.property
        rw [he,norm_zero] at h
        norm_num at h)=
        FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1) := by
  apply Subtype.ext
  rw [FramingInvariant.phase_coe,mem_sphere_zero_iff_norm.mp (FiniteSingleCancellation.outerCoordinates p).1.property,
    FiniteSingleCancellation.outerCoordinates_base]
  have h:=FiniteOuterCoordinates.circleCoordinate_symm_coe 1 (FiniteOuterCoordinates.circleCoordinate 1 p.1)
  rw [Homeomorph.symm_apply_apply] at h
  change (p.1:Plane)=FiniteKinkPorts.outerRadius 1 •
    (FiniteOuterTorusTwist.phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 p.1):Plane) at h
  rw [h,smul_smul]
  norm_num [FiniteKinkPorts.outerRadius,Complex.real_smul]

/-- Exact agreement of the ACTUAL one-kink corrected normal phase with
the actual spanning disk's outer normal direction. -/
theorem surfacePhase_corrected_mark (sign : Fin 1→Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign p)).2:Plane)=
      (surfacePhase (sign 0) (outerBase (FiniteSingleCancellation.outerCoordinates p).1):Plane)*(p.2:Plane) := by
  change ((FiniteCorrectedOuterMark.markingTwist sign p).2:Plane)=_
  rw [FiniteCorrectedOuterMark.markingTwist_normal,surfacePhase_outer,phase_finite,←correction_one]

private theorem corrected_base (sign : Fin 1→Bool) (p : FiniteKinkPorts.OuterTorus 1) :
    (FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign p)).1=
      (FiniteSingleCancellation.outerCoordinates p).1 := by
  apply Subtype.ext
  rw [FiniteSingleCancellation.outerCoordinates_base,FiniteSingleCancellation.outerCoordinates_base,
    FiniteCorrectedOuterMark.markingTwist_base]

/-- A real ambient homeomorphism compresses the WHOLE original corrected
mark into explicit normal coordinates. The same N preserves the whole old
disk. Its transverse coordinate C depends only on the original w and can
be made to lie in ANY prescribed open neighborhood of zero. -/
theorem exists_corrected_torus_normal_coordinates (sign : Fin 1→Bool) :
    ∃N : C(normalOpenSource (radius sign),S3), IsOpenEmbedding N ∧
      (∀d : HandleDisk, ∃p : normalOpenSource (radius sign),
        p.val=CocoreBall.linearCoordinates (0,(d:Plane)) ∧ N p=finiteSpanningDisk sign d) ∧
      ∀V : Set Plane, IsOpen V → (0:Plane)∈V →
      ∃(k:ℝ), 0<k ∧ k≤1 ∧
      ∃C : C(closedBall (0:Plane) normalRadius,Plane),
      Function.Injective C ∧ C ⟨0,by norm_num [normalRadius]⟩=0 ∧ (∀w,C w∈V) ∧
      ∃L : C(FiniteKinkPorts.OuterTorus 1,normalOpenSource (radius sign)),
      ∃A : S3≃ₜS3,
        (∀p, (L p).val=CocoreBall.linearCoordinates ((C p.2).im,
          ((1-(C p.2).re/4)/3:ℝ) • ((FiniteSingleCancellation.outerCoordinates p).1:Plane))) ∧
        (∀p, A (finiteOuter sign (FiniteSingleCancellation.outerCoordinates
          (FiniteCorrectedOuterMark.markingTwist sign p)))=N (L p)) := by
  obtain ⟨N,hN,hzero,hwhole⟩:=exists_marked_normal_neighborhood sign
  refine ⟨N,hN,hzero,?_⟩
  intro V hV h0V
  obtain ⟨k,hk,hk1,C,hCi,hC0,hCV,_hC,J,hJ,hread⟩:=hwhole V hV h0V
  obtain ⟨A,hA,_hfix⟩:=CassonOuterShrink.exists_actual_outer_shrink sign hk hk1
  let L : C(FiniteKinkPorts.OuterTorus 1,normalOpenSource (radius sign)) :=
    J.comp ⟨FiniteSingleCancellation.outerCoordinates,FiniteSingleCancellation.outerCoordinates.continuous⟩
  refine ⟨k,hk,hk1,C,hCi,hC0,hCV,L,A,?_,?_⟩
  · intro p
    exact hJ (FiniteSingleCancellation.outerCoordinates p)
  · intro p
    rw [hA]
    obtain ⟨w,hw,he⟩:=hread (FiniteSingleCancellation.outerCoordinates p)
    change _=N (J (FiniteSingleCancellation.outerCoordinates p))
    rw [he]
    apply congrArg (finiteOuter sign)
    apply Prod.ext
    · exact corrected_base sign p
    · apply Subtype.ext
      change k • ((FiniteSingleCancellation.outerCoordinates (FiniteCorrectedOuterMark.markingTwist sign p)).2:Plane)=(w:Plane)
      rw [surfacePhase_corrected_mark,hw]
      change k • ((surfacePhase (sign 0) (outerBase (FiniteSingleCancellation.outerCoordinates p).1):Plane)*(p.2:Plane))=
        (surfacePhase (sign 0) (outerBase (FiniteSingleCancellation.outerCoordinates p).1):Plane)*(k • (p.2:Plane))
      simp only [Complex.real_smul]
      ring

end Poincare4D.CassonNormalProduct
