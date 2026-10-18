import Poincare4D.Freedman.Casson.FiniteCancellation.StandardMarkedBall
import Poincare4D.Freedman.Casson.FiniteCancellation.TorusNormalProfile
import DifferentialGeometry.Topology.Homeomorph.SphereExtension

/-! The exact original finite filling and its entire corrected attaching
region are preserved when the actual sphere-torus standardization is consumed. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CassonFiniteStandardPair
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing
open CassonStandardHandle CassonTorusProfile
open StandardKirbyReference FiniteOuterTorusTwist
open CoreFramedTubeBridge
open GeneratorCompressionSphere Round7FiniteOuterDiskRead

/-- The original corrected outer marking into the SAME finite filling. -/
def correctedInclusion (sign:Fin 1→Bool) (p:FiniteKinkPorts.OuterTorus 1) :
    FiniteSingleCancellation.Filled sign :=
  CoreFramedTubeBridge.parentInclusion sign FiniteSingleCancellation.zeroCount
    FiniteSingleCancellation.childSigns (FiniteCorrectedOuterMark.correctedMark sign p)

def standardTorusParameters {r:ℝ} (hr:0<r) (p:FiniteKinkPorts.OuterTorus 1) :
    loopCircle×closedBall (0:ℂ) r :=
  (FiniteOuterCoordinates.circleCoordinate 1 p.1,
    ⟨(r/normalRadius) • (p.2:ℂ),by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_pos (div_pos hr (by norm_num [normalRadius]))]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.property)
        (div_pos hr (by norm_num [normalRadius])).le).trans_eq
          (div_mul_cancel₀ r (by norm_num [normalRadius]))⟩)

/-- Both positive-radius normal disks and the entire original longitude
are covered. No surjectivity of a profile is assumed. -/
theorem surjective_standardTorusParameters {r:ℝ} (hr:0<r) :
    Function.Surjective (standardTorusParameters hr) := by
  rintro ⟨θ,w⟩
  let v:closedBall (0:ℂ) normalRadius:=⟨(normalRadius/r) • (w:ℂ),by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num [normalRadius]) hr)]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp w.property)
      (div_pos (by norm_num [normalRadius]) hr).le).trans_eq (div_mul_cancel₀ _ hr.ne')⟩
  refine ⟨((FiniteOuterCoordinates.circleCoordinate 1).symm θ,v),?_⟩
  apply Prod.ext
  · exact (FiniteOuterCoordinates.circleCoordinate 1).apply_symm_apply θ
  · apply Subtype.ext
    change (r/normalRadius) • ((normalRadius/r) • (w:ℂ))=(w:ℂ)
    rw [smul_smul]
    have he:(r/normalRadius)*(normalRadius/r)=1 := by
      field_simp [hr.ne',show normalRadius≠0 by norm_num [normalRadius]]
    rw [he,one_smul]

theorem finiteBallCoordinates_corrected (sign:Fin 1→Bool) (p:FiniteKinkPorts.OuterTorus 1) :
    finiteBallCoordinates sign (correctedInclusion sign p)=
      (⟨actualCorrectedPoint sign p,sphere_subset_closedBall
        (actualCorrectedPoint sign p).property⟩:Ball) := by
  apply Subtype.ext
  exact (finiteOuter_original_corrected_mark sign p).symm

/-- This consumer retains the exact original filling. The sole geometric
input is the explicit ambient sphere normalization, supplied by the actual
torus construction in the next file. -/
theorem finite_pair_of_sphere_standardization (sign:Fin 1→Bool)
    (B:sphere (0:E4) 1≃ₜsphere (0:E4) 1)
    (hB:∀p:FiniteKinkPorts.OuterTorus 1,
      B (actualCorrectedPoint sign p)=sphereHomeomorph
        (tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one
          (standardTorusParameters canonicalRadius_pos p))) :
    ∃H:FiniteSingleCancellation.Filled sign≃ₜ(CassonStandardHandle.Disk×CassonStandardHandle.Disk),
      H '' range (correctedInclusion sign)=range standardAttaching := by
  let F:FiniteSingleCancellation.Filled sign≃ₜBall:=
    (finiteBallCoordinates sign).trans (closedBallHomeomorphExtension B)
  let H:=F.trans markedBall.symm
  have hpoint (p:FiniteKinkPorts.OuterTorus 1) :
      markedBall (H (correctedInclusion sign p))=
        tubeInBall canonicalRadius_pos canonicalRadius_lt_one
          (standardTorusParameters canonicalRadius_pos p) := by
    change markedBall (markedBall.symm (closedBallHomeomorphExtension B
      (finiteBallCoordinates sign (correctedInclusion sign p))))=_
    rw [markedBall.apply_symm_apply,finiteBallCoordinates_corrected,
      closedBallHomeomorphExtension_apply_sphere]
    apply Subtype.ext
    change (B (actualCorrectedPoint sign p):E4)=
      (sphereHomeomorph (tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one
        (standardTorusParameters canonicalRadius_pos p)):E4)
    exact congrArg (fun x:sphere (0:E4) 1=>(x:E4)) (hB p)
  refine ⟨H,?_⟩
  apply Subset.antisymm
  · rintro y ⟨x,⟨p,rfl⟩,rfl⟩
    have hy:markedBall (H (correctedInclusion sign p))∈markedBall '' range standardAttaching := by
      rw [markedBall_attaching_image,hpoint]
      exact mem_range_self _
    obtain ⟨z,hz,he⟩:=hy
    exact (markedBall.injective he) ▸ hz
  · intro y hy
    have hmy:markedBall y∈range (tubeInBall canonicalRadius_pos canonicalRadius_lt_one) := by
      rw [←markedBall_attaching_image]
      exact ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩:=hmy
    obtain ⟨p,hp⟩:=surjective_standardTorusParameters canonicalRadius_pos a
    refine ⟨correctedInclusion sign p,mem_range_self p,?_⟩
    apply markedBall.injective
    rw [hpoint,hp]
    exact ha

end Poincare4D.CassonFiniteStandardPair
