import Poincare4D.Freedman.Casson.FiniteCancellation.StandardMarkedBall

/-! The actual normal coordinate of the marked standard ball is a homeomorphism
of complete closed disks. This retains the rim and permits later exact marking
comparison, instead of inferring it from a setwise attaching-pair theorem. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonFiniteStandardPair
open Set Metric Topology
open DifferentialGeometry.Topology
open StandardKirbyReference FiniteOuterTorusTwist CassonStandardHandle

def standardNormalRead (w : closedBall (0 : ℂ) canonicalRadius) : Disk :=
  (markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one
    (phaseCoordinate.symm 1, w))).2

theorem standardNormalRead_coe (w : closedBall (0 : ℂ) canonicalRadius) :
    (standardNormalRead w : ℂ) = (height w)⁻¹ • (w : ℂ) :=
  markedBall_symm_tube_second (phaseCoordinate.symm 1, w)

theorem standardNormalRead_eq_second (θ : loopCircle)
    (w : closedBall (0 : ℂ) canonicalRadius) :
    standardNormalRead w =
      (markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one (θ,w))).2 := by
  apply Subtype.ext
  rw [standardNormalRead_coe,markedBall_symm_tube_second]

theorem continuous_standardNormalRead : Continuous standardNormalRead := by
  apply continuous_snd.comp
  apply markedBall.symm.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_subtype_val.comp (sphereHomeomorph.continuous.comp
    ((tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one).continuous.comp
      (continuous_const.prodMk continuous_id)))

theorem standardNormalRead_injective : Function.Injective standardNormalRead := by
  intro a b hab
  have he : markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one
      (phaseCoordinate.symm 1,a)) =
      markedBall.symm (tubeInBall canonicalRadius_pos canonicalRadius_lt_one
        (phaseCoordinate.symm 1,b)) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [markedBall_symm_tube_first,markedBall_symm_tube_first]
    · exact hab
  have ht : tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one
      (phaseCoordinate.symm 1,a) =
      tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one
        (phaseCoordinate.symm 1,b) := by
    apply sphereHomeomorph.injective
    apply Subtype.ext
    exact congrArg (fun x : Ball => (x : E4)) (markedBall.symm.injective he)
  exact congrArg Prod.snd
    ((isClosedEmbedding_tube canonicalRadius canonicalRadius_pos canonicalRadius_lt_one).injective ht)

theorem standardNormalRead_surjective : Function.Surjective standardNormalRead := by
  intro w
  let q : Disk × Disk := (⟨1,by simp⟩,w)
  obtain ⟨a,ha⟩ := markedBall_face_mem_tube q (by simp [q])
  refine ⟨a.2,?_⟩
  rw [standardNormalRead_eq_second a.1]
  rw [ha,markedBall.symm_apply_apply]

def standardNormalHomeomorph : closedBall (0 : ℂ) canonicalRadius ≃ₜ Disk :=
  IsHomeomorph.homeomorph standardNormalRead
    (isHomeomorph_iff_continuous_bijective.mpr
      ⟨continuous_standardNormalRead,standardNormalRead_injective,standardNormalRead_surjective⟩)

theorem standardNormalHomeomorph_coe (w : closedBall (0 : ℂ) canonicalRadius) :
    (standardNormalHomeomorph w : ℂ) = (height w)⁻¹ • (w : ℂ) :=
  standardNormalRead_coe w

end Poincare4D.CassonFiniteStandardPair
