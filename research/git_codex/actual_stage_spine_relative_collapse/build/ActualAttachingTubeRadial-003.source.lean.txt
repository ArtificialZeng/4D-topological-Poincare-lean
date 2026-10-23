import ActualAttachingTubeChart

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualStageSpineRelativeCollapse
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology GlobalSelfPlumbing
open ActualReembeddingContract

@[simp] theorem radialDisk_zero (R : ℝ) (w : ball (0 : Plane) R) : radialDisk R 0 w = w := by
  apply Subtype.ext
  simp [radialDisk]

@[simp] theorem radialDisk_one_val (R : ℝ) (w : ball (0 : Plane) R) :
    (radialDisk R 1 w).val = 0 := by simp [radialDisk]

@[simp] theorem radialDisk_center (R : ℝ) (hR : 0 < R) (t : I) :
    radialDisk R t ⟨0,by simpa using hR⟩ = ⟨0,by simpa using hR⟩ := by
  apply Subtype.ext
  simp [radialDisk]

def radialCoordinates (R : ℝ) : C(I × TubeCoordinates R, TubeCoordinates R) where
  toFun p := (p.2.1,radialDisk R p.1 p.2.2)
  continuous_toFun := continuous_snd.fst.prodMk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd.snd)).subtype_mk _)

variable {B : Type*} [TopologicalSpace B] {R : ℝ}

def chartRangeHomeomorph (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) :
    TubeCoordinates R ≃ₜ range e := he.isEmbedding.toHomeomorph

def localRadialDeformation (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e) :
    C(I × range e,range e) where
  toFun p := chartRangeHomeomorph e he
    (radialCoordinates R (p.1,(chartRangeHomeomorph e he).symm p.2))
  continuous_toFun := (chartRangeHomeomorph e he).continuous.comp
    ((radialCoordinates R).continuous.comp (continuous_fst.prodMk
      ((chartRangeHomeomorph e he).symm.continuous.comp continuous_snd)))

theorem localRadialDeformation_formula (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (t : I) (z : loopCircle) (w : ball (0 : Plane) R) :
    (localRadialDeformation e he (t,⟨e (z,w),⟨(z,w),rfl⟩⟩)).val =
      e (z,radialDisk R t w) := by
  change e (radialCoordinates R (t,(chartRangeHomeomorph e he).symm
    ((chartRangeHomeomorph e he) (z,w)))) = _
  rw [(chartRangeHomeomorph e he).symm_apply_apply]
  rfl

theorem localRadialDeformation_zero (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (x : range e) : localRadialDeformation e he (0,x) = x := by
  obtain ⟨⟨z,w⟩,rfl⟩ := (chartRangeHomeomorph e he).surjective x
  apply Subtype.ext
  exact (localRadialDeformation_formula e he 0 z w).trans (by rw [radialDisk_zero]; rfl)

theorem localRadialDeformation_center (e : C(TubeCoordinates R,B)) (he : IsOpenEmbedding e)
    (hR : 0 < R) (t : I) (z : loopCircle) :
    localRadialDeformation e he
      (t,⟨e (z,⟨0,by simpa using hR⟩),⟨_,rfl⟩⟩) =
      ⟨e (z,⟨0,by simpa using hR⟩),⟨_,rfl⟩⟩ := by
  apply Subtype.ext
  exact (localRadialDeformation_formula e he t z _).trans (by rw [radialDisk_center R hR])

end Poincare4D.ActualStageSpineRelativeCollapse
