import H3XFramedBandRoom
import H3XBandSphere

/-! Glue the capped sphere using the very annulus constructed in the
framed chart. The two surviving native caps are named inputs. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped ContinuousMap
namespace Poincare4D.H3X
open Section10Skeleton Thm51Rows34

private abbrev complexCoordinates := Complex.orthonormalBasisOneI.repr

private def complexCircleToSlide : C(S1,SlideCircle) :=
  ⟨fun z => ⟨complexCoordinates z.val, mem_sphere_zero_iff_norm.mpr (by
      rw [complexCoordinates.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.property)⟩,
    (complexCoordinates.continuous.comp continuous_subtype_val).subtype_mk _⟩

private theorem complexCircleToSlide_surjective : Surjective complexCircleToSlide := by
  intro z
  have hz : complexCoordinates.symm z.val ∈ (Metric.sphere (0 : ℂ) 1) :=
    mem_sphere_zero_iff_norm.mpr (by
      rw [complexCoordinates.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp z.property)
  exact ⟨⟨complexCoordinates.symm z.val,hz⟩,
    Subtype.ext (complexCoordinates.apply_symm_apply z.val)⟩

variable {Y : Type*} [TopologicalSpace Y] {L R : C(SlideDisk,Y)} {avoid : Set Y}

def FramedBandRoom.withCaps (G : FramedBandRoom L R avoid)
    (left right : C(UnitDisk,Y))
    (left_rim : ∀ z : S1, left (rim z) = L (bandDiskRim (complexCircleToSlide z)))
    (right_rim : ∀ z : S1, right (rim z) = R (bandDiskRim (complexCircleToSlide z))) :
    BeltPatch Y where
  left := left
  right := right
  wall := G.rimChart.annulus.comp ⟨fun p => (complexCircleToSlide p.1,p.2),
    (complexCircleToSlide.continuous.comp continuous_fst).prodMk continuous_snd⟩
  left_mark z := ((G.rimChart.annulus_faces (complexCircleToSlide z)).1).trans (left_rim z).symm
  right_mark z := ((G.rimChart.annulus_faces (complexCircleToSlide z)).2).trans (right_rim z).symm

theorem FramedBandRoom.withCaps_wall_range (G : FramedBandRoom L R avoid)
    (left right : C(UnitDisk,Y))
    (left_rim : ∀ z : S1, left (rim z) = L (bandDiskRim (complexCircleToSlide z)))
    (right_rim : ∀ z : S1, right (rim z) = R (bandDiskRim (complexCircleToSlide z))) :
    range (G.withCaps left right left_rim right_rim).wall = range G.rimChart.annulus := by
  ext y
  constructor
  · rintro ⟨⟨z,t⟩,rfl⟩
    exact ⟨(complexCircleToSlide z,t),rfl⟩
  · rintro ⟨⟨q,t⟩,rfl⟩
    obtain ⟨z,rfl⟩ := complexCircleToSlide_surjective q
    exact ⟨(z,t),rfl⟩

theorem FramedBandRoom.embeddedSphereWithCaps [T2Space Y] (G : FramedBandRoom L R avoid)
    (left right : C(UnitDisk,Y))
    (left_rim : ∀ z : S1, left (rim z) = L (bandDiskRim (complexCircleToSlide z)))
    (right_rim : ∀ z : S1, right (rim z) = R (bandDiskRim (complexCircleToSlide z)))
    (clean : CleanBeltPatch (G.withCaps left right left_rim right_rim)) :
    ∃ f : C(Sphere2,Y), IsClosedEmbedding f ∧
      range f = range left ∪ range G.rimChart.annulus ∪ range right := by
  let p := G.withCaps left right left_rim right_rim
  refine ⟨p.sphere,p.sphere_embedded clean,?_⟩
  rw [p.sphere_range]
  change range left ∪ range (G.withCaps left right left_rim right_rim).wall ∪ range right = _
  rw [G.withCaps_wall_range]

#print axioms FramedBandRoom.withCaps_wall_range
#print axioms FramedBandRoom.embeddedSphereWithCaps
end Poincare4D.H3X
