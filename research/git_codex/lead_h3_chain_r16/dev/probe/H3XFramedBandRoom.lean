import H3XLocalBand

/-! A clean framed cylinder with exactly the two marked end disks.
Its center path and annulus are constructed from the same chart. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped ContinuousMap
namespace Poincare4D.H3X

def bandDiskRim : C(SlideCircle,SlideDisk) :=
  ⟨fun z => ⟨z.val,z.property.le⟩, continuous_subtype_val.subtype_mk _⟩

private def diskCenter : SlideDisk := ⟨0,Metric.mem_closedBall_self (by norm_num)⟩

variable {Y : Type*} [TopologicalSpace Y]

/-- A native framed placement. The whole cylinder stays in the specified room
and its end disks agree pointwise with the marked cut disks. -/
structure FramedBandRoom (L R : C(SlideDisk,Y)) (avoid : Set Y) where
  chart : OpenPartialHomeomorph Y BandCoordinates
  contains : ∀ p : SlideDisk × unitInterval, bandCylinder p ∈ chart.target
  first_disk : ∀ z, chart.symm (bandCylinder (z,0)) = L z
  second_disk : ∀ z, chart.symm (bandCylinder (z,1)) = R z
  clear : ∀ p : SlideDisk × unitInterval, chart.symm (bandCylinder p) ∉ avoid

variable {L R : C(SlideDisk,Y)} {avoid : Set Y}

def FramedBandRoom.rimChart (D : FramedBandRoom L R avoid) :
    StandardBandChart (L.comp bandDiskRim) (R.comp bandDiskRim) where
  chart := D.chart
  contains := D.contains
  left_mark z := D.first_disk (bandDiskRim z)
  right_mark z := D.second_disk (bandDiskRim z)

def FramedBandRoom.axis (D : FramedBandRoom L R avoid) : Path (L diskCenter) (R diskCenter) :=
  ⟨⟨fun t => D.chart.symm (bandCylinder (diskCenter,t)),
     D.chart.symm.continuousOn.comp_continuous
       (bandCylinder.continuous.comp (continuous_const.prodMk continuous_id))
       (fun t => D.contains (diskCenter,t))⟩,
    D.first_disk diskCenter, D.second_disk diskCenter⟩

theorem FramedBandRoom.axis_clear (D : FramedBandRoom L R avoid) (t : unitInterval) :
    D.axis t ∉ avoid :=
  D.clear (diskCenter,t)

theorem FramedBandRoom.annulus_clear (D : FramedBandRoom L R avoid) :
    Disjoint (range D.rimChart.annulus) avoid := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨z,t⟩,rfl⟩
  exact D.clear (bandDiskRim z,t)

theorem FramedBandRoom.annulus_embedded [T2Space Y] (D : FramedBandRoom L R avoid) :
    IsClosedEmbedding D.rimChart.annulus :=
  D.rimChart.annulus_embedded

private def flatDisk (t : unitInterval) : C(SlideDisk,BandCoordinates) :=
  bandCylinder.comp ⟨fun z => (z,t), continuous_id.prodMk continuous_const⟩

theorem native_framed_band_reference :
    Nonempty (FramedBandRoom (flatDisk 0) (flatDisk 1)
      {p : BandCoordinates | p.2.2 = 1}) := by
  refine ⟨⟨OpenPartialHomeomorph.refl _,fun _ => trivial,fun _ => rfl,fun _ => rfl,?_⟩⟩
  intro p
  change (0 : ℝ) ≠ 1
  norm_num

#print axioms FramedBandRoom.axis_clear
#print axioms FramedBandRoom.annulus_clear
#print axioms FramedBandRoom.annulus_embedded
#print axioms native_framed_band_reference
end Poincare4D.H3X
