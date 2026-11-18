import WhiteheadDiskCutGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadDiskCut
open Set Topology
open ActualSignedRamifiedDesignBridge (Parameters)

abbrev DiskEdge := {z : Disk | diskBoundary z}

variable {d : C(Disk, Parameters)} (c : BoundaryBicollar d)

include c in
theorem disk_isEmbedding : IsEmbedding d := by
  have h : (fun z : Disk => c.chart (z,middle)) = d := funext c.center
  rw [← h]
  exact c.openEmbedding.isEmbedding.comp
    (isEmbedding_prodMkLeft middle)

def boundaryMap : C(DiskEdge, outerBoundary) :=
  ⟨fun z => ⟨d z.val, by
    rw [← c.center]; exact (c.boundary z.val middle).2 z.property⟩,
    (d.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem boundaryMap_isEmbedding : IsEmbedding (boundaryMap c) := by
  apply IsEmbedding.of_comp (f := (boundaryMap c : DiskEdge → outerBoundary))
    (g := (Subtype.val : outerBoundary → Parameters)) (boundaryMap c).continuous
    continuous_subtype_val
  exact (disk_isEmbedding c).comp IsEmbedding.subtypeVal

/-- The disk meets the outer torus in its exact embedded boundary circle. -/
theorem boundary_trace :
    range d ∩ outerBoundary = range (fun z : DiskEdge => ((boundaryMap c z : outerBoundary) : Parameters)) := by
  ext x
  constructor
  · rintro ⟨⟨z,rfl⟩,hz⟩
    have hb : diskBoundary z := (c.boundary z middle).1 (c.center z |>.symm ▸ hz)
    exact ⟨⟨z,hb⟩,rfl⟩
  · rintro ⟨z,rfl⟩
    exact ⟨mem_range_self z.val,(boundaryMap c z).property⟩

/-- The boundary circle carries a nontrivial class in the outer torus. -/
def EssentialBoundary : Prop :=
  ∃ x : DiskEdge, ∃ g : FundamentalGroup DiskEdge x,
    FundamentalGroup.map (boundaryMap c) x g ≠ 1

/-- The remaining surface implication on the literal boundary trace. -/
def EssentialBoundaryNonseparation : Prop :=
  ∀ (d : C(Disk, Parameters)) (c : BoundaryBicollar d), EssentialBoundary c →
    IsPathConnected (outerBoundary \ range d)

end Poincare4D.ActualDesignDatum.WhiteheadDiskCut
