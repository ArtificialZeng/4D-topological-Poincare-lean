import WhiteheadPLCutConsumer

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Set Metric Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open WhiteheadDiskCut (Disk BoundaryBicollar outerBoundary)
open ActualSignedRamifiedDesignBridge (Parameters)

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _

variable {b : Bool} (T : WhiteheadExteriorTriangulation b) (d : C(closedDisk,prototypeExterior b))

abbrev TriangulationAmbient := EuclideanSpace ℝ (Fin T.N)

/-- The literal footprint appearing in the PL certificate of the given disk. -/
def footprint : Set (TriangulationAmbient T) :=
  Subtype.val '' (T.homeo ⁻¹' range d)

theorem footprint_subset : footprint T d ⊆ T.K.space := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem footprint_isPLBall (h : IsActualOuterCompression b T d) :
    IsPLBall 2 (footprint T d) := h.2.2.2.2.1

def footprintInclusion (x : footprint T d) : T.K.space :=
  ⟨x.val,footprint_subset T d x.property⟩

def footprintRead (z : Disk) : footprint T d :=
  ⟨(T.homeo.symm (d (radiusOneHomeomorph z))).val,
    ⟨T.homeo.symm (d (radiusOneHomeomorph z)),
      by change T.homeo (T.homeo.symm _) ∈ range d; rw [T.homeo.apply_symm_apply]; exact mem_range_self _,
      rfl⟩⟩

theorem footprintRead_read (z : Disk) :
    T.homeo (footprintInclusion T d (footprintRead T d z)) = d (radiusOneHomeomorph z) :=
  T.homeo.apply_symm_apply _

theorem footprintRead_continuous : Continuous (footprintRead T d) :=
  (continuous_subtype_val.comp (T.homeo.symm.continuous.comp
    (d.continuous.comp radiusOneHomeomorph.continuous))).subtype_mk _

theorem footprintRead_injective (h : IsActualOuterCompression b T d) :
    Function.Injective (footprintRead T d) := by
  intro x y he
  apply radiusOneHomeomorph.injective
  apply h.1.injective
  have hh := congrArg (fun z : footprint T d => T.homeo (footprintInclusion T d z)) he
  rw [footprintRead_read,footprintRead_read] at hh
  exact congrArg (Subtype.val : prototypeExterior b → Parameters) hh

theorem footprintRead_surjective : Function.Surjective (footprintRead T d) := by
  rintro ⟨x,y,⟨z,hz⟩,rfl⟩
  refine ⟨radiusOneHomeomorph.symm z,Subtype.ext ?_⟩
  change (T.homeo.symm (d (radiusOneHomeomorph (radiusOneHomeomorph.symm z)))).val = y.val
  rw [radiusOneHomeomorph.apply_symm_apply,hz,T.homeo.symm_apply_apply]

def footprintHomeomorph (h : IsActualOuterCompression b T d) : Disk ≃ₜ footprint T d :=
  (footprintRead_continuous T d).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (footprintRead T d) ⟨footprintRead_injective T d h,footprintRead_surjective T d⟩)

theorem footprintRead_boundary_iff (h : IsActualOuterCompression b T d) (z : Disk) :
    (footprintRead T d z).val ∈ T.Bd.space ↔ WhiteheadDiskCut.diskBoundary z := by
  have hh := T.boundary (footprintInclusion T d (footprintRead T d z))
  rw [footprintRead_read] at hh
  exact hh.trans ((h.2.1 (radiusOneHomeomorph z)).trans (radiusOne_boundary z))

theorem footprint_boundary_trace (h : IsActualOuterCompression b T d) :
    footprint T d ∩ T.Bd.space =
      range (fun θ : loopCircle => (footprintRead T d (markedDiskEdge θ).val).val) := by
  ext x
  constructor
  · rintro ⟨hx,hb⟩
    obtain ⟨z,hz⟩ := footprintRead_surjective T d ⟨x,hx⟩
    have he : (footprintRead T d z).val = x := congrArg Subtype.val hz
    have hnorm : ‖(radiusOneHomeomorph z : ℂ)‖ = 1 :=
      (radiusOne_boundary z).mpr ((footprintRead_boundary_iff T d h z).mp (he.symm ▸ hb))
    let w : Circle := ⟨radiusOneHomeomorph z,mem_sphere_zero_iff_norm.mpr hnorm⟩
    obtain ⟨θ,hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective w
    have hread : DifferentialGeometry.Topology.diskBoundary θ = radiusOneHomeomorph z := by
      apply Subtype.ext
      rw [AddCircle.homeomorphCircle_apply] at hθ
      exact congrArg (Subtype.val : Circle → ℂ) hθ
    have hz' : (markedDiskEdge θ).val = z :=
      radiusOneHomeomorph.injective ((markedDiskEdge_read θ).trans hread)
    exact ⟨θ,(congrArg (fun v : Disk => (footprintRead T d v).val) hz').trans he⟩
  · rintro ⟨θ,rfl⟩
    exact ⟨(footprintRead T d (markedDiskEdge θ).val).property,
      (footprintRead_boundary_iff T d h _).mpr (markedDiskEdge θ).property⟩

theorem footprint_boundary_subset_outer (h : IsActualOuterCompression b T d) :
    footprint T d ∩ T.Bd.space ⊆ T.Outer := by
  rintro x ⟨hx,hb⟩
  obtain ⟨z,hz⟩ := footprintRead_surjective T d ⟨x,hx⟩
  have he : (footprintRead T d z).val = x := congrArg Subtype.val hz
  rw [← he]
  apply (T.outer_iff (footprintInclusion T d (footprintRead T d z))).mpr
  rw [footprintRead_read]
  exact (h.2.2.1 _).mpr ((radiusOne_boundary z).mpr
    ((footprintRead_boundary_iff T d h z).mp (he.symm ▸ hb)))

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
