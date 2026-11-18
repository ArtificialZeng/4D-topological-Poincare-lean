import WhiteheadPLCutTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Set Metric Topology DifferentialGeometry.Topology
open WhiteheadDiskCut (Disk DiskEdge outerBoundary BoundaryBicollar boundaryMap EssentialBoundary)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)

def originalOuterMark (b : Bool) : C(OuterPhases,outerBoundary) :=
  ⟨fun q => ⟨(actualOuterBoundary b q).val,
    (range_actualOuterBoundary b).subset (mem_range_self q)⟩,
    (continuous_subtype_val.comp (actualOuterBoundary b).continuous).subtype_mk _⟩

def originalOuterMarkHomeomorph (b : Bool) : OuterPhases ≃ₜ outerBoundary := by
  apply (originalOuterMark b).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (originalOuterMark b) ⟨?_,?_⟩)
  · intro x y h
    apply actualOuterBoundary_injective b
    exact Subtype.ext (congrArg (Subtype.val : outerBoundary → Parameters) h)
  · intro y
    have hnorm : ‖(y.val.2 : ℂ)‖ = 2 := y.property
    let x : prototypeExterior b :=
      ⟨y.val, prototypeOuterBand_mem_exterior b y.val (by rw [hnorm]; norm_num)⟩
    obtain ⟨q,hq⟩ := (range_actualOuterBoundary b).superset (show x ∈ prototypeOuterFace b from hnorm)
    exact ⟨q,Subtype.ext (congrArg (Subtype.val : prototypeExterior b → Parameters) hq)⟩

theorem originalOuterMarkHomeomorph_apply (b : Bool) (q : OuterPhases) :
    originalOuterMarkHomeomorph b q = originalOuterMark b q := rfl

private theorem unitBoundary_norm (θ : loopCircle) :
    ‖(DifferentialGeometry.Topology.diskBoundary θ : ℂ)‖ = 1 :=
  Circle.norm_coe (AddCircle.toCircle θ)

def markedDiskEdge : freeLoop DiskEdge :=
  let f : loopCircle → Disk := fun θ => radiusOneHomeomorph.symm (DifferentialGeometry.Topology.diskBoundary θ)
  have hf : Continuous f := radiusOneHomeomorph.symm.continuous.comp
    DifferentialGeometry.Topology.diskBoundary.continuous
  have hm (θ : loopCircle) : WhiteheadDiskCut.diskBoundary (f θ) := by
    apply (radiusOne_boundary (f θ)).mp
    change ‖(radiusOneHomeomorph (radiusOneHomeomorph.symm
      (DifferentialGeometry.Topology.diskBoundary θ)) : ℂ)‖ = 1
    rw [radiusOneHomeomorph.apply_symm_apply]
    exact unitBoundary_norm θ
  ⟨fun θ => ⟨f θ,hm θ⟩,hf.subtype_mk hm⟩

theorem markedDiskEdge_read (θ : loopCircle) :
    radiusOneHomeomorph (markedDiskEdge θ).val = DifferentialGeometry.Topology.diskBoundary θ :=
  radiusOneHomeomorph.apply_symm_apply _

variable {b : Bool} {T : WhiteheadExteriorTriangulation b} {d : C(closedDisk,prototypeExterior b)}

theorem parentDisk_boundary_iff (h : IsActualOuterCompression b T d) (z : Disk) :
    parentDisk d z ∈ outerBoundary ↔ WhiteheadDiskCut.diskBoundary z := by
  change d (radiusOneHomeomorph z) ∈ prototypeOuterFace b ↔ _
  exact (h.2.2.1 _).trans (radiusOne_boundary z)

theorem parentDisk_avoids_child (h : IsActualOuterCompression b T d) (z : Disk) :
    parentDisk d z ∉ range (signedTubeParam₀ b) :=
  h.2.2.2.1 (radiusOneHomeomorph z)

theorem markedTrace_read (c : BoundaryBicollar (parentDisk d)) (γ : freeLoop OuterPhases)
    (h : (actualOuterBoundary b).comp γ = diskTrace d) :
    (boundaryMap c).comp markedDiskEdge = (originalOuterMark b).comp γ := by
  apply ContinuousMap.ext
  intro θ
  apply Subtype.ext
  change (d (radiusOneHomeomorph (markedDiskEdge θ).val)).val = _
  rw [markedDiskEdge_read]
  exact congrArg Subtype.val (congrFun (congrArg DFunLike.coe h) θ).symm

/-- The original nonzero meridian winding witnesses essentiality for
the boundary map of the reparametrized actual disk. -/
theorem actualOuterCompression_essentialBoundary (h : IsActualOuterCompression b T d)
    (c : BoundaryBicollar (parentDisk d)) : EssentialBoundary c := by
  obtain ⟨-, -, -, -, -, γ, -, htrace, -, hmer⟩ := h
  let p := circleToPath (⟨markedDiskEdge,rfl⟩ : basedCircleLoop (markedDiskEdge 0))
  refine ⟨markedDiskEdge 0, FundamentalGroup.fromPath ⟦p⟧, ?_⟩
  intro hzero
  have hp : pathToCircle p = markedDiskEdge :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (markedDiskEdge 0)).apply_symm_apply ⟨markedDiskEdge,rfl⟩)
  have hnull : (pathToCircle (p.map (boundaryMap c).continuous)).Nullhomotopic :=
    (pathToCircle_nullhomotopic_iff (p.map (boundaryMap c).continuous)).mpr
      (Path.Homotopic.Quotient.eq.mp (congrArg CategoryTheory.End.asHom hzero))
  rw [pathToCircle_natural, hp, markedTrace_read c γ htrace] at hnull
  let inv : C(outerBoundary,OuterPhases) :=
    ⟨(originalOuterMarkHomeomorph b).symm,(originalOuterMarkHomeomorph b).symm.continuous⟩
  have hback := hnull.comp_right inv
  have he : inv.comp ((originalOuterMark b).comp γ) = γ :=
    ContinuousMap.ext (fun θ => (originalOuterMarkHomeomorph b).symm_apply_apply (γ θ))
  rw [he] at hback
  exact hmer (by rw [(outerBoundaryLoopClass_eq_one_iff γ).mpr hback, map_one])

/-- A bicollar of this very disk contradicts its certified avoidance of
the same closed signed child. -/
theorem actualOuterCompression_bicollar_contradiction (h : IsActualOuterCompression b T d)
    (c : BoundaryBicollar (parentDisk d)) : False := by
  obtain ⟨u,z,hu⟩ := WhiteheadDiskCut.signedCore_intersects_actual_essential_disk (c := c)
    (actualOuterCompression_essentialBoundary h c) b
  exact parentDisk_avoids_child h z ⟨_,hu⟩

/-- The Loop Theorem and the compatible exterior triangulation give
injectivity once the relative bicollar supplier has been proved. -/
theorem actualOuterBoundary_pi1_injective_of_compression_bicollars
    (h252 : BoundaryLoop252) (T : WhiteheadExteriorTriangulation b)
    (hc : CompressionBicollarSupplier b T) :
    Function.Injective (FundamentalGroup.map (actualOuterBoundary b) innerPeripheralPhaseBase) := by
  by_contra h
  obtain ⟨disk,hd⟩ := actualOuterCompression_of_not_injective h252 b T h
  obtain ⟨c⟩ := hc disk hd
  exact actualOuterCompression_bicollar_contradiction hd c

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
