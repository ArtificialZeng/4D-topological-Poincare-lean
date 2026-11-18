import WhiteheadPLCutFootprint
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.ActualDesignDatum.WhiteheadPLCut
open Set Metric Topology DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open WhiteheadDiskCut (Disk diskBoundary)
open ActualSignedRamifiedDesignBridge (Parameters)

local instance (priority := 2000) {N : ℕ} : DecidableEq (EuclideanSpace ℝ (Fin N)) :=
  Classical.decEq _

private theorem diskHomeomorph_interior (e : Disk ≃ₜ Disk) (z : Disk)
    (hz : (z : ℂ) ∈ interior Disk) : ((e z : Disk) : ℂ) ∈ interior Disk := by
  classical
  let f : ℂ → ℂ := fun x => if h : x ∈ WhiteheadDiskCut.Disk then (e ⟨x,h⟩).val else 0
  have fe (x : ℂ) (hx : x ∈ WhiteheadDiskCut.Disk) : f x = (e ⟨x,hx⟩).val :=
    dite_eq_left hx
  have hf : ContinuousOn f (interior Disk) := by
    have h0 : Continuous (fun x : interior Disk => (⟨x.val,interior_subset x.property⟩ : Disk)) :=
      continuous_subtype_val.subtype_mk _
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp (e.continuous.comp h0)).congr
      (fun x => (fe x.val (interior_subset x.property)).symm)
  have hi : InjOn f (interior Disk) := by
    intro x hx y hy he
    rw [fe x (interior_subset hx),fe y (interior_subset hy)] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  have ho := invariance_of_domain_isOpen_image isOpen_interior hf hi
  have hs : f '' interior Disk ⊆ Disk := by
    rintro x ⟨w,hw,rfl⟩
    rw [fe w (interior_subset hw)]
    exact (e _).property
  apply interior_maximal hs ho
  exact ⟨z.val,hz,fe z.val z.property⟩

/-- The edge of this disk is intrinsic to its topological parametrization. -/
theorem diskHomeomorph_boundary_iff (e : Disk ≃ₜ Disk) (z : Disk) :
    diskBoundary (e z) ↔ diskBoundary z := by
  have hnorm (w : Disk) : (w : ℂ) ∈ interior Disk ↔ ¬ diskBoundary w := by
    change (w : ℂ) ∈ interior (closedBall (0 : ℂ) 2) ↔ ‖(w : ℂ)‖ ≠ 2
    rw [interior_closedBall _ (by norm_num : (2 : ℝ) ≠ 0), mem_ball_zero_iff]
    exact ⟨ne_of_lt,fun hn => lt_of_le_of_ne (mem_closedBall_zero_iff.mp w.property) hn⟩
  have hf : (z : ℂ) ∈ interior Disk ↔ ((e z : Disk) : ℂ) ∈ interior Disk := by
    constructor
    · exact diskHomeomorph_interior e z
    · intro hz
      simpa only [e.symm_apply_apply] using diskHomeomorph_interior e.symm (e z) hz
  rw [hnorm,hnorm] at hf
  simpa only [not_not] using not_congr hf.symm

variable {b : Bool} (T : WhiteheadExteriorTriangulation b) (d : C(closedDisk,prototypeExterior b))

private theorem footprintModel {r : (Fin 3 → ℝ) → TriangulationAmbient T}
    (hr : IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (footprint T d)) :
    ∃ e : Disk ≃ₜ footprint T d, ∀ z : Disk,
      (e z).val ∈ r '' stdSimplexBoundary 2 ↔ diskBoundary z := by
  obtain ⟨σ,hσc,hσi,hσball,hσsphere,-⟩ :=
    exists_continuous_injective_image_closedBall_eq_stdSimplex
  let R := Complex.orthonormalBasisOneI.repr
  let q : Disk ≃ₜ closedDisk := radiusOneHomeomorph
  let s : Disk → (Fin 3 → ℝ) := fun z => σ (R (q z))
  have hs (z : Disk) : s z ∈ Convexity.StdSimplex.coordinateSet ℝ (Fin 3) := by
    rw [← hσball]
    refine ⟨R (q z), ?_, rfl⟩
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp (q z).property
  have hsEdge (z : Disk) : s z ∈ stdSimplexBoundary 2 ↔ diskBoundary z := by
    change σ (R (q z)) ∈ stdSimplexBoundary 2 ↔ _
    rw [← hσsphere, hσi.mem_set_image,mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map]
    exact radiusOne_boundary z
  let f : Disk → footprint T d := fun z => ⟨r (s z),hr.bijOn.mapsTo (hs z)⟩
  have fc : Continuous f := (hr.isPiecewiseAffineOn.continuousOn.comp_continuous
    (hσc.comp (R.continuous.comp (continuous_subtype_val.comp q.continuous))) hs).subtype_mk _
  have fi : Function.Injective f := fun x y he =>
    q.injective (Subtype.ext (R.injective (hσi (hr.bijOn.injOn (hs x) (hs y)
      (congrArg Subtype.val he)))))
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨u,hu,hy⟩ := hr.bijOn.surjOn y.property
    rw [← hσball] at hu
    obtain ⟨v,hv,rfl⟩ := hu
    have hv' : R.symm v ∈ closedDisk := by
      rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
      exact mem_closedBall_zero_iff.mp hv
    let w : closedDisk := ⟨R.symm v,hv'⟩
    refine ⟨q.symm w,Subtype.ext ?_⟩
    change r (σ (R (q (q.symm w)))) = y.val
    rw [q.apply_symm_apply,show R (w : ℂ) = v from R.apply_symm_apply v]
    exact hy
  let e := fc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨fi,fs⟩)
  refine ⟨e,fun z => ?_⟩
  change r (s z) ∈ r '' stdSimplexBoundary 2 ↔ _
  rw [hr.bijOn.injOn.mem_image_iff (show stdSimplexBoundary 2 ⊆ _ from fun _ h => h.1) (hs z)]
  exact hsEdge z

/-- Supplies a PL parametrization with the exact proper boundary equation
needed before the relative derived-neighborhood construction. -/
theorem footprint_PL_rim (h : IsActualOuterCompression b T d) :
    ∃ r : (Fin 3 → ℝ) → TriangulationAmbient T,
      IsPLHomeomorphOn r (Convexity.StdSimplex.coordinateSet ℝ (Fin 3)) (footprint T d) ∧
      footprint T d ∩ T.Bd.space = r '' stdSimplexBoundary 2 := by
  obtain ⟨r,hr⟩ := footprint_isPLBall T d h
  obtain ⟨e,he⟩ := footprintModel T d hr
  let A := footprintHomeomorph T d h
  let M : Disk ≃ₜ Disk := A.trans e.symm
  have hmem (z : Disk) : (A z).val ∈ T.Bd.space ↔ (A z).val ∈ r '' stdSimplexBoundary 2 := by
    have hread : e (M z) = A z := e.apply_symm_apply _
    rw [← hread, he, diskHomeomorph_boundary_iff M]
    rw [hread]
    exact footprintRead_boundary_iff T d h z
  refine ⟨r,hr,?_⟩
  ext x
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨z,hz⟩ := A.surjective ⟨x,hx⟩
    have heq : (A z).val = x := congrArg Subtype.val hz
    exact heq ▸ (hmem z).mp (heq.symm ▸ hy)
  · intro hx
    have hxD : x ∈ footprint T d :=
      image_mono (show stdSimplexBoundary 2 ⊆ _ from fun _ h => h.1) hx |>
        hr.image_eq.subset
    obtain ⟨z,hz⟩ := A.surjective ⟨x,hxD⟩
    have heq : (A z).val = x := congrArg Subtype.val hz
    exact ⟨hxD,heq ▸ (hmem z).mpr (heq.symm ▸ hx)⟩

end Poincare4D.ActualDesignDatum.WhiteheadPLCut
