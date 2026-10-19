import ProductBoundaryDegree

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 100000
namespace Poincare4D.CassonCapFreeBoundary
open Set Metric Topology Function
open DifferentialGeometry.Topology DifferentialGeometry.LocalDegree

private def boundaryNormalCircle
    (G : C(UnitDisk,UnitDisk × UnitDisk))
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1) :
    C(EuclideanSphere 1,EuclideanSphere 1) := by
  let input : C(EuclideanSphere 1,UnitDisk) :=
    ⟨fun v => ⟨Complex.orthonormalBasisOneI.repr.symm v.val,by
      rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere v]⟩,
      (Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hb (v : EuclideanSphere 1) :
      -Complex.orthonormalBasisOneI.repr ((G (input v)).2 : ℂ) ∈ EuclideanSphere 1 := by
    rw [mem_sphere_zero_iff_norm,norm_neg,LinearIsometryEquiv.norm_map]
    let w : sphere (0 : ℂ) 1 := ⟨Complex.orthonormalBasisOneI.repr.symm v.val,by
      rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere v]⟩
    exact hGb w
  exact ⟨fun v => ⟨-Complex.orthonormalBasisOneI.repr ((G (input v)).2 : ℂ),hb v⟩,
    (Complex.orthonormalBasisOneI.repr.continuous.comp
      (continuous_subtype_val.comp (G.continuous.comp input.continuous).snd)).neg.subtype_mk hb⟩

private theorem complexCone_boundaryNormalCircle
    (G : C(UnitDisk,UnitDisk × UnitDisk))
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (w : sphere (0 : ℂ) 1) :
    complexCone (boundaryNormalCircle G hGb) w =
      -((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ) := by
  let v : EuclideanSphere 1 := ⟨Complex.orthonormalBasisOneI.repr (w : ℂ),by
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere w]⟩
  change Complex.orthonormalBasisOneI.repr.symm
    (sphereRadialExtension (boundaryNormalCircle G hGb) v.val) = _
  rw [sphereRadialExtension_sphere]
  change Complex.orthonormalBasisOneI.repr.symm
    (-Complex.orthonormalBasisOneI.repr
      ((G ⟨Complex.orthonormalBasisOneI.repr.symm v.val,_⟩).2 : ℂ)) = _
  rw [map_neg,LinearIsometryEquiv.symm_apply_apply]
  simp only [v,LinearIsometryEquiv.symm_apply_apply]

/-- A fully geometric two-disk criterion produces a continuous disk in the
ORIGINAL open free solid torus, with the entire original boundary map.
No winding number, nullhomotopy or desired filling is an input. -/
theorem exists_bidisk_meridian_filling
    (F G : C(UnitDisk,UnitDisk × UnitDisk))
    (hFb : ∀ z : sphere (0 : ℂ) 1,
      F ⟨z,sphere_subset_closedBall z.property⟩ =
        (⟨z,sphere_subset_closedBall z.property⟩,⟨0,by simp⟩))
    (hFi : ∀ z, ‖((F z).2 : ℂ)‖ < 1)
    (hGi : ∀ w, ‖((G w).1 : ℂ)‖ < 1)
    (hGb : ∀ w : sphere (0 : ℂ) 1,
      ‖((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)‖ = 1)
    (hd : Disjoint (range F) (range G)) :
    ∃ Δ : C(UnitDisk,ball (0 : ℂ) 1 × sphere (0 : ℂ) 1),
      ∀ w : sphere (0 : ℂ) 1,
        (((Δ ⟨w,sphere_subset_closedBall w.property⟩).1 : ℂ),
          ((Δ ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)) =
        (((G ⟨w,sphere_subset_closedBall w.property⟩).1 : ℂ),
          ((G ⟨w,sphere_subset_closedBall w.property⟩).2 : ℂ)) := by
  let ρ := boundaryNormalCircle G hGb
  have hcone := conePair_nullhomotopic_of_disjoint_disks F G hFb hFi hGi hGb hd ρ
    (complexCone_boundaryNormalCircle G hGb)
  have hρ := circle_nullhomotopic_of_degree_zero ρ
    (circle_degree_zero_of_cone_boundary_nullhomotopic ρ hcone)
  obtain ⟨A,hA⟩ := exists_disk_extension_of_nullhomotopic ρ hρ
  have hcBound (w : UnitDisk) : Complex.orthonormalBasisOneI.repr (w : ℂ) ∈ closedBall (0 : E2) 1 := by
    rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.mp w.property
  let c : C(UnitDisk,DifferentialGeometry.Topology.Disk 2) :=
    ⟨fun w => ⟨Complex.orthonormalBasisOneI.repr (w : ℂ),hcBound w⟩,
      (Complex.orthonormalBasisOneI.repr.continuous.comp continuous_subtype_val).subtype_mk hcBound⟩
  have hbase (w : UnitDisk) : ((G w).1 : ℂ) ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (hGi w)
  have hnormal (w : UnitDisk) :
      -Complex.orthonormalBasisOneI.repr.symm (A (c w)).val ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_neg,LinearIsometryEquiv.norm_map,
      norm_eq_of_mem_sphere (A (c w))]
  let Δ : C(UnitDisk,ball (0 : ℂ) 1 × sphere (0 : ℂ) 1) :=
    ⟨fun w => (⟨(G w).1,hbase w⟩,
      ⟨-Complex.orthonormalBasisOneI.repr.symm (A (c w)).val,hnormal w⟩),
      ((continuous_subtype_val.comp G.continuous.fst).subtype_mk hbase).prodMk
        ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp
          (continuous_subtype_val.comp (A.continuous.comp c.continuous))).neg.subtype_mk hnormal)⟩
  refine ⟨Δ,?_⟩
  intro w
  apply Prod.ext
  · rfl
  let x : diskSphere 2 := ⟨c ⟨w,sphere_subset_closedBall w.property⟩,by
    change Complex.orthonormalBasisOneI.repr (w : ℂ) ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm,LinearIsometryEquiv.norm_map,norm_eq_of_mem_sphere w]⟩
  have he := hA x
  have heCone : complexCone ρ w =
      Complex.orthonormalBasisOneI.repr.symm (ρ (diskSphereHomeomorph 2 x)).val := by
    change Complex.orthonormalBasisOneI.repr.symm
      (sphereRadialExtension ρ (diskSphereHomeomorph 2 x).val) = _
    rw [sphereRadialExtension_sphere]
  change -Complex.orthonormalBasisOneI.repr.symm (A x.val).val = _
  rw [he,←heCone,complexCone_boundaryNormalCircle G hGb w,neg_neg]

end Poincare4D.CassonCapFreeBoundary
