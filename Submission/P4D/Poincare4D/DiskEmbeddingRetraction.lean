import Submission.P4D.Port436
import Submission.P4D.PoincareLib.Topology.Homotopy.Sphere.SphereDiskExtension
import Submission.P4D.DifferentialGeometry.Topology.ClosedCover
import Submission.P4D.Poincare4D.BasicTopology

noncomputable section

/-! Closed-disk pasting for actual chart disks; the source is the reference
library's literal Euclidean closed unit disk. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.PunctureCoreRetraction
open Set Metric Topology DifferentialGeometry.Topology
universe u
variable {M : Type u} [TopologicalSpace M]

def diskOutside (d : Disk 4→M) : Set M := (d '' diskInterior 4)ᶜ

omit [TopologicalSpace M] in
theorem diskSphere_mem_outside (d : Disk 4→M) (hd : Function.Injective d)
    (x : sphere (0:Euclidean4) 1) :
    d ⟨x,sphere_subset_closedBall x.2⟩∈diskOutside d := by
  rintro ⟨y,hy,he⟩
  have he' : y=⟨x,sphere_subset_closedBall x.2⟩ := hd he
  have hlt : ‖(x:Euclidean4)‖<1 := (congrArg (fun z : Disk 4=>(z:Euclidean4)) he') ▸ (mem_diskInterior.mp hy)
  exact (not_lt_of_ge (mem_sphere_zero_iff_norm.mp x.2).ge) hlt

def diskSphereInOutside (d : Disk 4→M) (hd : IsClosedEmbedding d) :
    C(sphere (0:Euclidean4) 1,diskOutside d) :=
  ⟨fun x=>⟨d ⟨x,sphere_subset_closedBall x.2⟩,diskSphere_mem_outside d hd.injective x⟩,
    (hd.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩

theorem exists_retraction_of_disk_filling (d : Disk 4→M) (hd : IsClosedEmbedding d)
    (hopen : IsOpen (d '' diskInterior 4))
    (F : C(Disk 4,diskOutside d))
    (hF : ∀x : sphere (0:Euclidean4) 1,
      F ⟨x,sphere_subset_closedBall x.2⟩=diskSphereInOutside d hd x) :
    ∃r : C(M,diskOutside d), ∀x : diskOutside d, r x=x := by
  classical
  let e : Disk 4 ≃ₜ range d := hd.isEmbedding.toHomeomorph
  let insideMap : C(range d,diskOutside d) := F.comp e.symm
  have hmeet (x : M) (hc : x∈range d) (hn : x∈diskOutside d) :
      insideMap ⟨x,hc⟩=⟨x,hn⟩ := by
    let z : Disk 4 := e.symm ⟨x,hc⟩
    have hz : d z=x := congrArg Subtype.val (e.apply_symm_apply ⟨x,hc⟩)
    have hnorm : ‖(z:Euclidean4)‖=1 := by
      apply le_antisymm (mem_closedBall_zero_iff.mp z.2)
      exact le_of_not_gt (fun hlt => hn ⟨z,mem_diskInterior.mpr hlt,hz⟩)
    let a : sphere (0:Euclidean4) 1 := ⟨z,mem_sphere_zero_iff_norm.mpr hnorm⟩
    have hf := hF a
    apply Subtype.ext
    exact (congrArg Subtype.val hf).trans hz
  let S : Bool→Set M := fun b=>if b then diskOutside d else range d
  let maps : ∀b,C(S b,diskOutside d) := fun b=>by
    cases b
    · exact insideMap
    · exact ContinuousMap.id _
  have hcompat (i j : Bool) (x : M) (hi : x∈S i) (hj : x∈S j) :
      maps i ⟨x,hi⟩=maps j ⟨x,hj⟩ := by
    cases i <;> cases j
    · rfl
    · exact hmeet x hi hj
    · exact (hmeet x hj hi).symm
    · rfl
  have hcover : ⋃i,S i=univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x∈diskOutside d
    · exact mem_iUnion.mpr ⟨true,hx⟩
    · obtain ⟨z,_,rfl⟩ := (not_not.mp hx : x∈d '' diskInterior 4)
      exact mem_iUnion.mpr ⟨false,⟨z,rfl⟩⟩
  have hclosed (i : Bool) : IsClosed (S i) := by
    cases i
    · exact hd.isClosed_range
    · exact hopen.isClosed_compl
  let r := ContinuousMap.liftClosedCover S maps hcompat hcover hclosed (locallyFinite_of_finite _)
  refine ⟨r,fun x=>?_⟩
  exact ContinuousMap.liftClosedCover_coe (S:=S) (φ:=maps)
    (hφ:=hcompat) (hcov:=hcover) (hclosed:=hclosed)
    (hfinite:=locallyFinite_of_finite _) (i:=true) x

theorem exists_retraction_of_diskSphere_nullhomotopic (d : Disk 4→M) (hd : IsClosedEmbedding d)
    (hopen : IsOpen (d '' diskInterior 4)) (hn : (diskSphereInOutside d hd).Nullhomotopic) :
    ∃r : C(M,diskOutside d), ∀x : diskOutside d, r x=x := by
  obtain ⟨F,hF⟩ := Poincare.Topology.exists_disk_extension_of_nullhomotopic (diskSphereInOutside d hd) hn
  exact exists_retraction_of_disk_filling d hd hopen F hF
end Poincare4D.PunctureCoreRetraction
