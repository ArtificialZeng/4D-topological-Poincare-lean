import NativeBoundaryDataTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
namespace Poincare4D.ActualNativeBoundaryDataAssembly
open WhitneyBoundaryRealization WhitneyBoundaryConsumer CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation

/-- Choose one genuine collar width and actual open source patch inside the
original domains, then assemble the literal native BoundaryData structure. -/
theorem nativeBoundaryDataAssemblyTarget_holds : nativeBoundaryDataAssemblyTarget := by
  intro X M _ _ _ S g b hbtarget Um Us hUm hUs hKm hKs F d hzero hpre hclean
    Jb hJb hIJb hmoving
  obtain ⟨α,hα,B,hB,_hBJ,_hΓB,hcollar⟩ := exists_halfDisk_collar_domain
    (Um∪Us) (hUm.union hUs) (union_subset (hKm.trans subset_union_left)
      (hKs.trans subset_union_right)) univ isOpen_univ (subset_univ _)
  obtain ⟨β,hβ,hpatch⟩ := exists_moving_source_patch b hbtarget Um hUm hKm Jb hJb hIJb
  let η := min α β
  have hη : 0<η := lt_min hα hβ
  obtain ⟨hproduct,hboundary,hinside⟩ := hcollar η hη (min_le_left _ _)
  obtain ⟨j,hj,hjsource,hjcoord,hjback,hjUm,hjJb⟩ := hpatch η hη (min_le_right _ _)
  let U : Set (Base η) := Subtype.val ⁻¹' B
  have hU : IsOpen U := hB.preimage continuous_subtype_val
  have hΓU : boundaryRegion η⊆U := by
    intro p hp
    exact hboundary p.val p.property hp
  let disk : C(Base η,M) := d.comp ⟨Subtype.val,continuous_subtype_val⟩
  let lift : C(U × ball (0 : Plane) (2*η),↥(Um∪Us)) :=
    ⟨fun p => ⟨(p.1.val.val,p.2.val),hproduct p.1.val.val p.1.property p.2.val
      (mem_ball_zero_iff.mp p.2.property)⟩,by fun_prop⟩
  let collar : C(U × ball (0 : Plane) (2*η),M) := F.comp lift
  have hcollarzero (p : U) :
      collar (p,⟨0,mem_ball_self (mul_pos (by norm_num) hη)⟩)=disk p.val := by
    exact hzero _ _
  have hcollarpre (p : U) (z : ball (0 : Plane) (2*η)) :
      collar (p,z)∈S ↔ p.val∈fixedArc η ∧ z.val.re=0 := by
    exact hpre (lift (p,z))
  have haway (p : Base η) (hp : p∉U) : disk p∉S := by
    have hz := hinside ⟨p.property,hp⟩
    exact hclean p.val hz.1 hz.2
  have hmatch (y : SingularWhitneyMove.Patch η) :
      g (j y)=collar
        (⟨basePoint hη ⟨y.val,y.property.2⟩,hΓU (patch_base_mem hη y)⟩,
          normalPoint hη ⟨y.val,y.property.2⟩) := by
    have hy₁ : y.val 1=0 := by
      simpa [ReferenceWhitneyIsotopy.coordN] using y.property.1.1
    have hy₃ : y.val 3=0 := by
      simpa [ReferenceWhitneyIsotopy.coordN] using y.property.1.2 3 (by omega)
    have hbase : (basePoint hη ⟨y.val,y.property.2⟩).val=(y.val 0 : Plane) := by
      apply Complex.ext <;> simp [basePoint,hy₁]
    have hnormal : (normalPoint hη ⟨y.val,y.property.2⟩).val=(y.val 2 : Plane) := by
      apply Complex.ext <;> simp [normalPoint,hy₃]
    have hcoordtarget : (⟨y.val 0,y.val 2⟩ : Plane)∈b.target := by
      rw [←hjcoord y]
      exact b.map_source (hjsource y)
    have hlift : lift
        (⟨basePoint hη ⟨y.val,y.property.2⟩,hΓU (patch_base_mem hη y)⟩,
          normalPoint hη ⟨y.val,y.property.2⟩) =
      ⟨((y.val 0 : Plane),(y.val 2 : Plane)),Or.inl (hjUm y)⟩ := by
      apply Subtype.ext
      exact Prod.ext hbase hnormal
    change g (j y)=F (lift
      (⟨basePoint hη ⟨y.val,y.property.2⟩,hΓU (patch_base_mem hη y)⟩,
        normalPoint hη ⟨y.val,y.property.2⟩))
    rw [hlift,hmoving _ _ (hjJb y) (hjUm y) hcoordtarget,hjback y]
  let D : BoundaryData S g :=
    { η := η, positive := hη, U := U, open_U := hU, contains_boundary := hΓU,
      disk := disk, collar := collar, zero := hcollarzero, stationary := hcollarpre,
      interior := haway, patch := j, open_patch := hj, moving := hmatch }
  refine ⟨D,fun _ => rfl,hjback,?_,D.exists_move⟩
  rintro x ⟨y,rfl⟩
  exact hjsource y

#print axioms nativeBoundaryDataAssemblyTarget_holds
end Poincare4D.ActualNativeBoundaryDataAssembly
