import ActualBoundaryBands
import HalfDiskCollarDomain
import MovingSourcePatch
import FiniteWhitneyCancellation

/-! Construct the complete boundary data of the weak Whitney move from an
actual continuous clean half-disk, a smooth boundary germ, and actual source
charts of the two original surfaces. Neither a normal collar nor an open
moving patch is supplied as input. The disk in the resulting data is exactly
the original continuous filling, including its possibly singular interior. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Poincare4D.WhitneyBoundaryConsumer
open Set Filter Metric Topology Function
open WhitneyBoundaryRealization CleanArcRealization
open CoreReembedding CoreReembedding.BoundaryWhitneyMove
open CoreReembedding.FiniteWhitneyCancellation
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_boundaryData_and_move_of_clean_halfDisk_filling
    {H N X : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    [TopologicalSpace X] [T2Space X]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    (g : C(X,FourSpace)) (b : OpenPartialHomeomorph X Plane)
    (σ χ T : Plane → FourSpace)
    (hσ : ContDiff ℝ ∞ σ) (hχ : ContDiff ℝ ∞ χ) (hT : ContDiff ℝ ∞ T)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns σ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) T t))
    (hpm : 0 < volumeCovector (boundaryColumns σ χ (-1)) (fderiv ℝ T (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns σ χ 1) (fderiv ℝ T (1 : Plane) Complex.I))
    (hatarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (haformula : ∀ u∈a.target,T u=f (a.symm u))
    (Ja : Set ℝ) (hJa : IsOpen Ja) (hIJa : Icc (-1 : ℝ) 1⊆Ja)
    (hashared : ∀ t∈Ja,T (t : Plane)=σ (UpperArc.circle t))
    (hafull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,
      f x=σ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,σ (t : Plane)∉range f)
    (hbtarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈b.target)
    (hbformula : ∀ u∈b.target,χ u=g (b.symm u))
    (Jb : Set ℝ) (hJb : IsOpen Jb) (hIJb : Icc (-1 : ℝ) 1⊆Jb)
    (hbshared : ∀ t∈Jb,χ (t : Plane)=σ (t : Plane))
    (d : C(Plane,FourSpace)) (J : Set Plane) (hJ : IsOpen J)
    (hΓJ : halfBoundary⊆J) (hagree : EqOn d σ J)
    (hclean : ∀ z : Plane,‖z‖<1 → 0<z.im → d z∉range f) :
    ∃ D : BoundaryData (range f) g,
      (∀ z : Base D.η,D.disk z=d z.val) ∧ range D.patch⊆b.source ∧
      ∃ C : Set X,IsCompact C ∧ C⊆range D.patch ∧ ∃ G : C(ℝ × X,FourSpace),
        (∀ t x,t≤0 → G (t,x)=g x) ∧
        (∀ t x,x∉C → G (t,x)=g x) ∧
        (∀ t x,1≤t → G (t,x)=G (1,x)) ∧
        ∀ x,G (1,x)∈range f ↔ x∉range D.patch ∧ g x∈range f := by
  obtain ⟨Um,Us,hUm,hUs,hKm,hKs,F,hzero,hpre,hmoving⟩ :=
    exists_actual_boundary_band_map f hf a hσ hχ hT hmclean hsclean hpm hpp
      hatarget haformula Ja hJa hIJa hashared hafull hdiam
  obtain ⟨α,hα,B,hB,hBJ,hΓB,hcollar⟩ := exists_halfDisk_collar_domain
    (Um∪Us) (hUm.union hUs) (union_subset (hKm.trans subset_union_left)
      (hKs.trans subset_union_right)) J hJ hΓJ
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
  let disk : C(Base η,FourSpace) := d.comp ⟨Subtype.val,continuous_subtype_val⟩
  let lift : C(U × ball (0 : Plane) (2*η),↥(Um∪Us)) :=
    ⟨fun p => ⟨(p.1.val.val,p.2.val),hproduct p.1.val.val p.1.property p.2.val
      (mem_ball_zero_iff.mp p.2.property)⟩,by fun_prop⟩
  let collar : C(U × ball (0 : Plane) (2*η),FourSpace) := F.comp lift
  have hcollarzero (p : U) :
      collar (p,⟨0,mem_ball_self (mul_pos (by norm_num) hη)⟩)=disk p.val := by
    change F ⟨(p.val.val,0),_⟩=d p.val.val
    exact (hzero _ _).trans (hagree (hBJ p.property)).symm
  have hcollarpre (p : U) (z : ball (0 : Plane) (2*η)) :
      collar (p,z)∈range f ↔ p.val∈fixedArc η ∧ z.val.re=0 := by
    exact hpre (lift (p,z))
  have haway (p : Base η) (hp : p∉U) : disk p∉range f := by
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
      rw [← hjcoord y]
      exact b.map_source (hjsource y)
    have hgf : g (j y)=χ (⟨y.val 0,y.val 2⟩ : Plane) := by
      rw [hjback y]
      exact (hbformula _ hcoordtarget).symm
    change g (j y)=F (lift
      (⟨basePoint hη ⟨y.val,y.property.2⟩,hΓU (patch_base_mem hη y)⟩,
        normalPoint hη ⟨y.val,y.property.2⟩))
    rw [hmoving]
    · change g (j y)=movingBoundaryMap σ χ
        ((basePoint hη ⟨y.val,y.property.2⟩).val,
          (normalPoint hη ⟨y.val,y.property.2⟩).val)
      rw [hbase,hnormal,movingBoundaryMap_sheet σ χ _ _ (hbshared _ (hjJb y))]
      exact hgf
    · change ((basePoint hη ⟨y.val,y.property.2⟩).val,
          (normalPoint hη ⟨y.val,y.property.2⟩).val)∈Um
      rw [hbase,hnormal]
      exact hjUm y
    · change ((normalPoint hη ⟨y.val,y.property.2⟩).val).im=0
      rw [hnormal]
      rfl
  let D : BoundaryData (range f) g :=
    { η := η, positive := hη, U := U, open_U := hU, contains_boundary := hΓU,
      disk := disk, collar := collar, zero := hcollarzero, stationary := hcollarpre,
      interior := haway, patch := j, open_patch := hj, moving := hmatch }
  refine ⟨D,fun _ => rfl,?_,D.exists_move⟩
  rintro x ⟨y,rfl⟩
  exact hjsource y

end Poincare4D.WhitneyBoundaryConsumer
