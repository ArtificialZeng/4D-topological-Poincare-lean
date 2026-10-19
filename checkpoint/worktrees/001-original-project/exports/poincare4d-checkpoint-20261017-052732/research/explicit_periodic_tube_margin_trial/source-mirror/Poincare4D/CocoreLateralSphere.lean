import Poincare4D.CocoreLateralCoordinates
import Poincare4D.CocoreBall

/-! The actual lateral coordinates are open charts of the complete
co-core boundary and of its same Euclidean S² parameterization. The
original entire closed attachment disk has exactly its original formula. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreLateralChart
open Set Metric Topology ContinuousMap
open GlobalSelfPlumbing ActualParentKirbyBridge CocoreAttachmentChart

/-- This subset is open in the full boundary, which also contains the
height endpoint faces. No lateral-boundary manifold property is assumed. -/
def lateral : Set CocoreBall.boundarySet :=
  {p | (p.val.1 : ℝ) ∈ Ioo (-3:ℝ) 3}

theorem isOpen_lateral : IsOpen lateral := by
  have hc : Continuous (fun p : CocoreBall.boundarySet => (p.val.1 : ℝ)) := by fun_prop
  exact isOpen_Ioo.preimage hc

theorem lateral_normal_norm (p : lateral) : ‖(p.val.val.2 : Plane)‖ = normalRadius := by
  have hp := p.val.property
  change (p.val.val.1 : ℝ) = -3 ∨ (p.val.val.1 : ℝ) = 3 ∨
    ‖(p.val.val.2 : Plane)‖ = normalRadius at hp
  rcases hp with h | h | h
  · have hlt := p.property.1
    linarith
  · have hlt := p.property.2
    linarith
  · exact h

def lateralCoordinates : lateral ≃ₜ HeightInterval × NormalCircle where
  toFun p := (⟨p.val.val.1,p.property⟩,
    ⟨p.val.val.2,mem_sphere_zero_iff_norm.mpr (lateral_normal_norm p)⟩)
  invFun p := ⟨⟨(⟨p.1,⟨p.1.property.1.le,p.1.property.2.le⟩⟩,
    ⟨p.2,sphere_subset_closedBall p.2.property⟩),
    Or.inr (Or.inr (mem_sphere_zero_iff_norm.mp p.2.property))⟩,p.1.property⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> rfl
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · apply Continuous.subtype_mk
      fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.prodMk <;> apply Continuous.subtype_mk <;> fun_prop

/-- The actual open side-boundary chart from the explicit complex source. -/
def boundaryMap (z : Source) : CocoreBall.boundarySet :=
  (lateralCoordinates.symm (parameterMap z)).val

theorem isOpenEmbedding_boundaryMap : IsOpenEmbedding boundaryMap :=
  isOpen_lateral.isOpenEmbedding_subtypeVal.comp
    (lateralCoordinates.symm.isOpenEmbedding.comp isOpenEmbedding_parameterMap)

@[simp] theorem boundaryMap_height (z : Source) :
    ((boundaryMap z).val.1 : ℝ) = height (z:Plane).re := rfl

@[simp] theorem boundaryMap_normal (z : Source) :
    ((boundaryMap z).val.2 : Plane) =
      normalRadius • (Circle.exp (Real.pi/2+(z:Plane).im) : Plane) := rfl

/-- Exact restriction to every point of the original closed disk, with
the disk edge included and no new parameterization. -/
theorem boundaryMap_disk (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    (boundaryMap (diskSource negative w)).val = tubeCutDisk negative w := by
  apply Prod.ext
  · apply Subtype.ext
    exact lateralMap_disk_height negative w
  · apply Subtype.ext
    exact lateralMap_disk_normal negative w

/-- The whole chart preimage of the actual endpoint disk is exactly the
original Euclidean closed disk, including its edge. -/
theorem boundaryMap_mem_range_tubeCutDisk_iff (negative : Bool) (z : Source) :
    (boundaryMap z).val ∈ range (tubeCutDisk negative) ↔
      (z:Plane) ∈ closedBall (0:Plane) (ExplicitPeriodicTube.radius negative) := by
  constructor
  · rintro ⟨w,hw⟩
    have he : boundaryMap (diskSource negative w) = boundaryMap z :=
      Subtype.ext ((boundaryMap_disk negative w).trans hw)
    have hz := congrArg (fun p : Source => (p:Plane))
      (isOpenEmbedding_boundaryMap.injective he)
    exact hz ▸ w.property
  · intro hz
    exact ⟨⟨z,hz⟩,(boundaryMap_disk negative ⟨z,hz⟩).symm⟩

/-- The already proved whole-source boundary correspondence induces a
homeomorphism to the actual Euclidean two-sphere. -/
def boundarySphereHomeomorph : CocoreBall.boundarySet ≃ₜ sphere (0:CocoreBall.E3) 1 where
  toFun p := ⟨CocoreBall.homeomorph p.val,
    (CocoreBall.homeomorph_mem_sphere_iff p.val).mpr p.property⟩
  invFun p := ⟨CocoreBall.parameterization ⟨p,sphere_subset_closedBall p.property⟩,
    (CocoreBall.parameterization_boundary_iff _).mpr p.property⟩
  left_inv p := by
    apply Subtype.ext
    exact CocoreBall.parameterization_homeomorph p.val
  right_inv p := by
    apply Subtype.ext
    exact congrArg (fun x : closedBall (0:CocoreBall.E3) 1 => (x:CocoreBall.E3))
      (CocoreBall.homeomorph_parameterization ⟨p,sphere_subset_closedBall p.property⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp (CocoreBall.homeomorph.continuous.comp continuous_subtype_val)).subtype_mk _
  continuous_invFun :=
    (CocoreBall.parameterization.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _

/-- A genuine open S² chart containing the entire original closed disk. -/
def sphereMap (z : Source) : sphere (0:CocoreBall.E3) 1 :=
  boundarySphereHomeomorph (boundaryMap z)

theorem isOpenEmbedding_sphereMap : IsOpenEmbedding sphereMap :=
  boundarySphereHomeomorph.isOpenEmbedding.comp isOpenEmbedding_boundaryMap

@[simp] theorem sphereMap_coe (z : Source) :
    (sphereMap z : CocoreBall.E3) = (CocoreBall.homeomorph (boundaryMap z).val : CocoreBall.E3) := rfl

theorem sphereMap_disk (negative : Bool)
    (w : closedBall (0 : Plane) (ExplicitPeriodicTube.radius negative)) :
    (sphereMap (diskSource negative w) : CocoreBall.E3) =
      (CocoreBall.homeomorph (tubeCutDisk negative w) : CocoreBall.E3) := by
  rw [sphereMap_coe,boundaryMap_disk]

/-- Exact closed-disk range recognition in the actual two-sphere chart. -/
theorem sphereMap_mem_range_endDisk_iff (negative : Bool) (z : Source) :
    (sphereMap z : CocoreBall.E3) ∈ range (fun w :
      closedBall (0:Plane) (ExplicitPeriodicTube.radius negative) =>
        (CocoreBall.homeomorph (tubeCutDisk negative w) : CocoreBall.E3)) ↔
      (z:Plane) ∈ closedBall (0:Plane) (ExplicitPeriodicTube.radius negative) := by
  constructor
  · rintro ⟨w,hw⟩
    apply (boundaryMap_mem_range_tubeCutDisk_iff negative z).mp
    refine ⟨w,?_⟩
    apply CocoreBall.homeomorph.injective
    exact Subtype.ext hw
  · intro hz
    obtain ⟨w,hw⟩ := (boundaryMap_mem_range_tubeCutDisk_iff negative z).mpr hz
    refine ⟨w,?_⟩
    exact congrArg (fun p : Cocore => (CocoreBall.homeomorph p : CocoreBall.E3)) hw

end Poincare4D.CocoreLateralChart
