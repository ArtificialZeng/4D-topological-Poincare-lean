import ClosedFrontierOneSidedCollar

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualFrontierClosedCollarData
open ClosedFrontierOneSidedCollar LocalRelativeCollarPatch

variable {Y W κ : Type*} [TopologicalSpace Y] [TopologicalSpace W]

/-- The literal frontier inclusion is continuously mapped into the SAME closed side. -/
def frontierInclusion {A : Set W} (hA : IsClosed A) : C(frontier A,A) where
  toFun := frontierInA hA
  continuous_toFun := continuous_subtype_val.subtype_mk _

@[simp] theorem frontierInclusion_coe {A : Set W} (hA : IsClosed A) (b : frontier A) :
    (frontierInclusion hA b : W)=(b : W) := rfl

theorem frontierInclusion_range {A : Set W} (hA : IsClosed A) :
    range (frontierInclusion hA)=Subtype.val ⁻¹' frontier A := by
  ext a
  constructor
  · rintro ⟨b,rfl⟩
    exact b.property
  · intro ha
    exact ⟨⟨a.val,ha⟩,Subtype.ext rfl⟩

theorem frontierInclusion_isClosedEmbedding {A : Set W} (hA : IsClosed A) :
    IsClosedEmbedding (frontierInclusion hA) := by
  have he : IsEmbedding (frontierInclusion hA) :=
    IsEmbedding.of_comp (frontierInclusion hA).continuous continuous_subtype_val
      IsEmbedding.subtypeVal
  refine ⟨he,?_⟩
  rw [frontierInclusion_range]
  exact isClosed_frontier.preimage continuous_subtype_val

/-- All markers are evaluated on the SAME explicitly constructed band and collar.
No independent choices of collar are made for different physical subsets. -/
theorem exists_marked_closed_patch_at_frontier [T2Space W] [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W) (hA : IsClosed A)
    (E : κ→Set W) (M : κ→Set Y)
    (hcut : ∀y∈φ.source,φ y∈A ↔ y.1≤0)
    (hmark : ∀j y, y∈φ.source → (φ y∈E j ↔ y.2∈M j))
    (x : frontier A) (hx : (x:W)∈φ.target)
    (O : Set W) (hO : IsOpen O) (hxO : (x:W)∈O) :
    ∃d : ClosedCollarPatch A hA O x,
      (∀z,d.collar z∈range (frontierInclusion hA) ↔ (z.2:ℝ)=0) ∧
      (∀j z,(d.collar z:W)∈E j ↔ (z.1.val:W)∈E j) := by
  obtain ⟨hzero,hp,heq⟩ :=
    LocalCutFrontierSlices.inverse_frontier_slice φ A hcut hx x.property
  obtain ⟨b⟩ := exists_controlledBand φ (φ.symm (x:W)).2 hp O hO (heq.symm ▸ hxO)
  have hcenter : center b hcut=x := Subtype.ext heq
  have result : ∃d : ClosedCollarPatch A hA O (center b hcut),
      (∀z,d.collar z∈range (frontierInclusion hA) ↔ (z.2:ℝ)=0) ∧
      (∀j z,(d.collar z:W)∈E j ↔ (z.1.val:W)∈E j) := by
    let d := ofControlledBand b hcut hA
    refine ⟨d,?_,?_⟩
    · intro z
      rw [frontierInclusion_range]
      exact d.frontier_iff z
    · intro j z
      exact oneSidedCollar_physical_iff b hcut (E j) (M j) (hmark j) z
  exact hcenter ▸ result

/-- Two physical markings are preserved by ONE collar, not by two independently
selected witnesses. -/
theorem exists_two_marked_closed_patch_at_frontier
    [T2Space W] [T2Space Y] [LocallyCompactSpace Y]
    (φ : OpenPartialHomeomorph (ℝ×Y) W) (A : Set W) (hA : IsClosed A)
    (E₀ E₁ : Set W) (M₀ M₁ : Set Y)
    (hcut : ∀y∈φ.source,φ y∈A ↔ y.1≤0)
    (hm₀ : ∀y∈φ.source,φ y∈E₀ ↔ y.2∈M₀)
    (hm₁ : ∀y∈φ.source,φ y∈E₁ ↔ y.2∈M₁)
    (x : frontier A) (hx : (x:W)∈φ.target)
    (O : Set W) (hO : IsOpen O) (hxO : (x:W)∈O) :
    ∃d : ClosedCollarPatch A hA O x,
      (∀z,d.collar z∈range (frontierInclusion hA) ↔ (z.2:ℝ)=0) ∧
      (∀z,(d.collar z:W)∈E₀ ↔ (z.1.val:W)∈E₀) ∧
      (∀z,(d.collar z:W)∈E₁ ↔ (z.1.val:W)∈E₁) := by
  let E : Bool→Set W := fun j=>if j then E₁ else E₀
  let M : Bool→Set Y := fun j=>if j then M₁ else M₀
  have hm : ∀j y,y∈φ.source → (φ y∈E j ↔ y.2∈M j) := by
    intro j y hy
    cases j
    · exact hm₀ y hy
    · exact hm₁ y hy
  obtain ⟨d,hd,hmk⟩ := exists_marked_closed_patch_at_frontier φ A hA E M
    hcut hm x hx O hO hxO
  exact ⟨d,hd,hmk false,hmk true⟩

end Poincare4D.ActualFrontierClosedCollarData
