import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ActualProductConsumer
import Submission.P4D.DifferentialGeometry.Topology.InvarianceOfDomainManifold

noncomputable section

/-! The unmarked-product adapter, immediately specialized to the literal capped
cobordism. Boundary preservation is topological: the any-chart invariance-of-
domain theorem is applied to a target chart composed with a homeomorphism.
No differentiability of the homeomorphism is assumed. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualProductConsumer
open Set Topology DifferentialGeometry.Topology ProperCobordism
open scoped Manifold ContDiff ContinuousMap
universe u

private theorem boundary_iff_homeomorph
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace H Y] (e : X ≃ₜ Y) (x : X) :
    I.IsBoundaryPoint x ↔ I.IsBoundaryPoint (e x) := by
  let : HasInvarianceOfDomain E := ⟨by
    intro x s f hf hs hsub
    obtain ⟨a, has, ha, hxa⟩ := mem_nhds_iff.mp hs
    have hopen : IsOpen (f '' a) :=
      invariance_of_domain_isOpen_image_of_finrank_eq (E := E) (F := E) rfl ha
        (hf.mono (has.trans hsub)) (f.injOn.mono (has.trans hsub))
    exact Filter.mem_of_superset (hopen.mem_nhds ⟨x,hxa,rfl⟩) (image_mono has)⟩
  let c : OpenPartialHomeomorph Y H := chartAt H (e x)
  let d : OpenPartialHomeomorph X H := e.toOpenPartialHomeomorph.trans c
  have hc : e x ∈ c.source := mem_chart_source H (e x)
  have hd : x ∈ d.source := ⟨mem_univ _, hc⟩
  exact (isBoundaryPoint_iff_any_chart I hd).trans
    (isBoundaryPoint_iff_any_chart I hc).symm

private theorem preconnected_closed_pair {X : Type*} [TopologicalSpace X]
    {s A B : Set X} (hs : IsPreconnected s) (hA : IsClosed A) (hB : IsClosed B)
    (hd : Disjoint A B) (hc : s ⊆ A ∪ B) : s ⊆ A ∨ s ⊆ B := by
  classical
  by_cases h : s ⊆ A
  · exact Or.inl h
  right
  obtain ⟨y, hy, hyA⟩ := not_subset.mp h
  intro x hx
  by_contra hxB
  have hxA : x ∈ A := (hc hx).resolve_right hxB
  have hyB : y ∈ B := (hc hy).resolve_left hyA
  obtain ⟨z, _, hzA, hzB⟩ := isPreconnected_closed_iff.mp hs A B hA hB hc
    ⟨x,hx,hxA⟩ ⟨y,hy,hyB⟩
  exact disjoint_left.mp hd hzA hzB

/-- Every unmarked homeomorphism of this ACTUAL capped space preserves its
native boundary, whose two ends are already known. No smoothness is used. -/
theorem capped_homeomorph_boundary
    {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    (U : TopologicalSpace.Opens P)
    (e : CappedCylinder (U : Set P) ≃ₜ P × unitInterval) :
    e '' (range (bottom (U : Set P)) ∪ range (top (U : Set P))) =
      (univ : Set P) ×ˢ ({0} : Set unitInterval) ∪
      (univ : Set P) ×ˢ ({1} : Set unitInterval) := by
  let : ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1))
      (CappedCylinder (U : Set P)) := CappedBoundary.cappedChartedSpace (E := Euclidean4) U
  let I := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)
  have hb : e '' I.boundary (CappedCylinder (U : Set P)) = I.boundary (P × unitInterval) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (boundary_iff_homeomorph I e x).mp hx
    · intro hy
      change I.IsBoundaryPoint y at hy
      exact ⟨e.symm y,(boundary_iff_homeomorph I e (e.symm y)).mpr (by simpa only [e.apply_symm_apply] using hy),by simp⟩
  rw [CappedBoundary.boundary_eq_ends U] at hb
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc] at hb
  convert hb using 1
  ext z
  have h0 : (⊥ : unitInterval) = 0 := Subtype.ext rfl
  have h1 : (⊤ : unitInterval) = 1 := Subtype.ext rfl
  simp [Set.prod, h0, h1]

/-- The two connected actual ends must map onto distinct entire product faces.
The range equations use boundary surjectivity, not connectedness alone. -/
theorem capped_homeomorph_end_permutation
    {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [ConnectedSpace P] (U : TopologicalSpace.Opens P) [ConnectedSpace U]
    (e : CappedCylinder (U : Set P) ≃ₜ P × unitInterval) :
    (e '' range (bottom (U : Set P)) = (univ : Set P) ×ˢ ({0} : Set unitInterval) ∧
     e '' range (top (U : Set P)) = (univ : Set P) ×ˢ ({1} : Set unitInterval)) ∨
    (e '' range (bottom (U : Set P)) = (univ : Set P) ×ˢ ({1} : Set unitInterval) ∧
     e '' range (top (U : Set P)) = (univ : Set P) ×ˢ ({0} : Set unitInterval)) := by
  let A : Set (P × unitInterval) := univ ×ˢ {0}
  let B : Set (P × unitInterval) := univ ×ˢ {1}
  let S := e '' range (bottom (U : Set P))
  let T := e '' range (top (U : Set P))
  have hA : IsClosed A := isClosed_univ.prod isClosed_singleton
  have hB : IsClosed B := isClosed_univ.prod isClosed_singleton
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro z hzA hzB
    exact zero_ne_one ((mem_singleton_iff.mp hzA.2).symm.trans (mem_singleton_iff.mp hzB.2))
  have hcover : S ∪ T = A ∪ B := by
    simpa only [image_union] using capped_homeomorph_boundary U e
  have hS : IsPreconnected S := by
    simpa only [range_comp] using isPreconnected_range
      (e.continuous.comp (bottom (U : Set P)).continuous)
  have hT : IsPreconnected T := by
    simpa only [range_comp] using isPreconnected_range
      (e.continuous.comp (top (U : Set P)).continuous)
  have hSa : S ⊆ A ∪ B := fun _ hx => hcover ▸ Or.inl hx
  have hTa : T ⊆ A ∪ B := fun _ hx => hcover ▸ Or.inr hx
  have hAn : A.Nonempty := ⟨(Classical.arbitrary P,0),mem_univ _,rfl⟩
  have hBn : B.Nonempty := ⟨(Classical.arbitrary P,1),mem_univ _,rfl⟩
  rcases preconnected_closed_pair hS hA hB hd hSa with hS0 | hS1 <;>
    rcases preconnected_closed_pair hT hA hB hd hTa with hT0 | hT1
  · obtain ⟨z,hz⟩ := hBn
    have hz' := hcover.ge (Or.inr hz)
    exact False.elim (disjoint_left.mp hd (hz'.elim (fun hs => hS0 hs) (fun ht => hT0 ht)) hz)
  · left
    constructor <;> apply subset_antisymm
    · exact hS0
    · intro z hz
      rcases hcover.ge (Or.inl hz) with hzs | hzt
      · exact hzs
      · exact False.elim (disjoint_left.mp hd hz (hT1 hzt))
    · exact hT1
    · intro z hz
      rcases hcover.ge (Or.inr hz) with hzs | hzt
      · exact False.elim (disjoint_left.mp hd (hS0 hzs) hz)
      · exact hzt
  · right
    constructor <;> apply subset_antisymm
    · exact hS1
    · intro z hz
      rcases hcover.ge (Or.inr hz) with hzs | hzt
      · exact hzs
      · exact False.elim (disjoint_left.mp hd (hT0 hzt) hz)
    · exact hT0
    · intro z hz
      rcases hcover.ge (Or.inl hz) with hzs | hzt
      · exact False.elim (disjoint_left.mp hd hz (hS1 hzs))
      · exact hzt
  · obtain ⟨z,hz⟩ := hAn
    have hz' := hcover.ge (Or.inl hz)
    exact False.elim (disjoint_left.mp hd hz (hz'.elim (fun hs => hS1 hs) (fun ht => hT1 ht)))

/-- Reflect the interval if the boundary components were interchanged.
The input is ONLY an unmarked homeomorphism of the literal W. -/
theorem endRespectingProduct_of_unmarked
    {P : Type u} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [ConnectedSpace P] (U : TopologicalSpace.Opens P) [ConnectedSpace U]
    (e : CappedCylinder (U : Set P) ≃ₜ P × unitInterval) : EndRespectingProduct U := by
  rcases capped_homeomorph_end_permutation U e with h | h
  · exact ⟨e,h⟩
  let r : P × unitInterval ≃ₜ P × unitInterval :=
    (Homeomorph.refl P).prodCongr unitInterval.symmHomeomorph
  refine ⟨e.trans r,?_,?_⟩
  · calc
      (e.trans r) '' range (bottom (U : Set P)) =
          r '' (e '' range (bottom (U : Set P))) := (Set.image_image r e _).symm
      _ = r '' (univ ×ˢ {1}) := congrArg (Set.image r) h.1
      _ = univ ×ˢ {0} := by
        ext z
        constructor
        · rintro ⟨y,⟨_,hy⟩,rfl⟩
          simp_all [r]
        · rintro ⟨_,hz⟩
          refine ⟨(z.1,1),⟨mem_univ _,rfl⟩,?_⟩
          apply Prod.ext
          · simp [r]
          · simpa [r] using (mem_singleton_iff.mp hz).symm
  · calc
      (e.trans r) '' range (top (U : Set P)) =
          r '' (e '' range (top (U : Set P))) := (Set.image_image r e _).symm
      _ = r '' (univ ×ˢ {0}) := congrArg (Set.image r) h.2
      _ = univ ×ˢ {1} := by
        ext z
        constructor
        · rintro ⟨y,⟨_,hy⟩,rfl⟩
          simp_all [r]
        · rintro ⟨_,hz⟩
          refine ⟨(z.1,0),⟨mem_univ _,rfl⟩,?_⟩
          apply Prod.ext
          · simp [r]
          · simpa [r] using (mem_singleton_iff.mp hz).symm

end Poincare4D.ActualProductConsumer
