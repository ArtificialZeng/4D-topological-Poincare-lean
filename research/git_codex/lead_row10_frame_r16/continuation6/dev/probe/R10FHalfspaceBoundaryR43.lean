import R10FHostInteriorR42
import PCEHalfCoordinates
import PCEHalfSpaceID

noncomputable section
set_option autoImplicit false
open Set Topology Function Filter
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3
open ParentCollarLead.PCE

private abbrev H := EuclideanHalfSpace 4

/-- The coordinate height detects the physical boundary throughout a native
chart, including at points other than its center. -/
theorem physicalBoundary_iff_chart_height {T : LevelTree} {m : ℕ} (G : SmoothStage T m)
    (a : Stage T m) {x : Stage T m} :
    letI := G.charts
    x ∈ (chartAt H a).source →
      (x ∈ physicalBoundary T m ↔ (halfCoordinates (chartAt H a x)).2.val = 0) := by
  letI := G.charts
  letI := G.manifold
  intro hx
  let J := 𝓡∂ 4
  let e := chartAt H a
  rw [← G.boundary_eq]
  change J.IsBoundaryPoint x ↔ (halfCoordinates (e x)).2.val = 0
  rw [J.isBoundaryPoint_iff_of_mem_atlas (by simp : (∞ : ℕ∞ω) ≠ 0) (chart_mem_atlas H a) hx]
  have ht : e.extend J x ∈ (e.extend J).target := (e.extend J).map_source (by
    rwa [OpenPartialHomeomorph.extend_source])
  have hr : e.extend J x ∈ range J := e.extend_target_subset_range ht
  have he : e.extend J x ∈ J.symm ⁻¹' e.target := by
    rw [e.extend_target] at ht
    exact ht.1
  have ho : IsOpen (J.symm ⁻¹' e.target) := e.open_target.preimage J.continuous_symm
  have hh : e.extend J x ∈ frontier ((e.extend J).target) ↔
      e.extend J x ∈ frontier (range J) := by
    rw [mem_frontier_iff_notMem_interior ht,mem_frontier_iff_notMem_interior hr,
      e.extend_target,interior_inter,ho.interior_eq]
    exact not_congr ⟨fun h => h.2, fun h => ⟨he,h⟩⟩
  rw [hh,frontier_range_modelWithCornersEuclideanHalfSpace]
  exact eq_comm

/-- A local boundary-reflecting embedding of actual stages fills a relative
open neighborhood in the target stage. -/
theorem interior_range_of_local_boundary_reflection {S T : LevelTree} {m n : ℕ}
    (A : SmoothStage S m) (B : SmoothStage T n) (f : C(Stage S m,Stage T n))
    (hf : IsEmbedding f) {W : Set (Stage S m)} (hW : IsOpen W) {a : Stage S m} (ha : a ∈ W)
    (hb : ∀ x ∈ W, f x ∈ physicalBoundary T n ↔ x ∈ physicalBoundary S m) :
    f a ∈ interior (range f) := by
  letI := A.charts
  letI := B.charts
  let e := (chartAt H a).trans halfCoordinates.toOpenPartialHomeomorph
  let d := (chartAt H (f a)).trans halfCoordinates.toOpenPartialHomeomorph
  let U := e.source ∩ (W ∩ f ⁻¹' d.source)
  have hU : IsOpen U := e.open_source.inter (hW.inter (d.open_source.preimage f.continuous))
  have hUa : a ∈ U := ⟨⟨mem_chart_source H a,mem_univ _⟩,ha,
    ⟨mem_chart_source H (f a),mem_univ _⟩⟩
  let V := e '' U
  have hV : IsOpen V := e.isOpen_image_of_subset_source hU inter_subset_left
  have hv : V ⊆ e.target := by rintro _ ⟨x,hx,rfl⟩; exact e.map_source hx.1
  have hs {z : Half3} (hz : z ∈ V) : e.symm z ∈ U := by
    obtain ⟨x,hx,rfl⟩ := hz
    rwa [e.left_inv hx.1]
  let g : Half3 → Half3 := d ∘ f ∘ e.symm
  have hgc : ContinuousOn g V := d.continuousOn.comp
    (f.continuous.comp_continuousOn (e.continuousOn_symm.mono hv)) (fun _ hz => (hs hz).2.2)
  have hgi : InjOn g V := fun _ hz _ hy he =>
    e.symm.injOn (hv hz) (hv hy) (hf.injective (d.injOn (hs hz).2.2 (hs hy).2.2 he))
  have hgb : ∀ z ∈ V, (g z).2.val = 0 ↔ z.2.val = 0 := by
    intro z hz
    have ht := hs hz
    change (halfCoordinates (chartAt H (f a) (f (e.symm z)))).2.val = 0 ↔ _
    rw [← physicalBoundary_iff_chart_height B (f a) ht.2.2.1, hb _ ht.2.1,
      physicalBoundary_iff_chart_height A a ht.1.1]
    change (e (e.symm z)).2.val = 0 ↔ _
    rw [e.right_inv (hv hz)]
  have hgo := isOpen_image_halfSpace_of_continuousOn_injOn_boundary_iff rfl hV hgc hgi hgb
  have hsub : g '' V ⊆ d.target := by
    rintro _ ⟨z,hz,rfl⟩
    exact d.map_source (hs hz).2.2
  have ho := d.isOpen_image_symm_of_subset_target hgo hsub
  apply interior_maximal (t := d.symm '' (g '' V)) ?_ ho
  · have he : e a ∈ V := ⟨a,hUa,rfl⟩
    refine ⟨g (e a),⟨e a,he,rfl⟩,?_⟩
    change d.symm (d (f (e.symm (e a)))) = f a
    rw [e.left_inv hUa.1,d.left_inv hUa.2.2]
  · rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    change d.symm (d (f (e.symm z))) ∈ range f
    rw [d.left_inv (hs hz).2.2]
    exact mem_range_self _
end Poincare4D.R10F.R43
