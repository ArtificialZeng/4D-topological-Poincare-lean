import I5XSublevelCarrier
import I5XSublevelBand
import I5XClosedCellExtension

noncomputable section
set_option autoImplicit false

open Set Filter Metric Function Topology
open scoped ContDiff Manifold

namespace Poincare4D.H1.Handle.I5X

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

attribute [local instance] closedCellChartedSpaceSucc closedCellIsManifold

/-- The sublevel recognition theorem in the form needed from the scalar route.
A given topological disk at level zero and a regular band supply the source for
a smooth closed-cell embedding with the same scalar boundary. -/
def regularSublevelClosedCellLeaf : Prop :=
  ∀ (f : Disk 2 → ℝ), ContDiff ℝ ∞ f →
    ∀ d : ℝ, 0 < d → IsCompact {x | f x ≤ d} →
    ∀ Y : Disk 2 → Disk 2, ContDiff ℝ ∞ Y →
      (∀ x, f x ∈ Icc 0 d → 0 < fderiv ℝ f x (Y x)) →
      ∀ φ : ClosedCell 2 → Disk 2, Continuous φ → Injective φ →
        range φ = {x | f x ≤ 0} → range (φ ∘ cellBoundaryInclusion 2) = {x | f x = 0} →
        ∃ b : ClosedCell 2 → Disk 2, Manifold.IsSmoothEmbedding (𝓡∂ 2) (𝓡 2) ∞ b ∧
          range b = {x | f x ≤ 0} ∧ range (b ∘ cellBoundaryInclusion 2) = {x | f x = 0}

/-- Producer for every input of closed-cell recognition from the normalized
scalar region. The topological parametrization is the actual one obtained
by selecting an innermost contour. -/
theorem regular_sublevel_closedCell_input (f : Disk 2 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hc : IsCompact {x | f x ≤ 1/2})
    (hr : ∀ x, f x = 0 → fderiv ℝ f x ≠ 0)
    (F : Disk 2 ≃ₜ Disk 2) (hK : {x | f x ≤ 0} = F '' closedBall 0 1)
    (hC : {x | f x = 0} = F '' sphere 0 1) :
    ∃ (d : ℝ) (Y : Disk 2 → Disk 2) (φ : ClosedCell 2 → Disk 2),
      0 < d ∧ IsCompact {x | f x ≤ d} ∧ ContDiff ℝ ∞ Y ∧
      (∀ x, f x ∈ Icc 0 d → 0 < fderiv ℝ f x (Y x)) ∧
      Continuous φ ∧ Injective φ ∧
      range φ = {x | f x ≤ 0} ∧ range (φ ∘ cellBoundaryInclusion 2) = {x | f x = 0} := by
  obtain ⟨d,hd,_,hdK,hdr⟩ := exists_regular_upper_band f hf hc hr
  obtain ⟨Y,hY,hpos⟩ := exists_smooth_field_positive_derivative f hf
  let i : ClosedCell 2 → Disk 2 := Subtype.val
  let φ := F ∘ i
  refine ⟨d,Y,φ,hd,hdK,hY,fun x hx => hpos x (hdr x hx),
    F.continuous.comp continuous_subtype_val,F.injective.comp Subtype.val_injective,?_,?_⟩
  · rw [hK, show φ = F ∘ i from rfl, range_comp]
    congr 1
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact mem_closedBall_zero_iff.mpr z.2
    · intro hx
      exact ⟨⟨x,mem_closedBall_zero_iff.mp hx⟩,rfl⟩
  · rw [hC, show φ ∘ cellBoundaryInclusion 2 = F ∘ (i ∘ cellBoundaryInclusion 2) from rfl,
      range_comp]
    exact congrArg (F '' ·) (range_cellBoundary 2)

/-- Extending the closed cell to the ambient plane supplies the full rank
on the core and the boundary/interface clauses consumed by the trade. -/
theorem regularSublevelDiskCarrierLeaf_of_regularSublevelClosedCell
    (h : regularSublevelClosedCellLeaf) : regularSublevelDiskCarrierLeaf := by
  intro f hf hc hr F hK hC
  obtain ⟨d,Y,φ,hd,hdK,hY,hpos,hφ,hiφ,hφK,hφC⟩ :=
    regular_sublevel_closedCell_input f hf hc hr F hK hC
  obtain ⟨b,hb,hbK,hbC⟩ := h f hf d hd hdK Y hY hpos φ hφ hiφ hφK hφC
  obtain ⟨e,he,hev,hed⟩ := exists_contDiff_closedCell_extension 1 hb.isImmersion
  have hfull (z : Disk 2) (hz : z ∈ closedBall 0 1) : Injective (fderiv ℝ e z) :=
    (hed ⟨z,mem_closedBall_zero_iff.mp hz⟩).1
  have him : e '' closedBall (0 : Disk 2) 1 ⊆ {x | f x ≤ 0} := by
    rintro _ ⟨z,hz,rfl⟩
    let w : ClosedCell 2 := ⟨z,mem_closedBall_zero_iff.mp hz⟩
    change e w.val ∈ {x | f x ≤ 0}
    rw [hev w, ← hbK]
    exact mem_range_self w
  refine ⟨2,e,by norm_num,he.contDiffOn,?_,hfull,?_,?_⟩
  · intro x hx y hy hxy
    let u : ClosedCell 2 := ⟨x,mem_closedBall_zero_iff.mp hx⟩
    let v : ClosedCell 2 := ⟨y,mem_closedBall_zero_iff.mp hy⟩
    have heq : e u.val = e v.val := hxy
    rw [hev,hev] at heq
    exact congrArg Subtype.val (hb.isEmbedding.injective heq)
  · rintro _ ⟨x,hx,rfl⟩
    let u : CellBoundary 2 := ⟨x,mem_sphere_zero_iff_norm.mp hx⟩
    change e (cellBoundaryInclusion 2 u).val ∈ {x | f x = 0}
    rw [hev, ← hbC]
    exact mem_range_self u
  · have hOpen : IsOpen (e '' ball (0 : Disk 2) 1) := by
      obtain ⟨r,hr,hopen⟩ := planar_open_enlargement he hfull isOpen_univ (subset_univ _)
      exact (hopen 1 hr.le).1
    intro x hx
    have hle := him ((image_mono ball_subset_closedBall) hx)
    change f x < 0
    refine lt_of_le_of_ne hle ?_
    intro hx0
    apply hr x hx0
    apply IsLocalMax.fderiv_eq_zero
    filter_upwards [hOpen.mem_nhds hx] with z hz
    rw [hx0]
    exact him ((image_mono ball_subset_closedBall) hz)

end Poincare4D.H1.Handle.I5X
