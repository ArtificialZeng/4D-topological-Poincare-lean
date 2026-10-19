import PositiveModelChart

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevel
open DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual intrinsic interior is OPEN in the COMPLETE original level. -/
def fullLevelInteriorOpen (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :
    Opens (FullLevel U g c) :=
  ⟨{w | nativeModel.IsInteriorPoint w.val},
    (nativeModel.isOpen_interior (M := CappedCylinder (U : Set P)) (n := ∞) (by simp)).preimage
      continuous_subtype_val⟩

/-- Pointwise identity between the open portion and frozen literal interior
level. This consumes the already proved interior atlas without rebuilding it. -/
def fullInteriorHomeomorph (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ) (c : ℝ) :
    fullLevelInteriorOpen U g c ≃ₜ InteriorLevel U g c where
  toFun w := ⟨w.val.val,w.val.property,w.property⟩
  invFun w := ⟨⟨w.val,w.property.1⟩,w.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Existing genuine E4 interior charts give full-level charts whose entire
source lies away from the physical ends. -/
theorem exists_full_level_interior_halfspace_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (w : FullLevel U g c)
    (hi : nativeModel.IsInteriorPoint w.val) (hr : ¬IsCriticalPointAt nativeModel g w.val) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      w∈E.source ∧ ∀ z∈E.source, ((E z).val 0=0 ↔
        z.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P))) := by
  let O := fullLevelInteriorOpen U g c
  let z₀ : O := ⟨w,hi⟩
  let h := fullInteriorHomeomorph U g c
  let i := O.openPartialHomeomorphSubtypeCoe ⟨z₀⟩
  obtain ⟨C,hC⟩ := exists_actual_interior_level_chart U g hg c (h z₀) hr
  let Cfull := i.symm.trans (h.toOpenPartialHomeomorph.trans C)
  have hinv : i.symm w=z₀ := i.left_inv (mem_univ z₀)
  have hw : w∈Cfull.source := by
    refine ⟨i.map_source (mem_univ z₀),?_⟩
    change i.symm w∈univ ∧ h (i.symm w)∈C.source
    rw [hinv]
    exact ⟨mem_univ _,hC⟩
  obtain ⟨E,hE,hsub,hpos⟩ := exists_positive_halfspace_chart_of_euclidean Cfull w hw
  refine ⟨E,hE,?_⟩
  intro z hz
  have hzc := hsub hz
  have hzi : nativeModel.IsInteriorPoint z.val := by
    have hz' : (i.symm z).val=z := i.right_inv hzc.1
    exact hz' ▸ (i.symm z).property
  have hnot : z.val∉range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
    rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
    exact (nativeModel.isInteriorPoint_iff_not_isBoundaryPoint z.val).mp hzi
  exact iff_of_false (hpos z hz).ne' hnot

/-- Actual end/interior regularity covers EVERY point of the original full
level by halfspace charts with correct physical-boundary readout. -/
theorem exists_full_level_halfspace_chart
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p)=c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)
    (w : FullLevel U g c) :
    ∃ E : OpenPartialHomeomorph (FullLevel U g c) (EuclideanHalfSpace 4),
      w∈E.source ∧ ∀ z∈E.source, ((E z).val 0=0 ↔
        z.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P))) := by
  rcases nativeModel.isInteriorPoint_or_isBoundaryPoint w.val with hi|hb
  · exact exists_full_level_interior_halfspace_chart U g hg c w hi (hrI w hi)
  · have he : w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
      rw [← CappedBoundary.boundary_eq_ends (E := Euclidean4) U]
      exact hb
    rcases he with ⟨p,hp⟩|⟨p,hp⟩
    · have hc : g (bottom (U : Set P) p)=c := by rw [hp]; exact w.property
      obtain ⟨E,hE,hread⟩ := exists_bottom_level_halfspace_chart U g hg c p hc (hrB p hc)
      have hw : (⟨bottom (U : Set P) p,hc⟩ : FullLevel U g c)=w := Subtype.ext hp
      exact ⟨E,hw ▸ hE,hread⟩
    · have hc : g (top (U : Set P) p)=c := by rw [hp]; exact w.property
      obtain ⟨E,hE,hread⟩ := exists_top_level_halfspace_chart U g hg c p hc (hrT p hc)
      have hw : (⟨top (U : Set P) p,hc⟩ : FullLevel U g c)=w := Subtype.ext hp
      exact ⟨E,hw ▸ hE,hread⟩

variable (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ)
  (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
    ¬IsCriticalPointAt nativeModel g w.val)
  (hrB : ∀ p : P, g (bottom (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
  (hrT : ∀ p : U, g (top (U : Set P) p)=c →
    ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p)

/-- Topological four-dimensional boundary atlas on the unchanged full level.
Smooth compatibility is a separately recorded obligation, not implied by
merely choosing topological charts. -/
@[instance_reducible]
def fullLevelHalfspaceChartedSpace : ChartedSpace (EuclideanHalfSpace 4) (FullLevel U g c) where
  atlas := range (fun w => (exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose)
  chartAt w := (exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose
  mem_chart_source w := (exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose_spec.1
  chart_mem_atlas w := ⟨w,rfl⟩

/-- Under this actual atlas the level boundary is exactly the physical ends.
No smoothness or fundamental-group claim is smuggled into this identity. -/
theorem fullLevelHalfspace_isBoundaryPoint_iff (w : FullLevel U g c) :
    let _ := fullLevelHalfspaceChartedSpace U g hg c hrI hrB hrT
    (𝓡∂ 4).IsBoundaryPoint w ↔
      w.val∈range (bottom (U : Set P)) ∪ range (top (U : Set P)) := by
  let _ := fullLevelHalfspaceChartedSpace U g hg c hrI hrB hrT
  change (𝓡∂ 4).IsBoundaryPoint w ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff,frontier_range_modelWithCornersEuclideanHalfSpace]
  change (0 : ℝ)=((exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose w).val 0 ↔ _
  rw [eq_comm]
  exact (exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose_spec.2 w
    (exists_full_level_halfspace_chart U g hg c hrI hrB hrT w).choose_spec.1

end Poincare4D.ActualRegularMiddleLevelBoundary
