import HTP2CenterCoordinates
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap Classical
namespace Poincare4D.H1.Handle
open DifferentialGeometry.Topology DifferentialGeometry.Manifold
variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] {U : Opens P}
variable {D Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Restrict ordinary normal coordinates with image in U to the open base U itself. -/
def htp2_coordinates_subtype (u0 : U) (c : D → P)
    (C : HTP2NormalCoordinates (Z:=Z) 𝓘(ℝ,Poincare4D.Euclidean4) c (U : Set P)) :
    HTP2NormalCoordinates (Z:=Z) 𝓘(ℝ,Poincare4D.Euclidean4)
      ((openSubtypePartialDiffeomorph 𝓘(ℝ,Poincare4D.Euclidean4) U ⟨u0⟩).symm ∘ c) univ := by
  let e := openSubtypePartialDiffeomorph 𝓘(ℝ,Poincare4D.Euclidean4) U ⟨u0⟩
  have htarget {p : P} (hp : p ∈ U) : p ∈ e.target := by
    rw [openSubtypePartialDiffeomorph_target]; exact hp
  let chart : D × Z → U := e.symm ∘ C.chart
  let inv : U → D × Z := C.inv ∘ Subtype.val
  have hpi (q : D × Z) (hq : q ∈ C.source) : (chart q : P) = C.chart q :=
    e.right_inv (htarget (C.support ⟨q,hq,rfl⟩))
  have hmaps : MapsTo (Subtype.val : U → P) (chart '' C.source) (C.chart '' C.source) := by
    rintro u ⟨q,hq,rfl⟩
    rw [hpi q hq]
    exact ⟨q,hq,rfl⟩
  refine {
    source := C.source
    open_source := C.open_source
    zero_mem := C.zero_mem
    chart := chart
    smooth := e.contMDiffOn_invFun.comp C.smooth (fun q hq => htarget (C.support ⟨q,hq,rfl⟩))
    open_image := ?_
    inv := inv
    inv_smooth := C.inv_smooth.comp (contMDiff_subtype_val (U:=U)).contMDiffOn hmaps
    left_inv := ?_
    core := ?_
    support := subset_univ _ }
  · change IsOpen ((e.symm ∘ C.chart) '' C.source)
    rw [image_comp]
    exact e.symm.toOpenPartialHomeomorph.isOpen_image_of_subset_source C.open_image
      (fun p hp => htarget (C.support hp))
  · intro q hq
    change C.inv (chart q : P) = q
    rw [hpi q hq]
    exact C.left_inv q hq
  · intro x hx
    change e.symm (C.chart (x,0)) = e.symm (c x)
    rw [C.core x hx]
end Poincare4D.H1.Handle
