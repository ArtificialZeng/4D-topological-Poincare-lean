import H2FOrderedBirthsR3

noncomputable section
set_option autoImplicit false
open Set Metric Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment

namespace Poincare4D.H2F
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open NativeRelativeCriticalSwap B2S

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev ProdW := W productCapR2

private theorem product_field_has_room {x : ProdW}
    (hx : productHeightR2 x ∈ Ioo (1/8 : ℝ) (7/8)) :
    x ∈ interior productTriadR2.carrier \ closure productBoundaryR2.N := by
  have hclosed : IsClosed (productHeightR2 ⁻¹' (Iic (1/8 : ℝ) ∪ Ici (7/8 : ℝ))) :=
    (isClosed_Iic.union isClosed_Ici).preimage productBoundaryR2.smooth.continuous
  have hsub : closure productBoundaryR2.N ⊆
      productHeightR2 ⁻¹' (Iic (1/8 : ℝ) ∪ Ici (7/8 : ℝ)) := by
    apply closure_minimal _ hclosed
    intro y hy
    change productHeightR2 y < 1/8 ∨ 7/8 < productHeightR2 y at hy
    exact hy.imp le_of_lt le_of_lt
  refine ⟨?_,?_⟩
  · change x ∈ interior (univ : Set ProdW)
    rw [interior_univ]
    exact mem_univ _
  · intro hc
    rcases hsub hc with h | h
    · exact hx.1.not_ge h
    · exact hx.2.not_ge h

private theorem product_native_interior {x : ProdW}
    (hx : productHeightR2 x ∈ Ioo (0 : ℝ) 1) : nativeModel.IsInteriorPoint x := by
  change x ∈ nativeModel.interior ProdW
  rw [← ModelWithCorners.compl_boundary]
  change x ∉ ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).boundary ProdW
  rw [CappedBoundary.boundary_eq_ends productCapR2]
  rintro (⟨y,rfl⟩ | ⟨y,rfl⟩)
  · exact lt_irrefl 0 hx.1
  · exact lt_irrefl 1 hx.2

private def sphereBasis (i : Fin 5) : Sphere4 :=
  ⟨EuclideanSpace.single i (1 : ℝ), by
    rw [mem_sphere_zero_iff_norm]
    simp [EuclideanSpace.single,PiLp.norm_single]⟩

private theorem sphereBasis_ne : sphereBasis 0 ≠ sphereBasis 1 := by
  intro h
  have h0 := congrArg (fun z : Sphere4 => z.val 0) h
  norm_num [sphereBasis,EuclideanSpace.single,PiLp.single_apply] at h0

/-- NON-VACUOUS ordered native input of the B3 test. The two births are
at distinct points of the same regular level in the compact cylinder.
The second birth lies strictly between the first birth's two values. -/
theorem ordered_native_state_with_intermediate_critical_R3 :
    ∃ (T : MorseState productBoundaryR2) (p r s q : Crit T),
      Crit T = {p.val,r.val,s.val,q.val} ∧
      Index T p = 2 ∧ Index T r = 2 ∧ Index T s = 3 ∧ Index T q = 3 ∧
      T.f p < T.f r ∧ T.f r < T.f s ∧ T.f s < T.f q ∧
      Allowed T {2,3} ∧ Ordered T ∧ 1/4 < T.f p ∧ T.f q < 3/4 := by
  let t : unitInterval := ⟨1/2, by constructor <;> norm_num⟩
  let x : ProdW := productLiftR2 (sphereBasis 0,t)
  let y : ProdW := productLiftR2 (sphereBasis 1,t)
  have hxy : x ≠ y := fun h => sphereBasis_ne (congrArg (fun w : ProdW => w.val.1) h)
  have hx : productHeightR2 x = (1/2 : ℝ) := rfl
  have hy : productHeightR2 y = (1/2 : ℝ) := rfl
  have ix := product_native_interior (x := x) (by rw [hx]; constructor <;> norm_num)
  have iy := product_native_interior (x := y) (by rw [hy]; constructor <;> norm_num)
  have wx := product_field_has_room (x := x) (by rw [hx]; constructor <;> norm_num)
  have wy := product_field_has_room (x := y) (by rw [hy]; constructor <;> norm_num)
  exact ordered_two_births_R3 productSeedR2 productCrit_emptyR2 x y hxy rfl ix iy wx wy
    (a := 1/4) (b := 3/4) (by norm_num)
    (by change productHeightR2 x ∈ _; rw [hx]; constructor <;> norm_num) (by norm_num)

/-- On the actual native state pick one 2-cell, one 3-cell, and a
strictly intermediate critical point. -/
theorem native_state_with_intermediate_critical_R3 :
    ∃ (T : MorseState productBoundaryR2) (p r q : Crit T),
      Index T p = 2 ∧ Index T q = 3 ∧ T.f p < T.f r ∧ T.f r < T.f q := by
  obtain ⟨T,p,r,s,q,_,hp,_,_,hq,hpr,hrs,hsq,_,_,_,_⟩ :=
    ordered_native_state_with_intermediate_critical_R3
  exact ⟨T,p,r,q,hp,hq,hpr,hrs.trans hsq⟩

end Poincare4D.H2F
