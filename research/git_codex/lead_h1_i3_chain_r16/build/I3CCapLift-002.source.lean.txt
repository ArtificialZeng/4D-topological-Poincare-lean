import I3CDoubleField

noncomputable section
set_option linter.unusedSectionVars false
open Set Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.H1.Handle.I3MarkedAmbient
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def clampHeight (t : ℝ) : unitInterval :=
  ⟨max 0 (min t 1),le_max_left ..,max_le_iff.mpr ⟨by norm_num,min_le_right ..⟩⟩

theorem clampHeight_val {t : ℝ} (ht : t ∈ Icc 0 1) : (clampHeight t).val = t := by
  change max 0 (min t 1) = t
  rw [min_eq_left ht.2,max_eq_right ht.1]

private def lineCoordinate : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toLinearMap).comp
    (LinearMap.pi (fun _ : Fin 1 => LinearMap.id))).toContinuousLinearMap

theorem smooth_clamped_height
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    {f : M → ℝ} {S : Set M} (h : ContMDiffOn I 𝓘(ℝ) ∞ f S)
    (hm : MapsTo f S (Icc 0 1)) :
    ContMDiffOn I (𝓡∂ 1) ∞ (clampHeight ∘ f) S := by
  have hcont : Continuous clampHeight :=
    (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
  intro x hx
  apply contMDiffWithinAt_iff_target.mpr
  refine ⟨(hcont.comp_continuousOn h.continuousOn) x hx,?_⟩
  let u := clampHeight (f x)
  have eq0 (y : M) (hy : y ∈ S) : (clampHeight (f y)).val = f y := clampHeight_val (hm hy)
  by_cases hu : u.val < 1
  · have hc : EqOn (↑(extChartAt (𝓡∂ 1) u) ∘ (clampHeight ∘ f)) (lineCoordinate ∘ f) S := by
      intro y hy
      change extChartAt (𝓡∂ 1) u (clampHeight (f y)) = lineCoordinate (f y)
      rw [extChartAt,Icc_chartedSpaceChartAt_of_le_top hu]
      change WithLp.toLp 2 (fun _ : Fin 1 => (clampHeight (f y)).val - 0) =
        WithLp.toLp 2 (fun _ : Fin 1 => f y)
      rw [eq0 y hy,sub_zero]
    exact ((lineCoordinate.contDiff.contMDiff.comp_contMDiffOn h).congr hc) x hx
  · have hc : EqOn (↑(extChartAt (𝓡∂ 1) u) ∘ (clampHeight ∘ f)) (lineCoordinate ∘ fun y => 1-f y) S := by
      intro y hy
      change extChartAt (𝓡∂ 1) u (clampHeight (f y)) = lineCoordinate (1-f y)
      rw [extChartAt,Icc_chartedSpaceChartAt_of_top_le (le_of_not_gt hu)]
      change WithLp.toLp 2 (fun _ : Fin 1 => 1-(clampHeight (f y)).val) =
        WithLp.toLp 2 (fun _ : Fin 1 => 1-f y)
      rw [eq0 y hy]
    exact ((lineCoordinate.contDiff.contMDiff.comp_contMDiffOn
      (contMDiffOn_const.sub h)).congr hc) x hx

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}

def liftToCap (w₀ : W U) (y : P × ℝ) : W U :=
  (openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w₀⟩).symm
    (y.1,clampHeight y.2)

theorem capInProduct_liftToCap (w₀ : W U) {y : P × ℝ}
    (hy : y ∈ range (capInProduct (U := U))) : capInProduct (liftToCap w₀ y) = y := by
  obtain ⟨w,rfl⟩ := hy
  have he : ((capInProduct w).1,clampHeight (capInProduct w).2) = w.val := by
    refine Prod.ext ?_ ?_
    · rfl
    · exact Subtype.ext (clampHeight_val w.val.2.property)
  have hh : liftToCap w₀ (capInProduct w) = w := by
    unfold liftToCap
    rw [he,openSubtypePartialDiffeomorph_symm_apply nativeModel (CappedBoundary.cappedOpen U)
      ⟨w₀⟩ w.property]
    rfl
  rw [hh]

theorem interior_in_range_cap {y : P × ℝ} (hy : y.2 ∈ Ioo 0 1) :
    y ∈ range (capInProduct (U := U)) := by
  exact ⟨⟨(y.1,⟨y.2,hy.1.le,hy.2.le⟩),Or.inl hy.2⟩,Prod.ext rfl rfl⟩

/-- Smooth reads in the two-sided product lift through the literal capped
subspace wherever their values are in it, including at a cap point. -/
theorem liftToCap_smoothOn
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}
    (w₀ : W U) {f : M → P × ℝ} {S : Set M}
    (hf : ContMDiffOn I productModel ∞ f S)
    (hF : MapsTo f S (range (capInProduct (U := U)))) :
    ContMDiffOn I nativeModel ∞ (liftToCap w₀ ∘ f) S := by
  let e := openSubtypePartialDiffeomorph nativeModel (CappedBoundary.cappedOpen U) ⟨w₀⟩
  let g (t : M) := ((f t).1,clampHeight (f t).2)
  have hG : ContMDiffOn I nativeModel ∞ g S := by
    have hfst : ContMDiffOn I 𝓘(ℝ, Euclidean4) ∞ (Prod.fst ∘ f) S :=
      contMDiff_fst.comp_contMDiffOn hf
    have hsnd : ContMDiffOn I 𝓘(ℝ) ∞ (Prod.snd ∘ f) S :=
      contMDiff_snd.comp_contMDiffOn hf
    refine hfst.prodMk (smooth_clamped_height hsnd ?_)
    intro x hx
    obtain ⟨w, hw⟩ := hF hx
    change (f x).2 ∈ Icc 0 1
    rw [← hw]
    exact w.val.2.property
  exact e.symm.contMDiffOn_toFun.comp hG (by
    intro x hx
    obtain ⟨w,he⟩ := hF hx
    change g x ∈ e.target
    rw [openSubtypePartialDiffeomorph_target]
    change ((f x).1,clampHeight (f x).2) ∈ (CappedBoundary.cappedOpen U : Set (P × unitInterval))
    rw [← he]
    have heq : ((capInProduct w).1,clampHeight (capInProduct w).2) = w.val :=
      Prod.ext rfl (Subtype.ext (clampHeight_val w.val.2.property))
    exact heq.symm ▸ w.property)

end Poincare4D.H1.Handle.I3MarkedAmbient
