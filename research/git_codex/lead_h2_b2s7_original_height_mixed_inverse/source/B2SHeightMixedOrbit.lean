import B2SHeightMixedDifferential

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

omit [T2Space P] in
theorem commonCenter_continuous : Continuous (commonCenter B) :=
  (C.flow.integral (X.gamma B.lower.sectionData.τ)).continuous.comp
    (continuous_const.sub continuous_id)

omit [T2Space P] in
theorem commonCenter_on_orbit (s : ℝ) : commonCenter B s ∈ range X.gamma :=
  ⟨B.cp - s + B.lower.sectionData.τ, X.orbit _ _⟩

omit [T2Space P] in
theorem commonCenter_height {s : ℝ} (hs : s ∈ Icc B.cp B.cq) :
    S.f (commonCenter B s) = s :=
  B.move_height _ ⟨B.orbit_in_V,B.lower.sectionData.section_height⟩ s hs

theorem commonCenter_eq_of_orbit {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    commonCenter B (S.f x) = x := by
  obtain ⟨v,hv⟩ := commonCenter_on_orbit B (S.f x)
  obtain ⟨u,rfl⟩ := hγ
  have hf := commonCenter_height B (Ioo_subset_Icc_self (B.height_mem hx))
  rw [← hv] at hf
  rw [← hv, (show v = u from (crossing_height_strictAnti X).injective hf)]

/-- All four transverse reads vanish on the literal crossing, with no
choice of new axial directions. -/
theorem heightMixed_and_perps_on_orbit {x : W U} (hx : x ∈ B.domain) (hγ : x ∈ range X.gamma) :
    heightMixed B x = (S.f x,0,0) ∧ commonLowerPerp B x = 0 ∧ commonUpperPerp B x = 0 := by
  have hp := lowerTube_coord_on_crossing B.lower hx.1.1 hγ
  have hq := upperTube_coord_on_crossing B.upper hx.1.2 hγ
  have hpφ := ((lowerTube_axial_iff_crossing B.lower hx.1.1).mpr hγ).2.1
  refine ⟨?_,hpφ,?_⟩
  · simp only [heightMixed, lowerMixedRead, upperMixedRead, hp, hq,
      ModelField.negPart_recombine, ModelField.posPart_recombine]
  · unfold commonUpperPerp
    rw [hq, qPerp, qArc_recombine _ _ (upperSectionDirection_norm B.upper),
      ModelField.negPart_recombine, sub_self]

theorem heightMixed_on_center {s : ℝ} (hs : s ∈ Ioo B.cp B.cq) :
    heightMixed B (commonCenter B s) = (s,0,0) := by
  calc
    heightMixed B (commonCenter B s) = (S.f (commonCenter B s),0,0) :=
      (heightMixed_and_perps_on_orbit B (B.center s hs) (commonCenter_on_orbit B s)).1
    _ = (s,0,0) := by rw [commonCenter_height B (Ioo_subset_Icc_self hs)]

omit [T2Space P] in
theorem commonPerps_smooth :
    ContMDiffOn fiveModel
      𝓘(ℝ, (EuclideanSpace ℝ (Fin (5 - (lowerChart C).k))) ×
        (EuclideanSpace ℝ (Fin (upperNativeChart C).k))) ∞
      (fun x => (commonLowerPerp B x, commonUpperPerp B x)) B.domain := by
  let d := lowerChart C
  let g := lowerDirection X B.lower.tail.T
  let A := (innerSL ℝ g).comp (ModelField.posPartL d.hk)
  let L := ModelField.posPartL d.hk - A.smulRight g
  have hL (z : Fin 5 → ℝ) : L z = lowerPerp X B.lower.tail.T z := by
    simp only [L,A,g,lowerPerp,lowerArc,sub_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, ModelField.posPartL_apply, real_inner_comm _ (lowerDirection X B.lower.tail.T)]
  have hp := L.contDiff.contMDiff.comp_contMDiffOn B.both_reads_smooth.1
  have hq := (qPerpL (upperNativeChart C).hk (upperSectionDirection B.upper)).contDiff.contMDiff
    |>.comp_contMDiffOn B.both_reads_smooth.2
  convert hp.prodMk_space hq using 1
  funext x
  exact Prod.ext (hL _).symm (qPerpL_apply _ _ _).symm

end Poincare4D.B2S
