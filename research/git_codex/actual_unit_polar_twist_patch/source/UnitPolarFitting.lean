import UnitPolarCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitPolarTwistPatch
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualUnitBoundaryPolarRoom ActualIntegerFrequencyTwistPatch ActualImmersionSelfPairs

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

/- Context-free compact-model fitting in SAME E. A genuine baseline sample
forces the returned epsilon below BOTH requested bounds. No star-shaped
chart source or unsupported arbitrary rescaling of a fit is used. -/
omit [T2Space X] [IsManifold JFour ∞ X] in
lemma exists_actual_fit (E : PolarRoom cap c theta0 beta a U) (m : ℤ)
    (bound : ℝ) (hb : 0<bound) :
    ∃ epsilon : ℝ,0<epsilon ∧ epsilon<bound ∧ epsilon<1/4 ∧
      ∃ V : Set Plane,IsOpen V ∧ ClosedBoundaryTwistPatch.rectangle⊆V ∧
        ∀ q∈V,centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)∈E.chart.source ∧
          centeredScale epsilon (multiPatch m q)∈E.chart.source := by
  let H : Set Four := E.chart.source ∩ {q | |q 2|<min bound (1/4)}
  have hH : IsOpen H := E.chart.open_source.inter
    (isOpen_lt (by fun_prop) continuous_const)
  have h0 : ActualNativeTwistRoom.center∈H := by
    refine ⟨E.center_source,?_⟩
    change |(0 : ℝ)|<min bound (1/4)
    rw [abs_zero]
    exact lt_min hb (by norm_num)
  obtain ⟨epsilon,he,V,hV,hRect,hfit⟩ :=
    ActualIntegerGlobalInsertion.multi_compact_fitting m (1/2) H hH h0
  have hsample : ((1/2 : ℝ),1)∈ClosedBoundaryTwistPatch.rectangle := by
    norm_num [ClosedBoundaryTwistPatch.rectangle]
  have hbound := (hfit ((1/2 : ℝ),1) (hRect hsample)).1.2
  change |epsilon*1|<min bound (1/4) at hbound
  rw [mul_one,abs_of_pos he] at hbound
  refine ⟨epsilon,he,(lt_min_iff.mp hbound).1,(lt_min_iff.mp hbound).2,V,hV,hRect,?_⟩
  intro q hq
  constructor
  · rw [scale_eq_affine]
    exact (hfit q hq).1.1
  · rw [scale_eq_affine]
    exact (hfit q hq).2.1

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma actual_patch_smooth (E : PolarRoom cap c theta0 beta a U) (epsilon : ℝ) (m : ℤ)
    (V : Set Plane)
    (hfit : ∀ q∈V,centeredScale epsilon (multiPatch m q)∈E.chart.source) :
    ContMDiffOn planeModel JFour ∞ (physicalPatch E epsilon m) V := by
  exact E.chart.contMDiffOn.comp
    (((scale_smooth epsilon).comp (multi_smooth m)).contMDiff.contMDiffOn) hfit

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma actual_baseline_smooth (E : PolarRoom cap c theta0 beta a U) (epsilon : ℝ)
    (V : Set Plane)
    (hfit : ∀ q∈V,centeredScale epsilon (ClosedBoundaryTwistPatch.straightBaseline q)∈E.chart.source) :
    ContMDiffOn planeModel JFour ∞ (physicalBaseline E epsilon) V := by
  exact E.chart.contMDiffOn.comp
    (((scale_smooth epsilon).comp ActualNativeTwistFitting.baseline_smooth).contMDiff.contMDiffOn) hfit

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma actual_patch_injective (E : PolarRoom cap c theta0 beta a U)
    {epsilon : ℝ} (he : 0<epsilon) (m : ℤ)
    (hfit : ∀ q∈ClosedBoundaryTwistPatch.rectangle,
      centeredScale epsilon (multiPatch m q)∈E.chart.source) :
    InjOn (physicalPatch E epsilon m) ClosedBoundaryTwistPatch.rectangle := by
  intro q hq p hp heq
  have hc := E.chart.toOpenPartialHomeomorph.injOn (hfit q hq) (hfit p hp) heq
  exact multi_injOn m hq.2.1 hp.2.1 (scale_injective he hc)

omit [IsManifold JFour ∞ X] in
lemma actual_patch_embedding (E : PolarRoom cap c theta0 beta a U)
    {epsilon : ℝ} (he : 0<epsilon) (m : ℤ) (V : Set Plane)
    (hRect : ClosedBoundaryTwistPatch.rectangle⊆V)
    (hfit : ∀ q∈V,centeredScale epsilon (multiPatch m q)∈E.chart.source) :
    IsEmbedding (fun q : ClosedBoundaryTwistPatch.rectangle => physicalPatch E epsilon m q) := by
  have hk : IsCompact ClosedBoundaryTwistPatch.rectangle := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace ClosedBoundaryTwistPatch.rectangle := isCompact_iff_compactSpace.mp hk
  have hc : Continuous (fun q : ClosedBoundaryTwistPatch.rectangle => physicalPatch E epsilon m q) :=
    (actual_patch_smooth E epsilon m V hfit).continuousOn.comp_continuous continuous_subtype_val
      (fun q => hRect q.property)
  exact (hc.isClosedEmbedding (fun q p h => Subtype.ext
    (actual_patch_injective E he m (fun z hz => hfit z (hRect hz)) q.property p.property h))).isEmbedding
end Poincare4D.ActualUnitPolarTwistPatch
#print axioms Poincare4D.ActualUnitPolarTwistPatch.exists_actual_fit
#print axioms Poincare4D.ActualUnitPolarTwistPatch.actual_patch_embedding
