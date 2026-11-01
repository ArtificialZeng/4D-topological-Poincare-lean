import UnitCapSourceCore
import UnitPolarCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapIntegerInsertion
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualUnitBoundaryPolarRoom
open ActualIntegerFrequencyTwistPatch ActualIntegerGlobalInsertionSpec ActualIntegerGlobalInsertion
open ActualGlobalBoundaryTwistInsertion ClosedBoundaryTwistPatch
open ActualUnitSourcePolarCoordinates ActualUnitPolarTwistPatch

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}

omit [T2Space X] [IsManifold JFour ∞ X]

/-- Compact bottom times ALL cutoff values supplies a genuine negative strip
inside BOTH the real source inverse and real physical chart. -/
lemma actual_negative_strip
    (E : PolarRoom cap c theta0 beta a U) {m : ℤ} {bound : ℝ}
    (P : UnitPolarTwistData E m bound)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞)
    (hrectS : rectangle⊆S.source) :
    ∃ d : ℝ,0<d ∧ ∀ u∈Icc (0 : ℝ) 1,∀ v∈Icc (-d) 0,∀ l∈Icc (0 : ℝ) 1,
      (u,v)∈P.V ∩ S.source ∧
      centeredScale P.epsilon (multiInterpolate m ((u,l),v))∈E.chart.source := by
  let W : Set Plane := P.V ∩ S.source
  have hW : IsOpen W := P.open_V.inter S.open_source
  let K : Set (ℝ×ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let H : Set ((ℝ×ℝ)×ℝ) :=
    (fun p=> (p.1.1,p.2)) ⁻¹' W ∩
      (centeredScale P.epsilon ∘ multiInterpolate m) ⁻¹' E.chart.source
  have hH : IsOpen H :=
    (hW.preimage (by fun_prop)).inter
      (E.chart.open_source.preimage ((scale_smooth P.epsilon).continuous.comp
        (multi_interpolate_continuous m)))
  have hbottom : K ×ˢ ({0} : Set ℝ)⊆H := by
    rintro ⟨⟨u,l⟩,v⟩ ⟨⟨hu,_hl⟩,hv⟩
    have hv0 : v=0 := mem_singleton_iff.mp hv
    subst v
    have hq : (u,(0 : ℝ))∈rectangle := ⟨hu,⟨le_rfl,by norm_num⟩⟩
    refine ⟨⟨P.rectangle_in hq,hrectS hq⟩,?_⟩
    have hb := (P.fit _ (P.rectangle_in hq)).1
    simpa [multiInterpolate,multi_bottom,straightBaseline] using hb
  obtain ⟨_G,J,_hG,hJ,hKG,h0,hsub⟩ := generalized_tube_lemma
    (show IsCompact K from isCompact_Icc.prod isCompact_Icc) isCompact_singleton hH hbottom
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp (hJ.mem_nhds (h0 (mem_singleton 0)))
  refine ⟨d/2,by positivity,?_⟩
  intro u hu v hv l hl
  change ((u,l),v)∈H
  apply hsub
  refine ⟨hKG ⟨hu,hl⟩,hball ?_⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith [hv.1,hv.2]

/-- The radius is chosen before the COMMON open domain; the entire compact
support, rectangle and actual cut values fit together. -/
lemma actual_extension_domain
    (E : PolarRoom cap c theta0 beta a U) {m : ℤ} {bound : ℝ}
    (P : UnitPolarTwistData E m bound)
    (S : PartialDiffeomorph planeModel IPlane Plane ℂ ∞)
    (hrectS : rectangle⊆S.source) :
    ∃ eta : ℝ,0<eta ∧ ∃ V : Set Plane,
      IsOpen V ∧ rectangle⊆V ∧ sourceSupport eta⊆V ∧
      V⊆S.source ∧ V⊆P.V ∧
      ∀ q∈V,centeredScale P.epsilon (multiCut eta m q)∈E.chart.source := by
  obtain ⟨eta,heta,hstrip⟩ := actual_negative_strip E P S hrectS
  let f := centeredScale P.epsilon ∘ multiCut eta m
  let V := (P.V ∩ S.source) ∩ f ⁻¹' E.chart.source
  have hcont : Continuous f := (scale_smooth P.epsilon).continuous.comp
    (multi_cut_smooth eta m).continuous
  have hV : IsOpen V := (P.open_V.inter S.open_source).inter
    (E.chart.open_source.preimage hcont)
  have hrect : rectangle⊆V := by
    intro q hq
    refine ⟨⟨P.rectangle_in hq,hrectS hq⟩,?_⟩
    change centeredScale P.epsilon (multiCut eta m q)∈E.chart.source
    rw [multi_cut_positive heta m q hq.2.1]
    exact (P.fit q (P.rectangle_in hq)).2
  have hsupport : sourceSupport eta⊆V := by
    intro q hq
    by_cases hv : 0≤q.2
    · exact hrect ⟨⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,
        ⟨hv,by linarith [hq.2.2]⟩⟩
    · have hu : q.1∈Icc (0 : ℝ) 1 := ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
      have hv0 : q.2∈Icc (-eta) 0 := ⟨hq.2.1,le_of_not_ge hv⟩
      exact hstrip q.1 hu q.2 hv0 (negativeCutoff eta q.2) (negativeCutoff_bounds eta q.2)
  exact ⟨eta,heta,V,hV,hrect,hsupport,fun _ hq=>hq.1.2,
    fun _ hq=>hq.1.1,fun _ hq=>hq.2⟩
end Poincare4D.ActualUnitCapIntegerInsertion
#print axioms Poincare4D.ActualUnitCapIntegerInsertion.actual_extension_domain
