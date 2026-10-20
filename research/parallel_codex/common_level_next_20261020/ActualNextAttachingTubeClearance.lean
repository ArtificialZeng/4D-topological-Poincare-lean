import ActualCircleNormalValue

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualCommonLevelNext
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport NormalTubeParallelTransversality ActualTubeParallelAmbientIsotopy
open ActualIndexTwoAttachingTubeClearance ActualNormalTubeObstacleAvoidance

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g} {a b c₂ cQ : ℝ}
  {R : RegularBand U g a b}
  (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
  (h₂ : c₂+(handleRadius D₂)^2/2 ∈ Icc a b)
  (Dq : MorseChart 5 2 two_le_five cQ fiveModel g)
  (hq : cQ-handleHeight Dq ∈ Icc a b)
  (B : SmoothTransportFamily U g hg a b R)

/-- The actual earlier belt, transported to the NEXT handle's original
attaching level and then moved by the proved ambient endpoint. -/
def movedBeltAtNext (a' : NormalBall (handleRadius D₂)) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    CellBoundary 3 → FullLevel U g (cQ-handleHeight Dq) := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  exact fun u => actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1
    (bandBeltSphere D₂ h₂ B _ hq u)

/-- SAME original q chart and SAME q attaching energy. One actual arbitrarily
small ambient move clears q's ENTIRE original S1; compactness then produces
one independent normal radius clearing the entire CLOSED B3 subball times S1.
Neither desired avoidance, radius, compact obstacle nor curve smoothness is
input. This is the preparation for, not a claim of, critical-level transport. -/
theorem exists_actual_next_attaching_tube_clearance {ε : ℝ} (hε : 0 < ε) :
    let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
    ∃ a' : NormalBall (handleRadius D₂),
      ‖a'.val‖ < ε ∧ ‖a'.val‖ < handleRadius D₂/4 ∧
      (∀u, movedBeltAtNext D₂ h₂ Dq hq B a' u =
        actualBandParallelBeltSphere D₂ h₂ B _ hq a' u) ∧
      IsCompact (range (movedBeltAtNext D₂ h₂ Dq hq B a')) ∧
      Disjoint (range (movedBeltAtNext D₂ h₂ Dq hq B a'))
        (range (attachingSphereAt Dq)) ∧
      ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ∃ hρr : ρ ≤ handleRadius Dq,
        ρ < handleRadius Dq ∧ IsOpen (AttachingRestrictedTarget Dq ρ) ∧
        (∀v, (attachingRestrictedProduct Dq hρr (⟨0,by simpa using hρ⟩,v)).val =
          attachingSphereAt Dq v) ∧
        (∀w : AttachingTubeDomain Dq, ‖w.1.val‖ ≤ ρ →
          attachingTubeMap Dq w ∉ range (movedBeltAtNext D₂ h₂ Dq hq B a')) ∧
        ∀z : AttachingRestrictedTarget Dq ρ,
          z.val ∉ range (movedBeltAtNext D₂ h₂ Dq hq B a') := by
  let _ := bandLevelChartedSpace R hg (cQ-handleHeight Dq) hq
  let _ := bandLevelChartedSpace R hg (c₂+(handleRadius D₂)^2/2) h₂
  have hf : ContMDiff 𝓘(ℝ,E1) (𝓡∂ 4) ∞ (attachingSphereAt Dq) :=
    actual_indexTwo_attachingCircle_smooth U g hg Dq
      (bandInteriorRegular R _ hq) (bandBottomRegular R _ hq) (bandTopRegular R _ hq)
  let O := transportedTubeOpen (B.maps _ h₂ _ hq) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ h₂ B _ hq
  obtain ⟨a',ha',har,havoid⟩ := exists_small_circle_avoiding_normal_slice
    O T (attachingSphereAt Dq) hf (beltNormalRadius_pos D₂) hε
  have hend (u) : movedBeltAtNext D₂ h₂ Dq hq B a' u =
      actualBandParallelBeltSphere D₂ h₂ B _ hq a' u :=
    actualBandAmbientBelt_endpoint D₂ h₂ B _ hq a' har u
  have hmove : movedBeltAtNext D₂ h₂ Dq hq B a' = normalSlice O T a' := funext hend
  have hdis : Disjoint (range (movedBeltAtNext D₂ h₂ Dq hq B a'))
      (range (attachingSphereAt Dq)) := by rw [hmove]; exact havoid
  have hmcont : Continuous (movedBeltAtNext D₂ h₂ Dq hq B a') := by
    change Continuous (fun u => actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1
      (bandBeltSphere D₂ h₂ B _ hq u))
    exact (actualBandAmbientBeltDiffeomorph D₂ h₂ B _ hq a' 1).continuous.comp
      (bandBeltSphere_smooth D₂ h₂ B _ hq).continuous
  have hcompact := isCompact_range hmcont
  let K := range (movedBeltAtNext D₂ h₂ Dq hq B a')
  have hT : Continuous (attachingTubeMap Dq) :=
    continuous_subtype_val.comp (attachingTubeHomeomorph Dq).continuous
  have hzero (v : CellBoundary 2) :
      attachingTubeMap Dq (⟨0,by simpa using beltNormalRadius_pos Dq⟩,v) ∉ K := by
    rw [attachingTube_zero_section]
    exact fun hz => disjoint_left.mp hdis hz ⟨v,rfl⟩
  obtain ⟨ρ,hρ,hρr,hthick⟩ := exists_uniform_normal_radius
    (beltNormalRadius_pos Dq) (attachingTubeMap Dq) hT K hcompact.isClosed hzero
  have hhalf : 0 < ρ/2 := half_pos hρ
  have hhalfle : ρ/2 ≤ handleRadius Dq := (half_le_self hρ.le).trans hρr
  have hhalflt : ρ/2 < handleRadius Dq := (half_lt_self hρ).trans_le hρr
  refine ⟨a',ha',har,hend,hcompact,hdis,ρ/2,hhalf,hhalfle,hhalflt,
    isOpen_attachingRestrictedTarget Dq (ρ/2),
    attachingRestrictedProduct_zero Dq hhalf hhalfle,?_,?_⟩
  · rintro ⟨w,v⟩ hw
    exact hthick w (hw.trans (half_le_self hρ.le)) v
  · intro z
    obtain ⟨w,rfl⟩ := (attachingRestrictedProduct Dq hhalfle).surjective z
    exact hthick (smallNormalInclusion hhalfle w).1
      (w.1.property.le.trans (half_le_self hρ.le)) w.2

end Poincare4D.ActualCommonLevelNext
