import OriginalOpenEdgeGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOpenEdgeWhitney
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open ActualTransverseSphereCornerChart PrescribedLocalCornerPatch
open OpenEqOnWhitneyCollar
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Only literal equality of actual derivative image planes is used. -/
theorem old_arc_line_of_range_eq (D D' : WholeWhitneyCollar.Plane →L[ℝ] VFour)
    (L : Submodule ℝ VFour) (w : VFour) (hR : D.range = D'.range)
    (h : D'.range ⊓ L = ℝ ∙ w ∧ Module.finrank ℝ (quotientSheetImage D' L) = 1) :
    D.range ⊓ L = ℝ ∙ w ∧ Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  let imageRank : Submodule ℝ VFour → ℕ := fun R => Module.finrank ℝ (L.map R.mkQ)
  have h2 : imageRank D'.range = 1 := h.2
  refine ⟨?_,(congrArg imageRank hR).trans h2⟩
  rw [hR]
  exact h.1

variable {r : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {a : NormalBall r} {γ : ℝ → CellBoundary 3} {u v : E2}

/-- All three open pieces of the actual trimmed complete edge. Join-line
premises are separately proved actual leaf outputs, discharged below. -/
theorem complete_edge_old_arc_line {η δ : ℝ} (hη : 0 < η)
    {P : IntervalBridgeRibbon O T a γ u v} {hw : η ≤ P.width}
    {K₀ K₁ : WholeWhitneyCollar.Plane → X}
    {params₀ params₁ : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane}
    {f₀ f₁ : ℝ → E2} {ν₀ ν₁ : E2}
    (J₀ : ActualTubeJoin false η O T a γ P hw K₀ params₀ f₀ ν₀)
    (J₁ : ActualTubeJoin true η O T a γ P hw K₁ params₁ f₁ ν₁)
    (E : CompleteEdgeRibbon η δ O T a γ K₀ K₁ params₀ params₁)
    (d : X) (hE : EdgeOpenIdentities E (joinExtension J₀ d)
      (extendOpen (normalRibbonStrip P.width) (fun z => (P.map z).val) d) (joinExtension J₁ d))
    (A : ℝ → X) (hA : ∀ t, normalSlice O T a (γ t) = A t)
    (hJ₀ : ∀ t, t ∈ Ioo (-η) η → JoinSheetLine J₀ d t)
    (hJ₁ : ∀ t, 1-t ∈ Ioo (-η) η → JoinSheetLine J₁ d t)
    {t : ℝ} (ht : (0,t) ∈ edgeRibbonDomain δ η) :
    let D := mfderiv planeModel (𝓡∂ 4) E.map (0,t)
    let L := originalSheetTangent O T a (γ t)
    D.range ⊓ L = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t 1) ∧
      Module.finrank ℝ (quotientSheetImage D L) = 1 := by
  have ht0 : 0 < t := by linarith [ht.2.1]
  have ht1 : t < 1 := by linarith [ht.2.2]
  by_cases hzero : t < 3*η/4
  · have hj : t ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
    have hd := hE.mfderiv_zero (show (0,t) ∈ edgeZeroOpen δ η from ⟨ht,hzero⟩)
    have hl := actual_join_old_arc_line J₀ d A hA hj (hJ₀ t hj)
    exact old_arc_line_of_range_eq _ _ _ _ (congrArg (fun D => D.range) hd) hl
  by_cases hone : 1-3*η/4 < t
  · have hj : 1-t ∈ Ioo (-η) η := ⟨by linarith,by linarith⟩
    have hd := hE.mfderiv_one (show (0,t) ∈ edgeOneOpen δ η from ⟨ht,hone⟩)
    have hl := actual_join_old_arc_line J₁ d A hA hj (hJ₁ t hj)
    exact old_arc_line_of_range_eq _ _ _ _ (congrArg (fun D => D.range) hd) hl
  · have hm : t ∈ Ioo (η/2) (1-η/2) := ⟨by linarith,by linarith⟩
    have hd := hE.mfderiv_middle (show (0,t) ∈ edgeMiddleOpen δ η from ⟨ht,hm⟩)
    have hl := actual_ribbon_old_arc_line P d A hA ⟨ht0.le,ht1.le⟩
    change (mfderiv planeModel (𝓡∂ 4) E.map (0,t)).range ⊓ _ = _ ∧ _
    rw [hd]
    exact hl

variable {s : ℝ} {Q : Opens X}
  {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {b : NormalBall s}

/-- Both ACTUAL selected complete edges retain the old arc derivative line. -/
theorem actual_complete_edges_old_arc_lines
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) :
    ∀ t, (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width →
      (let DL := mfderiv planeModel (𝓡∂ 4) E.edges.lower.map (0,t)
       let LL := originalSheetTangent O T a (γL t)
       DL.range ⊓ LL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) ∧
         Module.finrank ℝ (quotientSheetImage DL LL) = 1) ∧
      (let DU := mfderiv planeModel (𝓡∂ 4) E.edges.upper.map (0,t)
       let LU := originalSheetTangent Q S b (γR t)
       DU.range ⊓ LU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1) ∧
         Module.finrank ℝ (quotientSheetImage DU LU) = 1) := by
  intro t ht
  have hj := four_actual_join_sheet_lines O T Q S a b A E.edges.F
  exact ⟨complete_edge_old_arc_line E.edges.F.width_pos E.edges.F.zeroLower E.edges.F.oneLower
      E.edges.lower _ E.lower_open A.arcs.leftExtension E.edges.F.left_arc hj.1 hj.2.2.1 ht,
    complete_edge_old_arc_line E.edges.F.width_pos E.edges.F.zeroUpper E.edges.F.oneUpper
      E.edges.upper _ E.upper_open A.arcs.rightExtension E.edges.F.right_arc hj.2.1 hj.2.2.2 ht⟩

/-- SAME whole collar and SAME polynomial-lens source, at every trimmed
open-edge point. The omitted tiny endpoint pieces are handled separately. -/
theorem actual_whole_trimmed_edge_lines
    (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
    (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : (0,t) ∈ edgeRibbonDomain E.edges.width E.edges.F.width) :
    (let DL := mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)
     let LL := originalSheetTangent O T a (γL t)
     DL.range ⊓ LL = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) ∧
       Module.finrank ℝ (quotientSheetImage DL LL) = 1) ∧
    (let DU := mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)
     let LU := originalSheetTangent Q S b (γR t)
     DU.range ⊓ LU = ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.rightExtension t 1) ∧
       Module.finrank ℝ (quotientSheetImage DU LU) = 1) := by
  have hLmem : diam t ∈ lowerPatch E.edges.width E.edges.F.width :=
    ⟨(0,t),ht,(ribbon_sources_edge t).1⟩
  have hUmem : upper t ∈ upperPatch E.edges.width E.edges.F.width :=
    ⟨(0,t),ht,(ribbon_sources_edge t).2⟩
  have hdL := mfderiv_eq_of_open_eqOn (edge_patches_open _ _).1 W.lower hLmem
  have hdU := mfderiv_eq_of_open_eqOn (edge_patches_open _ _).2 W.upper hUmem
  have hfL := (E.edges.lower.smooth (0,t) ht).contMDiffAt
    ((edgeRibbonDomain E.edges.width E.edges.F.width).isOpen.mem_nhds ht)
  have hfU := (E.edges.upper.smooth (0,t) ht).contMDiffAt
    ((edgeRibbonDomain E.edges.width E.edges.F.width).isOpen.mem_nhds ht)
  have hRL : (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range =
      (mfderiv planeModel (𝓡∂ 4) E.edges.lower.map (0,t)).range := by
    rw [hdL,←(ribbon_sources_edge t).1]
    exact lower_source_derivative_range _ _ hfL
  have hRU : (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range =
      (mfderiv planeModel (𝓡∂ 4) E.edges.upper.map (0,t)).range := by
    rw [hdU,←(ribbon_sources_edge t).2]
    exact upper_source_derivative_range _ _ hfU
  have hl := actual_complete_edges_old_arc_lines A E t ht
  exact ⟨old_arc_line_of_range_eq _ _ _ _ hRL hl.1,
    old_arc_line_of_range_eq _ _ _ _ hRU hl.2⟩

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_whole_trimmed_edge_lines
