import WholeMiddleEdgeGeometry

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

/-- Actual derivative range transport from a PROVED along-source germ. -/
theorem actual_collar_range_of_germ
    (e : WholeWhitneyCollar.Plane ≃ₜ WholeWhitneyCollar.Plane)
    (hs : ContDiff ℝ ∞ (e : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (hi : ContDiff ℝ ∞ (e.symm : WholeWhitneyCollar.Plane → WholeWhitneyCollar.Plane))
    (C J : WholeWhitneyCollar.Plane → X) (t : ℝ)
    (hC : ContMDiffAt planeModel (𝓡∂ 4) ∞ C (e (0,t)))
    (he : (C ∘ e) =ᶠ[𝓝 (0,t)] J) :
    (mfderiv planeModel (𝓡∂ 4) C (e (0,t))).range =
      (mfderiv planeModel (𝓡∂ 4) J (0,t)).range := by
  have hr : (mfderiv planeModel (𝓡∂ 4) (C ∘ e) (0,t)).range =
      (mfderiv planeModel (𝓡∂ 4) C (e (0,t))).range := by
    have h := source_homeo_derivative_range e.symm hi hs C (e (0,t)) hC
    have hpoint : mfderiv planeModel (𝓡∂ 4) (C ∘ e) (e.symm (e (0,t))) =
        mfderiv planeModel (𝓡∂ 4) (C ∘ e) (0,t) :=
      mfderiv_congr_point (e.symm_apply_apply (0,t))
    exact (congrArg (fun D => D.range) hpoint).symm.trans h

  have hd : mfderiv planeModel (𝓡∂ 4) (C ∘ e) (0,t) =
      mfderiv planeModel (𝓡∂ 4) J (0,t) := he.mfderiv_eq
  exact hr.symm.trans (congrArg (fun D => D.range) hd)

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}

/-- Both literal original lens edges lie in this SAME actual collar's open
neighborhood, with no compactness or successful collar premise added. -/
theorem actual_whole_edges_mem (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    diam t ∈ W.collar.neighborhood ∧ upper t ∈ W.collar.neighborhood := by
  rw [W.neighborhood_eq]
  by_cases h0 : t < E.edges.F.width/8
  · have h := corner_edge_zero ht h0
    exact ⟨Or.inl (Or.inl h.1),Or.inl (Or.inl h.2)⟩
  by_cases h1 : 1-t < E.edges.F.width/8
  · have h := corner_edge_one ht h1
    exact ⟨Or.inl (Or.inr h.1),Or.inl (Or.inr h.2)⟩
  · have h := middle_edges_in_patches E.edges.width_pos E.edges.F.width_pos
      (le_of_not_gt h0) (le_of_not_gt h1)
    exact ⟨Or.inr (Or.inl h.1),Or.inr (Or.inr h.2)⟩

theorem actual_whole_edges_smooth (W : OpenWholeCollar O T Q S a b E)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ContMDiffAt planeModel (𝓡∂ 4) ∞ W.collar.map (diam t) ∧
    ContMDiffAt planeModel (𝓡∂ 4) ∞ W.collar.map (upper t) := by
  have h := actual_whole_edges_mem W ht
  exact ⟨(W.collar.smooth _ h.1).contMDiffAt (W.collar.open_neighborhood.mem_nhds h.1),
    (W.collar.smooth _ h.2).contMDiffAt (W.collar.open_neighborhood.mem_nhds h.2)⟩

/-- Exact lower-lens range for any actually proved corner-join germ. -/
theorem actual_lower_collar_range_of_germ
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (J : WholeWhitneyCollar.Plane → X)
    (he : (W.collar.map ∘ lowerRibbonSource) =ᶠ[𝓝 (0,t)] J) :
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range =
      (mfderiv planeModel (𝓡∂ 4) J (0,t)).range := by
  have hc := (actual_whole_edges_smooth W ht).1
  rw [←(ribbon_sources_edge t).1] at hc ⊢
  exact actual_collar_range_of_germ lowerRibbonSource ribbon_sources_smooth.1
    ribbon_sources_smooth.2.1 W.collar.map J t hc he

/-- Exact upper-lens range; it retains the original curved upper source. -/
theorem actual_upper_collar_range_of_germ
    (W : OpenWholeCollar O T Q S a b E) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (J : WholeWhitneyCollar.Plane → X)
    (he : (W.collar.map ∘ upperRibbonSource) =ᶠ[𝓝 (0,t)] J) :
    (mfderiv planeModel (𝓡∂ 4) W.collar.map (upper t)).range =
      (mfderiv planeModel (𝓡∂ 4) J (0,t)).range := by
  have hc := (actual_whole_edges_smooth W ht).2
  rw [←(ribbon_sources_edge t).2] at hc ⊢
  exact actual_collar_range_of_germ upperRibbonSource ribbon_sources_smooth.2.2.1
    ribbon_sources_smooth.2.2.2 W.collar.map J t hc he

end Poincare4D.ActualOpenEdgeWhitney
#print axioms Poincare4D.ActualOpenEdgeWhitney.actual_lower_collar_range_of_germ
