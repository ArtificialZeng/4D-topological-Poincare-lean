import MaskedFiniteChartControlTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualMaskedFiniteChartControl
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualOriginalFiniteMixedPlumbing ActualSameGMixedHitContinuation
open ActualOriginalMixedTransversality ActualMaskedCapSphereFeet

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- A true source-neighborhood formula in one fixed inverse chart, using an
OPEN mask-one room. Pointwise mask equality alone is not used as a germ. -/
theorem masked_chart_source_germ {cap : ℂ → X}
    {P : IsolatedDoublePointPacket cap sourceDisk}
    (G : CompatiblePlumbingData cap sourceDisk P) (χ : ℂ → ℝ)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (x : ℂ) (r : ℝ)
    (hroom : ∀ q∈ball (0:ℂ × ℂ) r,
      (x+q.1,q.2)∈G.Omega ×ˢ ball (0:ℂ) G.rho ∧
      G.H (x+q.1,q.2)∈c.source ∧ c (G.H (x+q.1,q.2))=q ∧
      q∈c.target ∧ c.symm q=G.H (x+q.1,q.2))
    (U : Set ℂ) (hU : IsOpen U) (hχU : ∀ z∈U,χ z=1)
    (z v : ℂ) (hz : z∈U) (hq : (z-x,v)∈ball (0:ℂ × ℂ) r) :
    maskedParallel G χ v z∈c.source ∧
    (fun y : ℂ=>c (maskedParallel G χ v y)) =ᶠ[𝓝 z]
      (fun y : ℂ=>(y-x,v)) := by
  have hvalue : ∀ y∈U,maskedParallel G χ v y=G.H (y,v) := by
    intro y hy
    change (if χ y=0 then cap y else G.H (y,χ y • v))=G.H (y,v)
    rw [hχU y hy]
    simp only [one_ne_zero,ite_false,one_smul]
  have hzroom := hroom (z-x,v) hq
  have hzsource : maskedParallel G χ v z∈c.source := by
    rw [hvalue z hz]
    simpa only [add_sub_cancel] using hzroom.2.1
  refine ⟨hzsource,?_⟩
  have hcoord : Continuous (fun y : ℂ=>(y-x,v)) :=
    (continuous_id.sub continuous_const).prodMk continuous_const
  have hn : {y : ℂ | (y-x,v)∈ball (0:ℂ × ℂ) r}∈𝓝 z :=
    hcoord.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hq)
  filter_upwards [hU.mem_nhds hz,hn] with y hy hyq
  rw [hvalue y hy]
  simpa only [add_sub_cancel] using (hroom (y-x,v) hyq).2.2.1

/-- The written first derivative is the literal ordered complex inclusion. -/
theorem masked_chart_first_fderiv (f : ℂ → ℂ × ℂ) (x z v : ℂ)
    (h : f =ᶠ[𝓝 z] fun y : ℂ=>(y-x,v)) :
    fderiv ℝ f z=ContinuousLinearMap.inl ℝ ℂ ℂ := by
  have hd : HasFDerivAt (fun y : ℂ=>(y-x,v))
      (ContinuousLinearMap.inl ℝ ℂ ℂ) z :=
    ((hasFDerivAt_id z).sub_const x).prodMk (hasFDerivAt_const v z)
  exact (hd.congr_of_eventuallyEq h).fderiv

-- Genuine written opposing-sheet smoothness in a fixed physical chart.
omit [T2Space X] [IsManifold JFour ∞ X] in
theorem written_opposing_contDiffAt (g : ℂ → X)
    (hg : ContMDiff IPlane JFour ∞ g)
    (c : PartialDiffeomorph JFour ICoord X (ℂ × ℂ) ∞)
    (y : ℂ) (hy : g y∈c.source) :
    ContDiffAt ℝ ∞ (fun z : ℂ=>c (g z)) y := by
  have hc : ContMDiffAt JFour ICoord ∞ c (g y) :=
    c.contMDiffOn.contMDiffAt (c.open_source.mem_nhds hy)
  exact (hc.comp y hg.contMDiffAt).contDiffAt

end Poincare4D.ActualMaskedFiniteChartControl
#print axioms Poincare4D.ActualMaskedFiniteChartControl.masked_chart_source_germ
#print axioms Poincare4D.ActualMaskedFiniteChartControl.masked_chart_first_fderiv
#print axioms Poincare4D.ActualMaskedFiniteChartControl.written_opposing_contDiffAt
