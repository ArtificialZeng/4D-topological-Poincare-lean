import RadialFreeFaceSource

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRadialReadNormalProduct

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualSmallNativeBeltBandShell ActualModelZeroCocoreAxis
open NormalTubeParallelTransversality FramedSphereTransport ActualOriginalParallelCollapseHomotopy
open ActualOriginalSameBandSmallNativeBelt ActualSuspensionChoiceIsotopy
open ActualTubeCorrection RelativeMarkedTrace ActualFreeFaceLevelIsotopy
open ActualFixedRoundingRadialComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Identity on every negative vector and the original positive unit angle. -/
def radialSourceHomeomorph : ActualSmoothMorseNormalProducts.NormalSphereProduct 1≃ₜOpenCore×CoreSphere :=
  (Homeomorph.setCongr (show {x : ActualSmoothMorseNormalProducts.E2 | ‖x‖<1}=Metric.ball (0:ActualSmoothMorseNormalProducts.E2) 1 from by
    ext x
    simp only [Metric.mem_ball,dist_zero_right,mem_ofPred_eq])).prodCongr cellBoundary3Sphere

theorem radialSourceHomeomorph_apply (w : NormalSphereProduct 1) :
    radialSourceHomeomorph w=radialProductSource w := rfl

theorem toIndexTwo_fields {k : ℕ} {hk : k≤5} {c' c₀ : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (h₂ : k=2) (hc : c'=c₀) :
    (ActualTubeCorrection.toIndexTwo D h₂ hc).χ=D.χ ∧
    (ActualTubeCorrection.toIndexTwo D h₂ hc).R=D.R ∧
    (ActualTubeCorrection.toIndexTwo D h₂ hc).smoothRadius=D.smoothRadius := by
  subst k
  subst c'
  exact ⟨rfl,rfl,rfl⟩

/-- True both-radius bound: the requested full tube squared radius is exactly
40δ; the actual transition inequality already places it strictly below R₁. -/
theorem actual_radial_tube_bounds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    let D:=ActualTubeCorrection.toIndexTwo (A.DI p) h₂ p.property
    let scale:=Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
    0<scale ∧ Real.sqrt (2*(A.b/4)+2*scale^2)<D.R ∧
      Real.sqrt (2*(A.b/4)+2*scale^2)<D.smoothRadius := by
  let q:=A.qI p
  let scale:=Real.sqrt (2*q.ε+q.r^2)
  have he:=q.ε_pos
  have hscale : 0<scale := by dsimp [scale];positivity
  have hsq : scale^2=2*q.ε+q.r^2 := Real.sq_sqrt (by positivity)
  have hr2 : q.r^2=A.b/4 := by
    rw [(A.ratiosI p).2.1,div_pow,Real.sq_sqrt A.positive.le]
    ring
  have hscalar : 2*(A.b/4)+2*scale^2=40*q.δ := by
    rw [hsq,(A.ratiosI p).1,hr2,(A.ratiosI p).2.2.1]
    ring
  have hR1 : 0<q.R₁ := lt_of_le_of_lt q.R₀_nonneg q.R₀_R₁
  have hsmall : Real.sqrt (2*(A.b/4)+2*scale^2)<q.R₁ := by
    rw [Real.sqrt_lt' hR1,hscalar]
    nlinarith [q.transition,sq_nonneg q.R₀]
  have hfields:=toIndexTwo_fields (A.DI p) h₂ p.property
  refine ⟨hscale,?_,?_⟩
  · rw [hfields.2.1]
    exact hsmall.trans_le (q.R₁_R₂.le.trans q.R₂_le)
  · rw [hfields.2.2]
    exact hsmall.trans_le (q.R₁_R₂.le.trans q.R₂_smooth)

/-- Generic index/value cast moves only proof indices; actual chart and every
source vector are fixed. This avoids rewriting dependent original chart data. -/
private theorem cast_radial_point {k : ℕ} {hk : k≤5} {c' c₀ : ℝ}
    (D : MorseChart 5 k hk c' fiveModel g) (h₂ : k=2) (hc : c'=c₀)
    (ε scale : ℝ) (q : ClosedCell 2) (b : ClosedCell 3) :
    (ActualTubeCorrection.toIndexTwo D h₂ hc).χ
      (recombine two_le_five (scale • q.val)
        (Real.sqrt (scale^2*‖q.val‖^2+2*ε) • b.val))=
    D.χ (recombine hk
      (scale • ((handleIndexHomeomorph k h₂ (q,b)).1.val))
      (Real.sqrt (scale^2*‖((handleIndexHomeomorph k h₂ (q,b)).1.val)‖^2+2*ε) •
        ((handleIndexHomeomorph k h₂ (q,b)).2.val))) := by
  subst k
  subst c'
  rfl

/-- Literal equality of all current radial points and the true smooth-tube
formula with SAME old χ and SAME original positive source angle. -/
theorem actual_radial_model_point
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (w : NormalSphereProduct 1) :
    let D:=ActualTubeCorrection.toIndexTwo (A.DI p) h₂ p.property
    let scale:=Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
    D.χ (recombine two_le_five (scale • w.1.val)
      (Real.sqrt (scale^2*‖w.1.val‖^2+2*(A.b/4)) • w.2.val))=
      radialOutgoingPoint F A p h₂ (radialProductSource w) := by
  let scale:=Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
  have hs : scale^2=2*(A.qI p).ε+(A.qI p).r^2 := Real.sq_sqrt (by
    have he:=(A.qI p).ε_pos
    positivity)
  have hcast:=cast_radial_point (A.DI p) h₂ p.property (A.b/4) scale
    (closedCore (radialProductSource w).1) (closedPositiveSphere (radialProductSource w).2)
  change _=radialOutgoingPoint F A p h₂ (radialProductSource w)
  refine hcast.trans ?_
  dsimp only [radialOutgoingPoint,selectedCellParameters]
  rw [hs,←(A.ratiosI p).1]
  rfl

#print axioms actual_radial_tube_bounds
#print axioms actual_radial_model_point
end Poincare4D.ActualRadialReadNormalProduct
