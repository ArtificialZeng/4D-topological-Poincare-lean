import RadialReadNormalProductTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Filter Topology TopologicalSpace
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
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ρ : ℝ} {N : Set (CappedCylinder (U:Set P))}

private theorem handle_index_snd_norm (k : ℕ) (h : k=2) (x : StandardHandle 2 3) :
    ‖((handleIndexHomeomorph k h x).2 : EuclideanSpace ℝ (Fin (5-k)))‖=‖x.2.val‖ := by
  subst k
  rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
private theorem selected_positive_norm (F : JointFamily U g f₀ f₁ u v N)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (q : ClosedCell 2) (b : CoreSphere) :
    ‖((selectedCellParameters F p h₂ (q,closedPositiveSphere b)).2 :
      EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))‖=1 := by
  exact (handle_index_snd_norm (F.interior.k p.val) h₂ (q,closedPositiveSphere b)).trans
    (mem_sphere_zero_iff_norm.mp b.property)

/-- The actual all-cell pasting supplier is used for every original negative
coordinate, including the entire closed normal disk. Its proof uses the true
normalized negative cap coordinates and the original cut scalar cancellation. -/
theorem radial_choice_selected_point
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hdata : fixedRoundingRadialData F A S p T)
    (hsource : ∀z : A.cut.adjunction,actualChoice S T 0 (a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val)
    (q : ClosedCell 2) (b : CoreSphere) :
    let x:=selectedCellParameters F p h₂ (q,closedPositiveSphere b)
    actualChoice S T 0 (upperSelectedPoint A.cut a p h₂ (q,closedPositiveSphere b)).val=
      (A.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) • x.1.val)
        (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*‖x.1.val‖^2+2*(A.qI p).ε) • x.2.val)) := by
  let x:=selectedCellParameters F p h₂ (q,closedPositiveSphere b)
  have hx : x∈cutFreeFace F c p := selected_positive_norm F p h₂ q b
  have hu : A.cut.unionHomeomorph hg.continuous
      (selectedPoint A.cut p h₂ (q,closedPositiveSphere b))=
      (⟨A.cut.allCellMap ⟨.inl p,x⟩,Or.inr ⟨⟨.inl p,x⟩,rfl⟩⟩ :
        (A.cut.lowerSet∪range A.cut.allCellMap:Set (CappedCylinder (U:Set P)))) := by
    apply Subtype.ext
    exact A.cut.unionHomeomorph_cell hg.continuous ⟨.inl p,x⟩
  have hp := (pasting_free_face_point A p x hx).2
  change actualChoice S T 0 (a (selectedPoint A.cut p h₂ (q,closedPositiveSphere b))).val=_
  rw [hsource,hu,hp]
  exact hdata.2.2.2.1 x hx

/-- Literal forward map of the full new open normal product. -/
theorem radial_choice_product_point
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hdata : fixedRoundingRadialData F A S p T)
    (hsource : ∀z : A.cut.adjunction,actualChoice S T 0 (a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val)
    (w : OpenCore×CoreSphere) :
    actualChoice S T 0 (upperSelectedPoint A.cut a p h₂
      (closedCore w.1,closedPositiveSphere w.2)).val=radialOutgoingPoint F A p h₂ w :=
  radial_choice_selected_point F A hg S T a p h₂ hdata hsource (closedCore w.1) w.2

/-- Exact witness-preserving forget projection back to the previous source
property; no witness is chosen again and no old field is discarded. -/
theorem radialReadNormalProductSource_forget
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (h : radialReadNormalProductSourceProperty F A S a hg p h₂) :
    fixedRoundingRadialSourceProperty F A S a hg.continuous p h₂ := by
  rcases h with ⟨T,hdata,hsource,_⟩
  exact ⟨T,hdata,hsource⟩

#print axioms radial_choice_selected_point
#print axioms radialReadNormalProductSource_forget
end Poincare4D.ActualRadialReadNormalProduct
