import ColevelThreeCoreIdentity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelThreeNativeColumn
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle DifferentialGeometry.Topology.Morse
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
open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow ActualOriginalNativeThreeBoundary
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualColevelThreeBasis
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- All old native witnesses are retained; only source-column conclusions
are appended, using the actual old producer's geometric output. -/
theorem colevelThreeNativeColumnProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (htLower : t≤c-A.cut.δ) :
    colevelThreeNativeColumnProperty F A a hg p h₃ lo hi R hband B t ht := by
  let L := transportedCutLower F A.cut a
  obtain ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,
    radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,
    hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES⟩ :=
    actual_native_three_boundary P U g f₀ f₁ u v c ρ N F A.cut (upperCarrier F A) a hg
      p h₃ lo hi R hband B t ht htLower
  have hKbasis := nativePacketCore_eq_allUpperCore3 F A a p h₃ K hKpoint
  have hClass := nativePacketClass_eq_basis_single F A a p h₃ K hK hKpoint
  have hColumnNative : integralRelativeConnecting 2 L
      (colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1))=
      integralSingularHomologyMap 2 bNative integralCanonicalSphereClass :=
    (congrArg (integralRelativeConnecting 2 L) hClass).symm.trans hNativeLES
  have hColumnOld : integralRelativeConnecting 2 L
      (colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1))=
      integralSingularHomologyMap 2 bOld integralCanonicalSphereClass :=
    (congrArg (integralRelativeConnecting 2 L) hClass).symm.trans hOldLES
  exact ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,
    radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,
    hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,hKbasis,hClass,hColumnNative,hColumnOld⟩

/-- Forget only the four appended conclusions. Every original witness,
full physical trajectory and both original LES equations are retained. -/
theorem colevelThreeNativeColumnProperty_forget
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (h : colevelThreeNativeColumnProperty F A a hg p h₃ lo hi R hband B t ht) :
    nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht := by
  obtain ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,
    radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,
    hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,_hKbasis,_hClass,_hColumnNative,_hColumnOld⟩ := h
  exact ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,
    radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,
    hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES⟩

/-- Frozen unconditional geometric target; the old native producer is
called internally, and no desired successful packet is an input. -/
theorem colevelThreeNativeColumnTarget_holds : colevelThreeNativeColumnTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A a hg p h₃ lo hi R hband B t ht htLower
  exact colevelThreeNativeColumnProperty_holds F A a hg p h₃ lo hi R hband B t ht htLower

theorem colevelThreeNativeColumnForgetTarget_holds : colevelThreeNativeColumnForgetTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A a hg p h₃ lo hi R hband B t ht _htLower h
  exact colevelThreeNativeColumnProperty_forget F A a hg p h₃ lo hi R hband B t ht h

#print axioms colevelThreeNativeColumnTarget_holds
#print axioms colevelThreeNativeColumnForgetTarget_holds
end Poincare4D.ActualColevelThreeNativeColumn
