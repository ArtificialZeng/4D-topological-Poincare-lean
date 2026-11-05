import ColevelThreeNativeColumnCore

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
/-- Actual SAME-A interior C3 column with ENTIRE original native packet. -/
theorem actual_colevel_three_native_column : colevelThreeNativeColumnTarget :=
  colevelThreeNativeColumnTarget_holds

theorem actual_colevel_three_native_column_forget : colevelThreeNativeColumnForgetTarget :=
  colevelThreeNativeColumnForgetTarget_holds

/-- Full output property literal, including every original witness and formula. -/
theorem actual_colevel_three_native_column_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ρ : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (_htLower : t≤c-A.cut.δ),
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let oldLevel := g p.val.val-handleHeight D₃
  let L := transportedCutLower F A.cut a
  let _ := bandLevelChartedSpace R hg oldLevel hband
  let _ := bandLevelChartedSpace R hg t ht
  oldLevel≤c-A.cut.δ ∧
  ∃ K : C(CoreDisk,upperCarrier F A),
    (∀q, K q=a (A.cut.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩)) ∧
    ∃ hK : MapsTo K coreBoundary L,
    ∃ ℓ : C(A.cut.lowerSet,L),
      (∀x, (ℓ x).val=a (A.cut.lowerCopy x)) ∧
      ∃ n : C(CoreSphere,A.cut.lowerSet),
        (∀z, (n z).val=(originalAttachingFamily D₃ hband B t ht z).val) ∧
        (∀z, g (n z).val=t) ∧
        ∃ bOld bNative : C(CoreSphere,L),
          (∀z, bOld z=ℓ (oldBoundaryMap F A.cut p h₃ z)) ∧
          (∀z, bNative z=ℓ (n z)) ∧
          ∃ radialH : ((singularPairRestriction K hK).comp
            (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))).Homotopy bOld,
            (∀s z, radialH (s,z)=ℓ (actualBoundaryRadialHomotopy F A.cut p h₃ (s,z))) ∧
            ∃ hgap : ∀s : unitInterval,gapLevel oldLevel t s∈Icc lo hi,
            ∃ trajectory : C(unitInterval×CoreSphere,A.cut.lowerSet),
              (∀z, trajectory (0,z)=oldBoundaryMap F A.cut p h₃ z) ∧
              (∀z, trajectory (1,z)=n z) ∧
              (∀s z, (trajectory (s,z)).val=
                B.dynamics.flow (actualAttaching D₃ z).val (gapTime oldLevel t s)) ∧
              (∀s z,
                let _ := bandLevelChartedSpace R hg (gapLevel oldLevel t s) (hgap s)
                (trajectory (s,z)).val=
                  (B.maps oldLevel hband (gapLevel oldLevel t s) (hgap s)
                    (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val) ∧
              (∀s z, g (trajectory (s,z)).val=gapLevel oldLevel t s) ∧
              (∀s z,
                ((trajectory (s,z)).val∈range (bottom (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (bottom (U:Set P))) ∧
                ((trajectory (s,z)).val∈range (top (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (top (U:Set P)))) ∧
              ∃ transportedH : bOld.Homotopy bNative,
                (∀s z, transportedH (s,z)=ℓ (trajectory (s,z))) ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bOld integralCanonicalSphereClass ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bNative integralCanonicalSphereClass ∧
                K=allUpperCore3 F A a ⟨.inl p,h₃⟩ ∧
                integralRelativeHomologyMap 3 K hK coreFundamentalClass=
                  colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1) ∧
                integralRelativeConnecting 2 L
                  (colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1))=
                  integralSingularHomologyMap 2 bNative integralCanonicalSphereClass ∧
                integralRelativeConnecting 2 L
                  (colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1))=
                  integralSingularHomologyMap 2 bOld integralCanonicalSphereClass := actual_colevel_three_native_column

/-- Entire specialized old output body after forgetting only the additions. -/
theorem actual_colevel_three_native_column_forget_literal :
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ρ : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (_htLower : t≤c-A.cut.δ),
    colevelThreeNativeColumnProperty F A a hg p h₃ lo hi R hband B t ht →
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let oldLevel := g p.val.val-handleHeight D₃
  let L := transportedCutLower F A.cut a
  let _ := bandLevelChartedSpace R hg oldLevel hband
  let _ := bandLevelChartedSpace R hg t ht
  oldLevel≤c-A.cut.δ ∧
  ∃ K : C(CoreDisk,upperCarrier F A),
    (∀q, K q=a (A.cut.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩)) ∧
    ∃ hK : MapsTo K coreBoundary L,
    ∃ ℓ : C(A.cut.lowerSet,L),
      (∀x, (ℓ x).val=a (A.cut.lowerCopy x)) ∧
      ∃ n : C(CoreSphere,A.cut.lowerSet),
        (∀z, (n z).val=(originalAttachingFamily D₃ hband B t ht z).val) ∧
        (∀z, g (n z).val=t) ∧
        ∃ bOld bNative : C(CoreSphere,L),
          (∀z, bOld z=ℓ (oldBoundaryMap F A.cut p h₃ z)) ∧
          (∀z, bNative z=ℓ (n z)) ∧
          ∃ radialH : ((singularPairRestriction K hK).comp
            (⟨coreBoundarySphere,coreBoundarySphere.continuous⟩ : C(CoreSphere,coreBoundary))).Homotopy bOld,
            (∀s z, radialH (s,z)=ℓ (actualBoundaryRadialHomotopy F A.cut p h₃ (s,z))) ∧
            ∃ hgap : ∀s : unitInterval,gapLevel oldLevel t s∈Icc lo hi,
            ∃ trajectory : C(unitInterval×CoreSphere,A.cut.lowerSet),
              (∀z, trajectory (0,z)=oldBoundaryMap F A.cut p h₃ z) ∧
              (∀z, trajectory (1,z)=n z) ∧
              (∀s z, (trajectory (s,z)).val=
                B.dynamics.flow (actualAttaching D₃ z).val (gapTime oldLevel t s)) ∧
              (∀s z,
                let _ := bandLevelChartedSpace R hg (gapLevel oldLevel t s) (hgap s)
                (trajectory (s,z)).val=
                  (B.maps oldLevel hband (gapLevel oldLevel t s) (hgap s)
                    (attachingSphereAt D₃ (cellBoundary3Sphere.symm z))).val) ∧
              (∀s z, g (trajectory (s,z)).val=gapLevel oldLevel t s) ∧
              (∀s z,
                ((trajectory (s,z)).val∈range (bottom (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (bottom (U:Set P))) ∧
                ((trajectory (s,z)).val∈range (top (U:Set P)) ↔
                  (actualAttaching D₃ z).val∈range (top (U:Set P)))) ∧
              ∃ transportedH : bOld.Homotopy bNative,
                (∀s z, transportedH (s,z)=ℓ (trajectory (s,z))) ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bOld integralCanonicalSphereClass ∧
                integralRelativeConnecting 2 L
                  (integralRelativeHomologyMap 3 K hK coreFundamentalClass)=
                  integralSingularHomologyMap 2 bNative integralCanonicalSphereClass := actual_colevel_three_native_column_forget

#print axioms actual_colevel_three_native_column
#print axioms actual_colevel_three_native_column_forget
#print axioms actual_colevel_three_native_column_literal
#print axioms actual_colevel_three_native_column_forget_literal
end Poincare4D.ActualColevelThreeNativeColumn
