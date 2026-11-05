import ColevelThreeNativeColumnTarget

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

/- Exact negative-dimension cast versus the original WHOLE 3+2 handle
cast. Equality elimination retains the same physical source coordinates. -/
theorem core3IndexCast_eq_threeHandleIndexCast (k : ℕ) (h : k=3) (q : CoreDisk) :
    ((closedCellThreeIndexHomeomorph k h q,closedCellCenter (5-k)) : StandardHandle k (5-k))=
      threeHandleIndexHomeomorph k h (q,closedCellCenter 2) := by
  subst k
  rfl

/- Actual pointwise equality, preserving SAME A/a and the original dimension2
positive zero. No range equality or source reparametrization is used. -/
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem allUpperCore3_normalized_point (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (q : CoreDisk) :
    allUpperCore3 F A a ⟨.inl p,h₃⟩ q=
      a (A.cut.cellCopy ⟨.inl p,threeCellParameters F p h₃ (q,closedCellCenter 2)⟩) := by
  change a (A.cut.cellCopy ⟨.inl p,allCellCore3 F c (.inl p) h₃ q⟩)=_
  apply congrArg a
  apply congrArg A.cut.cellCopy
  apply congrArg (fun z : cellSpace F c (.inl p) => (⟨.inl p,z⟩ : A.cut.cells))
  exact core3IndexCast_eq_threeHandleIndexCast (F.interior.k p.val) h₃ q

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem allUpperCore3_eq_normalizedThreeCore (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3) :
    allUpperCore3 F A a ⟨.inl p,h₃⟩=normalizedThreeCore F A.cut a p h₃ := by
  apply ContinuousMap.ext
  exact allUpperCore3_normalized_point F A a p h₃

/- The actual old producer's whole point formula identifies its SAME K. -/
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem nativePacketCore_eq_allUpperCore3 (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (K : C(CoreDisk,upperCarrier F A))
    (hKpoint : ∀q,K q=a (A.cut.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩)) :
    K=allUpperCore3 F A a ⟨.inl p,h₃⟩ := by
  have hn : K=normalizedThreeCore F A.cut a p h₃ := ContinuousMap.ext hKpoint
  exact hn.trans (allUpperCore3_eq_normalizedThreeCore F A a p h₃).symm

/- The SAME original pair-map proof differs only propositionally. The true
Finsupp single evaluates to this exact original source-class image. -/
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] in
theorem nativePacketClass_eq_basis_single (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (K : C(CoreDisk,upperCarrier F A))
    (hK : MapsTo K coreBoundary (transportedCutLower F A.cut a))
    (hKpoint : ∀q,K q=a (A.cut.cellCopy ⟨.inl p,
      threeCellParameters F p h₃ (q,closedCellCenter 2)⟩)) :
    integralRelativeHomologyMap 3 K hK coreFundamentalClass=
      colevelThreeBasisMap F A a (Finsupp.single ⟨.inl p,h₃⟩ 1) := by
  have heq := nativePacketCore_eq_allUpperCore3 F A a p h₃ K hKpoint
  subst K
  simp only [colevelThreeBasisMap,Finsupp.linearCombination_single,one_smul]
  rfl

#print axioms core3IndexCast_eq_threeHandleIndexCast
#print axioms allUpperCore3_eq_normalizedThreeCore
#print axioms nativePacketClass_eq_basis_single
end Poincare4D.ActualColevelThreeNativeColumn
