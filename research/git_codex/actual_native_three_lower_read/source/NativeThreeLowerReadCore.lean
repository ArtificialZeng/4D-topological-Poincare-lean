import NativeThreeLowerReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeThreeLowerRead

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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow ActualOriginalNativeThreeBoundary
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U:Set P))}


/-- The literal nested lower point with its unchanged physical value. -/
def lowerLiteralPoint (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (x : A.cut.lowerSet) : literalLowerCut F A := by
  have hx : g x.val≤c-A.b/4 := by
    have h := x.property
    change g x.val≤c-A.cut.δ at h
    rwa [A.cut_eq] at h
  have hu : g x.val≤c+A.b/4 := by linarith [A.positive]
  exact ⟨⟨x.val,hu⟩,hx⟩

/-- Pure nested-subtype reordering; the entire physical lower point is retained. -/
def literalLowerIdentity (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) : A.cut.lowerSet≃ₜliteralLowerCut F A where
  toFun := lowerLiteralPoint F A
  invFun := literalLowerToCut F A
  left_inv x := by apply Subtype.ext; rfl
  right_inv y := by apply Subtype.ext; apply Subtype.ext; rfl
  continuous_toFun := by
    change Continuous (fun x : A.cut.lowerSet=>lowerLiteralPoint F A x)
    exact (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

/-- The genuine whole-lower homeomorphism, not an equality of the lower sets. -/
def wholeLowerHomeomorph (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : Continuous g) : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a :=
  (literalLowerIdentity F A).trans
    (ActualOriginalCommonDeepPair.actualLowerTransport F A a hg)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem wholeLowerHomeomorph_point (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : Continuous g) (x : A.cut.lowerSet) :
    (wholeLowerHomeomorph F A a hg x).val=a (A.cut.lowerCopy x) := rfl

-- Deep inverse fixation uses actual forward fixation and bijectivity.
omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem wholeLowerHomeomorph_inverse_deep (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : Continuous g)
    (hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val)
    (y : transportedCutLower F A.cut a) (hy : g y.val.val≤c-A.b) :
    ((wholeLowerHomeomorph F A a hg).symm y).val=y.val.val := by
  let x : A.cut.lowerSet := ⟨y.val.val,by
    change g y.val.val≤c-A.cut.δ
    rw [A.cut_eq]
    linarith [A.positive]⟩
  have hfix : wholeLowerHomeomorph F A a hg x=y := by
    apply Subtype.ext
    apply Subtype.ext
    exact hdeep x hy
  have hinv : (wholeLowerHomeomorph F A a hg).symm y=x := by
    rw [←hfix]
    exact (wholeLowerHomeomorph F A a hg).symm_apply_apply x
  exact congrArg Subtype.val hinv

/-- Full SAME normalized3core/native trajectory/LES packet with an actual read
on the entire transported lower. Every geometric and class witness is internal. -/
theorem nativeThreeLowerReadProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hdeep : ∀x : A.cut.lowerSet,g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (htDeep : t≤c-A.b) (Q : C(A.cut.lowerSet,OnePoint OpenCore)) :
    nativeThreeLowerReadProperty F A a hg p h₃ lo hi R hband B t ht Q := by
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let L := transportedCutLower F A.cut a
  let Hlower := wholeLowerHomeomorph F A a hg.continuous
  let Rtilde : C(L,OnePoint OpenCore) :=
    Q.comp (⟨Hlower.symm,Hlower.symm.continuous⟩ : C(L,A.cut.lowerSet))
  have hHpoint (x : A.cut.lowerSet) : (Hlower x).val=a (A.cut.lowerCopy x) := rfl
  have hHdeep (x : A.cut.lowerSet) (hx : g x.val≤c-A.b) :
      (Hlower x).val.val=x.val := hdeep x hx
  have hinv (y : L) (hy : g y.val.val≤c-A.b) :
      (Hlower.symm y).val=y.val.val :=
    wholeLowerHomeomorph_inverse_deep F A a hg.continuous hdeep y hy
  have hread (x : A.cut.lowerSet) : Rtilde (Hlower x)=Q x := by
    change Q (Hlower.symm (Hlower x))=Q x
    rw [Hlower.symm_apply_apply]
  have htLower : t≤c-A.cut.δ := by rw [A.cut_eq]; linarith [A.positive]
  obtain ⟨hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,hnLevel,bOld,bNative,hbOld,hbNative,
    radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,hFlowPoint,hFlowMaps,hFlowLevel,
    hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES⟩ :=
    nativeThreeBoundaryProperty_holds F A.cut a hg p h₃ lo hi R hband B t ht htLower
  have hℓpoint (x : A.cut.lowerSet) : ℓ x=Hlower x :=
    Subtype.ext ((hℓ x).trans (hHpoint x).symm)
  have hNative (z : CoreSphere) : bNative z=Hlower (n z) :=
    (hbNative z).trans (hℓpoint (n z))
  have hNativePhysical (z : CoreSphere) :
      (bNative z).val.val=(originalAttachingFamily D₃ hband B t ht z).val := by
    calc
      (bNative z).val.val=(Hlower (n z)).val.val :=
        congrArg (fun y : L=>y.val.val) (hNative z)
      _=(n z).val := hHdeep (n z) (by rw [hnLevel]; exact htDeep)
      _=_ := hn z
  have hReadNative (z : CoreSphere) : Rtilde (bNative z)=Q (n z) := by
    rw [hNative]
    exact hread (n z)
  have hReadMap : Rtilde.comp bNative=Q.comp n := ContinuousMap.ext hReadNative
  have hReadClass : integralSingularHomologyMap 2 Rtilde
      (integralRelativeConnecting 2 L
        (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=
      integralSingularHomologyMap 2 (Q.comp n) integralCanonicalSphereClass := by
    have hcomp := LinearMap.congr_fun
      (integralSingularHomologyMap_comp 2 bNative Rtilde) integralCanonicalSphereClass
    calc
      _=integralSingularHomologyMap 2 Rtilde
          (integralSingularHomologyMap 2 bNative integralCanonicalSphereClass) :=
        congrArg (integralSingularHomologyMap 2 Rtilde) hNativeLES
      _=integralSingularHomologyMap 2 (Rtilde.comp bNative) integralCanonicalSphereClass :=
        hcomp.symm
      _=_ := by rw [hReadMap]
  exact ⟨Hlower,hHpoint,hHdeep,hinv,Rtilde,rfl,hread,hLo,K,hKpoint,hK,ℓ,hℓ,n,hn,
    hnLevel,bOld,bNative,hbOld,hbNative,radialH,hRadial,hgap,trajectory,hFlowZero,hFlowOne,
    hFlowPoint,hFlowMaps,hFlowLevel,hFlowEnds,transportedH,hTransported,hOldLES,hNativeLES,
    hNative,hNativePhysical,hReadNative,hReadClass⟩

#print axioms literalLowerIdentity
#print axioms wholeLowerHomeomorph
#print axioms wholeLowerHomeomorph_point
#print axioms wholeLowerHomeomorph_inverse_deep
#print axioms nativeThreeLowerReadProperty_holds
end Poincare4D.ActualNativeThreeLowerRead
