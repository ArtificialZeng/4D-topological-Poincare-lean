import OriginalAdjacentStageReadTarget
import NativeThreeLowerReadTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalAdjacentStageRead
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ProperMorseHandleCharts ProperMorseHandleAttachment OriginalSmoothSphereTubes
open ActualJointRoundingContract ActualAllStrataPairPasting ActualJointGlobalRegularFamily
open ActualJointDeepTransport HCAllStrataCriticalValueContract NativeComparisonTransport
open ControlledAllStrataAttachment NativeJointSuspension
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse ActualOriginalTwoHandleCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead ActualOriginalCellularReadNormalization
open ActualConstructedCellLevelTrace ActualOriginalHandleBoundary ActualOriginalThreeCoreBoundaryRadial
open ActualSphereHomologyOutwardComparison ActualOriginalThreeCoreConnecting ActualNativeAttachingGapFlow
open RegularLevelSmoothTransport ActualOriginalSphereIdentification ActualRegularMiddleLevelSmooth
open ActualRegularMiddleLevelBoundary ActualMorseLevelSpheres ActualSmoothMorseNormalProducts
open ActualOriginalNativeThreeBoundary ActualOriginalUpperLevelNormalProduct ActualSameBandReadExtension
open ActualRetainedCocoreFinishHomotopy ActualOriginalSameBandSmallNativeBelt
open CountableMorseSupplier RegularMorseSphereLevels RegularChartFamilyRefinement
open FiniteCommonCriticalAttachments ActualRefinedAdjacentCountBand
open ActualNativeStageInclusionPi1
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}



variable {c ρ : ℝ}

/-- Entire frozen root property retained under SAME witnesses, adding the actual working-read class. -/
def nativeThreeWorkingReadProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore)) : Prop :=
  let D₃ := indexThreeChart (F.interior.D p.val) h₃
  let oldLevel := g p.val.val-handleHeight D₃
  let L := transportedCutLower F A.cut a
  let _ := bandLevelChartedSpace R hg oldLevel hband
  let _ := bandLevelChartedSpace R hg t ht
  ∃Hlower : A.cut.lowerSet≃ₜtransportedCutLower F A.cut a,
    (∀x,(Hlower x).val=a (A.cut.lowerCopy x)) ∧
    (∀x,g x.val≤c-A.b → (Hlower x).val.val=x.val) ∧
    (∀y,g y.val.val≤c-A.b → (Hlower.symm y).val=y.val.val) ∧
    ∃Rtilde : C(transportedCutLower F A.cut a,OnePoint OpenCore),
      Rtilde=Q.comp (⟨Hlower.symm,Hlower.symm.continuous⟩ : C(transportedCutLower F A.cut a,A.cut.lowerSet)) ∧
      (∀x,Rtilde (Hlower x)=Q x) ∧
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
                  integralSingularHomologyMap 2 bNative integralCanonicalSphereClass
 ∧
                (∀z,bNative z=Hlower (n z)) ∧
                (∀z,(bNative z).val.val=(originalAttachingFamily D₃ hband B t ht z).val) ∧
                (∀z,Rtilde (bNative z)=Q (n z)) ∧
                integralSingularHomologyMap 2 Rtilde
                  (integralRelativeConnecting 2 L
                    (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=
                  integralSingularHomologyMap 2 (Q.comp n) integralCanonicalSphereClass ∧
                integralSingularHomologyMap 2 Rtilde
                  (integralRelativeConnecting 2 L
                    (integralRelativeHomologyMap 3 K hK coreFundamentalClass))=
                  integralSingularHomologyMap 2
                    (Rt.comp (originalAttachingFamily D₃ hband B t ht)) integralCanonicalSphereClass

/-- Entire first stage-pair packet retained before the actual lower/native/working read junction. -/
def adjacentStageClassReadProperty
    (F : JointFamily U g f₀ f₁ u v N) (c₂ c₃ η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3) : Prop :=
  ∃W₂ : StageWitness F c₂ η hg,∃W₃ : StageWitness F c₃ η hg,
  let D₂ := indexTwoChart (F.interior.D p₂.val) hk₂
  let D₃ := indexThreeChart (F.interior.D p₃.val) hk₃
  let α := c₂+W₂.A.b/4
  let β := c₃-W₃.A.cut.δ
  let σ₂ := g p₂.val.val+(handleRadius D₂)^2/2
  let σ₃ := g p₃.val.val-handleHeight D₃
  let t := (c₂+c₃)/2
  ∃Rband : RegularBand U g α β,
  ∃B : SmoothTransportFamily U g hg α β Rband,
    c₂<α ∧ α<σ₂ ∧ σ₂<t ∧ t<σ₃ ∧ σ₃<β ∧ β<c₃ ∧
    α∈Icc α β ∧ σ₂∈Icc α β ∧ σ₃∈Icc α β ∧ t∈Icc α β ∧
    α≤t ∧ t≤c₃-W₃.A.cut.δ ∧ t<c₃-W₃.A.b ∧
    ∃hα : α∈Icc α β,∃hβ : β∈Icc α β,∃hαβ : α≤β,
    ∃R₂ : C(upperCarrier F W₂.A,OnePoint OpenCore),
      ChosenStageRead F W₂.A W₂.a hg p₂ hk₂ R₂ ∧
      ∃Sret : StrongSublevelRetraction g α β hαβ,
      ∃readβ : C(SublevelSpace g β,OnePoint OpenCore),
        BandReadFacts hg Rband α β hα hβ hαβ B (c₂-W₂.A.b) R₂ Sret readβ ∧
        ∃hOld₃ : σ₃∈Icc α β,∃ht : t∈Icc α β,
        let _ := bandLevelChartedSpace Rband hg α hα
        let _ := bandLevelChartedSpace Rband hg t ht
        ∃Rt : C(FullLevel U g t,OnePoint OpenCore),
          (∀x,Rt x=readβ ⟨x.val,by change g x.val≤β;rw [x.property];exact ht.2⟩) ∧
          (∀x,Rt x=R₂ ⟨((B.maps α hα t ht).symm x).val,
            ((B.maps α hα t ht).symm x).property.le⟩) ∧
          (∀x : FullLevel U g α,Rt (B.maps α hα t ht x)=R₂ ⟨x.val,x.property.le⟩) ∧
          nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt

def originalAdjacentStageClassReadTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (A₀ : OriginalMorseData U g f₀ f₁)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F₀ : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)),
    let F := refinedJointFamily A₀ F₀
    ∀i j : valueIndex F, i.val+1=j.val →
    let c₂ := value F i
    let c₃ := value F j
    ∀p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂,∀hk₂ : F.interior.k p₂.val=2,
    ∀p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃,∀hk₃ : F.interior.k p₃.val=3,
      adjacentStageClassReadProperty F c₂ c₃ ((c₃-c₂)/8) hg p₂ hk₂ p₃ hk₃

#print axioms nativeThreeWorkingReadProperty
#print axioms adjacentStageClassReadProperty
#print axioms originalAdjacentStageClassReadTarget
end Poincare4D.ActualOriginalAdjacentStageRead
