import OriginalSameBandSmallNativeBeltMain
import SuspensionChoiceIsotopyMain
import RadialSuspension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualFixedRoundingRadialComparison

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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Additional radial T for this SAME original A/H/epsilon, compared to the
CURRENT S by the concrete whole-W actualChoice. Every radial/source/choice
law is output. This does not reselect A or replace the old S/a witnesses. -/
def fixedRoundingRadialData (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c)
    (T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)) : Prop :=
  tsupport T.χ ⊆ {z : CappedCylinder (U:Set P)×ℝ | c-A.b<g z.1} ∧
  (∀x,g x≤c-A.b → x∉T.active) ∧
  (∀x,g x≤c-A.b → T.endpointHomeomorph x=x ∧ T.endpointHomeomorph.symm x=x) ∧
  (∀q∈cutFreeFace F c p,
    T.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q))=(A.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*
          ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2+2*(A.qI p).ε) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))) ∧
  choiceIsotopyProperty S T ∧ choiceNonpositiveProperty S T ∧
  actualChoice S T 0=S.endpointHomeomorph.symm.trans T.endpointHomeomorph ∧
  actualChoice S T 1=Homeomorph.refl (CappedCylinder (U:Set P)) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U:Set P)=>actualChoice S T sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×CappedCylinder (U:Set P)=>(actualChoice S T sx.1).symm sx.2) ∧
  (∀s x,actualChoice S T s x=(T.dynamics.flow
    ((S.dynamics.flow (x,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
  (∀s x,(actualChoice S T s).symm x=(S.dynamics.flow
    ((T.dynamics.flow (x,1) ((s:ℝ)-1)).1,(s:ℝ)) (1-(s:ℝ))).1) ∧
  (∀s x,(actualChoice S T s x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    (actualChoice S T s x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
  (∀s x,((actualChoice S T s).symm x∈range (bottom (U:Set P)) ↔ x∈range (bottom (U:Set P))) ∧
    ((actualChoice S T s).symm x∈range (top (U:Set P)) ↔ x∈range (top (U:Set P)))) ∧
  IsCompact (S.active∪T.active) ∧
  (∀s x,x∉S.active∪T.active → actualChoice S T s x=x ∧ (actualChoice S T s).symm x=x) ∧
  (∀s x,normalizedFamily A (actualChoice S T s x,1)=0 ↔ normalizedFamily A (x,1)=0) ∧
  (∀s x,normalizedFamily A (actualChoice S T s x,1)≤0 ↔ normalizedFamily A (x,1)≤0) ∧
  (∀s x,(g (actualChoice S T s x)=c+A.b/4 ↔ g x=c+A.b/4) ∧
    (g (actualChoice S T s x)≤c+A.b/4 ↔ g x≤c+A.b/4)) ∧
  Continuous (fun sx : unitInterval×{x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)=0}=>
    actualZeroChoice S T sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×{x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)=0}=>
    (actualZeroChoice S T sx.1).symm sx.2) ∧
  (∀s x,(actualZeroChoice S T s x).val=actualChoice S T s x.val) ∧
  (∀s x,((actualZeroChoice S T s).symm x).val=(actualChoice S T s).symm x.val) ∧
  actualZeroChoice S T 1=Homeomorph.refl
    {x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)=0} ∧
  Continuous (fun sx : unitInterval×{x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)≤0}=>
    actualNonpositiveChoice S T sx.1 sx.2) ∧
  Continuous (fun sx : unitInterval×{x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)≤0}=>
    (actualNonpositiveChoice S T sx.1).symm sx.2) ∧
  (∀s x,(actualNonpositiveChoice S T s x).val=actualChoice S T s x.val) ∧
  (∀s x,((actualNonpositiveChoice S T s).symm x).val=(actualChoice S T s).symm x.val) ∧
  actualNonpositiveChoice S T 1=Homeomorph.refl
    {x : CappedCylinder (U:Set P) | normalizedFamily A (x,1)≤0} ∧
  ∀q∈cutFreeFace F c p,
    actualChoice S T 0 (S.endpointHomeomorph ((A.DI p).χ (freeFaceModel A p q)))=(A.DI p).χ (recombine (F.interior.hk p.val)
        (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) •
          (q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val))))
        (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*
          ‖(q.1 : EuclideanSpace ℝ (Fin (F.interior.k p.val)))‖^2+2*(A.qI p).ε) •
          (q.2 : EuclideanSpace ℝ (Fin (5-F.interior.k p.val)))))

/-- Fixed-A generic outcome; no desired radial/choice law or successful field
is supplied as a premise. Index two is a genuine original input restriction. -/
def fixedRoundingRadialComparisonProperty (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (_h₂ : F.interior.k p.val=2) : Prop :=
  ∃T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
    fixedRoundingRadialData F A S p T

/-- The SAME T and concrete C0 also compare the ENTIRE old adjunction a,
not only its selected cell or zero section. -/
def fixedRoundingRadialSourceProperty (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (hg : Continuous g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (_h₂ : F.interior.k p.val=2) : Prop :=
  ∃T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
    fixedRoundingRadialData F A S p T ∧
    ∀z : A.cut.adjunction,actualChoice S T 0 (a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg z)).val

def fixedRoundingRadialComparisonTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c ρ : ℝ) (A : JointRoundings F c ρ)
    (_hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2),
    fixedRoundingRadialComparisonProperty F A S p h₂

def originalFixedRoundingRadialComparisonTarget : Prop :=
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (_hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_hc : c∈allCriticalValues F) (η : ℝ) (_hη : 0<η)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ, IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (_hbottom : ∀x : P, g (bottom (U:Set P) x)=f₀ x)
    (_htop : ∀x : U, g (top (U:Set P) x)=f₁ x),
∃ρ : ℝ, 0<ρ ∧ ρ≤η ∧ ∃A : JointRoundings F c ρ,
      ∃S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
      ∃E : CappedCylinder (U:Set P)≃ₜCappedCylinder (U:Set P),
        E=S.endpointHomeomorph ∧
      ∃e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
        ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
        (∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val) ∧
        (∀x, g x.val≤c-A.b → (e x).val=x.val) ∧
        (∀y, g y.val≤c-A.b → (e.symm y).val=y.val) ∧
        (∀x, ((e x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((e x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀y, ((e.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
          ((e.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) ∧
        (∀x, g x≤c-A.b → E x=x ∧ E.symm x=x) ∧
        ∃a : A.cut.adjunction≃ₜ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _),
          (∀z, (a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val) ∧
          (∀x : A.cut.lowerSet, (a (A.cut.lowerCopy x)).val=
            (e ⟨x.val,Or.inl x.property⟩).val) ∧
          (∀x : A.cut.lowerSet, g x.val≤c-A.b → (a (A.cut.lowerCopy x)).val=x.val) ∧
          (∀q : A.cut.cells, (a (A.cut.cellCopy q)).val=
            (e ⟨A.cut.allCellMap q,Or.inr ⟨q,rfl⟩⟩).val) ∧
          (∀z, ((a z).val∈range (bottom (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (bottom (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (bottom (U:Set P)) ∧ z=A.cut.cellCopy q)) ∧
            ((a z).val∈range (top (U:Set P)) ↔
            (∃x : A.cut.lowerSet, x.val∈range (top (U:Set P)) ∧ z=A.cut.lowerCopy x) ∨
            (∃q : A.cut.cells, A.cut.allCellMap q∈range (top (U:Set P)) ∧ z=A.cut.cellCopy q))) ∧
          lowerBandRegularity F A ∧
          commonDeepPairProperty F A a ∧
          ∃C : ReadGeometry F A a,normalizedReadFamilyProperty F A a C ∧
          constructedCellLevelTraceProperty F A a ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            upperLevelNormalProductProperty F A a p h₂
              (actualUpperSelectedRead A.cut a p h₂ hg.continuous)) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∃R : C(({x : CappedCylinder (U:Set P) | g x≤c+A.b/4}:Set _),OnePoint OpenCore),
              upperSelectedReadSpecification A.cut a p h₂ R ∧
              (∀y,g y.val≤c-A.b → R y=OnePoint.infty) ∧
              upperLevelNormalProductProperty F A a p h₂ R ∧
              ∀lo hi : ℝ,∀Rband : RegularBand U g lo hi,
              ∀β : ℝ,∀hα : c+A.b/4∈Icc lo hi,∀hβ : β∈Icc lo hi,
              ∀hαβ : c+A.b/4≤β,∀B : SmoothTransportFamily U g hg lo hi Rband,
                sameBandReadExtensionProperty hg (c+A.b/4) β hα hβ hαβ B (c-A.b) R) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            retainedSphereFinishProperty F A a S p h₂) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            ∀lo hi : ℝ,∀Rband : RegularBand U g lo hi,
            ∀hα : c+A.b/4∈Icc lo hi,
            ∀hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi,
            ∀B : SmoothTransportFamily U g hg lo hi Rband,∀t : ℝ,∀ht : t∈Icc lo hi,
              sameBandSmallNativeBeltProperty F A a S hg p h₂ lo hi Rband hα hOld B t ht) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₂ : F.interior.k p.val=2,
            fixedRoundingRadialSourceProperty F A S a hg.continuous p h₂) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
          ∀lo hi : ℝ,∀R : RegularBand U g lo hi,
          ∀hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi,
          ∀B : SmoothTransportFamily U g hg lo hi R,∀t : ℝ,∀ht : t∈Icc lo hi,
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht

#print axioms fixedRoundingRadialData
#print axioms fixedRoundingRadialComparisonProperty
#print axioms fixedRoundingRadialSourceProperty
#print axioms fixedRoundingRadialComparisonTarget
#print axioms originalFixedRoundingRadialComparisonTarget
end Poincare4D.ActualFixedRoundingRadialComparison
