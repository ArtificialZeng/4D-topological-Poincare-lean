import RadialSmoothTubeTarget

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
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

/-- Exact SAME original chart, normal scale and positive source angle. -/
def radialOutgoingPoint (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (w : OpenCore×CoreSphere) : CappedCylinder (U:Set P) :=
  let q := selectedCellParameters F p h₂ (closedCore w.1,closedPositiveSphere w.2)
  (A.DI p).χ (recombine (F.interior.hk p.val)
    (Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2) • q.1.val)
    (Real.sqrt ((2*(A.qI p).ε+(A.qI p).r^2)*‖q.1.val‖^2+2*(A.qI p).ε) • q.2.val))

/-- Canonical identity-vector source identification; no angular relabeling. -/
def radialProductSource (w : NormalSphereProduct 1) : OpenCore×CoreSphere :=
  (⟨w.1.val,by simpa only [Metric.mem_ball,dist_zero_right] using w.1.property⟩,
    cellBoundary3Sphere w.2)

/-- Whole-level conjugated read and complete finite-locus normal product,
plus an ACTUAL smooth radial chart/inverse on that same open image. -/
def radialReadNormalProductProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (hrI : ∀y : FullLevel U g (c+A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val)
    (hrB : ∀x : P,g (bottom (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x)
    (hrT : ∀x : U,g (top (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x) : Prop :=
  let α := c+A.b/4
  let scale := Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
  let _ := actualFullLevelSmoothChartedSpace U g hg α hrI hrB hrT
  ∃L : FullLevel U g α≃ₜFullLevel U g α,
    (∀y,(L y).val=actualChoice S T 0 y.val) ∧
    (∀y,(L.symm y).val=(actualChoice S T 0).symm y.val) ∧
  ∃Rrad : C(FullLevel U g α,OnePoint OpenCore),
    (∀y,Rrad y=R (upperLevelInclusion F A (L.symm y))) ∧
    (∀y,Rrad (L y)=R (upperLevelInclusion F A y)) ∧
  ∃V Vr : Opens (FullLevel U g α),
    ∃e : OpenCore×CoreSphere≃ₜV,
    ∃er : OpenCore×CoreSphere≃ₜVr,
      (V:Set _)={y | R (upperLevelInclusion F A y)≠OnePoint.infty} ∧
      (∀w,((e w).val).val=(upperSelectedPoint A.cut a p h₂
        (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,R (upperLevelInclusion F A (e w).val)=(w.1:OnePoint OpenCore)) ∧
      (Vr:Set _)=L '' (V:Set _) ∧
      (Vr:Set _)={y | Rrad y≠OnePoint.infty} ∧
      (∀w,(er w).val=L (e w).val) ∧
      (∀w,((er w).val).val=actualChoice S T 0
        (upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,((er w).val).val=radialOutgoingPoint F A p h₂ w) ∧
      (∀w,Rrad (er w).val=(w.1:OnePoint OpenCore)) ∧
      (∀x : OpenCore,{y : FullLevel U g α | Rrad y=(x:OnePoint OpenCore)}=
        range (fun z : CoreSphere=>(er (x,z)).val)) ∧
      (∀x : OpenCore,IsClosedEmbedding (fun z : CoreSphere=>(er (x,z)).val)) ∧
      ∃d : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Vr,
        (∀w,d w=er (radialProductSource w)) ∧
        (∀y : Vr,0<‖posPart two_le_five ((A.DI p).χ.symm y.val.val)‖) ∧
        (∀y : Vr,(d.symm y).1.val=scale⁻¹ •
          negPart two_le_five ((A.DI p).χ.symm y.val.val)) ∧
        (∀y : Vr,(d.symm y).2.val=
          (‖posPart two_le_five ((A.DI p).χ.symm y.val.val)‖)⁻¹ •
            posPart two_le_five ((A.DI p).χ.symm y.val.val))

/-- A single SAME T witness strengthens the old source property. Its forget
projection recovers exactly the old fixedRoundingRadialSourceProperty. The
actual regularity and read/product/smooth outcomes are supplied internally. -/
def radialReadNormalProductSourceProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) : Prop :=
  ∃T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200),
    fixedRoundingRadialData F A S p T ∧
    (∀z : A.cut.adjunction,actualChoice S T 0 (a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val) ∧
    ∃hrI : ∀y : FullLevel U g (c+A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val,
    ∃hrB : ∀x : P,g (bottom (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x,
    ∃hrT : ∀x : U,g (top (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x,
    ∀R : C(upperCarrier F A,OnePoint OpenCore),
      upperSelectedReadSpecification A.cut a p h₂ R →
      radialReadNormalProductProperty F A hg S T a p h₂ R hrI hrB hrT

/-- Generic earlier fixed-T/source/read/regularity data are legitimate real
inputs. No conjugated read, radial product or smooth outcome is assumed. -/
def radialReadNormalProductTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v c ρ : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (_htrace : constructedCellLevelTraceProperty F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (_hdata : fixedRoundingRadialData F A S p T)
    (_hsource : ∀z : A.cut.adjunction,actualChoice S T 0 (a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph A
        (A.cut.unionHomeomorph hg.continuous z)).val)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (_hR : upperSelectedReadSpecification A.cut a p h₂ R)
    (hrI : ∀y : FullLevel U g (c+A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val)
    (hrB : ∀x : P,g (bottom (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x)
    (hrT : ∀x : U,g (top (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x),
    radialReadNormalProductProperty F A hg S T a p h₂ R hrI hrB hrT

def originalRadialReadNormalProductTarget : Prop :=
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
            radialReadNormalProductSourceProperty F A S a hg p h₂) ∧
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
          ∀lo hi : ℝ,∀R : RegularBand U g lo hi,
          ∀hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi,
          ∀B : SmoothTransportFamily U g hg lo hi R,∀t : ℝ,∀ht : t∈Icc lo hi,
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht

#print axioms radialOutgoingPoint
#print axioms radialProductSource
#print axioms radialReadNormalProductProperty
#print axioms radialReadNormalProductSourceProperty
#print axioms radialReadNormalProductTarget
#print axioms originalRadialReadNormalProductTarget
end Poincare4D.ActualRadialReadNormalProduct
