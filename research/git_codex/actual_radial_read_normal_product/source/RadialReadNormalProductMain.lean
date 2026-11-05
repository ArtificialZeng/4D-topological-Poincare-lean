import RadialReadNormalProductCore
import SuspensionFinalRegularityMain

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

/-- Actual complete generic source/read/smooth consumer. -/
theorem actual_radial_read_normal_product : radialReadNormalProductTarget :=
  radialReadNormalProductTarget_holds

/-- The new stronger property keeps the actual old T, supplies all final
regularity internally from the SAME current S, and handles EVERY legitimate
read R without replacing old source parameters or the selected-read witness. -/
theorem actual_original_radial_read_normal_product : originalRadialReadNormalProductTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F hends c hc η hη hg hsub hbottom htop
  obtain ⟨ρ,hρ,hρη,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,
    hcanonical,hreads,hretained,hsameband,hradial,hthree,hnative⟩ :=
    actual_original_fixed_rounding_radial_comparison P U g f₀ f₁ u v N F hends c hc η hη
      hg hsub hbottom htop
  refine ⟨ρ,hρ,hρη,A,S,E,hE,e,hevalue,hefix,heifix,heends,heiends,hdeep,
    a,ha,halower,halowerdeep,hacell,haends,hreg,hcommon,C,hnorm,htrace,
    hcanonical,hreads,hretained,hsameband,?_,hthree,hnative⟩
  intro p h₂
  obtain ⟨T,hdata,hsource⟩:=hradial p h₂
  obtain ⟨hI,hB,hT⟩:=ActualSuspensionFinalRegularity.actual_normalized_final_regularity
    P U g f₀ f₁ u v c ρ N F A S hg
  let hrI : ∀y : FullLevel U g (c+A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val := fun y _=>hI y.val y.property
  refine ⟨T,hdata,hsource,hrI,hB,hT,?_⟩
  intro R hR
  exact actual_radial_read_normal_product P U g f₀ f₁ u v c ρ N F A hg S T a htrace p h₂
    hdata hsource R hR hrI hB hT

#print axioms actual_radial_read_normal_product
#print axioms actual_original_radial_read_normal_product

theorem actual_radial_read_normal_product_literal :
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
    radialReadNormalProductProperty F A hg S T a p h₂ R hrI hrB hrT :=
  actual_radial_read_normal_product

#print axioms actual_radial_read_normal_product_literal

theorem actual_original_radial_read_normal_product_literal :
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
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht :=
  actual_original_radial_read_normal_product

#print axioms actual_original_radial_read_normal_product_literal

theorem actual_radial_smooth_tube_literal :
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (D : MorseChart 5 2 two_le_five c fiveModel g)
    (ε a : ℝ) (_hε : 0<ε) (_ha : 0<a)
    (_hsource : Real.sqrt (2*ε+2*a^2)<D.R)
    (_hsmooth : Real.sqrt (2*ε+2*a^2)<D.smoothRadius)
    (hrI : ∀w : FullLevel U g (c+ε),nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀p : P,g (bottom (U:Set P) p)=c+ε →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) p)
    (hrT : ∀p : U,g (top (U:Set P) p)=c+ε →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) p),
    let _ := actualFullLevelSmoothChartedSpace U g hg (c+ε) hrI hrB hrT
    ∃V : Opens (FullLevel U g (c+ε)),
      ∃e : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ V,
        (V:Set _)={y : FullLevel U g (c+ε) |
          y.val∈D.χ.target ∧
          morseNorm 5 (D.χ.symm y.val)<Real.sqrt (2*ε+2*a^2) ∧
          ‖negPart two_le_five (D.χ.symm y.val)‖<a} ∧
        (∀w,((e w).val).val=D.χ (recombine two_le_five (a • w.1.val)
          (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val))) ∧
        (∀w : NormalSphereProduct 1,recombine two_le_five (a • w.1.val)
          (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val)∈D.χ.source) ∧
        (∀y : V,0<‖posPart two_le_five (D.χ.symm y.val.val)‖) ∧
        (∀y : V,(e.symm y).1.val=a⁻¹ • negPart two_le_five (D.χ.symm y.val.val)) ∧
        (∀y : V,(e.symm y).2.val=
          (‖posPart two_le_five (D.χ.symm y.val.val)‖)⁻¹ •
            posPart two_le_five (D.χ.symm y.val.val)) ∧
        ∀w,D.χ.symm ((e w).val).val=
          recombine two_le_five (a • w.1.val)
            (Real.sqrt (a^2*‖w.1.val‖^2+2*ε) • w.2.val) := radialSmoothTubeTarget_holds

#print axioms actual_radial_smooth_tube_literal

end Poincare4D.ActualRadialReadNormalProduct
