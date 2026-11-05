import OriginalAdjacentStageClassReadMain
import RadialReadCollapseMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAdjacentRadialReadClass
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

open ActualOriginalAdjacentStageRead ActualRadialReadCollapse ActualRadialReadNormalProduct ActualFixedRoundingRadialComparison
open ActualSuspensionChoiceIsotopy DifferentialGeometry.Topology.Morse.CellAttachment
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}



variable {c ρ : ℝ}


def sameBandRadialCollapseProperty
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S T : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R : C(upperCarrier F A,OnePoint OpenCore))
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband)
    (t : ℝ) (ht : t∈Icc lo hi)
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hrI : ∀y : FullLevel U g (c+A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val)
    (hrB : ∀x : P,g (bottom (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x)
    (hrT : ∀x : U,g (top (U:Set P) x)=c+A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x) : Prop :=
  let α := c+A.b/4
  let scale := Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
  let _ := actualFullLevelSmoothChartedSpace U g hg α hrI hrB hrT
  let _ := bandLevelChartedSpace Rband hg t ht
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
        ∧ Rrad=radialCollapseRead Vr d
        ∧ (∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g α)) (n : ℕ),
          integralSingularHomologyMap n ((radialCollapseRead Vr d).comp f)=
            integralSingularHomologyMap n ((R.comp (upperLevelInclusion F A)).comp f))
        ∧ ∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g t)) (n : ℕ),
          integralSingularHomologyMap n
            ((radialCollapseRead Vr d).comp
              ((⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩ :
                C(FullLevel U g t,FullLevel U g α)).comp f))=
          integralSingularHomologyMap n (Rt.comp f)

def sameStageRadialBandReadProperty
    (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (W : StageWitness F c η hg)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk : F.interior.k p.val=2)
    (R₂ : C(upperCarrier F W.A,OnePoint OpenCore))
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+W.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (Rt : C(FullLevel U g t,OnePoint OpenCore)) : Prop :=
  ∃T : GeneralComparisonSuspension U (normalizedFamily W.A) (W.A.b/200),
    fixedRoundingRadialData F W.A W.S p T ∧
    (∀z : W.A.cut.adjunction,actualChoice W.S T 0 (W.a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph W.A
        (W.A.cut.unionHomeomorph hg.continuous z)).val) ∧
    ∃hrI : ∀y : FullLevel U g (c+W.A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val,
    ∃hrB : ∀x : P,g (bottom (U:Set P) x)=c+W.A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x,
    ∃hrT : ∀x : U,g (top (U:Set P) x)=c+W.A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x,
      sameBandRadialCollapseProperty F W.A hg W.S T W.a p hk R₂
        lo hi Rband hα B t ht Rt hrI hrB hrT

def sameStageRadialBandReadTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
    (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (_hsub : ∀d : ℝ,IsCompact {x : CappedCylinder (U:Set P) | g x≤d})
    (W : StageWitness F c η hg)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hk : F.interior.k p.val=2)
    (R₂ : C(upperCarrier F W.A,OnePoint OpenCore))
    (_hR : ChosenStageRead F W.A W.a hg p hk R₂)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+W.A.b/4∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (Rt : C(FullLevel U g t,OnePoint OpenCore)),
    let _ := bandLevelChartedSpace Rband hg (c+W.A.b/4) hα
    let _ := bandLevelChartedSpace Rband hg t ht
    (∀x,Rt x=R₂ (upperLevelInclusion F W.A ((B.maps (c+W.A.b/4) hα t ht).symm x))) →
      sameStageRadialBandReadProperty F c η hg W p hk R₂ lo hi Rband hα B t ht Rt

def adjacentRadialNativeReadProperty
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
          (nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt ∧
          sameStageRadialBandReadProperty F c₂ η hg W₂ p₂ hk₂ R₂ α β Rband hα B t ht Rt)


def originalAdjacentRadialNativeReadTarget : Prop :=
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
      adjacentRadialNativeReadProperty F c₂ c₃ ((c₃-c₂)/8) hg p₂ hk₂ p₃ hk₃

#print axioms sameBandRadialCollapseProperty
#print axioms sameStageRadialBandReadProperty
#print axioms sameStageRadialBandReadTarget
#print axioms adjacentRadialNativeReadProperty
#print axioms originalAdjacentRadialNativeReadTarget
end Poincare4D.ActualAdjacentRadialReadClass
