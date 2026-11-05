import AdjacentStageWitness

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


/-- The complete SAME chosen read branch of the old full original stage. -/
def ChosenStageRead {c ρ : ℝ} (F : JointFamily U g f₀ f₁ u v N)
    (A : JointRoundings F c ρ) (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (R₂ : C(upperCarrier F A,OnePoint OpenCore)) : Prop :=
  upperSelectedReadSpecification A.cut a p h₂ R₂ ∧
  (∀y,g y.val≤c-A.b → R₂ y=OnePoint.infty) ∧
  upperLevelNormalProductProperty F A a p h₂ R₂ ∧
  ∀lo hi : ℝ,∀Rband : RegularBand U g lo hi,
    ∀β : ℝ,∀hα : c+A.b/4∈Icc lo hi,∀hβ : β∈Icc lo hi,
    ∀hαβ : c+A.b/4≤β,∀B : SmoothTransportFamily U g hg lo hi Rband,
      sameBandReadExtensionProperty hg (c+A.b/4) β hα hβ hαβ B (c-A.b) R₂

/-- Every old SAME-B retraction/read field with the actual produced data named. -/
def BandReadFacts (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {lo hi : ℝ} (Rband : RegularBand U g lo hi)
    (α β : ℝ) (hα : α∈Icc lo hi) (hβ : β∈Icc lo hi) (hαβ : α≤β)
    (B : SmoothTransportFamily U g hg lo hi Rband) (d : ℝ)
    (readα : C(SublevelSpace g α,OnePoint OpenCore))
    (S : StrongSublevelRetraction g α β hαβ)
    (readβ : C(SublevelSpace g β,OnePoint OpenCore)) : Prop :=
  let _ := bandLevelChartedSpace Rband hg α hα
  let _ := bandLevelChartedSpace Rband hg β hβ

  (sameBandRetractionSpecification hg α β hα hβ hαβ B S ∧

      readβ=readα.comp S.retract ∧
      (∀x : SublevelSpace g α,readβ (sublevelInclusion hαβ x)=readα x) ∧
      (∀x : FullLevel U g α,
        readβ ⟨(B.maps α hα β hβ x).val,(B.maps α hα β hβ x).property.le⟩=
          readα ⟨x.val,x.property.le⟩) ∧
      (∀x : SublevelSpace g β,g x.val≤d → readβ x=OnePoint.infty) ∧
      ∃hinc : MapsTo (sublevelInclusion hαβ)
        (bandDeepSubset (g:=g) α d) (bandDeepSubset (g:=g) β d),
      ∃hreadα : MapsTo readα (bandDeepSubset (g:=g) α d)
        ({OnePoint.infty}:Set (OnePoint OpenCore)),
      ∃hreadβ : MapsTo readβ (bandDeepSubset (g:=g) β d)
        ({OnePoint.infty}:Set (OnePoint OpenCore)),
        (∀n : ℕ,Bijective (integralRelativeHomologyMap n (sublevelInclusion hαβ) hinc)) ∧
        ∀n : ℕ,
          (integralRelativeHomologyMap n readβ hreadβ).comp
            (integralRelativeHomologyMap n (sublevelInclusion hαβ) hinc)=
            integralRelativeHomologyMap n readα hreadα)

/-- Two complete internally produced stages, real adjacent band and the entire
SAME earlier-read extension packet. No success input is hidden in this output. -/
def adjacentStageReadProperty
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
        BandReadFacts hg Rband α β hα hβ hαβ B (c₂-W₂.A.b) R₂ Sret readβ

/-- ORIGINAL data only: select refined F first, then both entire stages at
eta=(c3-c2)/8. All stage/band/flow/deep/read objects are produced internally. -/
def originalAdjacentStageReadTarget : Prop :=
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
      adjacentStageReadProperty F c₂ c₃ ((c₃-c₂)/8) hg p₂ hk₂ p₃ hk₃

#print axioms ChosenStageRead
#print axioms BandReadFacts
#print axioms adjacentStageReadProperty
#print axioms originalAdjacentStageReadTarget
end Poincare4D.ActualOriginalAdjacentStageRead
