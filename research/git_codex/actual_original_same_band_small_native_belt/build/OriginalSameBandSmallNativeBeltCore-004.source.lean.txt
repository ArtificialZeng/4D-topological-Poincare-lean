import OriginalSameBandSmallNativeBeltTarget
import SmallNativeBeltShellMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalSameBandSmallNativeBelt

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
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}

omit [T2Space P] in
/-- Reuse the existing entire native normal interpolation, on the SAME old
belt tube and every legitimate parameter; no third handle or transversality
assumption is needed for this existing geometric Homotopy. -/
theorem originalParallelBeltHomotopy
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    {lo hi c₂ : ℝ} (Rband : RegularBand U g lo hi)
    (D₂ : MorseChart 5 2 two_le_five c₂ fiveModel g)
    (hOld : c₂+(handleRadius D₂)^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi)
    (ν₀ ν₁ : NormalBall (handleRadius D₂)) :
    ∃H : (originalParallelBeltFamily D₂ hOld B t ht ν₀).Homotopy
      (originalParallelBeltFamily D₂ hOld B t ht ν₁),
      ∀sz,H sz=originalParallelBeltFamily D₂ hOld B t ht
        (normalInterpolate ν₀ ν₁ sz.1) sz.2 := by
  let _ := bandLevelChartedSpace Rband hg (c₂+(handleRadius D₂)^2/2) hOld
  let _ := bandLevelChartedSpace Rband hg t ht
  let O := transportedTubeOpen (B.maps _ hOld t ht) (beltTubeOpen U g D₂)
  let T := bandBeltTube D₂ hOld B t ht
  have hn (ν : NormalBall (handleRadius D₂)) :
      nativeTubeSphere O T ν=originalParallelBeltFamily D₂ hOld B t ht ν := by
    apply ContinuousMap.ext
    intro z
    rfl
  let H₀ := nativeParallelHomotopy O T ν₀ ν₁
  let H := H₀.cast (hn ν₀) (hn ν₁)
  refine ⟨H,?_⟩
  intro sz
  change nativeTubeFamily O T (normalInterpolate ν₀ ν₁ sz.1,sz.2)=_
  rfl

/-- Actual composition of the retained-S upper-level finish with the fixed
SAME-B original shell and existing native parallel interpolation. -/
theorem sameBandSmallNativeBeltProperty_holds
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (hE : E=S.endpointHomeomorph)
    (e : (A.cut.lowerSet∪range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (hevalue : ∀x,(e x).val=E (controlledAllStrataPastingHomeomorph A x).val)
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _))
    (ha : ∀z,(a z).val=(e (A.cut.unionHomeomorph hg.continuous z)).val)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (lo hi : ℝ) (Rband : RegularBand U g lo hi)
    (hα : c+A.b/4∈Icc lo hi)
    (hOld : g p.val.val+(handleRadius (indexTwoChart (F.interior.D p.val) h₂))^2/2∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi Rband) (t : ℝ) (ht : t∈Icc lo hi) :
    sameBandSmallNativeBeltProperty F A a S hg p h₂ lo hi Rband hα hOld B t ht := by
  let _ := bandLevelChartedSpace Rband hg (c+A.b/4) hα
  let _ := bandLevelChartedSpace Rband hg t ht
  obtain ⟨γ,hcoord,hzero,b₀,b₁,hb₀,hb₁,K,hK⟩ :=
    actual_retained_cocore_finish P U g f₀ f₁ u v N F c ρ A hg.continuous
      S E hE e hevalue a ha p h₂
  obtain ⟨Y,_hr,_hradii,hYaxis,_hint,hY,_hlevels,small,_old,hsmall,_hYstart,
    _hold,_hYend,fSmall,fOld,hfSmall,hfOld,hfParallel,Kshell,hKshell,hKvalue,_hKmaps,hKends⟩ :=
    actual_small_native_belt_band_shell P U g f₀ f₁ u v N F c ρ A hg p h₂
      lo hi Rband hα hOld B t ht
  let φ : C(FullLevel U g (c+A.b/4),FullLevel U g t) :=
    ⟨B.maps _ hα t ht,(B.maps _ hα t ht).continuous⟩
  let fCurrent : C(CoreSphere,FullLevel U g t) := φ.comp b₀
  have hbsmall : b₁=small := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (hb₁ z).trans (hsmall z).symm
  let Kfinish : fCurrent.Homotopy fSmall :=
    { toContinuousMap := φ.comp K.toContinuousMap
      map_zero_left := by
        intro z
        change φ (K (0,z))=φ (b₀ z)
        exact congrArg φ (K.apply_zero z)
      map_one_left := by
        intro z
        change φ (K (1,z))=fSmall z
        calc
          φ (K (1,z))=φ (b₁ z) := congrArg φ (K.apply_one z)
          _=φ (small z) := congrArg (fun q : C(CoreSphere,FullLevel U g (c+A.b/4))=>φ (q z)) hbsmall
          _=fSmall z := (hfSmall z).symm }
  have hcurrent (z : CoreSphere) :
      g (upperSelectedPoint A.cut a p h₂
        ((⟨0,by simp⟩:ClosedCell 2),closedPositiveSphere z)).val=c+A.b/4 := by
    rw [←hb₀ z]
    exact (b₀ z).property
  have hfinish (sz : unitInterval×CoreSphere) :
      g (S.dynamics.flow (γ sz,(sz.1:ℝ)) (1-(sz.1:ℝ))).1=c+A.b/4 := by
    rw [←hK sz.1 sz.2]
    exact (K sz).property
  dsimp only [sameBandSmallNativeBeltProperty]
  refine ⟨γ,?_,(fun sz=>hzero sz.1 sz.2),hcurrent,hfinish,
    fCurrent,fSmall,fOld,?_,?_,hfOld,hfParallel,Kfinish,?_,?_,Kshell,?_,hKvalue,?_,
    Kfinish.trans Kshell,rfl,?_⟩
  · intro sz
    exact hcoord sz.1 sz.2
  · intro z
    apply Subtype.ext
    change (B.maps _ hα t ht (b₀ z)).val=_
    exact congrArg (fun q : FullLevel U g (c+A.b/4)=>(B.maps _ hα t ht q).val)
      (Subtype.ext (hb₀ z))
  · intro z
    rw [hfSmall z,B.apply_flow]
    exact congrArg (fun x=>B.dynamics.flow x ((c+A.b/4)-t)) (hsmall z)
  · intro sz
    change (B.maps _ hα t ht (K sz)).val=_
    exact congrArg (fun q : FullLevel U g (c+A.b/4)=>(B.maps _ hα t ht q).val)
      (Subtype.ext (hK sz.1 sz.2))
  · intro sz
    exact (Kfinish sz).property
  · intro sz
    simpa only [hYaxis sz] using hKshell sz
  · intro sz
    simpa only [hYaxis sz] using hKends sz
  · intro ν
    let D₂ := indexTwoChart (F.interior.D p.val) h₂
    let ν₀ : NormalBall (handleRadius D₂) := ⟨0,by simpa using beltNormalRadius_pos D₂⟩
    let fν := originalParallelBeltFamily D₂ hOld B t ht ν
    have hold : fOld=originalParallelBeltFamily D₂ hOld B t ht ν₀ := by
      apply ContinuousMap.ext
      exact hfParallel
    obtain ⟨H,hH⟩ := originalParallelBeltHomotopy hg Rband D₂ hOld B t ht ν₀ ν
    let H' : fOld.Homotopy fν := H.cast hold.symm rfl
    refine ⟨fν,(fun _=>rfl),H',?_,(Kfinish.trans Kshell).trans H',rfl⟩
    intro sz
    exact hH sz

theorem sameBandSmallNativeBeltTarget_holds : sameBandSmallNativeBeltTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v N F c ρ A hg S E hE e hevalue a ha p h₂
    lo hi Rband hα hOld B t ht
  exact sameBandSmallNativeBeltProperty_holds F A hg S E hE e hevalue a ha p h₂
    lo hi Rband hα hOld B t ht

#print axioms originalParallelBeltHomotopy
#print axioms sameBandSmallNativeBeltProperty_holds
#print axioms sameBandSmallNativeBeltTarget_holds
end Poincare4D.ActualOriginalSameBandSmallNativeBelt
