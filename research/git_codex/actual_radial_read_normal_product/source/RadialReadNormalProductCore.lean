import RadialReadGeometry
import RadialTubeSmooth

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

/-- The complete frozen generic consumer: all smooth geometry, the concrete
choice restriction and the old read product are genuinely produced below. -/
theorem radialReadNormalProductTarget_holds : radialReadNormalProductTarget := by
  intro P _ _ _ _ U g f₀ f₁ u v c ρ N F A hg S T a htrace p h₂ hdata hsource R hR hrI hrB hrT
  let _:=actualFullLevelSmoothChartedSpace U g hg (c+A.b/4) hrI hrB hrT
  let _ : IsManifold (𝓡∂ 4) ∞ (FullLevel U g (c+A.b/4)) :=
    actualFullLevel_isManifold U g hg (c+A.b/4) hrI hrB hrT
  let D:=ActualTubeCorrection.toIndexTwo (A.DI p) h₂ p.property
  let scale:=Real.sqrt (2*(A.qI p).ε+(A.qI p).r^2)
  obtain ⟨hscale,hsourceR,hsmoothR⟩:=actual_radial_tube_bounds F A p h₂
  obtain ⟨Vr,d0,_,hd0,_,hpos,hinv1,hinv2,_⟩:=radialSmoothTubeTarget_holds
    P U g hg c D (A.b/4) scale (div_pos A.positive (by norm_num)) hscale
      hsourceR hsmoothR hrI hrB hrT
  have hlevel : ∀s x,(g (actualChoice S T s x)=c+A.b/4 ↔ g x=c+A.b/4) ∧
      (g (actualChoice S T s x)≤c+A.b/4 ↔ g x≤c+A.b/4) := by
    rcases hdata with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hlevel,_⟩
    exact hlevel
  let L : FullLevel U g (c+A.b/4)≃ₜFullLevel U g (c+A.b/4) :=
    (actualChoice S T 0).subtype (fun x=>(hlevel 0 x).1.symm)
  have hL (y : FullLevel U g (c+A.b/4)) : (L y).val=actualChoice S T 0 y.val := rfl
  have hLi (y : FullLevel U g (c+A.b/4)) : (L.symm y).val=(actualChoice S T 0).symm y.val := rfl
  let Rrad : C(FullLevel U g (c+A.b/4),OnePoint OpenCore) :=
    R.comp ((upperLevelInclusion F A).comp ⟨L.symm,L.symm.continuous⟩)
  have hRrad (y : FullLevel U g (c+A.b/4)) :
      Rrad y=R (upperLevelInclusion F A (L.symm y)) := rfl
  obtain ⟨V,e,hV,hepoint,heread,hfibre,hclosed⟩:=
    upperLevelNormalProductProperty_holds F A a htrace p h₂ R hR
  let er : OpenCore×CoreSphere≃ₜVr := radialSourceHomeomorph.symm.trans d0.toHomeomorph
  have her_radial (w : OpenCore×CoreSphere) :
      ((er w).val).val=radialOutgoingPoint F A p h₂ w := by
    let z:=radialSourceHomeomorph.symm w
    change ((d0 z).val).val=_
    have hm:=(hd0 z).trans (actual_radial_model_point F A p h₂ z)
    have hz : radialProductSource z=w := by
      exact (radialSourceHomeomorph_apply z).symm.trans (radialSourceHomeomorph.apply_symm_apply w)
    rw [hz] at hm
    exact hm
  have her_choice (w : OpenCore×CoreSphere) :
      ((er w).val).val=actualChoice S T 0
        (upperSelectedPoint A.cut a p h₂ (closedCore w.1,closedPositiveSphere w.2)).val :=
    (her_radial w).trans (radial_choice_product_point F A hg S T a p h₂ hdata hsource w).symm
  have hmap (w : OpenCore×CoreSphere) : (er w).val=L (e w).val := by
    apply Subtype.ext
    rw [hL,hepoint]
    exact her_choice w
  have hread (w : OpenCore×CoreSphere) : Rrad (er w).val=(w.1:OnePoint OpenCore) := by
    rw [hRrad,hmap,L.symm_apply_apply]
    exact heread w
  have hVimage : (Vr:Set _)=L '' (V:Set _) := by
    ext y
    constructor
    · intro hy
      obtain ⟨w,hw⟩:=er.surjective ⟨y,hy⟩
      exact ⟨(e w).val,(e w).property,(hmap w).symm.trans (congrArg Subtype.val hw)⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨w,hw⟩:=e.surjective ⟨x,hx⟩
      have hm : (er w).val=L x := (hmap w).trans (congrArg L (congrArg Subtype.val hw))
      exact hm ▸ (er w).property
  have hVr : (Vr:Set _)={y | Rrad y≠OnePoint.infty} := by
    rw [hVimage,L.image_eq_preimage_symm,hV]
    rfl
  have hfibrerad (x : OpenCore) :
      {y : FullLevel U g (c+A.b/4) | Rrad y=(x:OnePoint OpenCore)}=
        range (fun z : CoreSphere=>(er (x,z)).val) := by
    ext y
    constructor
    · intro hy
      have ho : R (upperLevelInclusion F A (L.symm y))=(x:OnePoint OpenCore) := hy
      have hh := (Set.ext_iff.mp (hfibre x) (L.symm y)).mp ho
      obtain ⟨z,hz⟩:=hh
      refine ⟨z,?_⟩
      change (er (x,z)).val=y
      change (e (x,z)).val=L.symm y at hz
      rw [hmap,hz,L.apply_symm_apply]
    · rintro ⟨z,rfl⟩
      exact hread (x,z)
  have hclosedrad (x : OpenCore) : IsClosedEmbedding (fun z : CoreSphere=>(er (x,z)).val) := by
    have hh:=L.isClosedEmbedding.comp (hclosed x)
    convert hh using 1
    funext z
    exact hmap (x,z)
  refine ⟨L,hL,hLi,Rrad,hRrad,?_,V,Vr,e,er,hV,hepoint,heread,hVimage,hVr,hmap,
    her_choice,her_radial,hread,hfibrerad,hclosedrad,d0,?_,?_,?_,?_⟩
  · intro y
    rw [hRrad,L.symm_apply_apply]
  · intro w
    change d0 w=d0 (radialSourceHomeomorph.symm (radialProductSource w))
    rw [←radialSourceHomeomorph_apply,radialSourceHomeomorph.symm_apply_apply]
  · have hχ : D.χ=(A.DI p).χ := (toIndexTwo_fields (A.DI p) h₂ p.property).1
    simpa only [hχ] using hpos
  · have hχ : D.χ=(A.DI p).χ := (toIndexTwo_fields (A.DI p) h₂ p.property).1
    simpa only [hχ] using hinv1
  · have hχ : D.χ=(A.DI p).χ := (toIndexTwo_fields (A.DI p) h₂ p.property).1
    simpa only [hχ] using hinv2

#print axioms radialReadNormalProductTarget_holds
end Poincare4D.ActualRadialReadNormalProduct
