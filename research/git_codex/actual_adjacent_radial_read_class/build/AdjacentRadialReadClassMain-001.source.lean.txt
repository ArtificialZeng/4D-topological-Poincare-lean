import AdjacentRadialReadClassCore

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

/-- SAME fixed actual stage/read, with all working sources and degrees. -/
theorem actual_same_stage_radial_band_read : sameStageRadialBandReadTarget :=
  sameStageRadialBandReadTarget_holds

/-- BOTH complete original stages and entire native3 LES retained unchanged. -/
theorem actual_original_adjacent_radial_native_read : originalAdjacentRadialNativeReadTarget :=
  originalAdjacentRadialNativeReadTarget_holds

theorem actual_same_stage_radial_band_read_literal :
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
      let α := c+W.A.b/4
  let scale := Real.sqrt (2*(W.A.qI p).ε+(W.A.qI p).r^2)
  let _ := actualFullLevelSmoothChartedSpace U g hg α hrI hrB hrT
  let _ := bandLevelChartedSpace Rband hg t ht
  ∃L : FullLevel U g α≃ₜFullLevel U g α,
    (∀y,(L y).val=actualChoice W.S T 0 y.val) ∧
    (∀y,(L.symm y).val=(actualChoice W.S T 0).symm y.val) ∧
  ∃Rrad : C(FullLevel U g α,OnePoint OpenCore),
    (∀y,Rrad y=R₂ (upperLevelInclusion F W.A (L.symm y))) ∧
    (∀y,Rrad (L y)=R₂ (upperLevelInclusion F W.A y)) ∧
  ∃V Vr : Opens (FullLevel U g α),
    ∃e : OpenCore×CoreSphere≃ₜV,
    ∃er : OpenCore×CoreSphere≃ₜVr,
      (V:Set _)={y | R₂ (upperLevelInclusion F W.A y)≠OnePoint.infty} ∧
      (∀w,((e w).val).val=(upperSelectedPoint W.A.cut W.a p hk
        (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,R₂ (upperLevelInclusion F W.A (e w).val)=(w.1:OnePoint OpenCore)) ∧
      (Vr:Set _)=L '' (V:Set _) ∧
      (Vr:Set _)={y | Rrad y≠OnePoint.infty} ∧
      (∀w,(er w).val=L (e w).val) ∧
      (∀w,((er w).val).val=actualChoice W.S T 0
        (upperSelectedPoint W.A.cut W.a p hk (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,((er w).val).val=radialOutgoingPoint F W.A p hk w) ∧
      (∀w,Rrad (er w).val=(w.1:OnePoint OpenCore)) ∧
      (∀x : OpenCore,{y : FullLevel U g α | Rrad y=(x:OnePoint OpenCore)}=
        range (fun z : CoreSphere=>(er (x,z)).val)) ∧
      (∀x : OpenCore,IsClosedEmbedding (fun z : CoreSphere=>(er (x,z)).val)) ∧
      ∃d : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Vr,
        (∀w,d w=er (radialProductSource w)) ∧
        (∀y : Vr,0<‖posPart two_le_five ((W.A.DI p).χ.symm y.val.val)‖) ∧
        (∀y : Vr,(d.symm y).1.val=scale⁻¹ •
          negPart two_le_five ((W.A.DI p).χ.symm y.val.val)) ∧
        (∀y : Vr,(d.symm y).2.val=
          (‖posPart two_le_five ((W.A.DI p).χ.symm y.val.val)‖)⁻¹ •
            posPart two_le_five ((W.A.DI p).χ.symm y.val.val))
        ∧ Rrad=radialCollapseRead Vr d
        ∧ (∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g α)) (n : ℕ),
          integralSingularHomologyMap n ((radialCollapseRead Vr d).comp f)=
            integralSingularHomologyMap n ((R₂.comp (upperLevelInclusion F W.A)).comp f))
        ∧ ∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g t)) (n : ℕ),
          integralSingularHomologyMap n
            ((radialCollapseRead Vr d).comp
              ((⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩ :
                C(FullLevel U g t,FullLevel U g α)).comp f))=
          integralSingularHomologyMap n (Rt.comp f) :=
  actual_same_stage_radial_band_read

theorem actual_original_adjacent_radial_native_read_literal :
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
      ∃W₂ : StageWitness F c₂ ((c₃-c₂)/8) hg,∃W₃ : StageWitness F c₃ ((c₃-c₂)/8) hg,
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
          ∃T : GeneralComparisonSuspension U (normalizedFamily W₂.A) (W₂.A.b/200),
    fixedRoundingRadialData F W₂.A W₂.S p₂ T ∧
    (∀z : W₂.A.cut.adjunction,actualChoice W₂.S T 0 (W₂.a z).val=
      T.endpointHomeomorph (controlledAllStrataPastingHomeomorph W₂.A
        (W₂.A.cut.unionHomeomorph hg.continuous z)).val) ∧
    ∃hrI : ∀y : FullLevel U g (c₂+W₂.A.b/4),nativeModel.IsInteriorPoint y.val →
      ¬IsCriticalPointAt nativeModel g y.val,
    ∃hrB : ∀x : P,g (bottom (U:Set P) x)=c₂+W₂.A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P=>g (bottom (U:Set P) x)) x,
    ∃hrT : ∀x : U,g (top (U:Set P) x)=c₂+W₂.A.b/4 →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U=>g (top (U:Set P) x)) x,
      let α := c₂+W₂.A.b/4
  let scale := Real.sqrt (2*(W₂.A.qI p₂).ε+(W₂.A.qI p₂).r^2)
  let _ := actualFullLevelSmoothChartedSpace U g hg α hrI hrB hrT
  let _ := bandLevelChartedSpace Rband hg t ht
  ∃L : FullLevel U g α≃ₜFullLevel U g α,
    (∀y,(L y).val=actualChoice W₂.S T 0 y.val) ∧
    (∀y,(L.symm y).val=(actualChoice W₂.S T 0).symm y.val) ∧
  ∃Rrad : C(FullLevel U g α,OnePoint OpenCore),
    (∀y,Rrad y=R₂ (upperLevelInclusion F W₂.A (L.symm y))) ∧
    (∀y,Rrad (L y)=R₂ (upperLevelInclusion F W₂.A y)) ∧
  ∃V Vr : Opens (FullLevel U g α),
    ∃e : OpenCore×CoreSphere≃ₜV,
    ∃er : OpenCore×CoreSphere≃ₜVr,
      (V:Set _)={y | R₂ (upperLevelInclusion F W₂.A y)≠OnePoint.infty} ∧
      (∀w,((e w).val).val=(upperSelectedPoint W₂.A.cut W₂.a p₂ hk₂
        (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,R₂ (upperLevelInclusion F W₂.A (e w).val)=(w.1:OnePoint OpenCore)) ∧
      (Vr:Set _)=L '' (V:Set _) ∧
      (Vr:Set _)={y | Rrad y≠OnePoint.infty} ∧
      (∀w,(er w).val=L (e w).val) ∧
      (∀w,((er w).val).val=actualChoice W₂.S T 0
        (upperSelectedPoint W₂.A.cut W₂.a p₂ hk₂ (closedCore w.1,closedPositiveSphere w.2)).val) ∧
      (∀w,((er w).val).val=radialOutgoingPoint F W₂.A p₂ hk₂ w) ∧
      (∀w,Rrad (er w).val=(w.1:OnePoint OpenCore)) ∧
      (∀x : OpenCore,{y : FullLevel U g α | Rrad y=(x:OnePoint OpenCore)}=
        range (fun z : CoreSphere=>(er (x,z)).val)) ∧
      (∀x : OpenCore,IsClosedEmbedding (fun z : CoreSphere=>(er (x,z)).val)) ∧
      ∃d : NormalSphereProduct 1 ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Vr,
        (∀w,d w=er (radialProductSource w)) ∧
        (∀y : Vr,0<‖posPart two_le_five ((W₂.A.DI p₂).χ.symm y.val.val)‖) ∧
        (∀y : Vr,(d.symm y).1.val=scale⁻¹ •
          negPart two_le_five ((W₂.A.DI p₂).χ.symm y.val.val)) ∧
        (∀y : Vr,(d.symm y).2.val=
          (‖posPart two_le_five ((W₂.A.DI p₂).χ.symm y.val.val)‖)⁻¹ •
            posPart two_le_five ((W₂.A.DI p₂).χ.symm y.val.val))
        ∧ Rrad=radialCollapseRead Vr d
        ∧ (∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g α)) (n : ℕ),
          integralSingularHomologyMap n ((radialCollapseRead Vr d).comp f)=
            integralSingularHomologyMap n ((R₂.comp (upperLevelInclusion F W₂.A)).comp f))
        ∧ ∀ (X : Type) [TopologicalSpace X] (f : C(X,FullLevel U g t)) (n : ℕ),
          integralSingularHomologyMap n
            ((radialCollapseRead Vr d).comp
              ((⟨(B.maps α hα t ht).symm,(B.maps α hα t ht).symm.continuous⟩ :
                C(FullLevel U g t,FullLevel U g α)).comp f))=
          integralSingularHomologyMap n (Rt.comp f)) :=
  actual_original_adjacent_radial_native_read


#print axioms actual_same_stage_radial_band_read
#print axioms actual_original_adjacent_radial_native_read
#print axioms actual_same_stage_radial_band_read_literal
#print axioms actual_original_adjacent_radial_native_read_literal
end Poincare4D.ActualAdjacentRadialReadClass
