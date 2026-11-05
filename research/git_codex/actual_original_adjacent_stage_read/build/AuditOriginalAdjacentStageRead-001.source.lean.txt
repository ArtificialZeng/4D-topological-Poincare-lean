import OriginalAdjacentStageClassReadMain
import Lean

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




/-- Gate-local whole old tuple expansion, including the unchanged chosen read branch. -/
theorem checked_stage_payload_expanded (F : JointFamily U g f₀ f₁ u v N) (c η : ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (W : StageWitness F c η hg) :
  let ρ := W.ρ
  let A := W.A
  let S := W.S
  let E := W.E
  let e := W.e
  let a := W.a
  let C := W.C
 0<ρ ∧ ρ≤η ∧ 
      
      
        E=S.endpointHomeomorph ∧
      
        (∀x, (e x).val=E (controlledAllStrataPastingHomeomorph A x).val) ∧
        (∀x, g x.val≤c-A.b → (e x).val=x.val) ∧
        (∀y, g y.val≤c-A.b → (e.symm y).val=y.val) ∧
        (∀x, ((e x).val∈range (bottom (U:Set P)) ↔ x.val∈range (bottom (U:Set P))) ∧
          ((e x).val∈range (top (U:Set P)) ↔ x.val∈range (top (U:Set P)))) ∧
        (∀y, ((e.symm y).val∈range (bottom (U:Set P)) ↔ y.val∈range (bottom (U:Set P))) ∧
          ((e.symm y).val∈range (top (U:Set P)) ↔ y.val∈range (top (U:Set P)))) ∧
        (∀x, g x≤c-A.b → E x=x ∧ E.symm x=x) ∧
        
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
          normalizedReadFamilyProperty F A a C ∧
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
          (∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
            threeCoreConnectingProperty F A.cut a p h₃) ∧
          ∀p : InteriorAt (g:=g) (u:=u) (v:=v) c,∀h₃ : F.interior.k p.val=3,
          ∀lo hi : ℝ,∀R : RegularBand U g lo hi,
          ∀hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi,
          ∀B : SmoothTransportFamily U g hg lo hi R,∀t : ℝ,∀ht : t∈Icc lo hi,
            t≤c-A.cut.δ → nativeThreeBoundaryProperty F A.cut a hg p h₃ lo hi R hband B t ht := W.facts

variable {c ρ : ℝ}
open ActualNativeThreeLowerRead

/-- Gate-local ENTIRE root native lower/working class property, not only the outer forall. -/
theorem checked_native_working_property_expanded
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction≃ₜupperCarrier F A)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₃ : F.interior.k p.val=3)
    (lo hi : ℝ) (R : RegularBand U g lo hi)
    (hband : g p.val.val-handleHeight (indexThreeChart (F.interior.D p.val) h₃)∈Icc lo hi)
    (B : SmoothTransportFamily U g hg lo hi R) (t : ℝ) (ht : t∈Icc lo hi)
    (Q : C(A.cut.lowerSet,OnePoint OpenCore))
    (Rt : C(FullLevel U g t,OnePoint OpenCore))
    (hpoint : ∀x : A.cut.lowerSet,∀hx : g x.val=t,Rt ⟨x.val,hx⟩=Q x)
    (hpacket : nativeThreeLowerReadProperty F A a hg p h₃ lo hi R hband B t ht Q) :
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
                    (Rt.comp (originalAttachingFamily D₃ hband B t ht)) integralCanonicalSphereClass :=
  nativeThreeWorkingRead_of_lowerRead F A a hg p h₃ lo hi R hband B t ht Q Rt hpoint hpacket

/-- Gate-local ENTIRE original two-stage/read/band/native packet expansion. -/
theorem checked_original_packet_expanded :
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
      let η := (c₃-c₂)/8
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
          nativeThreeWorkingReadProperty F W₃.A W₃.a hg p₃ hk₃ α β Rband hOld₃ B t ht readβ Rt := actual_original_adjacent_stage_class_read

end Poincare4D.ActualOriginalAdjacentStageRead

open Lean Elab Command in
run_cmd do
  let env := (←getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let owned : Array Name := #[`AdjacentStageWitness,`OriginalAdjacentStageReadTarget,`OriginalAdjacentStageReadCore,`OriginalAdjacentStageReadMain,`OriginalAdjacentStageClassReadTarget,`OriginalAdjacentStageClassReadCore,`OriginalAdjacentStageClassReadMain,`AuditOriginalAdjacentStageRead]
  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut modules : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `AuditOriginalAdjacentStageRead
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard owned axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      modules := modules.insert m (modules.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if modules.getD m 0 == 0 then throwError "Missing owned module {m}"
  let producers : Array Name := #[`Poincare4D.ActualOriginalAdjacentStageRead.actual_original_adjacent_stage_read,`Poincare4D.ActualOriginalAdjacentStageRead.actual_original_adjacent_stage_class_read]
  let targets : Array Name := #[`Poincare4D.ActualOriginalAdjacentStageRead.originalAdjacentStageReadTarget,`Poincare4D.ActualOriginalAdjacentStageRead.originalAdjacentStageClassReadTarget]
  let literals : Array Name := #[`Poincare4D.ActualOriginalAdjacentStageRead.actual_original_adjacent_stage_read_literal,`Poincare4D.ActualOriginalAdjacentStageRead.actual_original_adjacent_stage_class_read_literal]
  for i in [:producers.size] do
    let some ci := env.find? producers[i]! | throwError "Missing actual producer"
    unless ci.type == mkConst targets[i]! do throwError "Changed exact frozen raw producer type"
    let some (.defnInfo ti) := env.find? targets[i]! | throwError "Missing frozen raw"
    let some li := env.find? literals[i]! | throwError "Missing literal consumer"
    unless (←liftTermElabM <| Meta.isDefEq li.type ti.value) do throwError "Changed expanded literal"
    liftIO <| IO.println s!"SUPPLIED {producers[i]!} {targets[i]!}"
    liftIO <| IO.println s!"LITERAL {literals[i]!} {targets[i]!}"
  let some expanded := env.find? `Poincare4D.ActualOriginalAdjacentStageRead.checked_native_working_property_expanded | throwError "Missing expanded native property"
  let some original := env.find? `Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingRead_of_lowerRead | throwError "Missing native supplier"
  unless (←liftTermElabM <| Meta.isDefEq expanded.type original.type) do throwError "Changed full expanded native property"
  let some full := env.find? `Poincare4D.ActualOriginalAdjacentStageRead.checked_original_packet_expanded | throwError "Missing expanded original packet"
  let some (.defnInfo raw) := env.find? `Poincare4D.ActualOriginalAdjacentStageRead.originalAdjacentStageClassReadTarget | throwError "Missing raw"
  unless (←liftTermElabM <| Meta.isDefEq full.type raw.value) do throwError "Changed full expanded original packet"
  let mut seen : Std.HashSet Name := {}
  let mut stack := producers ++ literals
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unknown actual closure constant {n}"
      if ci.isUnsafe then throwError "Unsafe actual closure {n}"
      if ci.isAxiom && !allowed.contains n then throwError "Nonstandard actual closure axiom {n}"
      let vals : Array Expr := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | _ => #[]
      for e in vals.push ci.type do
        for k in e.getUsedConstants do
          unless seen.contains k do stack := stack.push k
  let required : Array Name := #[`Poincare4D.ActualOriginalAdjacentStageRead.exists_stage_witness,`Poincare4D.ActualOriginalAdjacentStageRead.stage_witness_chosen_read,`Poincare4D.ActualOriginalAdjacentStageRead.originalAdjacentStageReadTarget_holds,`Poincare4D.ActualOriginalAdjacentStageRead.nativeThreeWorkingRead_of_lowerRead,`Poincare4D.ActualOriginalAdjacentStageRead.originalAdjacentStageClassReadTarget_holds,`Poincare4D.ActualOriginalSameBandSmallNativeBelt.actual_original_same_band_small_native_belt,`Poincare4D.ActualRefinedAdjacentCountBand.actual_refined_adjacent_count_band,`Poincare4D.ActualNativeThreeLowerRead.actual_native_three_lower_read,`Poincare4D.RegularLevelSmoothTransport.SmoothTransportFamily.inverse_flow,`Poincare4D.ActualSameBandReadExtension.sameBandReadExtensionProperty,`Poincare4D.ActualSameBandReadExtension.sameBandRetractionSpecification,`DifferentialGeometry.Topology.integralSingularHomologyMap_comp]
  for n in required do
    unless seen.contains n do throwError "Missing actual supplier {n}"
    liftIO <| IO.println s!"USES {n}"
    if let some i := env.getModuleIdxFor? n then
      liftIO <| IO.println s!"PROVIDER {env.header.moduleNames[i.toNat]!} {n}"
  for forbidden in #[`Poincare4D.ActualFreeFaceLevelIsotopy.radial_suspension_endpoint,
      `Poincare4D.ActualFreeFaceLevelIsotopy.radialSuspensionTarget_holds] do
    if seen.contains forbidden then throwError "Unaccepted replacement special suspension {forbidden}"
  liftIO <| IO.println "FULL_GATE_LOCAL_STAGE_FACTS_ORIGINAL_PACKET_AND_NATIVE_WORKING_PROPERTIES_EXPANDED"
  liftIO <| IO.println "ACTUAL_ORIGINAL_BOTH_COMPLETE_STAGE_WITNESSES_SAME_R2_RBAND_B_WHOLE_S13_PACKET_MIDPOINT_DEEP_LOWER3_NATIVE_PHYSICAL_AND_LES_WORKING_READ_CLASS_NOT_BASIS_ROLE_ORIENTATION_COUNT_WHITNEY"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} CLOSURE {seen.size} SUPPLIERS {required.size} EXACT_TARGETS 2 LITERALS 2 STD3 {allowed}"
