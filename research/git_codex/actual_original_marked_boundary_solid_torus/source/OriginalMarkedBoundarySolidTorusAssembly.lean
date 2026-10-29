import OriginalMarkedBoundarySolidTorusTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalMarkedBoundarySolidTorus
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualOriginalCanonicalBoundaryJet
open ActualMarkedComparisonPhysicalRoom
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualTruncatedThirdCoreIncidence (betaPt)

/-- Conditional SAME-original assembly. Root must actually supply the generic
full physical marking factory; no success premise is claimed eliminated yet. -/
theorem originalMarkedBoundarySolidTorusFromReady_of_geometry
    (hGeometry : markedBoundarySolidTorusTarget) : originalMarkedBoundarySolidTorusFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hReady
  unfold OriginalCanonicalBoundaryJetReady at hReady
  unfold OriginalMarkedBoundarySolidTorusReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  have hsource : ∀ u : Circle, ((u:ℂ),(β:ℂ))∈(ieMarkedChart T v hT j).source := by
    intro u
    exact ActualIncomingNativeCutNextSpec.incoming_marked_chart_annulus T hT v j
      (ActualCassonMarkedNullityNextSpec.unit_mem_annulus u β)
  have hphysical := hGeometry (ieSet T v) cap (ieMarkedChart T v hT j) (β:ℂ) (a/2)
    (by linarith) (fun z hz => (hmark z hz).2) hsource
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact fun h => ⟨h,hphysical⟩

theorem originalMarkedBoundarySolidTorusPair_of_geometry
    (hGeometry : markedBoundarySolidTorusTarget) : originalMarkedBoundarySolidTorusPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := originalCanonicalBoundaryJetPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalMarkedBoundarySolidTorusFromReady_of_geometry hGeometry T hT w g hReady⟩

theorem originalMarkedBoundarySolidTorusForget : originalMarkedBoundarySolidTorusForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalMarkedBoundarySolidTorusReady OriginalCanonicalBoundaryJetReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact And.left

theorem originalMarkedBoundarySolidTorusPairForget : originalMarkedBoundarySolidTorusPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalMarkedBoundarySolidTorusForget T hT w g hReady⟩

end Poincare4D.ActualOriginalMarkedBoundarySolidTorus
#print axioms Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReady_of_geometry
#print axioms Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForget

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    let own := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]! == `OriginalMarkedBoundarySolidTorusAssembly
      | none => true
    if own then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      liftIO <| IO.println s!"CONDITIONAL_AUDIT {n} {axs}"
  for (p,t) in #[(`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReady_of_geometry, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusFromReadyTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPair_of_geometry, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairTarget)] do
    let some ci := env.find? p | throwError "Missing conditional producer {p}"
    match ci.type with
    | .forallE _ domain body _ =>
      unless domain == mkConst `Poincare4D.ActualMarkedComparisonPhysicalRoom.markedBoundarySolidTorusTarget && body == mkConst t do
        throwError "Changed exact conditional type {p}"
    | _ => throwError "Missing explicit geometry condition {p}"
    liftIO <| IO.println s!"CONDITIONAL {p} GEOMETRY_INPUT_EXPLICIT {t}"
  for (p,t) in #[(`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForget, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusForgetTarget),
    (`Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairForget, `Poincare4D.ActualOriginalMarkedBoundarySolidTorus.originalMarkedBoundarySolidTorusPairForgetTarget)] do
    let some ci := env.find? p | throwError "Missing forget {p}"
    unless ci.type == mkConst t do throwError "Changed exact forget raw {p}"
    liftIO <| IO.println s!"SUPPLIED_FORGET {p} {t}"
  liftIO <| IO.println s!"ALL_CONDITIONAL {count} STD3 {allowed}; FULL_ORIGINAL_SOLID_TORUS_UNSUPPLIED"
