import H1I3AttachingTipUpperNormals
import H1I3LocalStripCommonWidth
import H1I3MarkedAnnulusSmallerShell
import H1I3OriginalMarkedAnnulusFilling
import H1I3MatchedLocalStrips
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3AttachingAnnulusAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar I3DiskSource I3AttachingAnnulus
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let tip := ``tipStrip_rank
  let ann := ``MarkedStripGerm.original_annulus
  let fill := ``OriginalMarkedAnnulus.fill_original_marked_disk
  for (n,m) in #[
    (tip,`H1I3AttachingTipStrips),(ann,`H1I3OriginalMarkedAnnulus),
    (fill,`H1I3OriginalMarkedAnnulusFilling),
    (``stripGerm_of_matched_local_strips,`H1I3MatchedLocalStrips),
    (``original_upper_tip_normals,`H1I3AttachingTipUpperNormals),
    (``left_signed_seam,`H1I3MarkedCircleSeams),(``right_signed_seam,`H1I3MarkedCircleSeams),
    (``SmoothMarkedAttachingCircle,`H1I3OriginalSmoothAttachingCircle),
    (``original_marked_circle_with_whiskers,`H1I3OriginalSmoothAttachingCircle),
    (``FullUpperEmbedding,`H1I3UpperSideAssembly),(``FullLowerEmbedding,`H1I3OriginalFullLowerEmbedding),
    (``PreparedTipPair,`H1I3PreparedTipPair),(``CollarAnnulus,`H1I3CollarAnnulus),
    (``lowerOnAnnulus,`H1I3CollarTraces),(``upperOnAnnulus,`H1I3CollarTraces),
    (``fill_original_side_disk_with_admitted_collar,`H1I3CollarFilling)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing import identity at {n}"
    let owner := env.header.moduleNames[ix.toNat]!
    unless owner == m do throwError "Wrong owner for {n}: {owner} instead of {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let ty ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let ty ← instantiateMVars ty
      let ci ← getConstInfo n
      unless !ty.hasMVar && (← isDefEq ci.type ty) do
        throwError "Exact type mismatch at {n}: {ci.type}"
    check tip (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p : W U}
        {G : Set (W U)} (C : NativeTipBox U s p G) {v : Euclidean4},
        ‖v‖ = C.radius/2 → ∀ (first : Bool) {z : ℝ × ℝ}, z ∈ tipStripDomain C →
        Injective (mfderivWithin 𝓘(ℝ,ℝ × ℝ) nativeModel (tipStrip C v first) (tipStripDomain C) z)))
    check ann (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
        MarkedStripGerm E K → Nonempty (OriginalMarkedAnnulus E K)))
    check fill (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L : Path p q}
        {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
        (left : Path p p₀) (right : Path q₀ q)
        (ηL : ((left.trans γ).trans right).Homotopy L)
        (T₀ : PreparedTipPair R m b N s L ((left.trans δ).trans right))
        {D₀ : EmbeddedLowerMiddle T₀} (E₀ : FullLowerEmbedding D₀) (K₀ : FullUpperEmbedding T₀)
        (M : OriginalMarkedAnnulus E₀ K₀),
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ t, left t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
        (∀ t, right t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        ∃ (v : ℝ) (hv : M.r < v) (_hv₁ : v < 1) (F : C(ClosedDisk,W U)),
          (∀ z, F z ∈ H1.band R m b) ∧
          (∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) ∧
          IsEmbedding (fun z : outerRegion v => F z.val) ∧
          (∀ t, F (lowerSemicircle t) = longitudePath E₀.improved.lower t) ∧
          (∀ t, F (upperSemicircle t) = longitudePath K₀.upper t)))
  for (n,deps) in #[
    (``left_tip_strip_boundary,#[``left_signed_seam]),
    (``right_tip_strip_boundary,#[``right_signed_seam]),
    (tip,#[``tipStrip_left_inverse,``mfderiv_comp_mfderivWithin]),
    (ann,#[``MarkedStripGerm.original_annulus_exact]),
    (``MarkedStripGerm.original_annulus_exact,#[``MarkedStripGerm.thin,``shell_rank_of_strip,``polar_boundary]),
    (``original_upper_tip_normals,#[``original_smooth_marked_attaching_circle,
      ``upper_half_tipStrip_actual_depth,``left_tip_strip_boundary,``right_tip_strip_boundary]),
    (``actual_tip_local_strip,#[ ``tip_local_angle_coordinate,``tipStrip_rank,
      ``tipStrip_radial_depth_derivative]),
    (``original_annulus_of_matched_local_strips,#[``stripGerm_of_matched_local_strips_exact,
      ``MarkedStripGerm.original_annulus_exact]),
    (fill,#[``original_marked_circle_with_whiskers,``fill_original_side_disk_with_admitted_collar,
      ``OriginalMarkedAnnulus.lower_path,``OriginalMarkedAnnulus.upper_path])] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    for d in deps do
      unless v.getUsedConstants.contains d do throwError "{n} does not directly use {d}"
  logInfo "H1 I3 attaching annulus literal types, source identities and proof arcs PASS"

  let mut roots : Array Name := #[]
  for module in #[`H1I3AttachingTipStrips,`H1I3AttachingTipContacts,`H1I3AttachingAnnulusPolar,
    `H1I3MarkedStripCompact,`H1I3MatchedLocalStrips,`H1I3OriginalMarkedAnnulus,
    `H1I3OriginalMarkedAnnulusFilling,`H1I3AttachingTipPatches,
    `H1I3MarkedAnnulusFromLocalStrips,`H1I3MarkedAnnulusSmallerShell,`H1I3LocalStripCommonWidth,
    `H1I3AttachingTipUpperNormals] do
    let some ix := env.getModuleIdx? module | throwError "Missing module {module}"
    let some mod := env.header.moduleData[ix.toNat]? | throwError "Missing module data {module}"
    unless !mod.constNames.isEmpty do throwError "No owned declarations in {module}"
    for n in mod.constNames do
      let some ci := env.find? n | throwError "Missing owned declaration {n}"
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some ix.toNat do
        throwError "Wrong owned origin for {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
      roots := roots.push n
    logInfo m!"OWNED_MODULE {module} declarations={mod.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let runtime := #[
    (`Lean.Name.anonymous,`Lean.Name.anonymous._override),
    (`Lean.Name.str,`Lean.Name.str._override),
    (`Lean.Name.num,`Lean.Name.num._override),
    (`Nat.repr,`Nat.reprFast),
    (`List.attachWith, Name.str (Name.str (Name.num `_private.Init.Data.List.Attach 0) "List") "attachWithImpl"),
    (`Array.foldlM,`Array.foldlMUnsafe)]
  let mut overrides : Array (Name × Name) := #[]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut pending := roots
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if let some impl := Lean.Compiler.getImplementedBy? env n then
        let some ix := env.getModuleIdxFor? n | throwError "Unowned implementation {n}"
        unless (runtime.contains (n,impl)) && env.header.moduleNames[ix.toNat]!.toString.startsWith "Init." do
          throwError "Unexpected implementation override {n} → {impl}"
        overrides := overrides.push (n,impl)
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo info => #[info.value]
        | .defnInfo info => #[info.value]
        | .opaqueInfo info => #[info.value]
        | .recInfo info => info.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo info => info.all ++ info.ctors
        | .ctorInfo info => [info.induct]
        | .recInfo info => info.all ++ info.rules.map RecursorRule.ctor
        | _ => []
      for name in structural do
        unless seen.contains name do pending := pending.push name
      for expr in values.push ci.type do
        for name in expr.getUsedConstants do
          unless seen.contains name do pending := pending.push name
  for (n, impl) in overrides do
    if seen.contains impl then throwError "Runtime override {impl} cited in the kernel closure of {n}"
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"
  logInfo m!"INIT_RUNTIME_OVERRIDE_PASS {overrides}"
  logInfo m!"AUDIT PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms left_signed_seam
#print axioms right_signed_seam
#print axioms seam_depth_hasDerivAt_zero
#print axioms original_smooth_marked_attaching_circle
#print axioms original_marked_circle_with_whiskers

#print axioms original_upper_tip_normals
#print axioms tipStrip_rank
#print axioms left_tip_strip_boundary
#print axioms right_tip_strip_boundary
#print axioms stripGerm_of_matched_local_strips
#print axioms original_annulus_of_variable_local_strips
#print axioms MarkedStripGerm.original_annulus
#print axioms OriginalMarkedAnnulus.fill_original_marked_disk

end Poincare4D.H1.Handle.I3AttachingAnnulusAudit
