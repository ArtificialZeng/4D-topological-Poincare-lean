import H1I3InitialStripRank
import Lean

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.I3MarkedNormalFieldAudit
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport DifferentialGeometry.Manifold
open I3Middle I3StrictLower I3SmoothMiddle I3NativePeriodic I3UpperSide I3AttachingCircle
open I3Collar I3DiskSource I3AttachingAnnulus I3RelativeNormal
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let lower := ``original_lower_relative_normal_section
  for (n,m) in #[
    (lower,`H1I3OriginalLowerNormalSection),
    (``original_marked_normal_field,`H1I3OriginalMarkedNormalField),
    (``original_angular_normal_field,`H1I3OriginalAngularNormalField),
    (``fill_original_side_disk_with_admitted_collar,`H1I3CollarFilling),
    (``OriginalMarkedAnnulus.fill_original_marked_disk,`H1I3OriginalMarkedAnnulusFilling),
    (``diskBoundaryRead,`H1I3OriginalSmoothAttachingCircle),
    (``native_inward_field_on_side,`H1I3NativeUpperInwardField),
    (``left_signed_seam,`H1I3MarkedCircleSeams),(``right_signed_seam,`H1I3MarkedCircleSeams),
    (``tipStrip_rank,`H1I3AttachingTipStrips),
    (``tipStrip_radial_depth_derivative,`H1I3AttachingTipContacts),
    (``physical_interior_native,`H1I3NativeMiddle),
    (``FullUpperEmbedding,`H1I3UpperSideAssembly),(``FullLowerEmbedding,`H1I3OriginalFullLowerEmbedding),
    (``PreparedTipPair,`H1I3PreparedTipPair),(``MarkedStripGerm,`H1I3MarkedStripCompact)] do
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
    check lower (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
        ∃ v : ℝ → NativeVector,
          (ContMDiffOn 𝓘(ℝ) nativeModel.tangent ∞
            (fun t => (⟨actualAngular E K t,v t⟩ : TangentBundle nativeModel (W U)))
              (Ioo (-T.ε/8) (1/2+T.ε/8)) ∧
            ∀ t ∈ Ioo (-T.ε/8) (1/2+T.ε/8),
              v t ∉ LinearMap.range (mfderiv 𝓘(ℝ) nativeModel (actualAngular E K) t).toLinearMap) ∧
          EqOn v (leftAngularRadial T) (Iic (T.ε/32)) ∧
          EqOn v (rightAngularRadial T) (Ici (1/2-T.ε/32))))
    check ``original_marked_normal_field (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
        Nonempty (OriginalMarkedNormalField E K)))
    check ``OriginalMarkedNormalField.initial_strip_rank (← `(
      ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
        [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {s : Side} {p q : W U}
        {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)}
        {N : NeatFrontier U X} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
        {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
        (S : OriginalMarkedNormalField E K) {r : ℝ} (read : Circle × ℝ → W U) (z : Circle),
        (∀ x : TangentSpace (𝓡 1) z, mfderivWithin radialModel nativeModel read
          (radialDomain r) (z,0) (x,0) = mfderiv (𝓡 1) nativeModel (diskBoundaryRead E K) z x) →
        mfderivWithin radialModel nativeModel read (radialDomain r) (z,0) (0,1) = (S.field z).2 →
        Injective (mfderivWithin radialModel nativeModel read (radialDomain r) (z,0))))
  for (n,deps) in #[
    (``original_marked_normal_field,#[``original_angular_normal_field,``smooth_circle_descent_of_matching_turn,
      ``lower_angular_interior,``diskBoundaryRead_smooth]),
    (``original_angular_normal_field,#[``original_lower_relative_normal_section,
      ``native_inward_field_on_side,``smooth_along_cutover]),
    (``OriginalMarkedNormalField.initial_strip_rank,#[``injective_of_transverse_radial_column,
      ``diskBoundaryRead_derivative_injective]),
    (lower,#[``relative_interval_section,``splice_goodNormalGerm_of_interior,
      ``lower_angular_interior,``left_angular_normal_jet,``right_angular_normal_jet]),
    (``signedTipRadial_transverse,#[``tipStrip_rank]),
    (``signedTipRadial_inward,#[``tipStrip_radial_depth_derivative]),
    (``left_angular_normal_jet,#[``left_signed_seam]),
    (``right_angular_normal_jet,#[``right_signed_seam]),
    (``native_inward_field_on_side,#[``native_side_write_covers_side])] do
    let some v := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body for {n}"
    for d in deps do
      unless v.getUsedConstants.contains d do throwError "{n} does not directly use {d}"
  logInfo "Relative normal field exact original circle and lower types, source identities and proof arcs PASS"

  let mut roots : Array Name := #[]
  for module in #[`H1I3NormalInterpolation,`H1I3NormalCoordinateSplice,`H1I3NormalProjection,
    `H1I3RelativeIntervalSections,`H1I3SignedTipNormalJets,`H1I3InteriorNormalCoordinates,
    `H1I3InteriorNormalSplice,`H1I3OriginalLowerNormalSection,`H1I3NativeUpperInwardField,
    `H1I3AlongFieldCutover,`H1I3OriginalAngularNormalField,`H1I3PeriodicNormalFieldDescent,
    `H1I3OriginalMarkedNormalField,`H1I3InitialStripRank] do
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

#print axioms original_marked_normal_field
#print axioms OriginalMarkedNormalField.initial_strip_rank
#print axioms original_lower_relative_normal_section
#print axioms native_inward_field_on_side
#print axioms signedTipRadial_smooth
#print axioms signedTipRadial_transverse
#print axioms signedTipRadial_inward

end Poincare4D.H1.Handle.I3MarkedNormalFieldAudit
