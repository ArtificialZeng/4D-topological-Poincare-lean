import H3OriginalMiddleCollarReads
import Lean

open Lean Meta Elab Command
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualNativeWhitneyPhysicalSeam (nativeWhitneyPhysicalSeamTarget_holds)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.WholeWhitneyCollar (Lens lens lensDiam lensUpper)
open Poincare4D.ActualWhitneyCircle (ClosedDisk)

namespace Poincare4D.H3.OriginalMiddleEdge

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Expected official Lean 4.35.0"
  let seam := ``convex_physical_seam
  let original := ``original_middle_convex_strips
  let env := (← getEnv).setExporting false
  for (n, module) in #[
      (seam, `H3MiddleCollarConvexCore),
      (original, `H3OriginalMiddleCollarReads),
      (``PhysicalStripOverlap, `H3MiddleCollarConvexRaw),
      (``convexPhysicalStripResult, `H3MiddleCollarConvexRaw),
      (``nativeWhitneyPhysicalSeamTarget_holds, `NativeWhitneyPhysicalSeamCore),
      (``nativeMiddleArcChartProperty, `NativeWhitneyMiddleArcDataTarget),
      (``TubePair.d_read, `H3OriginalMiddleTubes),
      (``TubePair.a_read, `H3OriginalMiddleTubes),
      (``ChosenOriginalLensFilling, `H3OriginalInteriorLensFillingRaw),
      (``physicalCircle_retained_half_reads, `H3OriginalLensFilling)] do
    let some ix := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let actualModule := env.header.moduleNames[ix.toNat]!
    unless actualModule == module do
      throwError "Wrong owner for {n}: expected {module}, got {actualModule}"
    logInfo m!"SUPPLIER_PASS {module} {n}"

  for (n, deps) in #[
      (seam, #[``nativeWhitneyPhysicalSeamTarget_holds, ``PhysicalStripOverlap.same_inward_side]),
      (original, #[seam, ``TubePair.d_read, ``TubePair.a_read,
        ``physicalCircle_retained_half_reads])] do
    let some (.thmInfo info) := env.find? n | throwError "Missing theorem {n}"
    for dep in deps do
      unless info.value.getUsedConstants.contains dep do
        throwError "{n} does not directly use {dep}"
    logInfo m!"DIRECT_USES_PASS {n}"

  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      let actual ← inferType (← mkConstWithFreshMVarLevels n)
      unless !expected.hasMVar && (← isDefEq actual expected) do
        throwError "Exact type mismatch at {n}: {actual}"
      logInfo m!"EXACT_TYPE_PASS {n}"
    check seam (← `(∀ {X : Type} [TopologicalSpace X] [T2Space X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
        {Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞} {W : Set ℂ}
        {room sheet : Set X} {ρ l u : ℝ} {d : ℂ → X} {γ : ℝ → ℂ} {A : ℝ → X},
      nativeMiddleArcChartProperty Φ W room sheet ρ l u d γ A →
      ∀ {a b : ℝ}, a ≤ b → ∀ {J : Set ℝ}, Icc a b ⊆ J → J ⊆ Ioo l u →
      ∀ {r : ℝ} {C M : StripPoint → X} {θ : ℝ → ℝ} {n : ℝ → ℂ},
      PhysicalStripOverlap Φ A J r C M θ n →
      convexPhysicalStripResult Φ sheet γ A a b J r C M θ n))
    check original (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
      {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
      {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
      {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
      {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
      {C : BPairCertificate B first second χd χa ud vd ua va} {δ : ℝ} {V : OriginalRooms C δ}
      (Tubes : OriginalTubes V)
      (χ : Lens ≃ₜ ClosedDisk) (D : C(ClosedDisk,T.N i 7)) (F F' : C(Lens,T.N i 7)),
      ChosenOriginalLensFilling C χ D F →
      (∀ z : Lens, z.val ∈ frontier lens → F' z = F z) →
      ∀ {a b : ℝ}, a ≤ b → ∀ {J : Set ℝ}, Icc a b ⊆ J →
      (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
        J ⊆ Ioo Tubes.lower Tubes.upper) →
      ∀ {r : ℝ} {Cd Md Ca Ma : StripPoint → T.N i 7} {θd θa : ℝ → ℝ} {nd na : ℝ → ℂ},
      (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
        PhysicalStripOverlap Tubes.descending.chart (sheetRead (B.d k) χd ∘ descCurve C)
          J r Cd Md θd nd) →
      (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
        PhysicalStripOverlap Tubes.ascending.chart (sheetRead (B.a j) χa ∘ ascCurve C)
          J r Ca Ma θa na) →
      letI := (T.Nsmooth i 7).charts
      letI := (T.Nsmooth i 7).manifold
      convexPhysicalStripResult Tubes.descending.chart (range (B.d k)) (descCurve C)
        (sheetRead (B.d k) χd ∘ descCurve C) a b J r Cd Md θd nd ∧
      convexPhysicalStripResult Tubes.ascending.chart (range (B.a j)) (ascCurve C)
        (sheetRead (B.a j) χa ∘ ascCurve C) a b J r Ca Ma θa na ∧
      ∀ t : unitInterval,
        F' (lensDiam t) = sheetRead (B.d k) χd (descCurve C t.val) ∧
        F' (lensUpper t) = sheetRead (B.a j) χa (ascCurve C t.val)))

  let mut roots : Array Name := #[]
  for module in #[`H3MiddleCollarConvexRaw, `H3MiddleCollarConvexCore, `H3OriginalMiddleCollarReads] do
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

#print axioms convex_physical_seam
#print axioms original_middle_convex_strips

end Poincare4D.H3.OriginalMiddleEdge
