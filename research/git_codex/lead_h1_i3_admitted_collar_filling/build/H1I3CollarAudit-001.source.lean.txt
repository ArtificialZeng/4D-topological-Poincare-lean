import H1I3CollarRelative
import Lean

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap Manifold ContDiff
namespace Poincare4D.H1.Handle.I3CollarAudit
open I3DiskSource I3Collar Section10Skeleton OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology

example {T : Type} [TopologicalSpace T] (Y S : Set T) (h : S ⊆ Y) :
    RelativePi1Zero S Y h ↔ ∀ p q : S, ∀ γ : Path (inc S Y h p) (inc S Y h q),
      ∃ δ : Path p q, γ.Homotopic (δ.map (f := ⇑(inc S Y h)) (inc S Y h).continuous) := Iff.rfl

example {r u v : ℝ} (hu : 0 < u) (huv : u < v) (hrv : r ≤ v) (hv : v ≤ 1)
    (z : ClosedDisk) (h : z ∈ middleRegion u v) :
    (middlePoint hu huv hrv hv z h).val =
      ((1 - (1-v) * ((‖(z : ℂ)‖-u)/(v-u))) / ‖(z : ℂ)‖) • (z : ℂ) := rfl

example {u : ℝ} (hu : 0 < u) (z : ClosedDisk) (h : z ∈ innerRegion u) :
    (innerPoint hu z h).val = u⁻¹ • (z : ℂ) := rfl

example {r : ℝ} (hr : r ≤ 1) (t : unitInterval) :
    (lowerOnAnnulus hr t).val = (lowerSemicircle t : ℂ) ∧
    (upperOnAnnulus hr t).val = (upperSemicircle t : ℂ) := ⟨rfl,rfl⟩

-- Use the original finite disk's exact pullback to discharge the band input for Δ.
example {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} (R : OriginalRealization U)
    (m b : ℕ) {p q : W U} {γ δ : Path p q} (Δ : γ.Homotopy δ)
    (D : C(ClosedDisk,W U)) (hband : ∀ w, D w ∈ H1.band R m b)
    (hread : ∀ z, D (diskQuotient z) = Δ z) (z : I3DiskSource.Square) :
    Δ z ∈ H1.band R m b :=
  hread z ▸ hband (diskQuotient z)

open Lean Meta Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let fill := ``fill_original_side_disk_with_admitted_collar
  let relative := ``original_path_relativePi1_clause_of_collaredDisk
  let owners : Array (Name × Name) := #[
    (fill, `H1I3CollarFilling), (relative, `H1I3CollarRelative),
    (``finite_original_side_disks_in_band, `H1I3DiskSource),
    (``lowerSemicircle, `H1I3DiskSource), (``upperSemicircle, `H1I3DiskSource),
    (``diskDescend, `H1I3DiskSource), (``diskQuotient, `H1I3DiskSource),
    (``RelativePi1Zero, `Section10Geometry), (``annularGlue, `H1I3CollarGlue)]
  for (n,m) in owners do
    let some idx := env.getModuleIdxFor? n | throwError "Missing import identity for {n}"
    unless env.header.moduleNames[idx.toNat]! == m do
      throwError "Wrong import owner for {n}: expected {m}"
  liftTermElabM do
    let check (n : Name) (stx : TSyntax `term) : TermElabM Unit := do
      let expected ← Term.elabTerm stx none
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved signature for {n}"
      let ci ← getConstInfo n
      unless ← isDefEq ci.type expected do
        throwError "Exact type mismatch for {n}: {ci.type}"
      match ci with
      | .thmInfo _ => pure ()
      | _ => throwError "Expected theorem {n}"
    check fill (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
      ∀ (R : OriginalRealization U) (m b : ℕ) (X : Set (W U)) (s : Side)
        {p q p' q' : W U} (γ δ : Path p q) (Δ : γ.Homotopy δ)
        (lPath : Path p' p) (rPath : Path q q') {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
        (A : C({z : ℂ // r ≤ ‖z‖ ∧ ‖z‖ ≤ 1},W U)) (hEmbed : IsEmbedding A)
        (hp : A (lowerOnAnnulus hr1.le 0) = p') (hq : A (lowerOnAnnulus hr1.le 1) = q')
        (ηL : ((lPath.trans γ).trans rPath).Homotopy (lowerBoundaryPath A hr1.le hp hq))
        (ηU : ((lPath.trans δ).trans rPath).Homotopy (upperBoundaryPath A hr1.le hp hq)),
        (∀ t, lPath t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
        (∀ t, rPath t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
        (∀ z, Δ z ∈ H1.band R m b) →
        (∀ z, ηL z ∈ X ∩ H1.band R m b) →
        (∀ z, ηU z ∈ sideSet U s ∩ H1.band R m b) →
        (∀ z, A z ∈ H1.band R m b) →
        ∃ (v : ℝ) (hrv : r < v) (hv : v < 1) (u : ℝ) (hu : 0 < u) (huv : u < v)
          (F : C(↥(Metric.closedBall (0 : ℂ) 1),W U)),
          (∀ z, F z ∈ H1.band R m b) ∧
          (∀ (z : ClosedDisk) (hz : ‖(z : ℂ)‖ ≤ u),
            F z = diskDescend (spliceBoundaryHomotopy lPath rPath Δ ηL ηU) (innerPoint hu z hz)) ∧
          (∀ (z : ClosedDisk) (hz : u ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ v),
            F z = A (middlePoint hu huv hrv.le hv.le z hz)) ∧
          (∀ (z : ClosedDisk) (hz : v ≤ ‖(z : ℂ)‖), F z = A (diskInAnnulus z (hrv.le.trans hz))) ∧
          IsEmbedding (fun z : {z : ClosedDisk // v ≤ ‖(z : ℂ)‖} => F z.val) ∧
          (∀ t, F (lowerSemicircle t) = A (lowerOnAnnulus hr1.le t)) ∧
          (∀ t, F (upperSemicircle t) = A (upperOnAnnulus hr1.le t)) ∧
          (∀ t, A (upperOnAnnulus hr1.le t) ∈ sideSet U s) ∧ p' ≠ q'))
    check relative (← `(∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
      [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P},
      ∀ (Y : Set (W U)) (s : Side) {p q p' q' : W U} (γ δ : Path p q)
        (lPath : Path p' p) (rPath : Path q q') {r : ℝ} (hr : r ≤ 1)
        (A : C({z : ℂ // r ≤ ‖z‖ ∧ ‖z‖ ≤ 1},W U))
        (hp' : A (lowerOnAnnulus hr 0) = p') (hq' : A (lowerOnAnnulus hr 1) = q')
        (ηL : ((lPath.trans γ).trans rPath).Homotopy (lowerBoundaryPath A hr hp' hq'))
        (ηU : ((lPath.trans δ).trans rPath).Homotopy (upperBoundaryPath A hr hp' hq'))
        (F : C(↥(Metric.closedBall (0 : ℂ) 1),W U)),
        (∀ t, F (lowerSemicircle t) = A (lowerOnAnnulus hr t)) →
        (∀ t, F (upperSemicircle t) = A (upperOnAnnulus hr t)) →
        (∀ z, F z ∈ Y) → (∀ z, ηL z ∈ Y) →
        (∀ t, lPath t ∈ Y ∩ sideSet U s) → (∀ t, rPath t ∈ Y ∩ sideSet U s) →
        (∀ z, ηU z ∈ sideSet U s) →
        let incl : C(↥(Y∩sideSet U s),↥Y) := inc (Y∩sideSet U s) Y inter_subset_left
        ∃ (hp : p ∈ Y ∩ sideSet U s) (hq : q ∈ Y ∩ sideSet U s)
          (γY : Path (incl ⟨p,hp⟩) (incl ⟨q,hq⟩)),
          (∀ t, (γY t).val = γ t) ∧
          ∃ δY : Path (⟨p,hp⟩ : ↥(Y∩sideSet U s)) ⟨q,hq⟩,
            γY.Homotopic (δY.map (f := ⇑incl) incl.continuous)))
  for (n, deps) in #[
    (fill, #[``annularGlue, ``diskDescend, ``spliceBoundaryHomotopy, ``diskDescend_boundary_contact]),
    (``annularGlueFun_continuous, #[``ContinuousOn.union_of_isClosed]),
    (``diskDescend_boundary_contact, #[``range_lowerSemicircle, ``range_upperSemicircle]),
    (``whiskerHomotopy, #[``Path.Homotopy.hcomp]),
    (``spliceBoundaryHomotopy, #[``Path.Homotopy.trans, ``Path.Homotopy.symm, ``whiskerHomotopy]),
    (relative, #[``relativePi1_clause_of_disk]),
    (``relativePi1_clause_of_disk, #[``diskReadHomotopy, ``homotopyIn, ``homotopic_unwhisker]),
    (``diskReadHomotopy, #[``diskQuotient])] do
    let some value := (env.find? n).bind (·.value? (allowOpaque := true))
      | throwError "Missing proof body {n}"
    let used := value.getUsedConstants
    for d in deps do
      unless used.contains d do throwError "{n} does not use {d}"
  logInfo "H1 I3 exact terminal signatures, supplier owners, and proof arcs PASS"

  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut overrides : Array (Name × Name) := #[]
  for root in #[fill,relative] do
    let before := seen.size
    let mut pending := [root]
    while let name :: rest := pending do
      pending := rest
      unless seen.contains name do
        let some ci := env.find? name | throwError "Missing kernel dependency {name} of {root}"
        if ci.isUnsafe || ci.isPartial then
          throwError "Unsafe or partial dependency {name} of {root}"
        if let some impl := Lean.Compiler.getImplementedBy? env name then
          let some idx := env.getModuleIdxFor? name
            | throwError "Unowned implementation override {name} → {impl}"
          let owner := env.header.moduleNames[idx.toNat]!
          unless owner.toString.startsWith "Init." do
            throwError "Non-Init implementation override {name} → {impl} in {owner}"
          overrides := overrides.push (name,impl)
        seen := seen.insert name
        pending := ci.type.getUsedConstants.toList ++ pending
        if let some value := ci.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
        match ci with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains name do throwError "Unexpected axiom {name} of {root}"
          axioms := axioms.insert name
        | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
          unless (ci.value? (allowOpaque := true)).isSome do
            throwError "Missing kernel value for {name}"
        | _ => pure ()
    logInfo m!"ROOT {root} new dependency count={seen.size-before}"
  for (name,impl) in overrides do
    if seen.contains impl then
      throwError "Runtime override {impl} cited as a kernel dependency of {name}"
  unless axioms.size == allowed.size do throwError "Unexpected axioms {axioms.toArray}"
  logInfo m!"Init-only runtime overrides outside the kernel closure: {overrides}"
  logInfo m!"H1 I3 COLLAR FULL SAFETY PASS closure={seen.size} axioms={axioms.toArray}"

#print axioms fill_original_side_disk_with_admitted_collar
#print axioms original_path_relativePi1_clause_of_collaredDisk
end Poincare4D.H1.Handle.I3CollarAudit
