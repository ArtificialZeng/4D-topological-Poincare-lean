import H2LJoint
import H2LRimPaste
import H2LSharedPush
import H2LMotionComposition
import H2LSharedAt
import H2LFittedA2
import Lean

set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2L
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F B2S A2X NativeComparisonTransport DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "h2l_check_type " decl:ident " : " expected:term : command => do
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo decl
    let actual := (← getConstInfo name).type
    let t ← Term.elabType expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let t ← instantiateMVars t
    if t.hasMVar then
      throwError "Unresolved metavariables in expected type of {name}"
    unless ← isDefEq actual t do
      throwError "Wrong type for {name}: {actual}, expected {t}"

h2l_check_type canonicalLayout :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    (O : AnchoredOutput seed) → (ℕ → RelTriad U) → (ℕ → RelTriad U) → Layout (canonicalWindows O)

h2l_check_type canonicalSlabs :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    (O : AnchoredOutput seed) → (B X : ℕ → RelTriad U) → SlabLayout (canonicalLayout O B X)

h2l_check_type canonicalPush :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    (O : AnchoredOutput seed) → (B X : ℕ → RelTriad U) →
    (i : ℕ) → SlabPushR2 (canonicalSlabs O B X) i

h2l_check_type a2_on_canonical :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      A2TargetR2 (canonicalLayout O B X) (canonicalSlabs O B X) (canonicalPush O B X)

h2l_check_type canonical_a2_nonvacuous :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ O : AnchoredOutput seed, ∃ B X : ℕ → RelTriad U,
      A2TargetR2 (canonicalLayout O B X) (canonicalSlabs O B X) (canonicalPush O B X)

h2l_check_type canonical_intrinsic :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ (O : AnchoredOutput seed) (i : ℕ),
      (canonicalY O i).boundary = intrinsicBoundary (canonicalY O i).carrier ∧
      (canonicalQ O i).boundary = intrinsicBoundary (canonicalQ O i).carrier ∧
      (canonicalZ O i).boundary = intrinsicBoundary (canonicalZ O i).carrier

h2l_check_type canonicalQ_no_roundedInput :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ O : AnchoredOutput seed, IsEmpty (RoundedInput (canonicalQ O 0))

h2l_check_type canonicalQ_no_R3 :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ O : AnchoredOutput seed, IsEmpty (Σ D : BoundaryData (canonicalQ O 0), AdmissibleInputR3 D)

h2l_check_type canonical_no_joint :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      ¬ ∃ (Y : ∀ i, RoundedInput ((canonicalLayout O B X).Yplus i))
          (Q : ∀ i, RoundedInput ((canonicalLayout O B X).Qplus i)),
          A3Target (canonicalLayout O B X) Y Q

h2l_check_type canonicalQ_side_required :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ O : AnchoredOutput seed, ∃ x : W U, x ∈ frontier (canonicalQ O 0).carrier ∧
      ∀ (Z : RelTriad U), Z.carrier = (canonicalQ O 0).carrier →
        frontier Z.carrier ⊆ Z.boundary → B2S.BoundaryData Z → x ∈ closure Z.side

h2l_check_type a2_a3_of_reshaped_bands :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}
    (M : ∀ i, SlabPreservingMotion O B X i) (L : Layout (canonicalWindows O)),
    ReshapedCarriers M L →
    ∀ (GY : ∀ i, MarkedCollarSupply (L.Yplus i)) (GQ : ∀ i, MarkedCollarSupply (L.Qplus i)),
      A2TargetR2 L (reshapedSlabs O B X L) (fun i => reshapedPush (M i) L) ∧
      ∃ (Y : ∀ i, RoundedInput (L.Yplus i)) (Q : ∀ i, RoundedInput (L.Qplus i)),
        A3Target L Y Q ∧
        (∀ i, Nonempty (AdmissibleInputR3 (Y i).boundaryData) ∧
          (GY i).seed ∈ interior (L.Yplus i).carrier \ closure (Y i).boundaryData.N) ∧
        (∀ i, Nonempty (AdmissibleInputR3 (Q i).boundaryData) ∧
          (GQ i).seed ∈ interior (L.Qplus i).carrier \ closure (Q i).boundaryData.N)

h2l_check_type diagonalChamferPush_image :
  ∀ ε : ℝ, (fun p => diagonalChamferPush ε (1,p)) '' {p | 0 ≤ p.1 ∧ 0 ≤ p.2} =
    {p | 0 ≤ chamfer ε p}

h2l_check_type slabRimPush_local_image :
  ∀ {r : ℝ}, 0 < r → ((fun p => slabRimPush r (1,p)) '' rimBefore) ∩ rimSquare r =
    rimAfter ∩ rimSquare r

h2l_check_type sharedCutPush_images :
  ∀ {r : ℝ} (hr : 0 < r) (upper : Bool),
    ((fun p => sharedCutPush hr (1,p)) '' sharedHalf upper) ∩ rimSquare r =
      sharedRounded r upper ∩ rimSquare r

h2l_check_type canonical_reshape_identity :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      ReshapedCarriers (fun i => SlabPreservingMotion.identity O B X i) (canonicalLayout O B X)

h2l_check_type sharp_shared_correction_at :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U},
    ∀ O : AnchoredOutput seed,
    let w := canonicalWindows O
    ∃ (D : SharpFittedPatches w 0) (x : W U)
        (e : OpenPartialHomeomorph (W U) ((Fin 3 → ℝ) × (ℝ × ℝ)))
        (r : ℝ) (G : Opens (W U)) (M : C(unitInterval × W U,W U)),
      0 < r ∧ x ∈ G ∧ (G : Set (W U)) ⊆ e.source ∧ (e x).2 = (0,0) ∧
      (∀ y, M (0,y) = y) ∧ (∀ t, Injective (fun y => M (t,y))) ∧
      (∀ t y, y ∉ range (boundaryCollar U).map → M (t,y) = y) ∧
      (∀ t y, y ∈ D.toFittedPatches.Yslabs.carrier ∪ D.toFittedPatches.Qslabs.carrier → M (t,y) = y) ∧
      (∀ y ∈ G, (y ∈ (fun z => M (1,z)) '' (D.toFittedPatches.Yplus
          ((canonical_selection O).1.2.2.1 0).2.1.le).carrier ↔ (e y).2 ∈ sharedRounded r false) ∧
        (y ∈ (fun z => M (1,z)) '' (D.toFittedPatches.Qplus
          ((canonical_selection O).1.2.2.1 0).1.le).carrier ↔ (e y).2 ∈ sharedRounded r true))

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2LStrip,`H2LMarking,`H2LActualBands,`H2LCanonical,`H2LCanonicalA2,
    `H2LCornerHeight,`H2LBottomPush,`H2LBottomRelation,`H2LPushedCorner,`H2LChamferPush,
    `H2LReshape,`H2LChamferSupport,`H2LChartMotion,`H2LSideNecessity,`H2LJoint,
    `H2LRimShear,`H2LRimModel,`H2LRimPaste,`H2LMotionComposition,`H2LSharedFlat,
    `H2LSharedPush,`H2LSharpSlabs,`H2LSharpGap,`H2LTrackRead,`H2LSharedActual,
    `H2LSharedPaste,`H2LSharedAt,`H2LFittedA2]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.RoundedInput `H2FData
  origin `Poincare4D.H2F.A3Target `H2FStatements
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.A2X.actualA2_of_carriers `A2XActual
  origin `Poincare4D.B2S.BoundaryData `B2SData
  origin `Poincare4D.B2S.AdmissibleInputR3.low_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.high_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.side_fiber `B2CStatementsR3
  origin `Poincare4D.H2L.canonicalLayout `H2LCanonical
  origin `Poincare4D.H2L.a2_on_canonical `H2LCanonicalA2
  origin `Poincare4D.H2L.canonicalQ_no_roundedInput `H2LPushedCorner
  origin `Poincare4D.H2L.a2_a3_of_reshaped_bands `H2LJoint
  origin `Poincare4D.H2L.sharp_shared_correction_at `H2LSharedAt
  origin `Poincare4D.H2L.sharp_fitted_extends_with_A2 `H2LFittedA2
  let mut owned : Array Name := #[]
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    if ns.isEmpty then throwError "No declarations in {m}"
    owned := owned ++ ns
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden declaration {n}"
    let axs ← collectAxioms n
    unless axs.all allowed.contains do
      throwError "{n} uses disallowed axioms {axs}"
  logInfo m!"H2L AUDIT PASS, {owned.size} declarations with allowed axioms only"

end Poincare4D.H2L
