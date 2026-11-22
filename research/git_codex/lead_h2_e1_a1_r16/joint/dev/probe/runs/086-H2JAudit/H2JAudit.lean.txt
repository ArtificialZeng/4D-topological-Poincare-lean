import H2JEveryFirst
import H2JFitObstruction
import H2JTransportedMarks
import H2JJointAdapter
import H2JIndexZero
import H2JFiniteSupports
import H2JRimFlows
import H2JCompose
import H2JRawClearances
import H2JSqueezeRead
import H2JSharedFixed
import H2JFirstCorrection
import H2JAllRidgeFields
import Lean

set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.H2J
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open H2F H2L B2S A2X A2XFit NativeComparisonTransport DifferentialGeometry.Topology
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open Lean Elab Command Meta in
elab "h2j_check_type " decl:ident " : " expected:term : command => do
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

h2j_check_type a2_from_jointCorrection :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {B X : ℕ → RelTriad U}
    (J : JointCorrection O B X), A2TargetR2 (jointLayoutFrom J) (jointSlabsFrom J) (jointPushFrom J)

h2j_check_type a3_from_jointMarkSupply :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} {J : JointCorrection O B X}
    (A : JointMarkSupply J),
      A3Target (jointLayoutFrom J) (jointYInputFrom A) (jointQInputFrom A) ∧
      (∀ i, Nonempty (AdmissibleInputR3 (jointYInputFrom A i).boundaryData) ∧
        (A.Y i).seed ∈ interior (J.Y i).carrier \ closure (jointYInputFrom A i).boundaryData.N) ∧
      (∀ i, Nonempty (AdmissibleInputR3 (jointQInputFrom A i).boundaryData) ∧
        (A.Q i).seed ∈ interior (J.Q i).carrier \ closure (jointQInputFrom A i).boundaryData.N)

h2j_check_type jointMarkSupplyAtIdentity_empty :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      IsEmpty (JointMarkSupply (identityCorrection O B X))

h2j_check_type firstRidgeCorrection_nonempty :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) {i : ℕ},
      0 < i → Nonempty (FirstRidgeCorrection O B X i)

h2j_check_type indexZeroDiagonal_requires_clearance :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U)
    (M : SlabPreservingMotion O B X 0) (d : W U → ℝ × ℝ) {ε : ℝ}, 0 < ε →
      (∀ x ∈ indexZeroBottomRidge O, d x = (0,0)) →
      (∀ x ∈ indexZeroBottomRidge O, d (M.finish x) = diagonalChamferPush ε (1,d x)) →
      Disjoint (indexZeroBottomRidge O)
        (((canonicalSlabs O B X).Yslabs 0).carrier ∪ ((canonicalSlabs O B X).Qslabs 0).carrier)

h2j_check_type actual_A2_can_lack_slab_fixed_A3 :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed),
      ∃ (F : ∀ i, FittedPatches (canonicalWindows O) i) (L : Layout (canonicalWindows O)),
        A2TargetR2 L (slabsOfFitted F L) (pushOfFitted (canonical_selection O) F L) ∧
        ∀ M : C(W U,W U), Injective M →
          (∀ x ∈ ((slabsOfFitted F L).Yslabs 0).carrier, M x = x) →
          ∀ Z : RelTriad U, Z.carrier = M '' (L.Yplus 0).carrier → IsEmpty (RoundedInput Z)

h2j_check_type no_jointMarkSupply_with_inherited_Q :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    {O : AnchoredOutput seed} {B X : ℕ → RelTriad U} (J : JointCorrection O B X) (i : ℕ),
      (∀ x ∈ (canonicalQ O i).upper, (J.motion i).finish x ∈ (J.Q i).upper) →
      (∀ x : (canonicalQ O i).side, ∃ h : (J.motion i).finish x.val ∈ (J.Q i).side,
        (((J.Q i).side_chart ⟨(J.motion i).finish x.val,h⟩).2:ℝ) = (((canonicalQ O i).side_chart x).2:ℝ)) →
      IsEmpty (JointMarkSupply J)

h2j_check_type a2_on_firstCorrection :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      let J := firstCorrection O B X
      A2TargetR2 (jointLayoutFrom J) (jointSlabsFrom J) (jointPushFrom J)

h2j_check_type firstCorrection_markSupply_empty :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U),
      IsEmpty (JointMarkSupply (firstCorrection O B X))

h2j_check_type indexZeroShared_requires_away_clearance :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) (M : SlabPreservingMotion O B X 0)
    (f : W U → ℝ), Continuous f →
    ∀ {r : ℝ} (hr : 0 < r) {p : P},
      bottom (U : Set P) p ∈ frontier (tail (canonicalWindows O) ((canonicalWindows O).middle 0)) →
      (∀ x ∈ indexZeroBottomRidge O, f x = 0) →
      (∀ x, let d := fun y => (pushedInwardDepth O 0 .bottom y,f y)
        d x ∈ rimSquare r → d (M.finish x) = sharedCutPush hr (1,d x)) →
      Sum.inl p ∉ (canonicalFit O 0).yAway

h2j_check_type indexZeroSharedFields_nonempty :
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} {seed : OriginalRealization U}
    (O : AnchoredOutput seed) (s : H1.Handle.Side),
      Nonempty (RawRidgeField O 0 ((canonicalWindows O).middle 0) s)

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let modules := #[`H2JStatements,`H2JFixedRidge,`H2JInwardField,`H2JBottomDepth,`H2JProfile,
    `H2JFieldChart,`H2JBottomField,`H2JNativeFlow,`H2JProfilePatch,`H2JSqueeze,`H2JRidgeMotion,
    `H2JBottomRidge,`H2JNoStrand,`H2JBottomTrack,`H2JFirstClearance,`H2JWallProfile,`H2JFirstMotion,
    `H2JMarkedWall,`H2JStrandFit,`H2JTopDepth,`H2JSliceField,`H2JTransportedMarks,`H2JJointAdapter,
    `H2JTopRidge,`H2JTopTrack,`H2JIndexZero,`H2JFirstTopClearance,`H2JFirstTopMotion,
    `H2JFitObstruction,`H2JFiniteSupports,`H2JEveryFirst,`H2JRimFlows,`H2JCompose,
    `H2JRawClearances,`H2JSqueezeRead,`H2JSharedFixed,`H2JFirstCorrection,`H2JAllRidgeFields]
  let origin (name moduleName : Name) : CommandElabM Unit := do
    let some idx := env.getModuleIdxFor? name | throwError "Missing {name}"
    unless env.header.moduleNames[idx.toNat]! == moduleName do
      throwError "Wrong origin for {name}, expected {moduleName}"
  origin `Poincare4D.H2F.A2TargetR2 `H2FStatementsR2
  origin `Poincare4D.H2F.A3Target `H2FStatements
  origin `Poincare4D.H2F.RoundedInput `H2FData
  origin `Poincare4D.H2F.SlabPushR2 `H2FCollarsR2
  origin `Poincare4D.H2L.canonicalFit `H2LCanonical
  origin `Poincare4D.H2L.a2_a3_of_reshaped_bands `H2LJoint
  origin `Poincare4D.B2S.AdmissibleInputR3.low_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.high_fiber `B2CStatementsR3
  origin `Poincare4D.B2S.AdmissibleInputR3.side_fiber `B2CStatementsR3
  origin `Poincare4D.H2J.actual_A2_can_lack_slab_fixed_A3 `H2JFitObstruction
  origin `Poincare4D.H2J.firstRidgeCorrection_nonempty `H2JEveryFirst
  origin `Poincare4D.H2J.a2_on_firstCorrection `H2JFirstCorrection
  origin `Poincare4D.H2J.indexZeroShared_requires_away_clearance `H2JSharedFixed
  origin `Poincare4D.H2J.rawRidgeField_nonempty `H2JAllRidgeFields
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut count : Nat := 0
  for m in modules do
    let some j := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let ns := env.header.moduleData[j]!.constNames
    if ns.isEmpty then throwError "No declarations in {m}"
    for n in ns do
      let some ci := env.find? n | throwError "Missing declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Forbidden declaration {n}"
      let axs ← collectAxioms n
      unless axs.all allowed.contains do
        throwError "{n} uses disallowed axioms {axs}"
      count := count + 1
  logInfo m!"H2J AUDIT PASS, {count} declarations with allowed axioms only"

end Poincare4D.H2J
