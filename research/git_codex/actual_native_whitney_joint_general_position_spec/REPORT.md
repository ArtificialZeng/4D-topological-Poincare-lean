# Original sphere and cap general position on the same corrected lens

Source-only refinement for CX-NATIVE-WHITNEY-JOINT-GENERAL-POSITION-SPEC-20261107 at integration `f53866646`. The proposed declarations are raw contracts for later Lean freezing. This report verifies their inputs against existing sources and specifies proof terms and intermediate obligations. It contains no new compiled proof.

The first supplier prepares one `β₁` relative to the original `d`, with the original sphere and cap fixed. The second supplier changes `β₁` only in a smaller sphere-free open source room to obtain the cap fiber condition. Choose the resulting `β` inside the same `D,C,v,s,h,V,P` existential chain before selecting `p,y`. The original closed cell data, prescribed frame and frontier remain the same objects.

## Exact proposed signatures

Use the existing imports `NativeWhitneyCapUniquePairsTarget`, `NativeWhitneyCapSphereTransportCore`, `CrossFiniteOpenFamily`, and `ControlledMixedTripleCore`. The latter two resolve to the first objects from `actual_cross_finite_open_controls` and `actual_original_fixed_sphere_mixed_triples` in the inherited cap-unique environment. The chosen source environment also resolves `MixedDerivativeAlgebra` to `actual_fixed_sheet_transverse_step`. These checks matter because other research scopes contain a module named `ControlledMixedTripleCore`.

Here are the shared predicates and both exact raw types. The cell predicate is applied to the complete original dependent P family. No successful output is assumed by the first target. The second target consumes exactly the first target's `β₁` and its checked fields.

~~~lean
import NativeWhitneyCapUniquePairsTarget
import NativeWhitneyCapSphereTransportCore
import CrossFiniteOpenFamily
import ControlledMixedTripleCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualNativeWhitneyJointGeneralPosition

open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open ManifoldRelativeImmersion (IPlane JFour RelativeReplacement)
open ActualFixedSheetTransverseStep (SphereModel MixedSpace NativeMixedSurjectiveOn)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyAddedClosedMixedCell (AddedClosedMixedCell correctedMixedDisk)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource)
open ActualIntegerFrequencyTwistPatch (addedSource)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualImmersionSelfPairs (NativeSelfTransverse tangentTransport doublePointImages)
open ActualFiniteTripleExclusion (selfTriples)
open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

def originalJointCapCellRead {X κ : Type} [TopologicalSpace X]
    (β d : ℂ → X) (x : κ → ℂ) (M : κ → Set X) (r : κ → ℝ) : Prop :=
  ∀ q, complexLens ∩ β ⁻¹' M q = closedBall (x q) (r q) ∧
    β '' complexLens ∩ M q = d '' complexLens ∩ M q

def originalJointCapLedgerRead {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g d β : ℂ → X) (R : ℝ)
    (A O : Set ℂ) (Q : Set X) : Prop :=
  let K := closedBall (0 : ℂ) R
  let cap := g '' K
  let Kres := complexLens \ A
  let qR := fun p : CellBoundary 3 => R • CompressionSphere.sxy p
  ContMDiff IPlane JFour ∞ β ∧
  (∀ z ∈ complexLens, Injective (mfderiv IPlane JFour β z)) ∧
  (∀ z ∈ complexLens, JFour.IsInteriorPoint (β z)) ∧
  NativeSelfTransverse β complexLens ∧ selfTriples β complexLens = ∅ ∧
  (∀ z ∈ frontier complexLens, ∀ z' ∈ complexLens, β z = β z' → z = z') ∧
  RelativeReplacement d β O ∧ EqOn β d (closure O)ᶜ ∧
  MapsTo β (closure O) Qᶜ ∧
  (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ complexLens \ closure A) ∧
  PlaneMixedSurjectiveOn β g (interior complexLens ×ˢ K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, ∀ he : g y = β z,
    IsCompl (mfderiv IPlane JFour β z).range
      (((tangentTransport he).toContinuousLinearMap.comp
        (mfderiv IPlane JFour g y)).range)) ∧
  {p : ℂ × ℂ | p.1 ∈ interior complexLens ∧ p.2 ∈ K ∧ β p.1 = g p.2}.Finite ∧
  Disjoint (β '' interior complexLens) (g '' sphere (0 : ℂ) R) ∧
  Disjoint (β '' interior complexLens) (doublePointImages g K) ∧
  (∀ z ∈ interior complexLens, ∀ y ∈ K, β z = g y →
    y ∈ ball (0 : ℂ) R ∧ (∀ y' ∈ K, g y' = g y → y' = y)) ∧
  NativeMixedSurjectiveOn β S (Kres ×ˢ univ) ∧
  NativeMixedSurjectiveOn β (g ∘ qR) (Kres ×ˢ univ) ∧
  {z : ℂ | z ∈ interior complexLens ∧ β z ∈ range S}.Finite ∧
  Disjoint (β '' interior complexLens) (range S ∩ cap)

def nativeWhitneyJointCapLedgerTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (univ : Set (expandedSphereHits S g R)).Finite →
    (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q))
      (A O : Set ℂ),
      let M := fun q => mixedCell (P q).plumbing
      let ρ := fun q => (P q).plumbing.plumbing.radius
      let Q := ⋃ q, M q
      let cap := g '' closedBall (0 : ℂ) R
      let Kres := complexLens \ A
      let Bann := closure O ∩ closure A
      IsOpen A → IsOpen O → Kres ⊆ O → closure O ⊆ interior complexLens →
      (∀ z ∈ closure A ∩ interior complexLens, d z ∉ cap ∧
        (d z ∈ range S → z ∈ range x)) →
      MapsTo d Bann (cap ∪ range S)ᶜ →
      IsCompact Q → MapsTo d (closure O) Qᶜ →
      ∃ β₁ : ℂ → X, originalJointCapLedgerRead S g d β₁ R A O Q ∧
        originalJointCapCellRead β₁ d x M ρ

def nativeWhitneyJointCapUniqueTarget : Prop :=
  ∀ (X ι : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (S : CellBoundary 3 → X) (g : ℂ → X) (R : ℝ)
    (E : ι ≃ expandedSphereHits S g R) (i j : ι)
    (D : ProtectedOriginalSignedBoundaryData S g R E i j)
    (C : CorrectedOriginalWhitneyData D),
    0 < R → ContMDiff SphereModel JFour ∞ S → ContMDiff IPlane JFour ∞ g →
    (doublePointImages g (closedBall (0 : ℂ) R)).Finite →
    let d := correctedMixedDisk C
    let x := fun q : addedSource C.m => lowerTwistFitSource C.δ q.val
    ∀ (s : addedSource C.m → CellBoundary 3)
      (h : ∀ q, S (s q) = d (x q))
      (V : addedSource C.m → Set X)
      (P : ∀ q : addedSource C.m, AddedClosedMixedCell C q.val (s q) (h q) (V q))
      (A O : Set ℂ) (β₁ : ℂ → X),
      let M := fun q => mixedCell (P q).plumbing
      let ρ := fun q => (P q).plumbing.plumbing.radius
      let Q := ⋃ q, M q
      let K := closedBall (0 : ℂ) R
      let cap := g '' K
      let H := Q ∪ (g '' sphere (0 : ℂ) R ∪ doublePointImages g K)
      IsOpen O → complexLens \ A ⊆ O → closure O ⊆ interior complexLens →
      IsCompact Q → originalJointCapLedgerRead S g d β₁ R A O Q →
      originalJointCapCellRead β₁ d x M ρ →
      ∃ (O' : Set ℂ) (β : ℂ → X),
        IsOpen O' ∧ IsCompact (closure O') ∧
        closure O' ⊆ (O ∩ (closure A)ᶜ) ∩ β₁ ⁻¹' (range S)ᶜ ∧
        RelativeReplacement β₁ β O' ∧
        MapsTo β (closure O') (range S ∪ H)ᶜ ∧
        originalJointCapLedgerRead S g d β R A O Q ∧
        originalJointCapCellRead β d x M ρ ∧
        MapsTo β (closure O) Hᶜ ∧
        (∀ z ∈ interior complexLens, β z ∈ cap → z ∈ O') ∧
        complexLens ∩ β ⁻¹' range S = complexLens ∩ β₁ ⁻¹' range S ∧
        (∀ z ∈ complexLens ∩ β₁ ⁻¹' range S, β =ᶠ[𝓝 z] β₁) ∧
        (∀ z ∈ interior complexLens, ∀ y ∈ K, β z = g y →
          ∀ z' ∈ complexLens, β z' = β z → z' = z)

end Poincare4D.ActualNativeWhitneyJointGeneralPosition
~~~

The first consequent contains every old clean-cap field. The old localization in `Kres` is obtained from the stronger `complexLens \ closure A` field. The second consequent contains every old cap-unique field: both source-uniqueness statements are supplied, and `O' ⊆ O` gives the old cap localization. Keeping the whole `originalJointCapLedgerRead` also exports both native mixed-surjectivity conditions on the original compact residual after the second change.

## B proof DAG with exact types and source evidence

1. **Read the compact inputs.** In the active joint support output take `A := U₁` and `O := interior complexLens \ closure U₀`. Its `closure U₁ ⊆ U₂` and the closed-`U₂` law give the displayed old disk law on `closure A ∩ interior complexLens`. Its joint annulus is exactly `Bann`. The other raw premises are its compact cell and support fields. Reuse the existing joint support author and do not rebuild the original frontier or closed foot lemmas.

2. **Bind exact original finite inputs.** The actual `expandedSphereHits` type is the subtype of `CellBoundary 3 × closedBall 0 R` with equality `S q.1 = g q.2` in `ExpandedSphereResidualTarget.lean:27`. Its whole finite field is present for the same `S v.val,g,R,E v` in `OriginalWhitneyThickenedSelectedTarget.lean:138` and already in `OriginalExpandedLedgerFamilyTarget.lean:159`. Use that actual field with the same selected parameter and label equivalence. The image of `univ` under `fun q : expandedSphereHits S g R => S q.val.1` equals `Iold := range S ∩ g '' closedBall 0 R`: the reverse direction pairs the given sphere source and closed-cap source with their image equality. Hence `hIold : Iold.Finite`. A generic `E : ι ≃ expandedSphereHits S g R` alone supplies no finiteness. The original matched-circle property only excludes bad labels along its two paths and gives local reads at the selected ends. The root wrapper must carry the actual finite ledger from that original selection.

3. **Choose one finite fixed family.** Obtain `⟨hqSmooth,hqRange,hqReg,hqReverse⟩` from `nativeWhitneyCapSphereTransportTarget_holds R hR`. Here `qR p = R • CompressionSphere.sxy p`, `range qR = closedBall 0 R` and its differential surjects at *every* preimage of the open ball. Let `γrim : ℝ → X := g ∘ fun t => R • boundaryCircle t`. Use the same boundary-circle smoothness and coverage as `NativeWhitneyCleanCapLedgerCore.lean:33–47,72–78`. The coverage proof there is private, so a small local exact-radius rim coverage helper is the only repeated analytic bookkeeping. Set
~~~lean
let Dbl := doublePointImages g (closedBall (0 : ℂ) R)
let Iold := range S ∩ (g '' closedBall (0 : ℂ) R)
let : Fintype Dbl := hDbl.fintype
let : Fintype Iold := hIold.fintype
let fixed : Option Bool ⊕ (Dbl ⊕ Iold) → CellBoundary 3 → X
  | .inl none => S
  | .inl (some false) => g ∘ qR
  | .inl (some true) => γrim ∘ theta
  | .inr (.inl p) => fun _ => p.val
  | .inr (.inr p) => fun _ => p.val
~~~
The family smoothness is the original smoothness of S, `hg.comp hqSmooth`, `hγrim.comp smooth_theta`, and `contMDiff_const` for each constant. The finite-family supplier asks for smoothness of the fixed maps. It obtains parameter transversality without a rank hypothesis for the constant maps or the cover on its rim.

4. **Use the actual finite-family Sard supplier.** Call `finiteFixedSheetsFiniteOpenControlsTarget_holds X (Option Bool ⊕ (Dbl ⊕ Iold)) Bool fixed d hFixed complexLens Kres O (frontier complexLens) B T ...`. Use `B false = Bann`, `T false = (cap ∪ range S)ᶜ`, `B true = closure O`, and `T true = Qᶜ`. The original lens is compact by `compact_complexLens`, `Kres` by `compact_complexLens.diff hA`, and `frontier complexLens` by compactness and closedness. `closure O` is compact inside the compact lens and `Bann` is its closed intersection. `range S` is the continuous image of the compact actual sphere, `cap` of the compact actual cap, and `Q` is compact by the selected cell family. Thus both controls are open in the actual Hausdorff X. Use the same old source-clean proof from `C.twist.whole_boundary_clean`, rank and interior from `C.twist.rank` and `C.twist.homotopy_interior 1`, and `nativeWhitneyTwistSelfPairsTarget_holds` with the exact existing C fields for `NativeSelfTransverse` and `selfTriples = ∅`. This call yields one `β₁`, its actual compactly supported relative replacement and both mixed native surjectivities on `Kres ×ˢ univ`, along with the rim and constant transversality.

5. **Localize the cap before using its finite ledger.** If `z ∈ interior complexLens`, `β₁ z ∈ cap`, and `z ∈ closure A`, then either `z ∈ closure O` and the new annulus control forbids it, or `β₁ z=d z` by `replacement_eq_outside` and the old corrected-disk collar law forbids it. This proves `z ∈ complexLens \ closure A`. It is the stronger statement needed in C. Apply `target_curve_disjoint_of_native_mixed` to `γrim`, to each constant curve at an actual cap double image, and to each constant curve at an actual `Iold` point, using `t=0` for the constants. The constant sphere maps agree definitionally with constant real curves composed with `theta`. The disk–curve difference factors through a real dimension-three domain, so surjectivity into the native dimension-four model excludes the coincidence. The cap rim, double images and `Iold` are all subsets of `cap`, so localization extends those exclusions to the entire lens interior. The old rim/double arguments give strict cap-source membership and whole-cap source uniqueness.

6. **Transport the cap derivative and count actual pairs.** Instantiate `originalMixedTransportTarget_holds X β₁ g qR hβ₁ hg hqSmooth Kres K hCover hNativeCap`. Derive `hCover` from the exact `hqRange`. It yields the plane mixed derivative and complementary native ranges on the actual cap. The forward transport uses the smooth exact cover and its surjective mixed difference at every actual equality. The reverse transport certificate uses cover rank over the open cap and the proven rim avoidance if a later consumer needs that direction. Apply `finite_plane_mixed_coincidences β₁ g ... Kres K ...`. The source models have real dimensions two and two, and the target tangent model is four. Surjectivity gives injectivity of the difference derivative, so the real coincidence set on the product of the two compact source sets is finite. Restrict this finite set to the interior cap ledger using the stronger localization.

7. **Count actual sphere feet and retain the original cells.** `ActualFixedSheetTransverseStep.finite_original_mixed_coincidences β₁ S hβ₁ hS Kres hKres hNativeSphere` uses `MixedSpace = ℂ × CellBoundary 3` and `MixedVector = ℂ × EuclideanSpace ℝ (Fin 2)` from `FixedSheetTarget.lean:15–24`. It uses compact `Kres ×ˢ univ` with the actual compact sphere and the same 2+2=4 mixed derivative argument in `MixedDerivativeAlgebra.lean:78–99`. Project its first source. An interior sphere-hit source outside `Kres` is in `A`. If it is in `closure O`, the joint annulus excludes it. Otherwise `β₁=d` there and the retained fixed-room law puts the source in `range x`. This set is finite by `C.twist.added_finite` after identifying `range x` with `lowerTwistFitSource C.δ '' addedSource C.m` by subtype projection. Therefore the interior sphere-foot set is contained in the union of two finite sets. The actual lower frontier keeps its original sphere arc. For each original `P q`, both d and β₁ avoid its entire cell on `closure O` and agree outside, so `originalJointCapCellRead` follows from the literal `disk_original_preimage` by the same extensional arguments as the old clean ledger.

## C proof DAG with an exact smaller source room

1. **Compact new support.** Let `Fcap := {z : ℂ | z ∈ interior complexLens ∧ β₁ z ∈ cap}`. It is finite as a subset of the first projection of the actual finite cap source-pair set. A point in it lies outside `closure A` by the strengthened B localization, lies in `O` by `Kres ⊆ O`, and its physical image misses S by the triple law. The proposed enclosing room `W := (O ∩ (closure A)ᶜ) ∩ β₁ ⁻¹' (range S)ᶜ` is open because the sphere image is compact closed and β₁ is continuous. Apply `exists_open_between_and_isCompact_closure hFcap.isCompact hW hFcapW` to obtain `O'`. Then `closure O' ⊆ Kres` directly. Indeed it lies in O, hence in the lens interior, and avoids `closure A`. If `Fcap = ∅`, choose `O'=∅`, `β=β₁` and `ManifoldRelativeImmersion.relativeReplacement_refl β₁ hβ₁.continuous ∅`. The new cap uniqueness and localization clauses are vacuous, all old fields are retained, and the sphere germ is reflexive.

2. **Use the exact old cap-triple supplier.** For nonempty `Fcap`, use `protectedMixedTripleFiniteOpenTarget_holds X β₁ (g ∘ qR) ... complexLens (closure O') (frontier complexLens) O' ...`, retaining the same β₁ rank, interior, self-transverse, self-triple and clean frontier data. The required native cap surjectivity is a literal restriction of the B field via `closure O' ⊆ Kres`. Every old `mixedTriples β₁ (g ∘ qR) complexLens` has both Whitney sources in `O'` because clean frontier fibers force both to be interior, `qR` ranges exactly over K, and `Fcap⊆O'`. This is exactly the original cap argument in `NativeWhitneyCapUniquePairsCore.lean:48–64` with the smaller room. For the `Unit` control use domain `closure O'` and target `(range S ∪ H)ᶜ`. The Q part follows from `closure O'⊆O`, the two cap-image parts from the B exclusions on the lens interior, and the sphere part from the room. This is the same `ControlledMixedTripleCore` actual finite family. An extra fixed-sheet stability extension is unnecessary here.

3. **Keep all exact sphere sources, germs and derivatives.** On `closure O'` both β₁ and β avoid `range S`, and outside the closed support they agree on a germ. This proves the whole-Λ preimage equality, the exact β₁-sphere germ law and interior sphere finiteness. At a final sphere coincidence, both maps agree near its source. Compose the equality of germs with `Prod.fst` using `continuous_fst.continuousAt.tendsto`, then compare `mfderiv` with `Filter.EventuallyEq.mfderiv_eq`. The same native tangent model makes the cast at the common image point the identity. This gives the retained sphere `NativeMixedSurjectiveOn` on `Kres ×ˢ univ`. Its mixed derivative equality holds at each actual coincidence. No self-transversality of the fixed sphere is used by this step.

4. **Rebuild all old cap fields on the one final β.** The entire old cap-hit set was in `O'`, so an interior cap hit outside `O'` would be an old one by `replacement_eq_outside`. Every final cap hit is in `O'⊆Kres`, away from S, and the native cap mixed field there is the second supplier's output. This also gives the exported native cap condition on all `Kres ×ˢ univ`, since all its coincidences have source in `O'`. Transport on the compact `closure O'` through the exact qR as before, count actual pairs, and use the original full-lens uniqueness projection of `protectedMixedTripleFiniteOpenTarget_holds`. Avoidance of H is preserved on all of `closure O` by the same two-region reasoning, using the old `MapsTo β₁ (closure O) Qᶜ` and its global interior rim/double exclusions. The exact original cell preimage and image are unchanged by the same equality-at-each-cell-point proof as `NativeWhitneyCapUniquePairsCore.lean:89–120`. All-time relative composition is `relativeReplacement_trans` followed by `relativeReplacement_mono` along `O ∪ O' ⊆ O`, or first promote the second replacement to `O` then use `union_self`. The original frontier and all earlier prescribed map germs follow because `closure O⊆interior complexLens`.

## Original integration boundary

In `NativePipingOriginalSourceRetentionCore.lean:303–334` retain the same source-retained signed splice, same selected `C,v,P`, and corrected geometric reads. Insert the completed joint support followed by B and C at the original β selection. Build `N`, its exact punctured source and the terminal protected-frame read from that very final β using the existing logic at lines 335–397. Append the two sphere laws to the same output record before any `p,y` is chosen. The completed sphere-arc supplier can then use them for every actual selected cap hit. Its upper exit is already protected by the original upper sheet room.

The bounded first implementation is B. It has all fixed sheets and compact controls already expressible by the existing finite-family API. The only additional local lemmas are the exact finite old image projection, the small rim coverage proof if copied into the new scope, and the finite sphere-foot projection. C needs the smaller room and germ transport, using the already compiled cap-triple supplier. No closed-cell, frontier, or physical arc proof needs to be repeated. The combined proof still needs to be implemented and checked.
