# SAME sphere → next actual boundary consumer

Task `CX-RESUME-SAME-SPHERE-NEXT-BOUNDARY-SPEC`, contract integration `48b93da9eaf22eb17e050bf0538ffa3ab8a66cc3`. This is bounded specification/dependency work. **No new mathematical theorem is proved, and no completion percentage changes.**

Follow-up requested by root: [IMMERSION_ROUTE.md](IMMERSION_ROUTE.md) inspects a different upstream consumer—replace the literal continuous C3 by a genuine smooth immersed disk while retaining its unique transverse torus germ. It identifies exact reusable finite smoothing/rank machinery, the missing compact/open-control and independent-rank-set adapters, and the still separate attaching-boundary requirement. It does not invalidate or silently transfer the SAME-map ledger below.

## Decision for the next dispatch

The next substantive gap is **relative separation of the actual coincident cap copies, with control of the ORIGINAL C3 image at the affected intersections and a complete new intersection ledger**. It is not another source-arc existence theorem or another opposite-sign matrix calculation.

The current SAME sphere `S` has distinct source points `enum (inl i)` and `enum (inr i)` with **equal ambient images**. The existing clean stationary-band producer requires an ambient-injective closed stationary arc. Therefore its original hypotheses cannot be instantiated by those unchanged endpoints. A single ambient isotopy postcomposed with `S` preserves their equality at every time and cannot separate them. A source reparametrization also preserves the equality for the transported endpoints. The needed deformation must distinguish the two source cap sheets, preserve the retained point on an open source neighborhood, and explicitly account for its changed intersections.

There is not yet a stable, justified no-extra-premise separation target in the inspected exports. The exact additional local geometry listed below is not supplied by the whole-C3 finite smooth-plane image cover. **No `Target.lean` has been frozen or compiled in this scope.** This follows the contract's explicit blocked-spec alternative; it avoids freezing a false or vacuous “successful BoundaryData” assumption. Source-clock packaging alone would not remove the identified obstruction and is not dispatched.

## Exact fixed witnesses and currently proved exports

Notation here refers to the literal existing witnesses, never fresh replacements:

```lean
v := (T.children 1 w).1
j := (T.children 1 w).2
β := ActualTruncatedThirdCoreIncidence.betaPt (T.sign 1 v j)
S := ActualPhaseLiftCompression.twoLiftCompressionMap
       (ThreeStageSmoothAtlas.Incoming.ieMarkedChart T v hT j)
       preparedCap εL β θ ell
F := ActualTruncatedThirdCoreIncidence.truncC3Map T w
```

| Actual export and exact type | Source, pinned proof | Relevant output / limitation |
|---|---|---|
| `Poincare4D.ActualSameSphereNativeTransverse.sameSphereNativeTransverseTarget_holds : sameSphereNativeTransverseTarget` | [SameSphereNativeTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_sphere_native_transverse/source/SameSphereNativeTarget.lean), proof `305f5f87e1e35de6e7a50f4b60d8bae90b281f76`, freeze `d3d56cd78ec79f8e63ab34250807bbb3320577f8` | Original `T,hT,w,δ,ρ` and whole original C3 finite smooth compact-plane image cover produce the same prepared cap, same sphere, same complete enumeration. Original-C3 chart, native transversality, nonzero determinant and unit coefficient are proved **at retained `p0/y0`**. They are not asserted at extra cap hits. |
| `Poincare4D.ActualSameSphereFiniteEnumeration.sameSphereFiniteEnumerationTarget_holds : sameSphereFiniteEnumerationTarget` | [SameSphereEnumerationTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_sphere_finite_enumeration/source/SameSphereEnumerationTarget.lean), proof `b460ce5b793b36b3e26c0fd390d2d6b5e484ab8c`, freeze `1f756f70886eb411a267c8ed0f560347a24083e0` | `Injective enum`, reflected pairs, `p0 ∉ range enum`, `S ⁻¹' range F = insert p0 (range enum)`. This enumerates **sphere-source points**, not opposing-source incidences or distinct ambient intersection values. |
| `Poincare4D.ActualSamePreparedCapTwoLift.fixedCapOpposingLedgerTarget_holds : fixedCapOpposingLedgerTarget` and `samePreparedCapTwoLiftTarget_holds : samePreparedCapTwoLiftTarget` | [FixedCapTwoLiftTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_prepared_cap_two_lift/source/FixedCapTwoLiftTarget.lean), proof `def76eea6ccabf493a9a337269379fca4bcfbbae`, freeze `d99692eabe8e7c19d63c5b625e8f7414dbd10c55` | `FixedOpposingLedgerData` retains `∀ q ∈ lowerCore εL, SignedPair S q`, full noncap incidence, both actual cap markings, same prepared-cap data. No new sign transfer is needed. |
| `Poincare4D.ActualCapFiniteEnumeration.capDiskLedgerConsumerTarget_holds : capDiskLedgerConsumerTarget` | [CapLedgerConsumerTarget.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_cap_finite_enumeration/source/CapLedgerConsumerTarget.lean), proof `2ce8494ed24d2b98e272afd5ff5e131424e3c4a4` | Produces finite enumeration; cancellation still universally quantifies paths, clocks, `BoundaryData`, disjoint source patches and a protected set. |

The first table row's full literal telescope is preserved verbatim in [evidence/SameSphereNativeTarget.lean.txt](evidence/SameSphereNativeTarget.lean.txt). Its type alias is not a weakened replacement: all original smoothness, cap genericity, whole collars, attaching-circle formulas, relative replacements and ledger clauses remain in that source.

## Opposite coefficients: already available for this twoLift sphere

The old rounded-sphere existential results are:

- `Poincare4D.ActualCompressionCapSign.actualOpenCapSignTarget_holds : actualOpenCapSignTarget`, [CapSignMain.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_sign/source/CapSignMain.lean).
- `Poincare4D.ActualCompressionCapSign.actualClosedCapSignTarget_holds : actualClosedCapSignTarget`, [CapSignClosedMain.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_sign/source/CapSignClosedMain.lean), proof `c1cf21e2dbf6dca07d2de6fdc81adbbd2e557664`.

They select `roundedCompressionMap` witnesses and must not be called to replace the fixed current preparedCap/twoLift sphere. Their reusable closed-jet and frame machinery has **already** been transported:

`Poincare4D.ActualPhaseLiftCompression.signed_pair_from_cap_markings`, [TwoLiftCapSigns.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_phase_lift_compression_repair/source/TwoLiftCapSigns.lean), proof `f05cfe05ab4533ad7cd59075960dffc536f2c733`, takes fixed `d,S`, arbitrary real lower and upper phase values, actual cap markings, smooth cap and marked collar, and closed inequalities `sh p ≤ -1/2`, `‖capCoord p‖ ≤ 1-ε/2`. It returns `SignedPair S p`. The current [FixedCapOpposingCore.lean:47](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_prepared_cap_two_lift/source/FixedCapOpposingCore.lean:47) actually calls it with `tUpper = -δ`. Thus the difference between upper phases `2π-δ` and `-δ` is already handled without identifying the two maps globally.

Exact stored predicate, from [WholeImageTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_whole_image_ledger/source/WholeImageTarget.lean), namespace `Poincare4D.ActualCompressionWholeImage`:

```lean
SignedPair S p :=
  ∃ u w u' w' : E2,
    positiveFrame p u w ∧ positiveFrame (capReflect p) u' w' ∧
    S (capReflect p) = S p ∧
    mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) u' =
      mfderiv 𝓘(ℝ,E2) JFour S p u ∧
    mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) w' =
      -(mfderiv 𝓘(ℝ,E2) JFour S p w) ∧
    ∀ B : Matrix (Fin 4) (Fin 2) ℝ,
      ActualIntersectionSign.localSign
        (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S (capReflect p)) u' w') B =
      -ActualIntersectionSign.localSign
        (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S p) u w) B
```

The same actual opposing matrix `B` may be substituted if independently supplied. This equation does not prove `B` is the derivative of a regular original-C3 branch, does not assert transversality/nonzero sign, and does not provide group labels, a Whitney disk, or prescribed framing.

`Poincare4D.ActualCompressionCapPairing.capIncidenceHomeomorph` is generic in fixed `S` and `f`, taking only whole-cap reflection equality. Its exact type is
`↥(capIncidences (lowerCore ε) S f) ≃ₜ ↥(capIncidences (upperCore ε) S f)`.
`capIncidenceHomeomorph_parameters` proves the mapped pair is `(capReflect p.val.1,p.val.2)` and preserves its ambient value. [CapPairingIncidence.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_compression_cap_pairing/source/CapPairingIncidence.lean), proof `932b28e05bdab82ce224bb6e8cecb61d19759e1c`. This generic supplier applies to the current fixed twoLift sphere using the retained `SignedPair` equality and involutive reflection. The old `original_cap_incidence_pairing` existential result chooses a different rounded sphere and is not the adapter to use. The opposing parameter is preserved, **not proved unique or finite**.

## Why the current BoundaryData consumers are not yet instantiated

Exact actual conditional consumer:
`Poincare4D.ActualSameSphereFiniteEnumeration.sameSpherePairedLedgerConsumer_raw`, [SameSphereEnumerationMain.lean:101](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_same_sphere_finite_enumeration/source/SameSphereEnumerationMain.lean:101), specializes
`Poincare4D.ActualPairedSourceIntersectionLedger.pairedSourceIntersectionLedgerTarget_holds : pairedSourceIntersectionLedgerTarget`, proof `e3d5cbadcdf129e0a0ce282b05b24fea8b6b9ebc`.

Its full exact type is [evidence/PairedSourceLedgerTarget.lean.txt](evidence/PairedSourceLedgerTarget.lean.txt). Besides the now-produced complete enumeration it takes:

```lean
γ : Fin n → ℝ → CellBoundary 3
hzero : ∀ i, γ i 0 = enum (Sum.inl i)
hone  : ∀ i, γ i 1 = enum (Sum.inr i)
b : Fin n → OpenPartialHomeomorph (CellBoundary 3) ℂ
hclock : ∀ i t, t ∈ Icc (-1:ℝ) 1 →
  (t:ℂ) ∈ (b i).target ∧ (b i).symm (t:ℂ) = γ i ((t+1)/2)
patchData : Fin n → BoundaryData (range F) Smap
hpatch : ∀ i (y : Patch (patchData i).η),
  (patchData i).patch y = (b i).symm (⟨y.val 0,y.val 2⟩:ℂ)
hdisj : Pairwise (fun i j =>
  Disjoint (range (patchData i).patch) (range (patchData j).patch))
A : Set (CellBoundary 3)
hpA : p0 ∈ A
hprotected : ∀ x ∈ A, ∀ i, x ∉ range (patchData i).patch
```

The consumer returns a **continuous** `g`, a relative homotopy, and `g ⁻¹' range F = {p0}`. It does not return that `g` is immersed or embedded. Its final preservation of a normal disk also takes an independently provided injective `σ`, its whole range in `A`, an ambient chart and the literal normal-disk formula.

`Poincare4D.CoreReembedding.FiniteWhitneyCancellation.BoundaryData` is the actual 12-field structure, copied exactly in [evidence/BoundaryData.lean.txt](evidence/BoundaryData.lean.txt), original [FiniteWhitneyCancellation.lean:19](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/FiniteWhitneyCancellation.lean:19). Its substantive unsupplied fields include a disk and a whole boundary normal collar, the biconditional

```lean
∀ p : U, ∀ z,
  collar (p,z) ∈ range F ↔ p.val ∈ fixedArc η ∧ z.val.re = 0
```

the interior avoidance `p ∉ U → disk p ∉ range F`, and the literal moving-patch formula for this same `Smap`. These are not consequences of finite intersections or a source clock. The structure deliberately permits singular transport; it does not certify a framed embedded Whitney disk. Its weak operation may still admit another construction for coincident endpoints, but none is supplied by the inspected chain.

### Concrete incompatible use of the clean-band producer

`Poincare4D.WhitneyBoundaryRealization.exists_actual_boundary_band_map`, [ActualBoundaryBands.lean:16](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/whitney_boundary_realization/ActualBoundaryBands.lean:16), has the exact type copied in [evidence/ActualBoundaryBands-type.lean.txt](evidence/ActualBoundaryBands-type.lean.txt). The relevant clauses are:

```lean
htarget : ∀ t ∈ Icc (-1:ℝ) 1, (t:Plane) ∈ a.target
hformula : ∀ u ∈ a.target, Slocal u = f (a.symm u)
hshared : ∀ t ∈ J, Slocal (t:Plane) = δ (UpperArc.circle t)
hfull : ∀ t ∈ Icc (-1:ℝ) 1, ∀ x,
  f x = δ (UpperArc.circle t) → x ∈ a.source ∧ a x = (t:Plane)
```

The proof at lines 42–48 already derives
`InjOn (fun t : ℝ => δ (UpperArc.circle t)) (Icc (-1:ℝ) 1)` from these clauses. If its endpoint values are the original `S (enum (inl i))` and `S (enum (inr i))`, the retained equality gives `(-1:ℝ)=1`, a contradiction. This rejects that **direct instantiation**, not Freedman's theorem or all possible weak BoundaryData constructions.

`Poincare4D.ActualOriginalNativeBoundaryData.originalNativeBoundaryDataTarget`, [OriginalNativeBoundaryDataTarget.lean](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_boundary_data/source/OriginalNativeBoundaryDataTarget.lean), proof `1fc369a28030155339d327441418434c2d848366`, is not an original-C3 bridge. Its exact full telescope is copied in [evidence/OriginalNativeBoundaryDataTarget.lean.txt](evidence/OriginalNativeBoundaryDataTarget.lean.txt). It starts with two actual `NormalSphereProduct` diffeomorphisms, `TubeArcData`, matched whole collars, a continuous filling, `ProtectedGenericDisk`, `RichBoundaryGeometry`, matching sphere arcs and an opposite cooriented-index equation. It ultimately returns BoundaryData for `range cleared` and a different original normal-slice sphere. None of the whole-C3-cover outputs supplies those normal-slice identifications. In particular, a globally embedded normal-slice model cannot simply be identified with the duplicate-cap immersed sphere.

## Reuse before creating any new source task

- `Poincare4D.ActualTwoDimensionalSourceArcs.sphere_network_avoiding_point`, [ProtectedSphereNetwork.lean:17](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_two_dimensional_source_arcs_next/source/ProtectedSphereNetwork.lean:17), proof `7f62f22f477de1b52043e755930bd527aa7e280b`, takes finite injective endpoint data on actual `SphereTwo` and `p ∉ range e`. It constructs smooth, regular, globally injective arcs, exact endpoints, pairwise-disjoint ranges and avoidance of `p`. No new arc-existence proof is needed.
- `sourceArc_eq_arc_of_clock` in that same namespace identifies the source arc with the actual closed parameter interval image, **given** its clock.
- `protected_source_neighborhoods_of_same_clock`, [TwoDimensionalSourceArcsConsumer.lean:14](/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_two_dimensional_source_arcs_next/source/TwoDimensionalSourceArcsConsumer.lean:14), transports through a fixed homeomorphism (including `cellBoundary3Sphere.symm`) and constructs pairwise-disjoint open neighborhoods avoiding the whole compact protected set, **given** clocked charts. The same scope also restricts an already supplied normal disk to avoid the arcs.
- `Poincare4D.WhitneyBoundaryConsumer.exists_moving_source_patch`, [MovingSourcePatch.lean:121](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/whitney_boundary_consumer/MovingSourcePatch.lean:121), constructs small actual source patches from a supplied chart and open controls. It does not construct a chart or a Whitney disk.

Clocked charts are a remaining local source bridge where needed; producing them in isolation now would not cure the ambient coincidence or supply the stationary biconditional. They should be incorporated only when the actual separated-pair consumer has been chosen.

## Exact remaining geometry and proposed order, not an accepted theorem

1. **Extra-hit original-image control.** At every affected `preparedCap z ∈ range F`, obtain an actual local original-C3 sheet description and cap transversality, or explicitly move the cap off a proved exceptional locus first. A possible local certificate uses a native partial diffeomorphism `c` on `ℂ × ℂ`, with `c (0,0)=preparedCap z` and
   `∀ u ∈ c.source, c u ∈ range F ↔ u.2=0`, plus the actual prepared-cap transverse derivative. The statement must distinguish full-image control from the inclusion of one chosen smooth cover image. It need not assert global smooth immersion of `F`, and it must not assume uniqueness of all raw opposing-source preimages merely from sphere-source finiteness. If several genuine branches meet there, use a proved multibranch model or avoid that locus; a single-sheet certificate is then not automatic.
2. **Source-supported relative cap separation.** Using those actual local data, construct an explicit deformation of the two cap copies, starting with the exact current `S`, fixed on an open neighborhood of the SAME `p0` and on the unchanged central/attachment region. Its end must have a complete finite intersection ledger with the SAME original `F`, not just a list of tracked candidate hits. If a regular homotopy/immersed end is needed by the chosen next consumer, demand and prove it explicitly. Distinct images of paired endpoints and opposite *actual transverse* coefficients must be produced; reuse the existing closed jets/sign algebra. No shared ambient postcomposition can meet the separation clause.
3. **Actual paired-boundary geometry.** Construct arcs on the separated sphere and the actual original-C3 local sheets, prove interior avoidance of all other sheets, actual disk filling/clearing and the precise boundary normal formulas. Produce `BoundaryData` with pairwise-disjoint source patches and a protected open neighborhood of `p0`. Source arcs, group-label/nullhomotopy conditions, and a prescribed Whitney framing are separate obligations; do not infer them from cancellation of real matrix signs.
4. **Consume, then certify the required output category.** The current weak consumer yields a continuous sphere map with one original-C3 intersection and relative preservation. It does not close the later framed embedded Whitney disk / DET / geometric handle-cancellation chain. If the next theorem needs an immersion, that is an additional producer or strengthened operation, not an interpretation of `ContinuousMap`.

There is a semantic choice before step 1 becomes an implementation-ready theorem: either construct weak singular BoundaryData that handles coincident endpoints directly, or take the relative-separation route and establish the relevant regular/multibranch original-image certificates. The latter matches the clean-band producer, subject to the actual local-sheet adaptation. Current exports do not settle which geometric statement can be proved from the original C3 construction. No “successful BoundaryData exists” premise is inserted to conceal this choice.

## Nonvacuity and rejected shortcuts

- `n=0` is allowed and needs no paired cancellation: the existing exact preimage already gives the singleton. This case is not evidence that the `n>0` geometry has been constructed.
- For any `i : Fin n`, `Injective enum` makes the two source endpoints distinct; their ambient equality is also a proved output. Source-arc availability is therefore consistent, whereas assuming distinct ambient endpoints for the unchanged pair is contradictory.
- `SignedPair` allows zero coefficients for a singular/nontransverse `B`. Its universal sign relation is not by itself a nonzero geometric intersection sign.
- Finite smooth compact-plane image cover is an image-containment statement. It does not produce an injective derivative, an embedded germ, or a unique source parameter of original `F` at a cap hit.
- Changing `S` without a same-source relative homotopy and rebuilt full ledger loses the current retained germ/finite enumeration. Selecting a fresh cap from an old existential producer loses the prepared cap. Neither is an admissible assembly shortcut.

## Provenance and validation

The mathematical route already cited by the inspected task contracts is Freedman (1982), the compression-sphere reflected-cap construction and Lemma 4.2; the retained original-core task cites printed pp. 385 and 388. See [enumeration TASK.md:23](/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-RESUME-SAME-SPHERE-FINITE-ENUMERATION/TASK.md:23) and [native TASK.md:25](/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-RESUME-SAME-SPHERE-NATIVE-TRANSVERSE/TASK.md:25). These are existing project references, not a new independent rereading of that paper. The exact weak-operation specifications are the local `BoundaryWhitneyMove` / `FiniteWhitneyCancellation` sources. No precise published theorem establishing the additional separation certificate has been verified by this bounded source inspection; source correspondence must be included in the implementation contract.

`evidence/SOURCE_MANIFEST.json` records the inspected files, exact SHA256 and declaration line numbers; `.lean.txt` files preserve the relevant exact types. `evidence/EXISTING_RECEIPTS.json` records the existing author audit receipts for the SAME sphere/cap chain: all four exit 0, unchanged source during each build, and stored log hashes match. They are existing author compilation evidence, not a new independent review. No unchanged supplier was recompiled, no other worktree was edited, and no Lean source or new axiom was added. There is no new Kernel-proof receipt because this is deliberately an unresolved geometric specification report.
