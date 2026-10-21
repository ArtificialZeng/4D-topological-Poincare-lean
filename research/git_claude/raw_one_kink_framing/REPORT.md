# CL-CASSON-RAW-ONE-KINK-FRAMING: original raw one-kink calibration (author report)

Author: Claude proof engineer (LEAD-011 Casson lane), on branch `agent/claude`, in the exclusive scope
`research/git_claude/raw_one_kink_framing/`.

**Status.** The Target is frozen. Three things are AUTHOR_COMPILED, and the all-owned gate PASSES:
- an unconditional ambiguity/obstruction;
- an unconditional child-sign lemma;
- a conditional Core reduction.

**The frozen raw Target is NOT proved.** Every main lemma about the actual chosen tube is unconditional,
but the frozen raw statement itself is reached only through the named comparison primitive. Nothing has
been independently reviewed.

Nothing outside this scope was changed:
- the raw candidate, `CandidateTargets`, the child marks and stable435 are untouched;
- `casson_pair_reduction` (`652999694`) and the plan (`3150fcc9d`) are preserved.

## 1. Frozen raw Target (`d62af5eb5`)

`source/RawOneKinkFramingTarget.lean` has sha256 `e2138506…`, recorded in `TARGET_FREEZE.sha256`
(`shasum -c` OK). `build/RawOneKinkFramingTarget-001` exited 0. The statement is copied verbatim
from codex-desk `casson_framing_dispatch/REPORT.md` §5 (`9956c2314`):

```lean
def rawOneKinkFillingMarkedTarget : Prop :=
  ∀ sign : Fin 1 → Bool,
    ∃ h : CoreCassonTarget.FilledParent sign ≃ₜ CoreCassonTarget.StandardCompactHandle 1,
      ∀ a : FiniteKinkPorts.OuterTorus 1,
        h (FiniteKinkActualChildren.parentInclusion sign (fun _ => 0) (fun _ => Fin.elim0)
            (FiniteCorrectedOuterMark.correctedMark sign a)) =
          (⟨a.1.val, Metric.sphere_subset_closedBall a.1.property⟩, a.2)
```

- The only input is `sign`; there is no framing, comparison or homeomorphism input.
- `rawOneKinkTarget_iff` (proved by `Iff.rfl`) shows it is exactly `∀ sign : Fin 1 → Bool, CandidateFiniteCancellation sign`.

## 2. What is proved

Everything below is in `source/RawOneKinkFraming.lean` (sha256 `7758147143c2…`).

### A. Full-parameter ambiguity of the exposed old-tube contract (unconditional)

Along the raw path, `FilledParent` → `FiniteKinkActualChildren.attachMap` →
`FiniteKinkGeneratorTubes.tube` → `BoundaryProtectedTube.tube` → `BoundaryPeriodicTube.tube`, the parent
leg is defined as `(BoundaryPeriodicTube.exists_closedDisk_tube negative).choose_spec.choose_spec.choose`.

The only other choices on that path are
- `BoundaryProtectedTube.radius` (`exists_radius_avoiding_collar`), and
- `FiniteKinkGeneratorTubes.radius` (`exists_radius_in_common`).

Both choose radii by conditions of the form `‖x‖ ≤ δ → tube(z,x) ∈ …`, which are invariant under
normal rotations. This was established by reading the source; it is not a Lean theorem.

| Lean declaration | Content |
|---|---|
| `OldTubeContract` | Literally the existential's body: closed embedding, center equal to `coreCircle`, open embedding on the open disk. `exposed_contract` typechecks as `exists_closedDisk_tube` itself. |
| `tube_contract` | The actual chosen tube's `choose_spec`. This is all Lean exposes about it. |
| `OldTubeContract.comp_twist` | Every integer normal twist `productTwist δ hδ m` (the project's existing `closedSolidTorusTwist` conjugate) preserves the contract. |
| `OldTubeContract.range_comp_twist` | Each twist has exactly the same image. |
| `comp_twist_injective` | Distinct integers give distinct full-parameter maps. |
| `oldTube_full_parameter_ambiguity` | The above, packaged for the ACTUAL `BoundaryPeriodicTube.tube`. |
| `explicitTube_contract`, `explicitTube_twists_admissible` | The literal explicit periodic tube `ExplicitPeriodicTube.tube` satisfies the same contract, and so does each of its integer twists. |

So the contract from which the old tube is chosen admits a ℤ-family of pairwise distinct witnesses with
the same core and the same image. The explicit tube and all its twists are among them.

### B. The exact missing primitive and a Core reduction (conditional)

```lean
def OldExplicitAmbientComparison (sign : Fin n → Bool) : Prop :=
  ∃ Ψ : FiniteKinkPlumbing.Space sign ≃ₜ FiniteKinkPlumbing.Space sign,
    (∀ k a, Ψ (FiniteKinkActualChildren.attachMap sign (fun _ => 0) k a) =
      CoreFramedTubeBridge.explicitAttachMap sign (fun _ => 0) k a) ∧
    ∀ p, Ψ (FiniteCorrectedOuterMark.correctedMark sign p) = FiniteCorrectedOuterMark.correctedMark sign p
```

The comparison primitive asks for an ambient self-homeomorphism of the actual parent. That homeomorphism
must:
- fix the whole corrected outer marking;
- carry each OLD chosen attaching map onto the explicit one, on the entire solid torus.

Supporting lemmas:
- `correctedChildMark_zeroKink`: for ZERO-kink children, `correction = 0` and `outerTwist _ 0 = id`, so `correctedChildMark = childMark` holds literally. This is not the general child-mark equation, which was explicitly not attempted.
- `comparisonHomeomorph`: a `reparamHomeomorph`-style homeomorphism of adjunction spaces, `FilledParent sign ≃ₜ ArbitraryFinite.Filled sign` (= `CorrectedNext sign 0 elim0`). Children are fixed and the parent moves by Ψ.
- `candidateFiniteCancellation_of_comparison` (any n): `OldExplicitAmbientComparison sign → CandidateFiniteCancellation sign`. It is proved by composing with the existing `ArbitraryFinite.exists_actual_finite_marked_pair`, used at its own type and not passed at a mismatched one.
- `rawOneKinkFillingMarked_of_comparison`: `(∀ sign : Fin 1 → Bool, OldExplicitAmbientComparison sign) → rawOneKinkFillingMarkedTarget`. This is **Core and conditional**.

### C. Child-sign dependence of the raw effective leg (unconditional; matters for FR beyond n = 1)

- `correction_oneKink_true = 2` and `correction_oneKink_false = -2`.
- `raw_effective_legs_core` and `raw_effective_legs_ne`: for one-kink children of opposite sign under
  the same raw leg `attachMap parentSign (fun _ => 1) k`, the raw gluing relative to the corrected child
  marks uses `attachMap ∘ markingTwist childSign`. The two effective legs agree on the core but are
  different full-parameter maps.
- The raw leg does not depend on `childSign`, and the corrected scheme glues to the child-sign-independent
  `explicitAttachMap`.

## 3. Receipts

All builds used official Lean 4.35.0 via `environment/build.py`, under the self-watchdog. Every failed
log and source snapshot is kept.

| Attempt | Exit | Notes |
|---|---|---|
| `RawOneKinkFramingTarget-001` | 0 | olean `73c897f5…` |
| `RawOneKinkFraming-001` | 1 | Kept. `Prod.ext` goals that were not unfolded, a coercion from Homeomorph to `C(_,_)`, and a namespace typo. |
| `RawOneKinkFraming-002` to `-004` | 1 | Kept. This Mathlib has no `Homeomorph.toContinuousMap`; fixed by using the `CoeTC` coercion and `ContinuousMap.coe_coe`. |
| `RawOneKinkFraming-005` | 1 | Kept. Ambiguous anonymous-constructor type in `adjunction_coherence`. |
| `RawOneKinkFraming-006` | 0 | |
| `RawOneKinkFraming-007` | 0 | Added Part C. |
| `RawOneKinkFraming-008` | 0 | Final source (docstring only), empty log, olean `e83c7baf…`. |
| `AuditRawOneKinkFraming-001` | 0 | Peak 4.0 GB. |

The audit prints:
- `RAW_ONE_KINK_FRAMING_ALL_OWNED_STD3_SAFETY_PASS`. It covers 49 owned declarations, private and generated ones included: 2 in `RawOneKinkFramingTarget` and 47 in `RawOneKinkFraming`. All use only `propext`, `Classical.choice` and `Quot.sound`. There are no owned axioms and nothing unsafe, partial or implementedBy.
- `RAW_ONE_KINK_TARGET_NOT_CLAIMED_UNCONDITIONALLY`. This is a syntactic check that no owned declaration has the frozen Target as its type.
- `RAW_ONE_KINK_FRAMING_EXACT_RAW_CONSUMERS_PASS`. It covers two consumers:
  - `exact_raw_target_of_comparison`: the Target fully unfolded on the raw `Next` and the literal `closedBall × closedBall`, from the named primitive;
  - `exact_raw_old_tube_ambiguity`: the literal body of `exists_closedDisk_tube` for every twist of the actual chosen tube.
- It also checks that every consumed declaration comes from its original module.

Like several project files (e.g. `FiniteMarkedPairBase`), the main module sets
`backward.isDefEq.respectTransparency false`.

## 4. Precise obstruction (source level; NOT a claim that anything is false)

1. **The raw Target is about an unspecified choice.**
   - Its truth depends only on the full normal framing of `BoundaryPeriodicTube.tube`.
   - Part A proves that the exposed contract leaves that framing free in ℤ.
   - `Classical.choose` exposes nothing beyond `choose_spec`, so a proof would have to hold uniformly for every contract witness.
   - Freedman's footnote 8 (p. 394) says the zero framings are the *unique* framings making (k ∪ H, ∂⁻k) the standard pair. If so, at most one integer twist yields the standard marked pair.
   - Hence the Target is not derivable from the current definitions, and `OldExplicitAmbientComparison` is not derivable either.

   This is an informal meta-argument, not a Lean theorem. Footnote 8 itself is not formalised here, and
   neither the Target nor its negation is claimed.
2. **The existing corrected theorem cannot be transported without B's primitive.** `reparamHomeomorph`
   relates `CorrectedNext` only to an INVERSE-TWISTED explicit leg, never to the old leg.
   `coreCircle_eq_original` and set equalities fix only the core and the images, which is exactly the
   data Part A shows to be twist-invariant.
3. **Beyond n = 1 (FR proper; Part C).**
   - The raw infinite scheme glues corrected child marks to `attachMap ∘ markingTwist childSign`. These effective legs differ between child signs of the same kink count (corrections ±2).
   - The corrected scheme glues to one child-sign-independent explicit leg.
   - So no single framing of the old tube can match the corrected scheme exactly for both one-kink child signs.
   - Whether an ambient self-homeomorphism of the parent rel ∂⁻ can absorb the resulting framing difference of 4 is the precise open question. Footnote-8-type uniqueness suggests it cannot.
   - This is not a proof that any `CandidatePairStandard T` fails.

## 5. Next primitives (for independent review; the architecture is untouched)

- **M1, model correction proposal (L/XL; needs independent mathematical review).**
  - Build the corrected infinite candidate: at every stage use `explicitAttachMap` as the parent leg and `correctedChildMark` as the child leg, i.e. the `CorrectedNext` recursion through `BranchingTower`/`InfiniteBranchingPlumbingTower`.
  - Then either (a) prove a stagewise comparison obligation to the raw candidate where one exists, or (b) let the leader re-point CH at the corrected candidate.
  - For zero-kink children, the finite base is already the proved `exists_actual_finite_marked_pair`.
- **M2, upstream definitional alternative (M; touches shared stable435, so it is the leader's call).** Replace the `Classical.choose` in `BoundaryPeriodicTube.tube` by a literal witness, e.g. the explicit tube (which is admissible by `explicitTube_contract`). Then `OldExplicitAmbientComparison` for zero-kink children reduces to a radius-rescaling comparison (P3). M2 alone does not repair the child-sign issue of Part C.
- **P3, radial rescaling ambient lemma (M; useful under M1 or M2).**
  - An ambient homeomorphism of the actual plumbing, supported in the explicit tube neighbourhood and fixing `correctedMark`, that carries `explicitTube r₁ ∘ torusCoordinates` to `explicitTube r₂ ∘ torusCoordinates`.
  - It discharges `OldExplicitAmbientComparison` whenever the two legs differ only by the radius choice.

The full Casson problem, DET and the original theorem all remain incomplete. This report adds no
progress weight.
