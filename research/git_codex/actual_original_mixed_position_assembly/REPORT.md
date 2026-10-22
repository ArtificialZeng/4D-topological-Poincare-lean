# Exact original relative mixed position

**AUTHOR PASS for the unchanged `originalRelativeMixedPositionTarget`.**
The two intermediate producer premises have been discharged by actual proved
theorems. The original target has no added hypotheses. This completes the
finite original mixed-position target, not the full Freedman4D theorem.

Main declaration:

```lean
Poincare4D.ActualOriginalMixedPositionAssembly.originalRelativeMixedPositionTarget_holds
  : Poincare4D.ActualNativeDualClearingNext.originalRelativeMixedPositionTarget
```

Import `OriginalMixedPositionMain`. The literal expanded original consumer is
`actual_original_relative_mixed_position` in `OriginalMixedPositionRaw` under
the same namespace.

## Exact original statement and sources

The original target is
`actual_native_dual_clearing_next_spec/source/OriginalMixedPositionTarget.lean:69–98`.
Its entire file was frozen before this proof in `TARGET_FREEZE.json` and
`freeze/OriginalMixedPositionTarget.lean.txt`; its current source bytes and
selected compiled object remain matched to the successful original receipt.
The original W, collar, F, N, normal slices, source coordinates, boundary
arcs, rich boundary geometry and target definition were not edited.

Direct actual producers are pinned, including committed source/receipt bytes
and current compiled object hashes, in `SUPPLIER_PINS.json`:

- Root protected fixed-sheet preparation:
  `b18486ebf665d6ced57ac22383cfcfc5760d887c`,
  `ActualFixedSheetProtectedPreparation.fixedSheetProtectedPreparationTarget_holds`.
- Protected mixed-triple exclusion:
  `248274fa66fab6cbc0d98093c76f0c905d6b1df8`,
  `ActualProtectedMixedTripleExclusion.protectedMixedTripleExclusionTarget_holds`.

The earlier actual Bnew consumer and compact region are reused from
`5a9448e66a199c34796fdcfaa13725cdec46cf21`. The original collar isolation is
reused directly. Neither producer's common-ball or Sard proof was repeated.

## Actual assembly and eliminated obligations

`source/OriginalMixedAssembly.lean:25` retains the honest conditional
assembly with exactly the two named producer targets as function parameters.
`source/OriginalMixedPositionMain.lean:10` supplies the actual producer
proofs. There is no successful Bnew, FamilyPosition, finite bump cover,
parameter choice, or mixed-triple-free replacement among the final premises.

1. Original collar isolation produces G from the original W/B/arc data.
   `prepare_original_mixed_region` chooses a smaller whole-frontier V₀ with
   compact closure inside G. The assembly itself sets
   `D := planeCoordinates ⁻¹' lens`, `Cwork := D \ V₀`,
   `Afront := planeCoordinates ⁻¹' frontier lens`, and
   `U := preInteriorLens \ closure V₀` (source lines 30–47).
   These are the actual compact source/residual/protected frontier and open
   allowed region; callers do not supply arbitrary replacements for them.

2. The first preparation receives B's actual smoothness, rank, interiority,
   self transversality, no-self-triples and boundary cleanliness. Old mixed
   hits in Cwork lie in U by the region theorem, using the original first
   sphere's avoidance on the protected closure. It produces one actual d
   carrying every required invariant and native mixed transversality on
   Cwork (lines 49–52).

3. The new geometric leaf
   `original_replacement_mixed_triples_movable`
   (`source/AssemblyGeometry.lean:29`) proves that both disk source points
   of every actual mixed triple of d lie in the SAME U. Distinct coincident
   source points cannot lie on the frontier because d is boundary clean.
   If an interior point lay in closure V₀, relative replacement fixes its
   value to B.beta there, contradicting the original G avoidance. The
   argument is applied to each point, including the reversed equality.
   This discharges the second producer's movability premise; it is not
   assumed or confused with disk self-no-triples.

4. The second producer yields the final literal beta with global native
   rank/interiority/self transversality/no-self-triples/boundary cleanness,
   same-U replacement, mixed transversality and no mixed triples on the
   entire original D (assembly lines 53–56). Both real replacements are
   composed using `relativeReplacement_trans`; U∪U reduces to U, preserving
   the compact source supports and actual concatenated homotopy.

5. Every final interior fixed-sheet hit lies in Cwork because the composed
   replacement fixes V₀ to the old isolated collar. Thus the final finite hit
   set and complementary native tangent planes on Cwork give precisely the
   first two clauses of `originalInteriorSheetPosition` on all interior hits.
   Existing `unique_disk_preimage_at_fixed_sheet` consumes the produced
   no-mixed-triples statement on D to give uniqueness against every source
   point of the entire lens (lines 59–67). The old disk no-self-triples
   assumption is not used as a substitute for this mixed conclusion.

6. `protected_disk_of_actual_replacement` packages exactly that beta into
   Bnew on SAME W.collar/F/N, constructing its thinner compact closed-embedded
   collar, actual original-F homotopy and finite self-pair data. The output
   equality `Bnew.beta = beta` transports mixed position without another
   perturbation. The final open V contains the full frontier and lies in
   both old and new collar interiors. Bnew.left/Bnew.right preserve both
   original side parameterizations for every t, including corners
   (assembly lines 68–71).

## Kernel and byte verification

Official Lean 4.35.0, exact command and source snapshots, streaming logs,
240-second / 5-GiB watchdog. Successful current receipts are:

- `AssemblyGeometry-001`
- `OriginalMixedAssembly-002`
- `OriginalMixedPositionMain-001`
- `OriginalMixedPositionRaw-001`
- `AuditOriginalMixedAssembly-002`

All returned 0 with zero warnings. The audit checks that Main's type is
literally the original target constant with no extra arguments, that the
expanded raw type is definitionally equal to it, and that the conditional
assembly's type contains exactly the two named producer premises.
It enumerates all declarations by owned module origin, including the current
audit module and any private/generated declarations: **ALL5**, one per module,
0 private and 0 generated. Every dependency axiom is among `propext`,
`Classical.choice`, `Quot.sound`; owned axiom/unsafe/partial/implementedBy
declarations are rejected.

`verify_recorded_evidence.py` passed **107** byte/receipt/origin checks. It binds
every current source and object to a successful receipt, all seven attempts
to their source/log/environment snapshots, the unchanged original and two
producer target bytes, the literal raw source, and the current original-target
and actual producer objects to successful supplier receipts. The environment
was enriched with the second producer's existing import paths after the first
geometry build; both exact environment snapshots are retained. No source or
object was changed after its successful build to obtain the final result.

Both failed attempts are preserved: one source cast elaboration and one
audit-code monadic-expression elaboration. Neither failure is counted as a
proof. There were no watchdog kills, dependency rebuilds, whole-bank hash
census or repeated ordinary supplier reviews.

## Limits and next use

No missing mathematical input remains for this exact original finite target.
This is author verification, not an independent semantic review. The author
also wrote the earlier Bnew consumer, so no independence from that supplier
is claimed.

The full disk may still have self double points away from the fixed sphere.
This theorem does not produce an embedded disk or sphere, a geometric dual,
a Whitney move, DET, arbitrary Casson standardness, actual handle cancellation
or a SAME-W ambient product. The full project remains incomplete. Subsequent
source conversion and geometric constructions must consume this exact result
under their own original-object statements.
