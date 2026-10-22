# Actual boundary stability and SAME-beta protected disk consumer

**AUTHOR PASS for the four stated intermediate theorems.** The original
`originalRelativeMixedPositionTarget` is still open: exclusion of mixed
disk–disk–fixed-sheet triple coincidences requires a separate producer.
No original definition or foreign source was changed.

Namespace: `Poincare4D.ActualProtectedDiskReplacement`.

| Theorem | Source | What is proved |
|---|---|---|
| `boundary_clean_common_ball` | `source/BoundaryCleanStability.lean:14` | A smaller positive parameter radius preserves injectivity between a compact protected source A and compact S, from old A/S cleanness, continuity at parameter zero, and the SAME family's uniform near-diagonal separation. |
| `shrink_protected_collar` | `source/ProtectedCollarShrink.lean:27` | A compact K around the entire original frontier lies in old `interior B.K` and an arbitrary prescribed open frontier germ. `C.map` restricted to K is a true closed embedding, and the closure of its complex open germ stays in the prescribed germ. |
| `protected_disk_of_actual_replacement` | `source/ProtectedReplacementConsumer.lean:30` | The supplied actual beta becomes `Bnew.beta` literally, on SAME collar/F/N. Finite self-pairs, involution, finite image set, isolated packet, smaller K, original F homotopy and both source-native comparisons are constructed internally. |
| `prepare_original_mixed_region` | `source/ProtectedMixedRegion.lean:29` | Original collar isolation yields a concrete compact residual C and open allowed U. All old mixed hits in C are movable in U; every actual relative replacement has all interior mixed hits in that same C. |

## Substantive mechanism and exact inputs

The boundary theorem uses
`K = (A × S) ∩ {q | ε ≤ dist q.1 q.2}`. This is compact. The old
boundary-clean property puts `(f 0 q.1, f 0 q.2)` outside the diagonal of X×X
on K. Hausdorffness makes that complement open, and the existing genuine
compact parameter tube gives a uniform parameter neighborhood. Intersecting
with the supplied radius handles the separated residual; the supplied SAME-f
near-diagonal ε handles its complement (source lines 27–57). No successful new
boundary-clean map or parameter is a premise. No boundary values are assumed
fixed by this lemma; the actual `RelativeReplacement` independently supplies
the required fixed germ.

For the original disk, use `A = planeCoordinates ⁻¹' frontier lens` and
`Sdisk = planeCoordinates ⁻¹' lens`. The old zero map is B.beta, so B's own
`boundary_clean` applies. Get the original η, ε, rank, interior, self
transversality and no-triple control from existing
`Poincare4D.ActualGenericMasterStability.genericMasterStabilityTarget_holds`
on the SAME chosen finite master family. Its no-triples premise is
`B.no_triples`; it is not inferred from `RelativeReplacement`. Our theorem
only reduces η, retaining zero and the same ε/family. All subsequent Sard
choices must use that common smaller radius.

The Bnew consumer explicitly requires the actual new beta's smoothness,
native rank on Sdisk, target interiority, native self transversality,
`selfTriples beta Sdisk = ∅`, boundary cleanness, and genuine
`RelativeReplacement B.beta beta (preInteriorLens \ closure V₀)` for an open
V₀ containing the full frontier. It has no Bnew, `FamilyPosition`, finite-pair
packet or successful mixed-position hypothesis. New map invariants are honest
intermediate inputs to be produced by the common-family preparation.

The consumer first restricts the old true embedded collar to a compact smaller
K. It uses `append_protected_replacement` with the actual old F homotopy and
the supplied replacement homotopy; it does not replace F or choose a fresh
generic disk. `finiteTransverseSelfPairsTarget_holds` and
`finite_isolated_double_point_packet` supply the new finite packet. The record
is assembled with `beta := beta`; its left and right fields evaluate the same
original `A.arcs.leftExtension t` and `A.arcs.rightExtension t` for every
original t, including corners. This is a closed embedding of the smaller
collar only, not an embedding of the full disk.

## Compact residual and allowed source region

Let G be the actual open first-sheet isolation output. The new region theorem
chooses an open V₀ containing the full frontier with compact closure inside G.
Set `Cwork := Sdisk \ V₀` and `U := preInteriorLens \ closure V₀`.
It proves Cwork compact and contained in the lens interior, and U open.
The old first-sheet avoidance on `closure V₀` shows that every old coincidence
whose disk coordinate lies in Cwork lies in U. For any replacement supported
in U, the homotopy endpoint identity gives beta = B.beta on V₀, so all new
interior coincidences lie in Cwork. Thus the concrete C/U obligations of the
finite preparation are discharged without taking the entire disk as C (its
boundary already meets the original first sphere).

Cwork need not be a subset of U. Only the old coincidences in Cwork must be
movable; this matches the finite preparation target exactly. The compact
support D of the actual replacement is different: the finite family's union
of bump supports lies in U and is already constructed by that producer.
There is no unproved ambient compact-image or whole-target chart assumption.

## Remaining original obligation

The finite mixed hit set and complementary tangent planes on Cwork extend to
all actual interior hits because of the region theorem. Keeping the literal
beta in Bnew preserves those facts. The final clause of
`originalInteriorSheetPosition`, however, still requires

```lean
∀ q ∈ originalInteriorSheetPairs beta (normalSlice O T a),
  ∀ z ∈ planeCoordinates ⁻¹' lens, beta z = beta q.1 → z = q.1
```

Two distinct disk source points on the fixed sphere violate this clause even
when the disk has no three distinct source preimages at any image. Native
self transversality and disk no-triples do not discharge this mixed condition.
No theorem in this scope claims to produce it. The original raw mixed target,
embedded disk/dual, Whitney move, DET, infinite Casson, actual cancellation
and SAME-W product are not proved here.

## Verification and provenance

Official Lean 4.35.0; each invocation uses the recorded exact source, root,
environment, stdout log, return code and source snapshot, with a 240-second /
5-GiB watchdog. Successful current receipts:

- `BoundaryCleanStability-003`
- `ProtectedCollarShrink-002`
- `ProtectedReplacementConsumer-001`
- `ProtectedMixedRegion-002`
- `AuditProtectedReplacement-002`

Each returned 0, with zero warnings and only standard
`propext`, `Classical.choice`, `Quot.sound` dependencies. The audit enumerated
all owned module origins, including generated declarations and its current
module: **ALL10** (2 + 2 + 4 + 1 + 1), 5 generated, 0 private. It rejected any
owned axiom, unsafe, partial or implementedBy declaration. The log prints the
four kernel elaborated theorem types. This scope introduced no alias target
whose raw statement might silently change.

All ten attempts are retained, including five failed elaboration/gate attempts;
there were no watchdog kills. `verify_recorded_evidence.py` performed 105
successful byte/receipt/import checks and recorded them in `VERIFICATION.json`.
It binds every current source/object to its successful receipt and all attempt
logs/snapshots/environments to their recorded hashes. Only immediate imports
are resolved/hashed; no whole-bank compile, hash census or supplier re-review
was performed. `CONTRACT_SNAPSHOT.json` is explicitly a post-proof snapshot.

This is author verification, not independent semantic acceptance. The four
proofs can be consumed under their explicit intermediate interfaces while the
mixed-triple producer proceeds separately. No staging or commit was performed
without a parent index window.
