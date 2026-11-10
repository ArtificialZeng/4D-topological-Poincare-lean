# LEAD-CX-TRIAD R2 — BLOCKED, acceptance NOT met

The requested full revision is **not complete and must not be accepted or
consumed**. Neither required honest full presentation instance was constructed:
not the nonempty zero-handle product, and not a product/cobordism with at least
one handle of each index. The compact product in the collar test below is NOT
an instance of the full interface. The original theorem remains INCOMPLETE.

R1's `RelativeModification` is inconsistent with its intended nonempty upper
face. The reviewer's argument is correct. R1's design was not usable: the safety/projection builds did not establish
consistency. The review's BLOCKER supersedes the earlier DONE label. All earlier files are
preserved byte-for-byte as required; this report supersedes that status.

## What changed, and what did not

The R2 work delivered checked partial fragments, not another claim of a full
repaired presentation. `TriadRegularizationTargetR2` retains the independent
characteristic geometry and canonical homology maps from R1 but does NOT use
R1's `RelativeModification` or `ActualRelativePresentation`.

The provisional `RegularComparisonR2` separates:

- a characteristic initial stage, after-two stage and terminal triad;
- a distinct regular triad with a relative function and regular sublevels;
- different homeomorphisms of the characteristic stages onto those sublevels;
- explicit continuous transports from the regular-cut image of an old point
  to its image under the terminal characteristic realization, fixed on lower
  faces.

There is no equality identifying the literal characteristic old carrier with
a strict regular sublevel of the SAME realization. `corner_requires_transportR2`
proves conditionally that a foot/free-face corner has DIFFERENT images under
the middle-cut and terminal comparisons. Those images have heights cut1 and
1. This makes the moving collar comparison explicit instead of hiding the
contradiction by simply dropping the old sublevel field.

This remains a provisional comparison contract. Full smooth collar/rounding,
corner-collar compatibility, actual relative Morse critical data and protected
allowed-move traces have not been constructed in R2. It is not an accepted
whole relative-presentation specification.

## Disposition of the review findings

| Review finding | R2 disposition |
| --- | --- |
| BLOCKER: full free-face seams equated with a strict regular sublevel | A concrete characteristic/regular comparison contract and a conditional corner-transport lemma are compiled. A nonempty regular-collar test is compiled. **Full repair NOT verified:** the required complete examples are missing. |
| HIGH: canonical supplier not consumed by legacy comparison | `CanonicalSphereRecordR2.boundary` is derived from the same filtration's `incidence`; `CanonicalCoefficientExportR2` requires an explicit canonical equality. Its independent-q forgery is rejected. This is only a temporary coefficient export. The skeleton's full typed presentation/sphere adapter and consumer replacement are NOT implemented; the read-only legacy consumer is unchanged. |
| HIGH: chosen charts/tracks/traces geometrically unrelated | No framed-return/Whitney/trace contract is implemented here. The new regular-stage transports retain their actual endpoint maps, but certify neither allowed handle moves nor the separate H4/H5 construction. |
| MEDIUM: unsigned geometric hits with free sign labels | No geometric intersection invariant is asserted. The retained incidence is a canonical homological composite. Agreement with oriented transverse signs remains open. The skeleton's sign port is untouched. |
| MEDIUM: normalization before nonsingularity | The raw/pass split is a separate skeleton issue, outside these records. No pass normalization or nonsingularity output is added here. |
| MEDIUM: selected controls not consumed | No improved-end/selected-tail producer is supplied. The proven stage adapter uses only the original compact exhaustion; it does not certify selected closed-tail protection. |
| MEDIUM: remaining assembly | M01–M07 in `ACTUAL_SLABS.md` name the missing constructions. No B/X triad, cancellation, product-line gluing or original theorem is inferred. |

## Positive compiled contributions

1. `compactStageComparisonTargetR2_holds` constructs, for every assumed compact
   K in the actual W, an index and continuous map into R's original finite
   source stage, with the exact same-point equation through R's own colimit
   inclusion and realization. Its construction uses
   `R.exhaustion.exists_superset_of_isCompact`, `R.exhaustion_eq`, the SAME
   stage homeomorphism's inverse and `R.point`. This completes the explicit
   adapter that had only successfully compiled ingredients in review §C.
2. `originalBand_compactR2` proves compactness of every literal original band
   `{a ≤ g ∧ g ≤ b}` from `R.data.sublevels` and continuity. It gives no corner
   atlas or relative face decomposition.
3. `productCutHomeomorphR2` and `productTransportR2` construct an actual
   reparametrization of a product copy onto a positive regular cut, and its
   explicit transport to the terminal product. They fix the lower face.
   `collarTestSpaceR2 = Sphere4 × unitInterval` is a genuine nonempty compact
   five-dimensional product; `spherePointR2` is explicit, and
   `collarTest_moves_upperR2` proves that its upper point at regular height 2/3
   is moved to terminal height 1. This is a COLLAR-PORT TEST ONLY, not either
   requested full triad/handle instance.
4. The conditional canonical coefficient export prevents a coefficient-only
   replacement from constituting a proof of comparison.

## Why the required examples are missing

The R1 underlying geometry record was never instantiated. A full zero-handle
example still needs its intrinsic corner charts, smooth face collars, marked
side product and the full characteristic/regular-stage comparison. Moreover
R1's `RelativeLayer.handle_smooth` is requested even when the layer count is
zero; it requires standard disk-product corner structures unused in that
case. This unnecessary requirement should be indexed by the actual handles
in a future complete redesign. Merely giving empty Fin-indexed maps does not
construct the current full record.

For at least one handle of each index, the full standard smooth handles,
actual embeddings/adjunction realizations, intrinsic outgoing faces, middle
marks, oriented relative handle bases and cycle-class comparison must be
constructed together. The inspected finite attaching API supplies original
cut-cell adjunctions, not this intrinsic face/rounding bridge. The compiled
same-point adapter does not substitute for any of those constructions.

I have not proved that these honest examples are impossible for a correct
repair. I have not constructed them here, and I have not replaced them by
empty carriers, count-only “pairs”, assumed records, or toy coefficient
complexes. Because the explicit acceptance requirement remains unmet, the
packet stops as BLOCKED rather than claiming the interface is repaired.

## Frozen fragment, compilation and negative evidence

`TARGET_FREEZE_R2.sha256` pins `TriadRegularizationTargetR2.lean` after its
successful official compilation and before the provenance target proof.
The frozen theorem is the PARTIAL `compactStageComparisonTargetR2`, NOT a full
relative-presentation existence or consistency target. The same file contains
the provisional comparison contract; its checksum is not acceptance of that
contract as a full replacement interface.

All official commands use the unchanged prepared runner:
`python3 environment/build.py Module`. Final receipts and the throwing audit
are listed in `revision2/HANDOFF.md` after verification. No dependency rebuild,
install, environment/config edit, Git operation or sub-agent was used.

Expected failures retained as raw Lean files, with archived logs:

- `dev/probe/RejectedBoundaryErasureR2.lean`: exit 1, precisely “boundary is not
  a field of structure CanonicalSphereRecordR2”.
- `dev/probe/RejectedIndependentIncidenceR2.lean`: exit 1 at the proposed
  canonical proof, with expected type `q = S.boundary`.

These are checks on the new conditional canonical export. They do not change
or repair the legacy skeleton's still-mutable type in another read-only scope.

Every accepted new constant is checked for safety and transitive axioms in
`{propext, Classical.choice, Quot.sound}` by `AuditTriadRegularizationR2`.
That audit explicitly announces `NO_FULL_R2_INSTANCE`; it is not a non-vacuity
or independent semantic acceptance certificate.


Final official receipts (all exit 0):

| Module | Receipt | Exit |
| --- | --- | --- |
| `TriadRegularizationTargetR2` | `build/TriadRegularizationTargetR2-001.json` | 0 |
| `TriadRegularizationR2` | `build/TriadRegularizationR2-001.json` | 0 |
| `ProductCollarComparisonR2` | `build/ProductCollarComparisonR2-001.json` | 0 |
| `AuditTriadRegularizationR2` | `build/AuditTriadRegularizationR2-001.json` | 0 |

The audit passed for 138 new owned declarations (93 target, 13 adapter,
32 collar-test), including private/generated constants; the printed axiom
sets of all four named results are exactly the standard three. There were no
failed official builds or killed attempts. All 50 earlier files remain byte
identical. The final sources, snapshots, objects, logs, environment hashes,
partial freeze and expected negative diagnostics passed
`python3 revision2/validate_r2.py`. These checks do not remedy the missing
full instances or confer acceptance on the provisional comparison contract.
