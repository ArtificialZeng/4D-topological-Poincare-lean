# Special axial-middle-to-bottom: noncircular native port

AUTHOR-COMPILED CONDITIONAL CANDIDATE. The raw leaf is NOT yet unconditionally
discharged: two original LEAD-006 crossing targets remain explicit. This is
not a proof of nativeReachBottomTarget or the original Freedman theorem.

## Exact interface

`Poincare4D.NativeRelativeCriticalSwap.NativeBottomAxialMiddle.nativeAxialMiddleBottom_of_crossing`:

```lean
  NativeCrossingRegionTargets.nativeCrossingRegionHitTarget →
  NativeCrossingRegionTargets.nativeCrossingLyapunovAntitoneTarget →
  NativeReachBottomLeaves.nativeAxialMiddleBottom
```

The conclusion is the pre-existing exact frozen raw leaf. The direct consumer
has the exact same two premises and raw conclusion. The local target aliases
the existing raw definition, with definitional equality proved by `rfl`.

All quantification uses original `CappedCylinder (U : Set P)`, `fiveModel`,
C/K/G, same radius ρs with ALL frozen `radiusControls`, and the SAME supplied Φ.
No BoundarylessManifold assumption is added on the actual W. No prior exit,
entry, stay, p-ball-bottom, generic crossing-bottom or ad hoc sign certificate
is inserted into the raw target.

## Port and dependency DAG

Reference source: `DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlowExit.lean:1009–1058`.

- LEAD-006 Hhit supplies an actual crossing-exit hit with the whole closed
  preceding crossing stay. The radius/cutoff arguments are extracted from
  the existing full four-field radiusControls, with no new selection.
- For a hypothetical inner p-sphere endpoint, LEAD-006 Hanti transfers the
  initial axial-defect bound B≤τ²/4 to that same original chart endpoint.
- Existing `PAxialAnnulusGeometry.inner_sphere_dot_positive` proves strict
  radial positivity there. Existing `PFirstAxialEntry.morseNormSq_rate`
  proves its actual derivative along the SAME Φ.
- A faithful 16-line real calculus port of CancelFlowTools:153–169 gives
  strictly smaller norm square just before the endpoint. This lemma is
  independent of all manifold and geometric assumptions.
- The actual original p chart formula and existing rhoB-square identity
  imply final height below lo₂, hence hit time >0 and nearby preceding
  heights remain below lo₂.
- Every preceding crossing point belongs to p closed annulus, middle or
  q-positive region. Respectively: annulus radius≥ρs contradicts the norm
  square inequality; middle height≥lo₂ contradicts that height; q-positive
  height≥hi₁>lo₂ contradicts it. The inner-sphere exit is impossible.
- The other exit is the existing intersection of q-positive and q-nonpositive
  regions; parent’s `NativeBottomQAdapters.nativeQPositiveNonpositiveBottom_holds`
  already proves its bottom descent. Compose actual times by `Flow.map_add`.

No p-ball-bottom↔generic-crossing-bottom cycle occurs: this special proof is
upstream of both. Its only open suppliers are the explicitly named Hhit/Hanti.
All radial sign, chart inverse, norm derivative, height and q-bottom suppliers
were reused from existing compiled native modules.

## Actual native suppliers

- `NativeCrossingRegionTarget` frozen LEAD-006 definitions (read-only codex scope).
- `CrossingRegion.lyapunov_of_pBall`, `rhoB_sq`, `pClosedAnnulus_inverse`,
  `isOpen_pBall`, `hi₁_le_of_qPositive`.
- `PAxialAnnulusGeometry.inner_sphere_dot_positive`.
- `PFirstAxialEntry.morseNormSq_rate`.
- `PAnnulusMiddleEntry.inverse_mem_annulus`.
- `NativeQPositiveFaceCore.lo₂_lt_hi₁`.
- `NativeBottomQAdapters.nativeQPositiveNonpositiveBottom_holds`.

## Validation

Run from this directory:

```sh
python3 environment/build.py NativeBottomAxialMiddleTarget
python3 environment/build.py NativeBottomAxialMiddleCore
python3 environment/build.py NativeBottomAxialMiddleConsumer
python3 environment/build.py AuditBottomAxialMiddle
python3 environment/verify.py
```

Actual failed compiler attempts 001–003 remain preserved (beta reduction,
missing imported calculus helper, and definitional height elaboration repairs).
Only the later exit-zero receipt and current source hashes count as validation.
The first audit attempt reached the preserved 240-second process timeout;
the second uses one full environment scan instead of three repeated scans,
with the same provenance criterion and no declaration-name filtering.
The final audit checks every owned logical declaration, including private and
generated ones, for transitive std3 axioms and unsafe/partial/implementedBy.
Independent semantic milestone review and integration remain parent-owned.
No Git operation, model invocation or write outside the two assigned worker
scopes was made. Parent owns commits, formal Handoff and final assembly.
