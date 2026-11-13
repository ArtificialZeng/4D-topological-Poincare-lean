# LEAD-CX-H1-TUBEPARTS report

Original `poincare_4d_topological`: **INCOMPLETE**.

## Frozen target status

| Target | Status | Exact outcome |
|---|---|---|
| T1 `ha_flowRegularityTarget U` | PROVED | `ha_flowRegularityTarget_holds`, exact frozen type |
| T2a `ha_centerChartTarget U` | OPEN | chart prerequisites only; no `HACenterChart S G` supplied |
| T2b `ha_radialFieldTarget U` | OPEN | local Euclidean patches only; no `HARadialField S G` supplied |

No change to the frozen definitions or to another scope. No conclusion about T3, T4, the full
one-core tube supplier, or the original theorem follows from these outputs alone.

## Official builds

Each module was probed successfully before its official build. All attempts used the supplied
Lean 4.35.0 wrappers with their 240 s / 8 GiB watchdogs. No official failure or watchdog kill.

| Module | Receipt | Official exit |
|---|---|---|
| HTPFlow | build/HTPFlow-001.json | 0 |
| HTPCenter | build/HTPCenter-001.json | 0 |
| HTPCenterNormal | build/HTPCenterNormal-001.json | 0 |
| HTPRadial | build/HTPRadial-001.json | 0 |
| HTPRadialPatch | build/HTPRadialPatch-001.json | 0 |

| HTPAudit | build/HTPAudit-001.json | 0 |

Throwing audit: probe 020 and official HTPAudit-001 both passed. The audit checked T1 against
the EXACT frozen type, checked that T2a/T2b still have no target proof constant, checked all
nine owned declarations (including generated/private declarations), and traversed the whole
52,456-constant closure. The only axioms are `propext`, `Classical.choice`, `Quot.sound`.
All owned declarations are safe, total and have no implementation override. All six official
source snapshots still match the final source hashes; all nine read-only provenance hashes
remain unchanged. Official audit peak RSS: 4,737,072 KiB, below the 8 GiB cap.

## Proved constructions

All names below are in namespace `Poincare4D.H1.Handle`.

* `HTPFlow.ha_flowRegularityTarget_holds`: invoke the actual capped complete solution family,
  retain its zero/integral/group/strata/support/stationarity laws, and promote the SAME family
  to global joint smoothness using the pre-existing
  `RegularLevelSmoothTransport.contMDiff_compact_solution_family` from `CompactSmoothFlow`.
  This existing lemma covers compact support by finitely many local smoothness boxes and uses
  stationarity off the support, time subdivision, and the group law. No new ODE theorem.
* `HTPCenter.htp_exists_euclidean_retraction`: choose a continuous linear left inverse L of
  df(a), apply the ordinary IFT to L composed with f, and construct r(y)=e.symm(L(y)).
  The output includes an OPEN ambient neighborhood on which r is smooth and r(f(x))=x near a.
* `HTPCenter.htp_projected_core_immersion`: for any frozen core-domain point on an end,
  d(haPi composed with core) is injective. Vanishing height derivative and `ha_tangent_eq_zero`
  reduce this to the frozen immersion hypothesis.
* `HTPCenterNormal.htp_exists_linear_completion`: complete an injective linear map by any
  prescribed finite-dimensional normal space whose dimension gives the ambient dimension.
* `HTPCenterNormal.htp_normal_completion_chart`: the ordinary normal-coordinate map
  c(x,z)=f(x)+L(0,z), with explicit IFT inverse, is smooth on an open neighborhood; its inverse
  is smooth on the open image, the image is inside prescribed G, and c(x,0)=f(x) exactly.
* `HTPRadial.htp_exists_local_radial_extension`: combine the retraction with
  v(y)=df(r(y))(-r(y)) and a compact smooth bump. This produces a globally smooth compactly
  supported Euclidean field inside prescribed G, equal to df(x)(-x) near a along f.
* `HTPRadialPatch.htp_isolate_compact_core`: for a compact embedded core into a T2 space,
  isolate a local parameter neighborhood by an ambient open set avoiding the compact remainder.
* `HTPRadialPatch.htp_exists_weighted_radial_patch`: produce a nonnegative compact smooth b
  equal to 1 near f(a), and a compact smooth R supported in G, with
  R(f(x))=b(f(x))*df(x)(-x) on the WHOLE compact core K. This prevents far-core interference.

Module prefixes above denote the source file, not an additional Lean namespace.

## Remaining formal obligations and failed route

The inspected Mathlib `IsDiffImmersionAt` API gives a continuous left inverse of the
mfderiv; `IsImmersionAt` itself packages straightening charts. A direct invocation of these
APIs did not produce the frozen capped chart. The implemented alternative supplies the ordinary
Euclidean inverse and normal-map steps instead. Failed probes were used to repair coercion,
local inverse and support API details; all final source modules have successful probes.

T2a still needs local chart-coordinate smooth extensions of the core, the ordinary normal
completion transported to the interior capped chart, and the half case transported through a
P chart times physical height using `haIb_smooth`/`haIt_smooth`. It must explicitly identify the
normal coordinates with `Disk (5-k)`, shrink to `haBox`, prove openness of the image in W,
and prove all inverse, face/off-face and G-containment fields of `HACenterChart`.
The generic Euclidean chart theorem assumes f is globally smooth; a chart-coordinate f is only
known smooth locally, so a local version or smooth cutoff extension is still required.

T2b still needs those local retractions transported to smooth sections of the capped tangent
bundle, horizontal lifts in the half case, and finite bump gluing/normalization over S.disk.
The local Euclidean patch identities are proved; finite assembly on W and preservation of
`NativeFlow.TangentToEnds` are not. No sigma-compactness can be added.

Mixed placement is already impossible for the frozen sites (`HA1Mixed`); this scope adds no
claim about a repaired mixed-handle definition.

## Reproducibility and boundary compliance

`PROVENANCE.json` hashes the frozen statement/consumer/spec/DAG, immutable environment scripts,
and the reused CompactSmoothFlow source/object. Each official receipt carries the local source
snapshot, before/after SHA256, object hash, command, exit, peak RSS, log hash and timing.
All source files are <=400 lines. No network, subagents, Git state changes, installs,
configuration changes or writes outside this scope were used. Existing WIP is preserved.
