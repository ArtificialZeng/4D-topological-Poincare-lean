# Actual global free normal frame: CP1–CP4 compiled

The exact generic normal-frame contract and the optional original A/D consumer
are proved and author-compiled. Public namespace:
`Poincare4D.ActualGlobalNormalFrame`.

`globalNativeNormalFrameFinal` takes only the original smooth native4 map
`d : ℂ → X`, compact actual `S : Set ℂ`, genuine `ContractibleSpace S`,
injective native derivative on `S` and target-native interiority on `S`.
It produces the literal quotient normal bundle, a global **real-linear**
trivialization, continuous real quotient basis sections and continuous native
tangent lifts whose literal quotient classes equal that basis at every point.
No bundle, trivialization, local atlas, coordinate-continuity or lift is a raw
input. There is no ambient `Boundaryless` assumption.

`originalGlobalNormalFrameFinal` takes exactly the preceding original A/D
boundary-clean filling prefix. It derives source contractibility internally,
adds the actual global free normal frame, and retains every preceding filling
conclusion and actual choice. This packet is ready for root's independent
substantive review; no ordinary review wait is requested.

## CP1: the actual quotient bundle and global linear basis

`GlobalQuotientBasis.lean` calls C3's actually proved
`ActualNormalQuotientBundle.actualNormalBundleTarget_holds`. The normal fibers
remain the literal `DiskNormalQuotient d z`; their total topology is the
coinduced topology of the actual native pullback tangent quotient, fixed by
C3 before any atlas is chosen. The produced `B.fiberBundle` and `B.vectorBundle`
are used as the genuine bundle instances. Compactness of the actual subtype
`S` supplies `CompactSpace S`, and its Hausdorff topology is inherited from ℂ.

The proof then instantiates the actual
`CompactContractibleLinearBundle.compactContractibleLinearTarget_holds`.
It obtains a genuine `Trivialization ℂ (π ℂ (NormalFiber d S))` with
`baseSet = univ` and `IsLinear ℝ`. This is the actual linear vector-bundle
producer, rather than an assumed product topology or a merely topological
trivialization.

For each source point, the fixed real basis `Complex.basisOneI` is transported
through the inverse of this same global trivialization's continuous linear
fiber equivalence. Thus `b z : Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)`
is a literal real basis and satisfies

```text
e ⟨z, b z i⟩ = (z, Complex.basisOneI i).
```

The total section `z ↦ ⟨z,b z i⟩` equals the actual continuous inverse
trivialization applied to `z ↦ (z,Complex.basisOneI i)`. This proves continuity
in the canonical normal total topology. The two requested sections are
`σ₀ z = b z 0` and `σ₁ z = b z 1`; no pointwise arbitrary-basis continuity is
asserted.

## CP2: continuity in every actual immersion chart

`QuotientChartContinuity.lean` proves that C3's `patchCoordinates` and the lift
supplier's `chartQuotientCoordinates` are the **same canonical quotient CLE**.
Their equality is definitional, with chart-domain and continuity proofs
identified by proof irrelevance; it does not identify different geometric
quotients by an arbitrary coordinate choice.

For every actual `x : ℂ` and every actual `ImmersionChart d x`, the proof uses
C3's genuine `normalTrivialization hd C S`. The restriction of a continuous
normal-total section lands in its actual open source patch. Composition with
the continuous local trivialization and projection to its second coordinate
is continuous. The canonical CLE equality identifies this function with the
literal function in
`ActualQuotientSectionLifting.QuotientSectionContinuousInCharts`.
The quantifier is over **every** actual chart, including relative patches at
the boundary of `S`; it is not limited to a selected finite atlas.
`GlobalChartCore.lean` applies this result to both actual CP1 basis sections.

## CP3: actual global native tangent lifts

The actual section-lift producer became available as
`QuotientSectionLifting.rawTarget_holds`, namespace
`Poincare4D.ActualQuotientSectionLifting`. Its successful producer002 receipt
matches its current source and compiled object and is locally snapshotted.
`GlobalNativeCore.lean` applies it separately to the two actual CP2 sections,
using their **proved** universal chart continuity. No finite partition of unity
or local section-lift proof is duplicated here.

The result is `v : Fin 2 → ∀ z : S, TangentSpace JFour (d z)` with both sections
continuous in the actual `ActualQuotientSectionLifting.NativePullback d S`
total topology. At every original source point,

```text
(Submodule.Quotient.mk (v i z) : DiskNormalQuotient d z) = b z i.
```

Because `b z` is a literal real `Fin 2` basis, these quotient classes form a
genuine global free normal frame. Continuity is native tangent-bundle
continuity, rather than a raw E4-coordinate continuity assumption. Smoothness
of the lifted frame is not claimed.

## CP4: the same original A/D filling

`ContractibleOriginalSource.lean` restricts the actual real continuous-linear
equivalence `planeCoordinates` to a homeomorphism from the literal
`planeCoordinates ⁻¹' lens` onto `Lens`. It composes this with the **same
original** `E : Lens ≃ₜ ClosedDisk` already produced by the original filling.
The real convex closed disk is proved contractible using
`Convex.contractibleSpace`; the composed actual homeomorphism transports
contractibility to the literal source. The topological comparison `E` is used
only for contractibility, never as a smooth source chart.

`OriginalGlobalFrameCore.lean` obtains the actual preceding boundary-clean
filling from original A/D, derives this contractibility instance internally,
and applies the actual CP3 producer to that same map. It keeps the original
`C/E/F/N/K`, map β, exact original edge parametrizations, native rank and
interiority, no-triple and self-transversality assertions, actual finite
pairs/swap/images, whole-boundary-versus-source injectivity, source-interior
pair laws and actual isolated packet unchanged. The genuine old homotopy from
the produced `F`, fixed on the OPEN whole-frontier neighborhood `interior K`,
is retained without modification.

The final original target outputs contractibility, the actual bundle,
global linear trivialization, quotient basis sections, universal chart
continuity and the two native tangent lifts. None is an extra original A/D
input. The input prefix is token-identical to the preceding boundary-clean
target. Removing only the new frame/contractibility output block recovers
all preceding output tokens exactly.

## Compiled checkpoints and evidence

| Checkpoint | Actual official kernel/std3/safety gate | Declarations |
| --- | --- | ---: |
| CP1 | `build/AuditGlobalQuotient-001.json` | ALL9 |
| CP2 | `build/AuditGlobalChart-001.json` | ALL14 |
| CP3 | `build/AuditGlobalNative-001.json` | ALL17 |
| CP4 | `build/AuditOriginalGlobalFrame-001.json` | ALL36 |

All 20 local modules have successful source-bound final receipts and objects.
The final gate checks every owned declaration in the 16 target/proof/consumer
modules, including 15 generated declarations; there are zero private
declarations. All four gates introduce zero declarations. Transitive axioms
are limited to `propext`, `Classical.choice`, `Quot.sound`; owned axioms,
unsafe constants, partial definitions and `implementedBy` are rejected.
All four exact expanded raw consumers compile. The actual supplied-geometry
global-trivialization and universal-chart continuity consumers also compile
and are printed by the final gate.

The compiler is official Lean 4.35.0 Release, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, binary SHA-256
`d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`.
The unchanged bounded wrapper uses `autoImplicit=false`, 8,000,000 heartbeats,
240 seconds and 5 GiB RSS. There were 28 Lean attempts, eight failures and
no watchdog kills. Peak observed RSS was 4,416,421,888 bytes.

The host reports that the original thirty-minute runtime actually timed out/
was killed at 03:49:35, after all mathematical checkpoints compiled and final
sealing started. The same-scope ten-minute continuation is recorded in
`environment/continuation.json` and is used only for final receipt verification
and sealing. This host runtime stop is distinct from the per-Lean watchdog
receipts above. No host commit of this new scope is claimed.

Preserved failure history:

- Generic Target001: an earlier partial Mathlib namespace hid an existing
  dependency required by the actual linear-bundle producer.
- Target002: prioritizing that supplier's full root hid a legacy project
  namespace module. No dependency was rebuilt.
- Target003: the namespace view initially lacked Lean 4.35 split-profile
  companion objects.
- Target004: its interpreter IR companions were also needed; this runtime
  native-dispatch abort has receipt exit code `-6`, not a watchdog timeout.
- Target005: the first complete elaboration exposed an unresolved
  `Module.Basis` namespace and implicit subtype binder. Only qualification and
  explicit subtype annotations were repaired **before any Core proof**. The
  unelaborated first freeze and every failed source snapshot remain. The
  repaired target froze and compiled006 before the first Core attempt; it has
  not changed since. The original A/D target froze and compiled001 before its
  first contractibility/Core attempt and has not changed.
- `GlobalQuotientBasis-001`: the real scalar parameter needed an explicit
  annotation in the inverse-trivialization identity; 002 compiled.
- `QuotientChartContinuity-001`: the dependent chart-domain proof needed an
  explicit ball-membership annotation; 002 compiled.
- `ContractibleOriginalSource-001`: the inverse restricted homeomorphism
  needed its explicit subtype-membership proof; 002 compiled.

The new scope's `dependency_objects/` is a read-only-by-use symlink view of
23,025 existing namespace objects, split-profile companions and interpreter IR
files. It combines existing configured dependency paths in their initial
module priority order. This repairs partial namespace shadowing without
rebuilding or editing a dependency. Each selected existing file and symlink
has a SHA-256 binding in `environment/dependency-namespace-merge.json` and the
manifest. Earlier import configurations and the pre-IR view inventory are
retained; the object-only inventory is explicitly labelled as reconstructed
from the preserved map. Every successful Lean receipt binds the same final
inventory hash. The library view contains reused compiler artifacts, not new
mathematical source or a new bundle proof.

Twelve named actual supplier modules have current source/object/success
receipt pins and local snapshots. The immediate predecessor's complete
142-entry manifest remains unchanged. `environment/verify_delivery.py` checks
all historical receipts, snapshots, logs and configurations, frozen targets,
four exact consumers, original-prefix and retained-output comparisons,
checkpoints, named supplier pins, dependency links and official binary identity.
It emits `verification.json`, `MANIFEST.json` and `MANIFEST.sha256`.
No Git, models, push, foreign writer edits or dependency rebuilds were used.
Host commit names are reported provenance, not worker Git-verified claims.

## Honest remaining DAG

CP1–CP4 of this contract are closed. The result is a **global free normal
frame**. Its compatibility with, extension of, or correction to the SPECIFIED
Whitney boundary framing has not been proved. Preserving the filling map and
its open collar does not supply that missing relative frame comparison.

Prescribed boundary-framing obstruction/correction remains before the later
framed-disk conclusions. Embedded/disjoint Whitney disks, DET and sheet
clearing, Whitney moves, geometric handle cancellation/M3, same-`W` product
and the original Freedman/Poincare theorem remain outside this packet.
