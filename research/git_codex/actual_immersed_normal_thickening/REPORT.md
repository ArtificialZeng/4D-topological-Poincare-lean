# Actual immersed normal thickening — raw contract discharged

The frozen generic `actualImmersedNormalThickeningTarget` and the expanded original A/D target are PROVED. Final official Lean 4.35.0 all-owned kernel/std3/safety gate: ALL100, covering all 30 current owned proof modules, including generated and private declarations. The only transitive axioms are `propext`, `Classical.choice`, and `Quot.sound`.

## Exact result and inputs

For the same native smooth four-manifold X with boundary and T2 topology, the same globally native-smooth d:ℂ→X, and compact contractible S with injective actual derivative and native-interior image ONLY on S, the proof produces OPEN Ω⊇S, ρ>0, genuine native smooth normal sections v on Ω, and an actual H:ℂ×ℂ→X. H is jointly native C∞ on Ω×ball(0,ρ), H(z,0)=d(z), and its actual differential at (z,0) is a continuous-linear equivalence with horizontal block the actual df_z and vertical block the actual normal columns. Those columns form a basis of the LITERAL normal quotient. The actual derivative is injective everywhere on that product.

No frame, complement, partition, chart atlas, H, local addition, exponential, global target chart or metric is an extra raw success input. No boundaryless instance on X or W was introduced. This is an immersed neighborhood; global injectivity of H is not proved or claimed.

## Actual construction

`SubordinateNativeAtlasCore` builds actual local immersion charts from d and its original rank/interior hypotheses. Compactness gives a finite cover by quarter-radius source balls intersected with the open smooth-frame room. A compact cthickening of S lies in this cover. Mathlib's genuine smooth partition of unity gives φ_i summing to one on an OPEN neighborhood of S, with support inside these chart preimages. The constructed auxiliary q_i equals one on a neighborhood of tsupport φ_i and has compact support in a half-radius ball inside the SAME chart preimage. The empty-S/zero-index branch is explicit.

`SupportedNormalCoordinates` and `JointNormalParameters` prove genuine global joint smoothness of the supported coordinate parameters. They compose the actual native tangent map in a chart; outside the scalar support the product is locally zero. There is no assertion that a global unweighted chart derivative is smooth.

The actual map is

    H(z,w) = masterFamily charts q d (weightedNormalParameters d v charts φ (z,w)) z.

`WeightedNormalJet` differentiates THIS parameter map and THIS existing finite master family. Each contribution is q_i(z)φ_i(z)N_z, not φ_i(z)²N_z. Since q_i=1 on the support of φ_i and sum φ_i=1 on the open room, the vertical derivative is exactly N_z. `NativeProductJet` differentiates the actual horizontal and vertical restrictions, using the global zero-section identity to identify the horizontal block with df. `NormalThickeningZeroJetCore` combines this with the literal quotient-basis block equivalence, discharging the complete raw CP2 target.

`NativeFullRankRoom` proves openness of full native rank using genuine tangent-coordinate changes and continuity of the C1 derivative in those coordinates. Compactness of S×{0} gives a smaller open source room and one positive normal radius. `ActualImmersedNormalThickeningCore` discharges the ORIGINAL unchanged frozen full raw target.

`OriginalImmersedThickeningCore` applies that result to the SAME original A/D boundary-clean immersed filling β. Contractibility of the literal lens-preimage source is derived from the existing E:Lens≃ₜClosedDisk. The original disk, open collar agreement, boundary-clean laws, isolated pair packet, compact protected collar and relative homotopy are retained.

## Compiled checkpoints and consumers

| Checkpoint | All-owned declarations | Result |
| --- | ---: | --- |
| CP1 | 15 | Raw quotient-basis block equivalence |
| CP2_PARTIAL_FIRST_JET | 31 | Actual ordered/master parameter jet |
| CP2B_PARTIAL_SMOOTH_FAMILY | 40 | Supported joint parameters and finite smooth composition |
| CP2C_ACTUAL_ATLAS_WEIGHTED_JET | 84 | Actual raw atlas producer and qφ vertical jet |
| CP2D_RAW_ZERO_JET | 87 | Complete frozen raw CP2 |
| CP3_FULL_RAW_IMMERSED_THICKENING | 97 | Complete frozen generic full target |
| CP4_ORIGINAL_AD_IMMERSED_THICKENING | 100 | Expanded original A/D consumer |

Primary public entry points in namespace `Poincare4D.ActualImmersedNormalThickening`:

- `actualImmersedNormalThickeningFinal` in `source/ActualImmersedThickeningConsumers.lean`.
- `originalImmersedNormalThickeningFinal` in `source/OriginalImmersedThickeningConsumers.lean`.
- Literal expanded generic consumer: `source/RawActualImmersedThickeningConsumer.lean`.
- Literal expanded original A/D consumer: `source/RawOriginalImmersedThickeningConsumer.lean`.

`RECEIPTS.json` indexes the exact successful source/object receipts and checkpoint hashes. The final gate is `build/AuditOriginalImmersedThickening-001.json`. `VERIFICATION.json` confirms all 60 attempt receipts and all 23 failures, including the original actual 240-second watchdog failure, remain source-bound with complete logs and source snapshots. Limits remain 240 seconds and 5 GiB RSS; no unchanged killed attempt was retried. The first downstream missing-import failure is also retained.

The generic full target remains SHA256 `92373c974e90ddd3a83c99ab6e63b6f379dd5678bd7bd2a4717307e43932c097`. The additional atlas and original targets froze and compiled before their Cores. Verification checks literal target/consumer text equality and compile ordering. All 188 files of the previous host-committed ALL40 packet are archived byte-for-byte in `environment/sealed-ALL40/`; its proof sources, objects and failure receipts also remain unchanged in their original locations. The prior global-normal-frame manifest and all 23,218 entries are unchanged. Imported actual suppliers have matching source/object/successful-receipt pins in `environment/reference-inputs.json`; existing library objects are distinguished from locally built supplier receipts.

## Honest residual DAG

No proof obligation remains for the two stated targets in this scope. These results provide a free native immersed normal neighborhood only. They do NOT establish agreement with a prescribed Whitney-boundary framing or remove its relative twist obstruction. They do not make an immersed disk or its thickening globally embedded, prove mutual disjointness of different disks, or supply global compatibility with the separately produced local double-point plumbing. No explicit packaged local inverse is exported; the formal target records actual smoothness and full native derivative rank.

Prescribed boundary-frame control, any required plumbing compatibility, Casson/DET clearing, a framed geometric Whitney move, marked Morse 2/3 cancellation, and the original Freedman/Poincare theorem are not completed or claimed by this packet. Nothing here is an all-pair selection theorem. These are downstream tasks for the leader to allocate; this handoff creates no new dispatch.

No Git, new models, other-author edits, foreign writes or pushes were used. All new proof work stayed in this exact exclusive scope. The original 30-minute bounded continuation was respected.
