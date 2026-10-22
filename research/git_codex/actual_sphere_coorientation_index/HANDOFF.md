# Sealed handoff: intrinsic sphere coorientation index

PASS, official Lean 4.35.0. ALL35 / 5 logical mathematical modules / private0 / generated6 / zero warnings / std3 and safety. All three parameterized raw target signatures match exactly. Writer has stopped mathematical edits.

Import `SphereCoorientationConsumer` from this packet's `objects/` prepended to the pinned inherited LEAN_PATH in `environment/environment.json`. Namespace: `Poincare4D.ActualSphereCoorientationIndex`.

Useful proved producers:

- `spherePositiveChangeTarget_holds`: literal dot/norm coefficients and matrix determinant a²+b²>0.
- `nativeArcCoorientationTarget_holds`: SAME sphere point, two actual canonical native tangent pairs, injective reading, explicit positive determinant factor and equal signs.
- `actualSphereCoorientationTarget_holds`: actual tube normal reading; injectivity derived from the original transverse meeting. The exact frozen target is discharged without any ambient global IsManifold assumption beyond the supplied actual local tube diffeomorphisms.
- `actual_cooriented_index_independent`: the integer index is independent of the same-point regular-arc presentation.
- `actual_cooriented_index_unit`: its value is ±1.
- `original_arcReadingDet_eq_endpointDelta`: literal equality with the sealed original γL determinant, at every time.
- `original_endpoint_index_independent`: actual A/E endpoints s=0 or1; any other smooth curve regular at its selected time, through SAME γL(s), has index equal to `integerSign (endpointDelta E s)`. This consumer retains the original native manifold context.
- `expanded_actual_coorientation_consumer`: fully expanded raw actual reading, computed factor, both nonzero determinants, exact factorization and sign equality.

The source/receipt/object pins below bind the final compiler outputs. Full paths and log hashes are in VERIFICATION.json.

| Module | Accepted receipt | Source SHA256 | Object SHA256 |
|---|---|---|---|
| SphereCoorientationTarget | SphereCoorientationTarget-002.json | `b7affeb237819bcabb5370e3eb734cbcea62832aba07960e436efb7dbf50dd1f` | `7ddc2bb26f9aed806f7442cf4c0d41e4c05efe3c3d47050c0c36fcc04ba533e7` |
| SpherePositiveChange | SpherePositiveChange-001.json | `06d9d703ca79c1a2615c898d77bb6815154870b00114bb1814738eab1f15cbb1` | `200301aa4eecdcdfd588f8c7376752ab9f242e03d2123ce6b88b53a26beabdbb` |
| NativeSphereCoorientation | NativeSphereCoorientation-002.json | `cb4b0c7aecdc8289f7cd18b81b255caa89a836cfa85ec0f32c5ad186d20f6728` | `b6d38cb7e8b48298f8dc48bbfdfda5bc3970b7c6cee3b5a26d135e9f9a0dbce9` |
| ActualSphereCoorientation | ActualSphereCoorientation-002.json | `5ff2b198f190a07bf961d2816b8870938b776801a180cf14902d07fe5281b9ee` | `a086acd98b552edde0dcdc7ce618d92e4313ed696d9746bf83d78a070abe10b2` |
| SphereCoorientationConsumer | SphereCoorientationConsumer-002.json | `fb10258f49b1769522fbe3165d9a1f176b652c2a172adb630980ee6140f0c137` | `58475355709a909b855227b6175b7d7cb2de2b83637410878e131b7fed3f8261` |
| AuditSphereCoorientation | AuditSphereCoorientation-002.json | `3e7bcc3b6cf3facc51e6d3f091e5e67baba0ad428253130d0457a9287f45c002` | `72672583c4757ea62983e5ffd9a36dec08b17bac582166321e2892d5e2afa5ae` |

History: Target001 syntax/name resolution failures, Native001 incorrect map' interface, and Audit001 extra IsManifold signature failure are preserved. Diagnostic `InspectCoorientationSignature001` records the initial extra binder. Actual002 repairs this with a narrow local proof of paired-normal injectivity; Target002 is untouched and genuinely fully proved. Consumer002 and Audit002 are the final consumers. The diagnostic module contributes no mathematical declarations and is not imported by the final consumer.

17 named accepted supplier source/object/log/receipt bindings were verified, plus sealed packet metadata and the actual paired-normal selected bytes. No object-bank scan or dependency rebuild occurred. The old paired-normal011 and CanonicalCellSphere004 receipt limitations remain inherited and explicit; see SUPPLIER_PINS.json and REPORT.md.

The next missing bridge is an actual cooriented intersection/group-ring vanishing theorem in this SAME fixed tube coorientation, supplying the corresponding DS204 coefficient sum and pairing input. No κ0=κ1 inference, global orientation identification, theta zero obstruction, Whitney move, framed embedded DET, or full Freedman completion is claimed. Independent peer review: NOT_PERFORMED_BY_THIS_AUTHOR. Original full Freedman semantics: NOT_REVIEWED.

Root owns Git hosting. No Git, additional models, dependency rebuild or foreign source writes were used by this author.
