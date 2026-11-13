# LEAD-CX-T81-ASSEMBLY — proof report

Two results are proved in namespace `Poincare4D.IdealHandleModel`:

```lean
idealTheorem81ReductionR2_holds : idealTheorem81ReductionR2Target
idealTheorem81_of_annularMajorant : annularMajorantTarget → idealTheorem81Target
```

The frozen statements were not changed. The second theorem closes all ten supplied premise slots, including the now-proved Step 3, and retains exactly `annularMajorantTarget` as its hypothesis. It can be applied directly when a proof of that target is supplied. This scope neither imports nor proves `annularMajorant_holds`.

## Reduction

`IdealTheorem81ReductionR2` proves the literal chart induces a homeomorphism `Annular ≃ₜ annularImage`, using its existing continuity, openness, injectivity and exact range. It also proves that protected chart points lie outside `coreU`: the literal base norm is at least 7/2, while `coreU` requires it to be less than 3. No height, padding, quotient or collar definition is replaced.

For each admissible P and θ, the proof unpacks the same path-design and disk-family witnesses and chooses a metric Ambient quotient from the existence conjunct of the supplied Ambient localization theorem, with the supplied Step 3 proof. The application-specific annular premise is then applied to exactly this quotient, P, θ and admissibility data, with that same Step 3 input.

For every genuine metric handle quotient q, the topology premise supplies properness, its exact central fibre, annular and collar properties, and a homeomorphism from the Ambient annular quotient to the handle annular quotient commuting with the literal chart. Majorant transport through the inverse chart and this comparison gives the annular handle approximation. The commuting equation identifies its specified map with `imageRestriction q annularImage`; fixed-set monotonicity and the protected-norm calculation give the exact requested protected collar.

The collar-gluing premise produces approximation off CIII. The flat-cell completion premise, supplied with the actual `typeIII`, its given flatness, the closed protected collar and the existing disjointness proof, gives majorant approximation on the whole handle. Local compactness of the literal handle is proved from its locally closed realization in ℂ². Properness of q remains the output of the quotient-topology premise.

For canonical recognition, choose one such metric realization and one majorant approximant at constant error 1. The canonical `Quot` projection has its genuine quotient topology and exactly the prescribed equivalence-closure fibres. Quotient uniqueness supplies a commuting homeomorphism from the metric realization to this canonical quotient. Composing it with the chosen approximant gives the canonical homeomorphism and its exact equation on the protected collar. Neither original quotient map is inverted.

The frozen R2 keeps annular-saturation and ambient-manifold premise slots for compatibility. The application-specific annular premise means this assembly does not need to invoke either directly inside its reduction proof. They are still supplied explicitly by their accepted proof constants in the conditional theorem, and the dependency audit checks that application. No stronger claim of logical indispensability of those two slots is made.

## Conditional assembly

`IdealTheorem81Conditional` applies R2 to these ten accepted proofs:

1. `IdealDesign.idealStepThree_holds`;
2. `IdealWholeModel.idealAmbientRelation_holds`;
3. `IdealWholeModel.idealAmbientLocalization_holds`;
4. `IdealHandleModel.annularSaturation_holds`;
5. `IdealHandleModel.typeIIIFlat_holds`;
6. `IdealHandleModel.handleQuotientTopology_holds`;
7. `IdealHandleModel.ambientManifold_holds`;
8. `IdealHandleModel.majorantTransport_holds`;
9. `IdealHandleModel.annularCollarGluing_holds`;
10. `IdealHandleModel.singleFlatCellCompletion_holds`.

All names have the prefix `Poincare4D`. In particular, the existing conditional Ambient localization is instantiated with the accepted Step 3 proof through the reduction. There is no remaining Step 3 hypothesis in the conditional theorem's type. Its only mathematical hypothesis is the exact frozen annular-majorant target.

## Verification and size

Official commands are `python3 environment/build.py <Module>` from this scope. The reduction was officially compiled before development of the conditional module; the conditional module was officially compiled before the audit. Successful official receipts are:

| Module | Receipt | Exit | Source lines |
|---|---|---:|---:|
| `IdealTheorem81ReductionR2` | `build/IdealTheorem81ReductionR2-001.json` | 0 | 99 |
| `IdealTheorem81Conditional` | `build/IdealTheorem81Conditional-001.json` | 0 | 26 |
| `AuditTheorem81Assembly` | `build/AuditTheorem81Assembly-001.json` | 0 | 96 |

Line counts include imports, comments and blank lines: 125 proof-module lines and 96 audit lines, total 221. The audit counts **13 owned constants**, including generated auxiliary declarations, across both proof modules. It throws unless the reduction's type is exactly its frozen target constant and the conditional type is exactly the arrow built from the two frozen target constants. It checks target origin modules, resolved object paths and pinned source/object SHA-256 values for `IdealTheorem81ReductionR2Target`, `AnnularMajorantTarget` and `IdealHandleTargets`.

Every owned declaration is checked for safety and transitive use of only `propext`, `Classical.choice`, and `Quot.sound`; owned axioms, unsafe/partial declarations and implementedBy replacements are rejected. The dependency traversal follows all owned auxiliary declarations, requires the conditional theorem's use of R2 and every one of the ten premise proofs, and pins each premise proof's origin module. The endpoint axiom reports contain only the three standard axioms.

There were zero failed official builds and three failed task-authored probes: one reduction draft cleared the original admissibility proof during unpacking (004), and two audit drafts needed the correct monadic `mkArrow` API and explicit `liftCoreM` (007–008). Corrected probes 005 and 009 passed. Conditional probe 006 passed immediately. The prescribed initial import probe was this run's 003, exit 0. Prepared runs 001–002 predate this work and remain preserved; prepared run 001 failed an import and 002 passed. The full ledger distinguishes these from task failures.

No module reached the three-failed-official / fifteen-failed-probe stop rule. The prepared environment and runners were unchanged, caps stayed at 240 seconds / 8 GiB, and no watchdog kill occurred. Successful reduction logs contain only two style suggestions. Probe archives are development records; official source snapshots, receipts and object hashes provide the build record. `HANDOFF.md` contains the full ledger and file hashes.

## Remaining scope

This is a conditional Theorem 8.1 **for the explicit ideal design**, not an unconditional ideal theorem until its sole annular premise is supplied. It is the assembly for link 4 of the reviewed chain. It does not prove the heightwise and branch-dependent marked comparison with the actual S(Q) design, identify the ideal quotient with the actual `CH/{gaps⁺}`, supply the actual β-side theorem, or establish the actual common-quotient collar equation and framed return used by §10. The original theorem remains **INCOMPLETE**.

No insufficiency of the frozen R2 premises or concrete mathematical obstruction was found. No target, other scope, Git state, environment/configuration or toolchain was edited. All writes stayed inside this assigned scope; no install, sub-agent, session control or external message was used.
