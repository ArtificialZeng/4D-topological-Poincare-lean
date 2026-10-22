# Canonical plumbing realization — scoped implementation review

**Verdict: PASS for the exact new implementation/assembly below.** No concrete proof-assembly defect was found.

Author snapshot: `f5b0db800cc6fcc528839419bc0bb6a0ebcf9453`.
Author scope: `codex-desk/research/git_codex/actual_canonical_plumbing_realization`.

**Independence disclosure.** I supplied the uncompiled original FullLevel consumer target suggestion in `86e8075a51eab50ab51e89063bd5be8f01115908`. I did **not** write this Core, either consumer proof, the generic canonical target, the four supplier implementations or this packet's gates. This is an implementation-independent assembly/API/evidence review. It is **not** an independent second design/audit of the original-consumer specification; no fully specification-independent semantic validation is claimed.

## Interface table

Names below belong to `Poincare4D.ActualCanonicalPlumbingRealization`.

| Interface | Result | Actual accepted conclusion |
| --- | --- | --- |
| `actualCanonicalPlumbingRealizationTarget_holds` | PASS | From the **existing original G** and explicit orientation, internally produces the actual normalization, new derivative-defined free map/frame/jets, canonical G′, and actual realized cuts of this same G′. |
| `rawCanonicalPlumbingRealizationConsumer` | PASS | The separate literal raw target equals the generic target; no new successful F, endpoints, frame or realization appears among its inputs. |
| `actualOriginalRegularLevelCanonicalPlumbingConsumer` | PASS for implementation | Specializes to the same actual native FullLevel atlas/manifold structure and internally constructs oX from the original realization/regular value, before invoking the generic producer. |
| Independent original-consumer specification-design audit | NOT PROVIDED by this reviewer | Reviewer assisted that specification. This limitation must remain visible if a milestone requires a reviewer independent of specification design too. |
| Standard finite kinky pair / framing zero / DET / cancellation | MISSING in this packet | Not conclusions of these targets or this PASS. |

## Genuine closure of the intermediate inputs

The generic raw target still explicitly takes original smooth d, compact contractible source S, its isolated-double-point packet P, and a starting `CompatiblePlumbingData d S P`. This theorem does **not** construct that starting G. What it removes are the previously conditional **new** normalized F, native free frame, endpoint identities and realized-cut success inputs.

The proof first invokes `rawOrientedGlobalSourceConsumer` once, obtaining one positive ε, selected local N family, actual global Z/K, and both endpoint laws. F is then literally `finalMap Z = G.H ∘ Z.K 1`. Its native smoothness, zero section and injective native derivative are the existing `finalMap_smooth/axis/rank`, not assumptions newly supplied by the caller.

`actualNormalizedPacketFromEndpointsTarget_holds` is conditional when considered alone. Here every F/smooth/rank/axis/endpoint premise is supplied by that same Z. Its implementation constructs new actual native vertical columns and their actual normal-quotient bases, then rebuilds both branches' actual `BranchJet` data. It does not reuse the old free map under a new name. Both `G′.H` and `G′.jets.free.H` are proved equal to this same F.

The new data retain these exact identities:

- `G′.Omega = G.Omega ∩ G.jets.free.Omega`, and the same equality for the **new** free domain;
- new G′ and free normal radii are `min G.rho (ε/2)`; source plateau radius is `min G.delta (ε/2)`;
- `G′.jets.rooms = G.jets.rooms`;
- both new changes are `canonicalChange` of the same actual original left `normalDet` sign;
- their actual `plumbingTransition` is the literal `KinkyPlumbing.signedSwap` for that sign;
- on the entire original `frontier S`, at every normal parameter, `G′.H = G.H`.

The actual derivative-frame supplier intersects the two old open source domains, derives old source rank/interiority there, shrinks the source/normal plateaux inside the produced closed polydisk, and constructs the new G′ from F. The conditional data have all been discharged; no successful new-frame or desired-transition certificate is silently retained as a raw premise.

Finally `actualRealizedCutTarget_holds` is invoked on **that identical G′**, for every positive requested radius. Thus its collision-compatible cut radius, original relation quotient and actual realization are chosen consistently. No unrelated G or independently incompatible cut radius is selected.

## Actual original level and orientation

The original consumer has the exact sequence of lets used by the sealed orientation producer: hrI/hrB/hrT, `actualFullLevelSmoothChartedSpace`, then `actualFullLevel_isManifold`. Its disk/jet data are quantified **after** those instances. In its proof, `intro` on these lets exposes their defined values, not arbitrary successful atlas assumptions; the local instances install those same values.

`actual_original_orientation_from_realization U R c hr` supplies oX internally. It uses the original bottom homotopy equivalence from puncture P₀ to W and known W simple connectivity; it does not assume the four-dimensional level is simply connected or the original compact M is contractible. It uses the supplied original realization and genuine three-stratum regular value. No arbitrary orientation is imposed to force a desired sign; the sign remains the actual original left jet's determinant sign.

Compactness of S supplies the compact realized-cut theorem. Contractibility of S is used by the oriented source/sign theorem. Neither property identifies S with a disk. No standard disk, standard finite handle, prescribed Whitney framing or full Poincare conclusion is inferred from them.

## Accepted formal and artifact evidence

- Official **Lean 4.35.0**, **21 declarations** from **5 mathematical modules**: counts 4/1/4/10/2, **0 private**, **15 internal/generated**. The audit introduces zero declarations.
- The gate scans all owned declarations with exporting disabled, rejects new axioms/unsafe/partial/`implementedBy`, and has exact transitive axiom union `propext`, `Classical.choice`, `Quot.sound`.
- All three terminal theorem types are checked by actual `Meta.inferType`/`Meta.isDefEq` against their generic/raw/original frozen targets. The generic/raw target bodies and original output tail also match textually.
- All **6 current accepted source/snapshot/log/object/receipt bindings** match the immutable author snapshot. The raw target and both consumer targets were compiled/frozen before their corresponding proof build.
- **11 genuine accepted warning headers**, **0 accepted errors**, final audit zero warnings. These are preserved style warnings, not omitted from the count.
- All **10 actual compiler attempts**, including **4 failures**, remain source/log-bound. No failed artifact is treated as an accepted proof.
- Exactly **4 named direct supplier source/snapshot/receipt/log/object bindings** and first resolutions match: normalized-source `18e401e05`, frame reconstruction `dda0b1ea`, realized cut `3e2a1d50`, original orientation `af8b35bac`. Transitive supplier gates/receipts are inherited; no blanket fresh validation claim is made.
- No compiler rerun, whole dependency-bank rebuild/hash or author-file mutation occurred in this review. The host's manifest validation is reused with selected evidence checked here.
- Compiler wall timeout is 240 seconds. This packet uses **post-exit** RSS measurement against 6 GiB; no live RSS cap is claimed.

`REVIEW.json` binds the exact sources, accepted receipts and objects, warning facts, supplier provenance, and this reviewer's specification-assistance role.

## Honest limits

This is a real closed producer for canonical signed plumbing data and the realized original cut, given the explicit starting data. It does not construct the starting G or original realization/regular value from this packet alone, prove S is a disk, identify the cut with standard `FiniteKinkPlumbing` including the corrected outer attaching pair, prove prescribed Whitney framing zero or embedded/disjoint disks, establish DET/Casson standardness, cancel marked 2/3 handles, construct the same-W proper product or complete the topological Poincare theorem.
