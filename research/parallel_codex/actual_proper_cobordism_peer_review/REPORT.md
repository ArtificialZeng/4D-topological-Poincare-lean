# Independent review: actual capped-space proper end equivalences

**FINAL PASS — four fresh complete sources, all 19 public declarations, official Lean 4.35.0.** All four complete proof bodies, the final round-three `HANDOFF.md` / `PROGRESS.json`, and the author verification/freeze were read. No mathematical correction is requested.

## Frozen scope and prerequisite reconciliation

| New source in `../proper_recognition/round3/` | SHA-256 | Public |
|---|---|---:|
| `ActualCapControl.lean` | `4e34cf3cc5965a0d860a730e9354774cfe078cda7bda0046ea74251dd10110d2` | 10 |
| `ProperHomotopyControl.lean` | `b3f0b81dc9febcb5f6dc9d90bc36f5e2ca23ac92becfba1f27fccdad8f4ddae5` | 4 |
| `CappedEndTransfer.lean` | `d77691ffe48ab50883bd7103272b13f08a01437236b7d410f926c2128da61a5d` | 3 |
| `ActualProperCobordism.lean` | `1791a9bf07db12aa73e357f589659f50d955c4c7ae1da6c08ec55300ebc59acd` | 2 |

The three standard-model prerequisites retain **exactly** the hashes independently reviewed in `../capped_cobordism_boundary_peer_review/`: `StandardCappedCylinder` (`16824b12…ffe36`), `StandardCapEnds` (`3b24fe34…2295d`), and `CappedMaps` (`f0d3b999…a6c5`). Their independently produced objects, and the eleven earlier independently reviewed core/PHE objects, are reused explicitly. The additional root `CappedBoundary` object from that prior directory is not imported or selected. All eighteen source hashes match the author's final round-three freeze.

## Actual endpoint

`Poincare4D.ProperCobordism.exists_actual_proper_capped_cobordism` has only the stated original ambient instances `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`, `h : M ≃ₕ Sphere4`, and the prescribed `p : M` as geometric input. It constructs an open **nonempty** `U` in the actual `P = ({p}ᶜ : Set M)`, a closed embedding `b : Disk 4 → P` whose entire disk interior has image exactly `U`, and an actual open partial homeomorphism with source `U` and target the unit Euclidean ball.

For the literal `W = CappedCylinder U ⊆ P × I`, it constructs a continuous inverse to each of the actual inclusions `bottom U : P → W` and `top U : U → W`. Each inclusion and each inverse is proper. For each end, both inverse-composition homotopies are supplied and proper **on their whole closed time cylinders**. The output is not merely a pair of abstract homotopy-equivalence certificates, time-slice properness, or a hypothetical cap-preservation input.

`capped_eq_union` also verifies the literal equality with `(P × [0,1)) ∪ (U × {1})`, including all endpoint cases of the unit interval.

## Mathematical audit

**Actual cap with full closed-ball control.** `ActualCapControl` chooses the explicit Euclidean ball of radius one centered at `3 e₀`. Its whole closed ball has norm at least two, hence lies strictly in the closed exterior where the already constructed puncture maps are exactly inverse. The core's forward image has norm at most one. Defining `U = F ⁻¹' ModelBall` therefore produces a genuine open region disjoint from the actual compact core, not an assumed chart/end certificate.

`controlled_puncture_homotopy` retains the actual core-image formula from the previously proved relative-core extension as well as its identity on the full chart tail. Thus every time maps the core into the core, which cannot enter `U`, while every point outside the core lies in the fixed tail. This proves the **two-directional equivalence** `x ∈ U ↔ H(s,x) ∈ U` for all `s,x`. It is stronger than forward invariance of `U` and is exactly what the deleted-face lift needs.

After translating the selected Euclidean ball to the unit ball, the normalized maps remain proper. Their composite agrees with the old one exactly, so the same proper homotopy is used with an endpoint cast. The whole-closed-ball identity `F'(G' y) = y` makes `b(v) = G'(v)` injective on every point of `Disk4`, not just its interior. Continuity and compact source/Hausdorff target give a closed embedding. Both inclusions in `b '' diskInterior 4 = U` are proved using the exact normalized cap conditions and inverse formulas. The open partial chart is built from these same actual maps. Finally `U.Nonempty` is explicitly witnessed by `b(diskCenter 4)`; no nonempty or desired-geometry premise is added.

**Whole-cylinder operations.** Reversal is precomposition by the genuine interval-reversal product homeomorphism. Whiskering uses the fixed proper maps and `id I × a`. Concatenation is proved uniformly: for compact target `C`, the spatial projections of both complete compact preimages `H ⁻¹' C` and `K ⁻¹' C` form one compact spatial set `L`; the new entire preimage is a closed subset of `I × L`. The two branches of the actual concatenation formula establish containment. No compactness conclusion is inferred from individual time slices.

**Actual cap lift.** `cappedInverseHomotopy` has the exact composite of the two cap lifts as its starting endpoint and `id W` as its terminal endpoint. The already reviewed `proper_capFamily` consumes the full proper input homotopy and the newly proved exact cap-preimage equivalence at every time. Its compact-pullback equality includes sequences approaching the deleted top face.

**Bottom end.** Its actual inverse is `G ∘ capBottomInverse ∘ capLift F`, not the naive spatial projection. The source-side composite is exactly `G ∘ F`, hence has the actual proper homotopy `H`. On `W`, the reversed lifted `H` moves `id` to the lifted `G ∘ F`; the standard repaired bottom-end homotopy, properly pre/post-composed with the actual cap lifts, then moves to `bottom ∘ r`. Reversal supplies the requested inverse direction. Properness of the bottom inclusion itself follows from its continuous spatial left inverse and properness of the resulting identity composite; the spatial projection is never asserted proper.

**Top end.** `capRestrictionEquiv` is the actual homeomorphism `U ≃ₜ UnitCap` from the exact restricted inverse maps. The inverse is its inverse composed with the standard proper top inverse and `capLift F`. The top source-side composite is strictly `id U`; its constant homotopy is proper because the time interval is compact. The `W`-side homotopy uses the same genuine lifted-core plus standard-end construction. Both full-cylinder properness proofs and both endpoint casts are explicit. The top inclusion's properness is derived from its actual continuous inverse composition, not from treating `U → P` as a proper open inclusion.

**No hidden or circular input.** The final theorem derives the needed locally compact puncture instance from its actual open charted-space subtype. It calls the proved cap-control producer and both proved transfer theorems. All geometry and exact cap controls assumed by the generic transfer statements are discharged from `h,p`; neither an end inverse nor a cap/relative-homotopy certificate is assumed at the terminal. The prior core/PHE chain does not import these new four modules.

## Independent fresh evidence

The author's final round-three gate was checked `PASS` (18 complete sources / 118 queries). This independent run rebuilds only the four new review sources and reuses the explicitly reviewed fourteen prerequisites. Session **88448** finished exit `0`.

- All four complete new sources were compiled in dependency order into a new empty independent prefix; each returned zero diagnostic bytes and no warning.
- All **19** public declarations were separately queried; each reports exactly `Classical.choice`, `Quot.sound`, and `propext`. No private declarations, extra named instances or forbidden proof tokens occur in these four sources.
- **5920** actual recursive source headers and **5916** selected reused objects were resolved without a missing source/object.
- Exactly **14** research objects are selected from this reviewer's existing independent object prefixes: earlier core two, relative-core three, proper-equivalence six, and standard-cap three. Their source hashes, successful earlier output provenance, selected paths and current object hashes are recorded explicitly. The other **5902** selected objects are existing package/reference/canonical/toolchain caches.
- All author research-object paths are removed. There is no author round-three object fallback for any of the four new modules. Reused prerequisites are read-only and are not claimed freshly rebuilt here.
- **11895** actual source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. The new four hashes and all fourteen prerequisite source hashes match the final eighteen-source author snapshot.

Reproduction: `python3 research/parallel_codex/actual_proper_cobordism_peer_review/verify.py` from the repository root with a new empty `evidence/objects` prefix. The checker refuses to overwrite completed independent objects. Machine evidence is in `evidence/verification.json`, with the public inventory, per-declaration axioms, explicit predecessor output hashes, freeze input/environment, resolved headers/cache selections, before/after hashes, and five logs.

## Scope limit and disposition

The actual topological capped space and its **both-end proper homotopy equivalences are proved** from the original inputs. The theorem does **not** assert a compatible smoothing of the original puncture, a packaged smooth proper h-cobordism, a homeomorphism `W ≃ P × I`, a proper h-cobordism product theorem, Euclidean recognition, or the unconditional Poincaré endpoint. The earlier independently checked inherited-boundary/smoothness consumer remains a separate, conditional layer; it does not remove these gaps.

Only this review directory was written. No author source, freeze, canonical/reference source, package or project configuration was changed. No extra agent was spawned. Review complete; no further proof work initiated.
