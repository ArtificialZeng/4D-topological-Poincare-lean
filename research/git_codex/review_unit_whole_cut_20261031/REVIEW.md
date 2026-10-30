# Independent semantic review — original finite source feet and whole unit cut

Verdict: **PASS_WITH_SCOPE** for the exact frozen finite planar/source-foot/common-radial/whole-cut/original-Pair packet. No blocking defect was found in those claims. This is not acceptance of the full 4D topological Poincaré theorem, a prescribed Whitney framing, the independently fixed marked boundary as the actual cut frontier, or a relative standard kinky-block identification.

Reviewer: fresh agent `/root/review_unit_whole_cut_20261031`. I did not author the reviewed sources. I read the mathematical construction and original signatures, checked the retained Ready body mechanically, and independently recomputed receipt/provenance/audit bindings. I did not modify any reviewed source, write into integration, change a provider, rerun a model, or perform a whole-library rebuild.

## Fixed scope

| Packet | Fixed proof | Final modules |
|---|---|---:|
| actual_finite_planar_closed_disk_motion | 7fc8df9a1d06eef3d1b4f40f926d4d629c56fed1 | 29 |
| actual_original_source_foot_geometry_assembly | 0732e3252cc23b9069a92f9bc518380f2219a486 | 5 |
| actual_original_unit_whole_cut_assembly | 26700e75560da5075036e57040242d51112343b8 | 3 |
| actual_original_finite_source_foot_normalization | 0900a3e2ef661d5d15ac45e3b1813a9706f9cf21 | 12 |

Root handoff: `84e3a95ada30ddb73fd38e62d664d49c30893975`.
Final source integration candidate inspected by dependency pointer: `d891782f5f9ab172bb027c40cdf082ba6fe75380`.
Actual original API:
`Poincare4D.ActualOriginalFiniteSourceFootNormalization.originalUnitWholeCutPairTarget_holds`.
Exact target lives in `actual_original_unit_whole_cut_assembly/source/OriginalUnitWholeCutTarget.lean`; actual implementation is in root `OriginalUnitWholeCutConsumer.lean`.

## Mathematical checks

1. **Literal finite planar target.** The target quantifies over arbitrary finite labels, positive outer radii and positive full-foot radii, with pairwise disjoint WHOLE closed source and target disks strictly inside the corresponding open outer disks. It outputs a genuine global plane homeomorphism with an exact affine-conjugating formula for every point of every closed foot and an exact conjugating formula on the entire exterior of the source outer open disk. It does not assume a successful motion, path/corridor, PL-ball recognition or the desired homeomorphism.

2. **Orientation consistency.** The main proof factors out one global conjugation followed by positive scaling `Q/R`. The residual motion is compactly supported and orientation-preserving in the target outer disk. Thus both the full-foot formula and the exterior formula reverse planar orientation consistently. There is no contradictory demand for positive exterior degree together with conjugating local feet.

3. **Actual protected center motion.** Finite-point complements inside the plane disk are shown preconnected using the univ-to-ball partial homeomorphism and the rank-two countable-complement result. Local compactly supported whole-ball translations then yield actual finite supported translations by a clopen reachability argument. This is an existence construction, not an assumed polygonal path.

4. **Arbitrary initial/target collisions.** Distinct finite parking centers are explicitly selected outside both finite center sets. Two disjoint-center stages handle arbitrary initial/final cross-collisions or permutations. At each finite induction step, the current images of other centers are protected by an actual compact-complement neighborhood germ, not merely pointwise fixedness.

5. **Whole disks, not merely germs.** A uniform positive radius is selected AFTER the actual center homeomorphism and its translation germs exist. The entire original source disks are shrunk into that common radius in protected collars, translated on the entire resulting closed disks, and expanded into the complete target disks. Exact formulas are composed through all three maps. The enlarged collars need not be pairwise disjoint: each factor fixes every other full radius-L disk, and each intermediate tested foot remains within its own radius-L disk. This is the sufficient invariant actually proved.

6. **Empty family.** The finite inductions start with the identity/empty compact support. The uniform-radius induction has the positive base choice `min A B/2`. Parking construction does not select an element of the label type. No `n > 0` or nonempty-label assumption has been smuggled into the frozen target or its actual G application.

7. **Actual G source hypotheses.** `actualClosedFoot_inside` uses `source_interior_radius G ha`, and `actualClosedFeet_disjoint` uses actual source disjointness plus `a < G.delta`. Standard target full feet use the actual center separation and radius/outer-radius bounds. The label equivalence is `κ.prodCongr (Equiv.refl Bool)`; it retains both the real representative and side label.

8. **One actual h for both restrictions.** `sourceFoot_unitClosedBall_iff` proves whole closed-disk membership by injectivity and an explicit exterior preimage. Closed-foot image surjectivity uses the explicit inverse `(a/b) • star (y-t)`; open-foot membership follows by interior transport. Thus the disk homeomorphism and outside-base homeomorphism are restrictions of the SAME global h, and the literal outside `hBmap` is obtained internally. They are not unrelated separately selected witnesses.

9. **One reflected radial map.** `CommonReflectedRadialCore` constructs positive scaling followed by the actual threshold homeomorphism and precomposes conjugation. Its norm threshold laws transport BOTH radii on the same map. The outer-sphere equation and entire inner-normal closed-disk equation are proved from the actual formula; neither is inferred from a weaker image-set statement. Positivity follows from `0 < r` and `r/2 < a`. Conjugation commutes with the same map.

10. **Whole-cut gluing on the actual supplied R.** `unitWholeCut_of_sourceFoot` supplies h/B/χ and all local/outside/trace squares internally. The reused `comparisonOfComponents` constructs the adjunction homeomorphism from actual component homeomorphisms and common trace. Its realization and frontier equations use that exact supplied `RealizedCut R`. The final closed embedding is an actual composition with the original realization, not a standard model substituted for the physical object.

11. **Caller control is constructive.** `unitWholeCutInsideOpen_of_whole` first obtains a compatible caller radius, then fixes source cutoff `a = G.delta/2`, and only then invokes the strict-cut producer with normal upper bound `min rmax δ`. The actual r is positive, below the original `G.rho`, below the caller threshold and below rmax, with `r/2 < a`. Entire-range containment in U is supplied by `realized_cut_range_in_caller` for that SAME R. There is no uncontrolled post hoc radius claim.

12. **Actual original success inputs are discharged.** The generic unit theorem has legitimate G/radius/signedSwap/R inputs. The actual original producer derives the finite enumeration from the real packet, signs from the retained original G jets, signedSwap from the SAME normalized G-prime witness, U openness and core coverage from the SAME old SDR, and then produces a concrete cut and comparison. The final Pair theorem takes only its declared original T/hT/w inputs; no hPlanar, h/B, χ, successful cut, comparison or U-containment input remains.

13. **Retained witness and ledger.** I mechanically extracted the new and old Ready definitions. After changing only `OriginalUnitWholeCutReady -> OriginalBoundaryNonlinearReady` and `NormalizedRealizedWithUnitWholeCut -> NormalizedRealizedWithNonlinearOverlap`, their complete 9,915-character bodies are identical. The core enhancement explicitly retains epsilon/N/Z/G-prime and every old field and appends only the new callback. The upgrade/forget implementations reuse the same existential witnesses and retain the left conjuncts, so the original F/g/cap/d0/a and entire old Ready ledger are not reselected.

14. **Enumeration and signs remain actual.** The old representative `i` is recovered through `κ.symm (κ i)` and `κ.symm_apply_apply`. The sign is read from `normalDet (G.jets.left i).change < 0`; it is not read from an arbitrary replacement model or assumed by a new axiom.

15. **Quantifier boundary.** Each positive caller bound produces a concrete cut on the SAME G-prime and inside the SAME U, with its own UnitWholeCutData referring to that exact cut. The old cut callbacks remain intact. The target does not assert that this newly chosen R is definitionally identical to every witness formerly selectable from the old weaker cut callback, nor that a previously chosen cut lacking the new strict-radius property has acquired it. The reported same-cut claim is correct within the new data and the generic supplied-R theorem.

## Independent evidence/provenance checks

I recomputed checks directly in a read-only script, without executing the author's verifier (which would rewrite its tracked VERIFICATION.json).

- All **49** final module sources match their fixed Git blobs. Their compiler source hash before/after, source snapshot, success receipt, log, object, environment snapshot/current environment and build-wrapper hash match. All final exit codes are zero, with no watchdog kill/timeout, and all final logs contain no warning/error/sorryAx.
- All current effective provider objects resolved by the actual frozen LEAN_PATH match those same success receipts. The 49-module list equals the entire source-module set of the four packets, rather than a selected successful subset.
- I read the audit implementations and checked the actual logs: **7 nonoverlapping owned audit packets cover exactly the same 49 modules**, sum **ALL284/private21/generated122**. Each AUDIT row lists only propext/Classical.choice/Quot.sound (or a subset). The implementation also rejects owned axioms, unsafe, partial and implementedBy declarations.
- The final original actual dependency closure is **99940**. Its successful log contains **23** required supplier edges and **9** literal frozen target checks. The gate checks exact producer types rather than just existence of similarly named declarations, and traverses actual proof values and types.
- The separate common radial 41-declaration gate overlaps the root actual unit packet and is correctly NOT added a second time to 284.
- All **17** PlanarRef source aliases match their recorded reference source bytes modulo deterministic import-name rewriting only. Original successful reference receipts and objects were checked as well. All **29** recorded frontier objects still have their frozen hash and effective provider path; no partial DifferentialGeometry namespace tree or silently replaced frontier object was found.
- All **19** separately pinned legacy provider source/receipt/object bindings match. **Six** legacy modules have historical linter warnings, as disclosed; they are not claimed among the 49 final zero-warning modules. Missing legacy receipt fields or absence of a recovered historical source Git SHA have not been fabricated into complete provenance. This is a recovery/provenance limitation, not a mathematical defect in the bounded packet.
- Finite guards remain **240 seconds, 8 GiB, 8M maxHeartbeats**; failed source attempts remain archived. The official executable currently reports Lean **4.35.0**, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc.
- Recomputed ordered source/receipt/object tuple digest: `a4b6d7d37a8ec422a15e582fae9ab9cd240eaa3dd1a545e5b3676ca0137999f5`.

The reused model/whole-cut and differential-geometric support was inspected at its decisive translation/scaling/flow and gluing constructions and checked by the bounded provenance gates; this is not a new independent proof of every imported library theorem. No fresh full-library kernel build or different-machine restoration was performed.

## Scope exclusions / next genuine obligations

This review supplies the previously missing independent scoped semantic verdict for the finite normalization/whole-cut/original-Pair milestone. It does **not** supply any of the following:

- An identification of the independently fixed full Gamma marking with the actual whole cut frontier. The existing nonlinear Xi allows base drift.
- A proof that an arbitrary selected normal comparison integer is zero, equals the explicit-model signed correction, or is computed by actual relative Euler/push-off intersections.
- A prescribed Whitney framing repair or an extension of an arbitrary boundary torus twist through the whole block relative to its fixed core.
- A relative fully parameter-marked standard kinky-block homeomorphism, complete controlled reembedding, embedded/disjoint Whitney disks, full DET, infinite Casson standardness/controlled shrinking, actual marked 2/3 handle cancellation, SAME-W proper product or the full original topological Poincaré theorem.

These are real remaining Lean obligations, not claims of mathematical openness or errors in Freedman's human theorem. The next free unit-cap outer-mark leaf may use the actual h exterior conjugation and same cut comparison, but must record the induced reversing boundary reparameterization and must not be promoted to the independent Gamma or prescribed-frame conclusion.

