# LEAD-CX-H1-HA0B — plan, 2026-11-13

Authority: Claude; worker scope only. Frozen R2/R2.1 sources remain read-only.
The original `poincare_4d_topological` is incomplete. No network, agents, Git
mutation, dependency rebuild, environment change, or new axiom is authorized.

## Construction to attempt

1. Prove each actual core is compact: the closed Euclidean disk (or its
   intersection with the closed coordinate half-space) is compact; the given
   globally smooth core is continuous. Its image is therefore compact.
2. Separate the finite family of disjoint compact cores by pairwise disjoint
   open neighborhoods contained in the supplied collar region `C.G`. This uses
   Hausdorff compact-set separation, not a metrizability assumption on `W U`.
3. Geometric single-site construction: extend the embedded disk slightly past
   its curved boundary, split the ambient tangent bundle along it, and choose
   a smooth trivialization of the normal bundle over the contractible disk.
   Use finitely many ambient charts and a partition of unity to build a smooth
   normal thickening with derivative invertible on the zero section. Compactness
   and the inverse function theorem give one injective tube and smooth inverse.
   Use `C.fflow` near the attaching sphere to level-correct the transverse
   coordinates, preserving the core. For a half site choose one inward collar
   coordinate using `bflow` or `tflow`; for a mixed site use face transversality
   and the corner-compatible collar. Shrink normally and extend/reparameterize
   tangentially to cover the fixed model radius 40 while fixing the unit core.
   This step must prove all three placements, including boundary inverse
   smoothness and the entire attaching normal slice condition.
4. Assemble the independent single-site tubes in the separated neighborhoods.
   If step 3 remains open, the terminal is explicitly conditional on its exact
   single-site supplier, with compactness/separation/finite assembly proved.

This is a proposed construction, not a claim that normal trivialization,
extension, inverse function theorem application, or corner correction has been
formalized. In particular a single ambient chart containing the core is NOT an
input justified by `HandleSiteR2`.

## Field suppliers

| Frozen `TubeData` field | Supplier |
|---|---|
| `tube`, `smooth`, `inv`, `inv_smooth`, `left_inv` | single-site normal thickening and inverse |
| `injOn` | derive from the left inverse |
| `isOpen_image` | single-site open chart image, including relative boundary |
| `core` | zero-section normalization |
| `face`, `off_face` | collar-compatible single-site construction |
| `adapted` | frontier collar correction along the attaching sphere |
| `in_G` | single-site image lies in chosen open neighborhood inside `C.G` |
| `disjoint` | finite compact separation plus image containment |

## Module split (each at most 400 lines)

* `HTCompact`: core compactness and finite disjoint open neighborhoods.
* `HTLocal`: explicit single-site supplier interface; derive injectivity from
  its inverse, and record what the existing library does/does not supply.
* `HTMain`: finite tube assembly, exact conditional HA0b terminal, empty-batch
  unconditional specialization. Attempt to eliminate the geometric supplier
  only with genuine constructions, never by relabeling the target.
* `HTCollar`: refinement after finite assembly: localize the supplied collar
  to a single site in any prescribed open neighborhood, and reduce the open
  supplier to singleton data with no other sites as parameters.
* `HTProjection`: construct the actual smooth frontier projection from the
  supplied collar. This supplies level-corrected boundary data and fixes the
  attaching core. It does not supply a full-rank tubular map.
* `HTEquivalence`: prove the singleton geometric residual is also necessary
  for the frozen target, so the final reduction has no hidden strengthening.
* `HTAudit`: throwing exact-type and transitive-axiom/safety audit of every
  owned declaration.

After every official module build update `REPORT.md` and `HANDOFF.md`. Three
failed official attempts maximum for each module; use only the prepared probe
runner for exploratory Lean. Only official `build/*.json` receipts are evidence.

## Initial reuse check

Read frozen `CollarData`, `TubeData`, `HandleSiteR2`, `modelRegion`, `modelOpen`,
the R2.1 report and reviewer scope. Historical `actual_original_neat_tube`
constructs a corrected tube from an existing crossing tube, not from a general
embedded 2-disk. `neat_tube_ambient_chart` composes that existing chart with a
correction. `normal_tube_parallel_transversality` consumes an existing sphere
tube. The regular embedded-arc result concerns a four-dimensional ambient
manifold and a three-dimensional normal section; it does not directly supply
this five-dimensional disk/half/corner interface. These are not accepted as
unconditional HA0b suppliers merely because they have “tube” in their names.
