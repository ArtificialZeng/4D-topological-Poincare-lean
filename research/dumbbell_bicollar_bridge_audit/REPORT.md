# From actual local boundary charts to a global bicollar

Read-only interface audit, 2026-10-17. Baseline at assignment: canonical **463 / 7878**. No Lean proof, reference source, canonical source, or configuration was changed or built in this audit. This is a source-contract investigation, not an independent compilation certificate for the candidate modules below.

## Decision

**No directly applicable C⁰ local-half-space-to-global-collar theorem was found in the scoped reference modules and their inspected dependencies.** The promising names do not close that implication: some start with a global product embedding; genuine producers require smooth embedding/regular-level data. The external `LocallyFlat` dependency contains the smooth immersion slice-chart theorem, not topological collaring.

The shortest useful existing topological endpoint is `exists_twoSidedCollar_of_closedInterval`: once the actual boundary has been given **one** continuous injective global closed strip, with actual zero marking and a neighbourhood-image proof, this endpoint supplies a genuine open bicollar. It does not assemble that strip from independently chosen local charts. For this specific dumbbell, the missing construction can be confined to matching the two foot collars and the tube collar across the two actual joining seam circles; it need not be a new general theorem about all topological manifolds.

An explicit ambient homeomorphism taking the complete dumbbell to a known standard foot would bypass general collar patching. A full ambient isotopy is stronger than is needed for this implication. No audited interface supplies that ambient homeomorphism from the present intrinsic ball identification or local C⁰ charts for free.

## Scoped search and complete candidate reads

File discovery used `rg --files` on `Topology/Schoenflies`, collar/bicollar and locally-flat filenames, followed by candidate declarations in `Topology/Collar`, `Topology/Manifold`, `Topology/SphereSeparation`, and the actual `Embedding` dependencies. In `Topology/ThreeManifold`, self-attachment/connected-sum collars were inspected only as concrete quotient constructions; the graph-manifold development was not audited. The actual external import `External/TauCeti/Geometry/Manifold/LocallyFlat/Smooth.lean` was followed and read completely. A scoped terminology scan of Mathlib `Topology` and `Geometry/Manifold` found no collaring/bicollar/locally-flat endpoint.

All final candidates discussed below were read in full, including their proofs. `evidence.json` records the exact source hashes, search scope, and observed normal-cache availability. Filename/declaration matches outside that list are discovery results only, not certificates that their full proofs have been audited. The negative search conclusion is restricted to this scope, not a claim that absence of a theorem has been proved about every source in the repository.

## Exact topological interfaces

Paths in this section are relative to `stable435/differential-geometry/DifferentialGeometry/`.

1. `Topology/VanKampen/TwoSidedCollarSeparation.lean:25` defines `ThreeManifold.TwoSidedCollar e` by an actual map `S × ℝ → X`, its `IsOpenEmbedding`, and the entire zero-slice equality. `Topology/BicollaredComplement.lean:15` defines `IsBicollared S` as nonempty such data for `Subtype.val`. These are honest definitions, **not existence theorems from local flatness**.

2. `Topology/VanKampen/TwoSidedCollarRescale.lean:63`, `TwoSidedCollar.ofOpenInterval`, takes `a>0`, an actual `φ:S×(-a,a)→X`, `IsOpenEmbedding φ`, and `φ(s,0)=e s`, then reparameterizes the interval to `ℝ`. The entire product neighbourhood is already present in its input.

3. `Topology/BicollarNeighborhood.lean:31–35` is the best short conversion:

   ```lean
   exists_twoSidedCollar_of_closedInterval [CompactSpace S]
       (ha : 0 < a) (ρ : S × Icc (-a) a → X) (hρ : IsEmbedding ρ)
       (hzero : ∀ s, ρ (s, ⟨0, ...⟩) = e s)
       (hneighborhood : Set.range ρ ∈ 𝓝ˢ (Set.range e)) :
       ∃ c : ThreeManifold.TwoSidedCollar e,
         Set.range c.toFun ⊆ Set.range ρ
   ```

   Its proof uses compactness of **all `S`** to extract a common interval whose image lies in `interior (range ρ)`, then proves the restricted image is ambient open. Neither injectivity of this global `ρ` nor its neighbourhood property is inferred from a local-chart cover. After a global continuous injective strip in `S3` has genuinely been constructed, invariance of domain on its open interior can establish the needed neighbourhood property; it need not be postulated as new original-problem data.

4. `Topology/BicollarNeighborhood.lean:88–100`, `TwoSidedCollar.isBicollared_image`, transports an already existing **whole** collar through an ambient open embedding on a set containing its image. It can transport a standard foot collar after an actual ambient dumbbell comparison is proved.

5. `Topology/Manifold/CollarFamily.lean:248,457`, `disjointBoundaryCollarFamily` and `exists_common_width_of_finite_twoSidedCollars`, shrink **already existing** collars around **pairwise disjoint cores** to a common disjoint width. Adjacent patches of one boundary overlap, so these do not glue local collar directions across overlap charts. They address separation, not local-to-global collaring.

6. `Topology/Collar/Attachment.lean:12–29` absorbs an already embedded open initial half-strip into a mapping cylinder. Its inputs include the actual global `c:B×[0,ε]→X`, `IsEmbedding c`, full zero marking, and openness of its initial strip. It cannot construct the missing exterior half-strip.

## Genuine producers with hypotheses not currently available

- `Topology/Manifold/EmbeddedHypersurface/Collar.lean:44–49`, `DifferentialGeometry.Manifold.EmbeddedHypersurface.nonempty_smoothTwoSidedCollar`, really constructs a collar. It assumes boundaryless smooth source/ambient models, `[IsManifold J ∞ M]`, Hausdorff and sigma compact ambient, an actual **smooth embedding** `e`, compact image, and a continuous tangent-bundle vector field transverse to `range (mfderiv e)` everywhere. The proof constructs a regular defining function and applies regular-level flow collaring. A C⁰ ambient half-space atlas does not supply these smooth hypotheses.
- `Topology/SphereSeparation/GlobalBicollarAssembly.lean:35–49`, `exists_openBicollar_of_smooth_normalField`, also is a producer, but starts with a smooth embedding `S2→E3` and a smooth everywhere nonzero normal field. Its “global assembly” is compact normal-bundle/tubular control, not patching arbitrary topological slice charts.
- `Topology/Manifold/BoundaryCollar/Diffeomorph.lean:76` and `BoundaryCollar/CollarStrip.lean:10–25` derive a genuine global boundary collar from a Hausdorff sigma compact **smooth** half-space manifold with compact manifold boundary. The latter does not require a pre-existing collar, but it requires `[IsManifold (𝓡∂ (n+1)) ∞ M]`, not only the newly intended `ChartedSpace` or `IsManifold ... 0`. Transporting a smooth structure to the *intrinsic* ball does not make its inclusion into the original `S3` smooth, nor does it smooth arbitrary exterior overlap charts.
- `Topology/Manifold/ProductChartCollar.lean:20–32` starts with a single global smooth product chart around the entire compact graph, not a family of point charts. `SmoothTwoSidedCollar.lean` itself is the collar-data structure and its transformations.
- `External/TauCeti/Geometry/Manifold/LocallyFlat/Smooth.lean:59–137` and `Topology/Embedding/SliceChart.lean:24` derive local slice charts from a complemented immersion plus an embedding/inducing hypothesis. They give the **opposite direction** from the proposed topological local-chart input; they contain no topological global collar construction.

None of these smoothness/normal-field premises should be supplied merely as a wrapper around the desired conclusion. The actual boundary has seams/corners, and the current Alexander/gauge parameterizations are topological homeomorphisms.

## Smallest constructive obligation for the actual dumbbell

Let `e` be the actual complete `sphereBoundary` and `D=range sphereBall`. Once the intended actual ambient pair charts have been established, a finite construction can target the following concrete tasks:

1. On each foot boundary away from its attaching circle, use the proved ambient foot chart. On the lateral tube away from both ends, use the actual entire transverse coordinates. On each joining circle use the new actual seam pair chart, including the **whole-union** half-space predicate, not only a coordinate formula for the tube branch.
2. Choose compact smaller pieces and buffers covering the boundary. Correct/reparameterize the transverse coordinates on the two seam annuli so the piece maps agree for **every small transverse time**, not just at time zero. Agreement of the boundary parameterization alone is insufficient. An arithmetic max-shear that flattens one corner is useful local data, but does not by itself give these global overlap equalities.
3. Paste the maps to one `ρ:S2×[-a,a]→S3`. Prove joint continuity and the actual global fiber condition: equality between images of distinct patches forces the same marked boundary point and the same transverse time. Per-patch injectivity does not imply this. Buffers/compactness permit a common positive width only after the cross-patch collision argument is established.
4. Use invariance of domain on `S2×(-a,a)` to obtain an ambient-open image containing the zero slice; then apply `exists_twoSidedCollar_of_closedInterval`. Keep the side coordinate compatible with the actual `D` predicate. A continuous global height can then be pasted with constants on the two sides outside a smaller strip, yielding the already compiled Brown height-collar interface (`BrownSchoenflies.lean:182`, `m=2`).

No averaging or partition-of-unity argument for arbitrary C⁰ chart maps was found: an average of local normal displacements need not remain injective. Proving a general topological collaring theorem would also close the implication, but would be a new substantive proof rather than a small application of the audited smooth interfaces.

## Does ambient tube swallowing really avoid this?

**Yes, if an actual ambient map is constructed; no, if “isotopy extension” is only invoked by name.** For the present collar/complement goal it is enough to construct one homeomorphism `H:S3≃ₜS3` with `H '' D = F`, where `F` is a standard actual foot with the existing whole chart `j:E3→S3`. Then `H.symm ∘ j` is a genuine open embedding with closed-ball image `D`, and `FlatCellHeightCollar.exists_flatCell_height_collar` directly supplies the full Brown input. A time-dependent isotopy is not required for that implication, although further relative Kirby markings might require additional compatibility.

The existing smooth `Manifold.exists_contDiff_compact_ambient_isotopy[_Icc]` in `Topology/Embedding/AmbientIsotopy.lean:77,131` assumes a jointly smooth family of embeddings **at every time**, together with compact source/support control. Its half-space variants (`:196,250`) retain the same smooth-family requirements. They extend an already built moving embedding; they do not construct a tube-swallowing family from an abstract intrinsic `D3` homeomorphism or C⁰ local flat charts.

Two concrete topological tools were checked:

- `Homeomorph/CylinderCap.lean:59–69,143–151` provides an actual compactly supported homeomorphism flattening a specified cylinder-cap graph, fixing the specified wall. This can be useful **after** the actual seam/region is identified with that complete Euclidean graph in one ambient chart. The current dumbbell is not identified with that graph by the existing intrinsic normalization.
- `Homeomorph/ClosedExtension.lean:61–103` extends a self-homeomorphism of a closed region by identity only when it fixes the **entire frontier pointwise**. It explicitly proves `extendById_image_self`. Thus extending a self-map of `D` this way cannot swallow its tube or change the image set `D`; and the current attaching-disk straightening need not fix the whole foot frontier. The intrinsic ball comparison cannot simply be extended by identity as the missing ambient map.

The direct ambient route replaces general collar patching with an explicit relative ambient deformation/extension construction. It may be shorter for this particular three-piece geometry, but that saving must come from a proved map and complete parameter/support formulas. Neither the generic smooth isotopy theorem nor an intrinsic ball map currently provides it.

## Recommended next decision

Finish the actual seam pair charts and their exact whole-union predicate first; both routes need this information. Then prioritize a **specific global closed-strip construction across just the two seam annuli**, unless the coordinate formulas give a single explicit ambient swallowing homeomorphism. Do not spend effort merely packaging local-flatness assumptions: the missing work is transverse overlap compatibility and global injectivity, or an explicit ambient comparison that replaces them. The existing Brown theorem is available after that actual geometry is supplied; no claim about the full 4D problem follows from this audit.
