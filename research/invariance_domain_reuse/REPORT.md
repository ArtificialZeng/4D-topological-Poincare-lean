# Invariance of domain: actual stable-4.35 reference reuse

**PASS.** This closes the compilation qualification in `research/dumbbell_boundary_interface_audit/REPORT.md`. The normal reference target, its proved Brouwer instance, and the concrete `S3` comparison call now compile on official Lean 4.35. No reference, canonical, configuration, or main-verification file was edited. No dumbbell interior/frontier consumer was implemented here.

Baseline supplied by root: **463 canonical modules / 7878 queries**. This task does not add a canonical module.

## Actual checks

1. From `stable435/formal`, official `lake build DifferentialGeometry.Topology.InvarianceOfDomainManifold` completed successfully: **3405 jobs**, exit 0, 124.7 seconds. This built the necessary normal import closure, including the external invariance-of-domain source, `Topology/FixedPoint/NoRetraction`, the geometric fixed-point-free retraction construction, and `Topology/FixedPoint/Brouwer`. There were upstream module-format migration warnings; no compatibility errors. The build tracked **4895 actual header sources / 4931 hashes**, all unchanged, with no unresolved imports. See `evidence/build.log`, `command.json`, `closure.json`, and `build-verification.json`.
2. `Probe.lean` was checked by the official compiler against the normal Lake environment, with no sparse namespace overlay. Final result: **exit 0, zero warnings**, concrete instance/model examples accepted, and **11 transitive axiom queries** containing only `propext`, `Classical.choice`, and `Quot.sound`. The probe tracked **4896 actual headers / 4933 hashes**, all unchanged. See `evidence/probe.log` and `verification.json`.
3. The actual inferred `BrouwerFixedPoint E3` and `HasInvarianceOfDomain E3` proofs themselves were queried, not just generic theorems with those classes as parameters. Thus the audit does not leave an assumed Brouwer principle behind a class argument.

The first probe already compiled and returned the same standard axiom lists. Its checker initially treated a newline in a multi-line axiom list as an empty axiom, producing a false-negative JSON. That record and its four probe-only class-definition linters are preserved in `initial-probe.log` and `initial-probe-verification.json`. Only our probe/checker was corrected: class proofs are now `theorem`, and axiom lists are parsed across lines. The final check was rerun, not manually marked successful.

## Exact imports and model

The tested import interface is:

```lean
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Geometry.Manifold.Instances.Sphere

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
abbrev I3 := modelWithCornersSelf ℝ E3
```

All of the following were actually synthesized, with no extra `Fact` declaration:

```lean
BrouwerFixedPoint E3
HasInvarianceOfDomain E3
ChartedSpace E3 S3
BoundarylessManifold I3 S3
```

For any `y : S3`, the actual interior hypothesis is simply:

```lean
(show I3.IsInteriorPoint y from BoundarylessManifold.isInteriorPoint)
```

For the relevant comparison, the probe accepts this full invocation:

```lean
example {X : Type*} [TopologicalSpace X] {f g : X → S3}
    (hf : Topology.IsEmbedding f) (hg : Topology.IsEmbedding g) {x : X}
    (hx : f x ∈ interior (Set.range f)) :
    g x ∈ interior (Set.range g) :=
  DifferentialGeometry.Topology.
    mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      I3 hf hg hx BoundarylessManifold.isInteriorPoint
```

The comparison source is `DifferentialGeometry/External/ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean:744–815`. It really permits arbitrary common source `X`; it does not require the two embeddings to agree or assume boundary preservation. The ambient-interior condition remains explicit and is essential for general manifolds with boundary. The `S3` specialization discharges it from the genuine boundaryless model.

## Complete source review

The following complete sources were read:

- `External/ClassificationOfSurfaces/Topology/InvarianceOfDomain.lean` (815 lines): approximation by differentiable maps on compact sets, zero stability using Brouwer, closed-ball and open-set invariance of domain, partial-equivalence neighbourhood transport, chart independence, open model-domain images, and the final comparison lemma.
- `External/ClassificationOfSurfaces/Moise/Brouwer.lean` (213 lines): the actual ray scale and its nonzero denominator, positive quadratic-root calculation, sphere endpoint and boundary fixing, continuity under a fixed-point-free hypothesis, and the derived retraction.
- `Topology/FixedPoint/NoRetraction.lean` (51 lines): the one-dimensional sphere uses total disconnectedness; dimensions at least two use nontrivial integral top homology against the contractible ball. Both cases contradict a genuine retraction.
- `Topology/FixedPoint/Brouwer.lean` (31 lines): zero dimension is treated separately; otherwise a fixed-point-free map would yield the prohibited retraction. The resulting instance is a theorem-backed instance, not a new axiom.
- `Topology/InvarianceOfDomainManifold.lean` (129 lines): finite-rank coordinate transport, local chart restriction, continuous injective open mapping, and convenience wrappers.

In the final comparison proof, an ambient chart around `f x` is restricted to the actual interior of `range f`; `hf.toHomeomorph.symm` supplies a continuous injective map back to the common source. Composing with `g` gives a genuine continuous injective local Euclidean-domain map. Its open range is contained in `range g` and contains `g x`. This verifies the precise mechanism needed for the proposed dumbbell consumer, rather than inferring interior preservation from the word “embedding.”

The reference files preserve their original provenance and Apache-2.0 notices. The external invariance-of-domain header records the Kai Lam and Steven Sivek source commits; no source text was copied or patched by this task.

## Normal cache and reproduction

The generated reference objects now exist in the ordinary reference cache:

```text
stable435/differential-geometry/.lake/build/lib/lean/DifferentialGeometry/
  External/ClassificationOfSurfaces/Topology/InvarianceOfDomain.olean
  Topology/FixedPoint/Brouwer.olean
  Topology/InvarianceOfDomainManifold.olean
```

Their exact SHA-256 values are recorded in `evidence/verification.json`. Reproduce from the workspace root with:

```text
python3 research/invariance_domain_reuse/build_probe.py
python3 research/invariance_domain_reuse/probe_verify.py
```

These scripts build only the named dependency target and check the probe. They neither update the canonical aggregate nor modify `main-verification.json`. A later canonical baseline may change the recorded main-verification hash, so before/after equality is the relevant invariant for each rerun.

## Scope

This verifies the reference tool needed for root's new actual interior/frontier consumer. It proves no new local flatness, exterior collar, ambient standardization, Schoenflies application, Kirby comparison, or complete 4D result. The earlier report's distinction between a closed-ball image boundary and a two-sided actual collar is unchanged.
