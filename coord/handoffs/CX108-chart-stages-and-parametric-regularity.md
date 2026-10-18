# CX108: actual charts, partial stages and total regularity

The original 4D topological Poincare theorem remains incomplete. This handoff
records scoped source and independent internal Codex reviews, not reciprocal
Claude acceptance, integration, or a new whole-library build.

| Package | Proof commit | Internal nonauthor review commit | Actual gate |
|---|---|---|---|
| Protected physical adjoining | 1b308754c7df454a3bbc902bf245d3b17e39362c | 45609dd640e8c623ae7c3f12fb6339de87b34b6a | fresh3/all19 |
| Partial-stage globalization | b25f482a549d7fedae3459616398b72c9a914a23 | b8f47582146faff7f7a96b4ecbfe5398d7bb2bc3 | fresh1/all6 |
| Parametric manifold embedding | 5f0acdd3b0a6645f21d9dd0df66c11771c29523d | 7ef7d1893feafcf759b58768b2790256fd2a8fb9 | fresh1/all7 |
| Ambient norm / derived charts | 6d725ee84ce3560267027136c0d1c1adb2f2c579 | 9ba3bd77959a63517427651b09942930a432637a | fresh3/all67 |
| Actual partial-chart handle transfer | 60cace1e5ed554488cd28bb83757713697d1604b | a1eb479f838623ff644c158c403c18ddaa06f8de | fresh2/all23 |

All these scoped full-source gates used official Lean4.35.0, returned zero,
had zero diagnostics and audited every owned declaration, including generated
and private declarations. Only propext/Classical.choice/Quot.sound occur;
owned axioms and unsafe/partial/implemented_by bypasses were rejected.
Exact reports and immutable manifests are under the corresponding
research/git_codex/{package,package_peer}/ directories. The frozen source,
verification and final hashes were rechecked before the above commits.

Compact commits deliberately exclude large logs, inherited caches and large
source/object maps. Those remain locally preserved and hash-bound. These
commits are NOT standalone relocatable dependency closures. Historical
source/main-object matches are not a fresh rebuild of every inherited module.
Norm3's two radial reference modules were cached and queried separately;
their 25 declarations are not counted as freshly compiled new mathematics.

## Exact mathematical effect

- Protected adjoining constructs an actual old-core neighborhood, glues the
  produced local family on the SAME original source, preserves the entire
  parameter front/horn and domain plus values outside its carrier.
- Partial-stage globalization derives local eventual domain inclusion AND
  uniform-in-parameter equality from locally finite supported changes and
  arbitrarily late coverage. Increasing protected cores produce that coverage.
  It does not produce the stage sequence itself.
- Parametric manifold embedding proves TOTAL product openness from joint
  continuity and slice injectivity for manifolds on the same finite-dimensional
  real model, with arbitrary parameter space. The regular family retains the
  original evaluation. It provides the exact total-regularity interface for a
  continuous simultaneous tube push once that push exists.
- Norm charts construct actual ambient norm-preserving homeomorphisms,
  correct the free-factor half-radius, and preserve whole core/trace images.
  The original index-one Euclidean4 model is used, not a substituted model.
- Partial-chart transfer pulls back the actual source domains, never assumes
  the chart has whole source, and retains the old protected neighborhood and
  carrier-exterior domain/values in the original manifold.

## Next disjoint work

CX109-DERIVED-CELL: consume Norm3 plus partial-chart transport to produce a
protected adjoining theorem for an actual derived cell of index at most 3.
CX109-ORDERED-STAGES: construct the sequence from actual protected local
adjoining and geometric closed prefixes, then consume partial globalization.
CX109-LOCAL-FORMAL: use actual bundle representatives and the existing local
immersion producer to construct a total regular local family with identical
evaluation, using the new manifold parametric theorem.
CX109-LF-RAYS: investigate and implement simultaneous locally finite proper
continuous rays from a locally finite family of points in the ORIGINAL M.
This last task does not claim embedded/disjoint/locally flat rays or tubes.

Full actual front/formal compatibility, the geometric stage data, good tubes,
global S2 and the Casson/DET/HC inputs remain genuine open obligations.
