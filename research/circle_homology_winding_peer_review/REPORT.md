# Independent review: circle homology action and native winding

**PASS.** Reviewer: `cell_stretching`; author: `supported_avoidance`.
No author source, canonical source, reference source, or configuration was edited.
All five complete proof sources were read before freezing. Their candidate
read hashes agree exactly with the final freeze, so no unreviewed final proof
change entered this gate. There are no requested mathematical repairs.

## Verified sources

| Source under `research/circle_homology_winding/` | Public declarations | SHA-256 |
| --- | ---: | --- |
| `HurewiczOneCompat.lean` | 9 | `411e2cf323d830d01dccad4d99ed0c255c75d29dabf3cc20605531859084e027` |
| `HurewiczNaturality.lean` | 3 | `b06b9baedc1249c720c5f7a5aa8d8a027b23c2571d07c9428b4991f44bac2444` |
| `CircleReducedComparison.lean` | 11 | `d850529494b08bfa0c289b395d91392c8140738b7a0f4d5e631ee52231c10c0b` |
| `CirclePiOneAction.lean` | 8 | `859be8056fc23d1d4de5a3105cbc814cb34cffa36b7771fa1ab3c1b42f1bf53c` |
| `CircleHomologyAction.lean` | 7 | `2fb841aff450a13b1d9284d18d4dd701f3afe6026a4acac907020e8e6f80f2ca` |

## Mathematical review

The terminal result is
`Poincare4D.CircleHomologyWinding.euclideanSphereDegree_conjugate_native`:
for **any** actual homeomorphism `e : loopCircle ≃ₜ EuclideanSphere 1`,
a continuous circle self-map `ρ`, and the explicit condition `ρ 0 = 0`,
the sphere degree of `e ∘ ρ ∘ e.symm` equals Mathlib's native winding of
the actual mapped positive standard loop. The homeomorphism is not required
to carry a separately designated homology generator to a positive generator.

1. `CirclePiOneAction` identifies the entire actual positive standard loop
   with `AddCircle.zsmulLoop 1 0 1`, then uses the native winding theorem.
   Injectivity of the **native** `windingNumberIso` proves that every loop
   class is the corresponding power of this calibrated positive class.
   Applying the based-map homomorphism gives its power action on every
   fundamental-group class. The path casts in `basedWinding_eq_native`
   relabel equal endpoints only. No legacy cyclic-group isomorphism is used
   to guess the sign.
2. `HurewiczOneCompat` is a full proof, including surjectivity for a
   path-connected space. Its loop class is an actual singular one-cycle
   modulo actual boundaries. Homotopy invariance and concatenation follow
   from the explicit path-chain two-simplex boundary formulas. Surjectivity
   joins each one-simplex's endpoints to the fixed basepoint, and the extra
   joining paths cancel on cycles; integer combinations remain in the
   Hurewicz image. The categorical reversed convention for fundamental-group
   multiplication is handled by commutativity of the additive target.
   `HurewiczOne-provenance.diff` records that changes from the reference
   Hurewicz proof are namespace and actual `End`-wrapper adaptations.
3. `HurewiczNaturality` proves the class-level map formula through actual
   chain maps and `moduleHomologyClass_map`. Its based `mapOfEq` version is
   derived from the ordinary map after substituting the equal target
   basepoint. Thus the Hurewicz square commutes for the actual homology map;
   naturality is not an assumed field.
4. `CircleReducedComparison` constructs the coefficient isomorphism using
   `ULift.moduleEquiv` from the actual integral coefficient module to `ℤ`.
   It takes this natural isomorphism through the chain-complex functor and
   homology, then through the genuine positive-degree reduced/ordinary
   homology comparison. The naturality equations are proved at each step.
   These are linear natural isomorphisms, so integer scalar action is
   preserved. They neither select nor assume a circle generator sign.
5. `CircleHomologyAction` uses actual Hurewicz **surjectivity**, not an
   unproved injectivity assumption, to transfer the native scalar action to
   every integral H1 class. The natural coefficient/reduced comparison
   transfers it to every reduced H1 class. Under conjugation by `e`, the
   actual inverse maps cancel on all classes and the same integer scalar
   remains. Evaluating this whole-module identity on the sphere's chosen
   top generator proves the stated sphere degree. Any sign of the
   homeomorphism's induced generator occurs on both sides and cancels.

The three provenance source files are hashed separately and were inspected.
The broad piecewise-linear closure and the old incompatible Hurewicz file
are not silently imported as completed dependencies. The adapted proof
sources themselves were freshly compiled here.

## Fresh official verification

Reproduce from the workspace root:

```text
python3 research/circle_homology_winding_peer_review/verify.py
```

The script first checks the final author gate and all frozen hashes. It
then recursively follows actual import headers, records all project and
package configurations and the three original provenance files, scans
the five full sources independently for public declarations (including
indented declarations, excluding private/local ones), and compares the
38 names with the author list. All five sources are built in dependency
order to **this peer directory's** `objects/`, which is the first import
path. No author object directory appears in `LEAN_PATH`. The audit then
queries all 38 declarations using these fresh objects.

Official Lean: `4.35.0`, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Every complete-source log is empty. The 38 public queries report only
`propext`, `Classical.choice`, and `Quot.sound`. Actual import closure:
**5261** source files; total tracked source/configuration/provenance/review
records: **5303**. Every before/after hash is equal. The freeze matches,
and forbidden-token and unresolved-import checks are empty.

Evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, complete
per-source logs, `evidence/environment.json`, the declaration list, and
before/after hash manifests. The author gate and this independent gate
are distinct.

## Scope

The terminal theorem still explicitly assumes `ρ 0 = 0`. Translation of an
arbitrary target basepoint is a separate, genuinely proved interface to be
composed afterwards. This batch alone does not identify a general normal
index with winding, establish preferred framing, or complete the original
four-dimensional recognition problem. No such conclusions were added to
its hypotheses or hidden in structures.
