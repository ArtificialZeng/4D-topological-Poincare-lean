# Actual cubical incoming-face pair — author handoff

**AUTHOR_VERIFIED_PENDING_PEER.** Official Lean 4.35.0: fresh whole two sources,
zero diagnostics; all **50** owned compiled declarations (10 public, including all
private/generated declarations in the census) use only the standard three axioms and
pass own-axiom/unsafe/partial/implemented-by exclusion. No Git/model/Claude operation.
Frozen old sources, canonical, and caches were not changed.

## Exact terminal

The final theorem in `CubicalIncomingFaces.lean` has precisely the requested type:

```lean
LashofCubicalIncoming.exists_front_to_lower_face_union
    (k : ℕ) (J : Finset (Fin k)) :
  ∃ e : (LashofHandleContract.Cube k × unitInterval) ≃ₜ
        (LashofHandleContract.Cube k × unitInterval),
    e '' Set.range (LashofHandleContract.front k) =
      {z | z.2 = 0 ∨ ∃ j ∈ J, z.1 j = 0}
```

There is no extra geometric/pair-homeomorphism hypothesis. `J=∅` is the identity case;
`k=0` consequently needs no fictitious coordinate. `J=univ` and every partial subset are
covered by actual finite induction, not a width-one substitute.

## Construction and proof

`SquareIncomingFaces.lean` constructs the plane homeomorphism

```
A(x,y) = (y + |x| + x, y + |x| - x),
A⁻¹(u,v) = ((u-v)/2, (u+v-|u-v|)/2).
```

It is positively homogeneous. The actual radial normalization
`p ↦ (‖p‖∞ / ‖A p‖∞) • A p` preserves the max norm and is a plane homeomorphism;
its inverse is the same normalization of `A⁻¹`. Continuity at zero is proved from
norm preservation, and away from zero from division by a genuinely nonzero denominator.
Conjugate its closed unit ball restriction by `(u,t) ↦ (2u−1,2t−1)`.
This gives `squareBend : I×I ≃ₜ I×I`, with the entire bottom-edge formula

```
squareBend(u,0) = (max(2u−1,0), max(1−2u,0)).
```

Both components are read as real values of their original `unitInterval` subtypes.
The source half `u≤1/2` parametrizes the whole left edge; `u≥1/2` parametrizes the
whole bottom edge. Their common corner is retained. The exact whole-set image and its
inverse membership criterion are proved, including both endpoint cases.
This is the report's boundary/conical-extension construction with a particularly short
explicit homogeneous boundary bend; no circle quotient, collar existence, or extension
certificate is supplied as input.

`coordinateBend k j` performs this square bend only in `(coordinate j,time)`. Its actual
inverse uses `squareBend.symm`; both joint maps are continuous. For **every other**
coordinate `i≠j`, both the map and inverse leave its value unchanged. Hence the entire
facet `{x_i=0}` is preserved as a set. These facets need not be fixed pointwise in their
other coordinates/time, and no such stronger conclusion is claimed.

For `j∉J`, the proof establishes the exact equation

```
coordinateBend k j '' lowerFaces J = lowerFaces (insert j J).
```

Finset induction composes this constructed bend after the already constructed one.
It proves the union equation including every higher-codimension intersection, not only
interiors of facets or a condition on the original front alone.

## Stable public APIs

- `squareBend`
- `squareBend_bottom`
- `squareBend_image_bottom`
- `squareBend_symm_bottom_iff`
- `coordinateBend`
- `coordinateBend_other`
- `coordinateBend_symm_other`
- `coordinateBend_symm_bottom_iff`
- `lowerFaces`
- `exists_front_to_lower_face_union`

All use namespace `LashofCubicalIncoming` and the original `LashofHandleContract.Cube`
and `front`. Only the **accepted flat Contract** module is imported. The new proof does
not import any provisional normalized sample, compression, local factorization, or
extension research module. It does not import both flat and qualified Contract identities.
A later canonical promotion would still require the usual import-identity audit; this
batch performs no canonical promotion.

## Actual validation and frozen inputs

- `verify.py` creates empty `evidence/objects` and recompiles both complete final sources.
- Actual census: `SquareIncomingFaces` **37**, `CubicalIncomingFaces` **13**; total **50**,
  public **10**. The native loop uses defining-module ownership, exporting disabled, and
  includes private/generated constants; it rejects own axioms, unsafe/partial and
  implemented-by attributes before checking transitive axioms.
- Official tool version: 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
- Prior actual loaded closure **5897**, final actual loaded closure **5899**. Both target
  objects resolve exactly to the empty-prefix fresh outputs. No development target or
  author target fallback is allowed by the final environment.
- **23201** scoped file hashes (tool/config/source/actual old primary and present compiler
  family sidecars) were identical before and after. The old native/reference closure is
  reused read-only, **not** reported as freshly compiled or newly independently reviewed.
- The direct flat Contract is selected from its earlier nonauthor peer object. Its source,
  selected object and both hashes are in `evidence/verification.json`.
- Formal environment: `evidence/environment.json`. The root `environment.json` and
  `development/` retain development setup/probes and are not final gate inputs.
- Source freeze: `SOURCE_FREEZE.json`; complete final artifact freeze:
  `FINAL_ARTIFACT_FREEZE.json`.

Sources:

| Source | SHA256 |
|---|---|
| `SquareIncomingFaces.lean` | `27d140cf43963a379257a3df80a8f7ae1c181a92ca418548d7f2693a167450f4` |
| `CubicalIncomingFaces.lean` | `e7168c06e20f7ba5cf8cad95438adcc905e10978c64a4418812bcc6c44159995` |

Verification SHA256: `43833caa6641d111a64c2e61d1e6af9d80164ad01dfdfb2c89087089dfa4f7a2`.

## Consumer boundary

This closes only the concrete parameter-pair producer in
`cx101_global_assembly_design/REPORT.md §3`. It supplies no subdivision, no equation
identifying a real grid cell's incoming overlap, no regular-family gluing on those cells,
and no CX-101 extension. Those remain actual consumers. It assumes neither their desired
extensions nor their compatibility. Stop/freeze this batch here for independent review.
