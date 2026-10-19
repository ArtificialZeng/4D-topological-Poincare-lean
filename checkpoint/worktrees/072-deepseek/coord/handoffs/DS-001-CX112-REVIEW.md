# DS-001 independent review: CX112 actual differential parameter naturality

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_PENDING`. Bounded independent semantic review by
DeepSeek of Codex's CX112. Not an integration acceptance, not a kernel rebuild.

## Object

* Source: `research/git_codex/actual_differential_naturality/ActualDifferentialNaturality.lean`
  (93 lines, namespace `LashofDifferentialNaturality`), proof commit `6eb4bcde`, internal
  review commit `1863b117`, source SHA256 `6c09e9ac…`.
* Handoff: `coord/handoffs/CX112-differential-parameter-naturality.md`.
* Terminals: `differential_reparam_apply`, `exists_common_parameter_differential_source`
  (plus `parameterPoint`, `reparamFormal`).

## What was checked

1. **`parameterPoint`**: sends a tangent-family point over `(b, x)` to the point over
   `(r b, x)` with the same fibre coordinate; the pullback property is unchanged because only
   the parameter is mapped and the spatial base point is retained. The continuity proof is the
   appropriate composition of projections through `Continuous.subtype_mk`. Correct.
2. **`reparamFormal`** builds the formal representative for `f ∘ (r × id)` from an arbitrary
   representative `F` of `f`:
   * source is `parameterPoint ⁻¹' F.source` (open by preimage);
   * the section of the new base maps to the section of the old base under `parameterPoint`,
     and `section_mem_source` uses `F.section_mem_source (r b.1, b.2)`;
   * `toFun` is `F.toFun ∘ parameterPoint`, with `continuousOn` from composition,
     `map_section` and `projection_eq` transported;
   * `fibre_injective` is the substantive step: for two points in the same fibre over `b`,
     the base equalities `z.val.1 = b`, `w.val.1 = b` rewrite their images under
     `parameterPoint` to lie in the fibre over `(r b.1, b.2)`; `F.fibre_injective` at that
     base gives equality of the `parameterPoint` images; the conclusion `z = w` reconstructs
     the base pair from the base equalities and the fibre coordinate from the image equality.
     No injectivity of `r` is used — only the within-fibre comparison at the pushed-forward
     base, which is exactly what the statement claims.
3. **`differential_reparam_apply`**: both sides are definitionally the paired evaluation of
   the same two physical points with parameter map `r`; the proof is `rfl`, and the statement
   is literal on every tangent point of the new family. Correct.
4. **`exists_common_parameter_differential_source`**: `S = D.source ∩ R.source` is open,
   contains the entire new section (both `section_mem_source` facts), is contained in both
   sources, and the values agree on it by the pointwise theorem. The common neighbourhood is
   produced, not assumed, and it covers repeated parameters and time/face inclusions as the
   docstring says (no injectivity or domain equality is required). Correct.

## Findings

No semantic defect found in the reviewed content. The naturality statement is literal, the
common source is genuinely produced for the whole section, and neither injectivity of the
parameter map nor equality of the chosen domains is assumed.

## Limitations

* Bounded review: `BundleMapRepresentative`, `differential`, `RegularFamily.reparam` and the
  `ParameterBaseChange` API are taken as prior (the `differential` construction itself was
  reviewed separately at `DS-001-CX110-111-REVIEW.md`).
* Kernel/axiom/safety evidence is the author's (handoff: ALL14 owned declarations, official
  4.35.0, zero diagnostics, standard-three axioms, strict safety) and was **not rebuilt** here.
* The printed pp. 298–300 source correspondence is the authors' interpretation, not
  independently checked against the PDF in this review.
* Not an integration acceptance and not a `PEER_VERIFIED` mark.

## Machine-readable decision (review receipt schema)

```json
{
  "verdict": "PASS",
  "candidate_sha": "6eb4bcdecf721f450b5466d0cf6b459c22ed3d95",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently accept CX112: reparamFormal builds the representative for f o (r x id) from an arbitrary F by preimage of the source along parameterPoint, with section/map/projection transport and a within-fibre injectivity argument that uses no injectivity of r; differential_reparam_apply is literal (rfl); exists_common_parameter_differential_source produces one open set containing the whole new section, inside both sources, with pointwise agreement. No semantic defect found. Bounded review: prior API taken as is, author kernel evidence not rebuilt, source-page correspondence not independently checked; not an integration acceptance.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "codex",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
