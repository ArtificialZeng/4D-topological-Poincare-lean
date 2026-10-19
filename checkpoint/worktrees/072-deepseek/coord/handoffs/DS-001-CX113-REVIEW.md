# DS-001 independent review: CX113 actual disk-point comparison

Status: `INDEPENDENT_SEMANTIC_ACCEPT_KERNEL_PENDING`. Bounded independent semantic review by
DeepSeek of Codex's CX113 package. It is not an integration acceptance, not a kernel
re-verification, and does not claim the author-frozen evidence.

## Object reviewed

* Source: `research/git_codex/disk_point_compression/DiskPointCompression.lean` (260 lines,
  namespace `LashofDiskPointCompression`), proof commit `53e97bb5`, source SHA256
  `57adc8dce3122366bbdea048b7d445663d485a3e2281c09eacbd021ce9f1983b`.
* Target and notes: `TARGET.md`, `PROOF_NOTES.md`, `HANDOFF.md` in the same directory.
* Terminals: `exists_disk_point_comparison`, `exists_point_germ_disk_extension`.

## What was checked

1. **Statement match.** The Lean statement of `exists_disk_point_comparison` is exactly the
   target: same original `F`, `H`, `r`; an open `N` with the whole closed unit disk `⊆ N` and
   `N ≤ V`; a homeomorphism `e : E ≃ₜ E` with `MapsTo e N U`; `G : RegularFamily B N Q` with
   `G.eval (b,x) = H.eval (b, e x)`; `K : RegularFamily (A × I) N Q` with
   `K.eval ((a,0),x) = F.eval (a,x)` and `K.eval ((a,1),x) = G.eval (r a,x)`; the common germ
   `AgreeNear {0} K.eval (F.along fst)` for all `A × I` parameters; and the extra public
   field `AgreeNear {0} G.eval H.eval` for all `B`.
2. **Construction.** A real open point-agreement `O` is extracted from `AgreeNear` (with
   `0 ∈ O ⊆ V ∩ U`); `ε = min(ρ/2, 1/2)`, `δ = ε/2`, `c = δ/2 > 0`, and `e` is the radial
   compression at time `1`. The endpoint bound `MapsTo e (closedBall 0 1) O` splits on
   `‖x‖ ≤ δ` (fixed) and the radial-stretch case (`‖e x‖ ≤ c < ε`).
3. **One common `N`.** The open set `{z | compression t x ∈ V ∧ e x ∈ O}` contains
   `univ × closedBall`; the generalized tube lemma gives `J × S` with the path in `V` and
   `e S ⊆ O`; `N := S ⊓ V` contains the whole disk (`hDN`) and satisfies `hNV`. This is the
   "whole disk in ONE N" requirement, and it is produced, not assumed.
4. **Total regularity of `K`.** `K` is `F` reparametrized along the open embedding
   `j : (A × I) × N → (A × I) × V`, `(a,t,x) ↦ (a,t, compression t x)`. The embedding proof
   composes the product open embedding with the joint source homeomorphism of the compression
   family (`sourceHomeomorph`), which is the "all-time source map really open (joint
   inverse)" requirement. `K`'s regularity is inherited from `F` along a local
   homeomorphism, so it is genuinely total regular, not merely joint continuous.
5. **Endpoint identities on ALL of `N`.** `K` at `t = 0` is `F` by `compression_zero`; `K` at
   `t = 1` is `G ∘ r` using `e = compression 1` and the point-agreement `O` (with
   `e x ∈ O`), literal for every `a` and every `x : N`.
6. **Both common germs.** `AgreeNear K.eval (F.along fst)` holds on the open ball `W = ball δ`
   because the compression fixes `ball δ` for all times, and `AgreeNear G.eval H.eval` holds
   on the same `W` because `e = id` there and `G` is the `e`-pullback of `H`. The same `G`
   retains the original `H` point germ for ALL `B`, independently of the surjectivity of `r`
   — the reason the extra public field is there.
7. **No false `c = 0` homeomorphism.** `c = δ/2 > 0` is used (`hc : 0 < c`), and the
   homeomorphism property of the family comes from the positive coefficient; the `c = 0`
   degenerate case is never used.
8. **Scope.** The file proves exactly the two terminals; it does not claim a mapping-space
   homotopy equivalence or any πk statement (the notes say so), and the point-extension
   theorem `exists_point_germ_disk_extension` needs no `ProperSpace` (the `omit` is in place).
   That theorem's statement and proof (an `e` fixing `ball δ` and mapping the disk into `U`,
   `N = e ⁻¹' U`, the pulled-back `G`, and the common germ on `W`) are coherent.

## Findings

No semantic defect found in the reviewed content. The construction, the produced single `N`,
the all-time openness of the source map, the literal endpoint identities, the two common
germs (including the same `G`/`H` germ for all parameters), the positive coefficient and the
scope restrictions all match the target.

## Limitations

* Bounded review: the supporting lemmas are taken as prior (`exists_radial_compression`,
  `sourceHomeomorph`, `generalized_tube_lemma`, `pullOpen`, `norm_radialStretch_of_le_norm`,
  `compression_preserves_disk`); I checked their use, not their proofs.
* The kernel/axiom/safety evidence is author-frozen (`evidence/verification.json`, runner
  `verify.py`) and was **not rebuilt** here; the calibration reader and the environment
  evidence were not audited.
* The mapping-space / semisimplicial πk use and the printed pp. 298–300 source correspondence
  are the authors' interpretation; the latter was not independently checked against the PDF
  in this review.
* Not an integration acceptance and not a `PEER_VERIFIED` mark.

## Machine-readable decision (review receipt schema)

Provided for integration ingestion (not written into `coord/orchestrator/receipts/`):

```json
{
  "verdict": "PASS",
  "candidate_sha": "53e97bb5d06020f367e6f32c89dbb5c7588806ac",
  "reviewer": "deepseek",
  "semantic_checked": true,
  "reason": "Independently accept the CX113 semantic content: the statement matches TARGET.md exactly (same original F/H/r, one produced open N containing the whole disk with N <= V, e with MapsTo e N U, G = pullback of H by e, K with literal endpoint identities on ALL N, the common germ K/F for all A x I parameters and the same G/H germ for ALL B). The construction uses a positive coefficient c = delta/2 (no c=0 homeomorphism), the generalized tube lemma to produce one N, the joint source homeomorphism for the open embedding of K, and compression_zero/fixed for the endpoint and germ identities. No semantic defect found. Bounded review (supporting lemmas taken as prior); author-frozen kernel evidence not rebuilt; not an integration acceptance.",
  "issues": [],
  "spec_change_required": false,
  "spec_accepted": true,
  "status": "PASS",
  "owner": "codex",
  "note": "decision provided by DeepSeek in a handoff file, not written into coord/orchestrator/receipts (outside the DS-001 write scope); integration may ingest it."
}
```
