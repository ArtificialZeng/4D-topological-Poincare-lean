# Independent review: marked spherical disk extension

**FINAL PASS.** Reviewer: `cell_stretching`; author: `root`. Both complete frozen sources and every public declaration were read. No author proof, canonical source, reference source, or project configuration was edited.

| Frozen source | Public declarations | SHA-256 |
|---|---:|---|
| `research/sphere_disk_extension/StereographicCompactification.lean` | 16 | `2719cd4dbead1e2afe70713ce797239733bb11fd5b79a405c36bb745caa5fdbf` |
| `research/sphere_disk_extension/SphereDiskExtension.lean` | 5 | `bc0e82b931734126a2bc923d48a3b1d43dcb112d61937b46e4cee0a5f4cfd87d` |

Reading hashes for these sources and the used planar/radial reference interfaces are in `semantic-read-hashes.json`.

## Mathematical findings

The types are genuine Euclidean `Plane = EuclideanSpace ℝ (Fin 2)`, `E3 = EuclideanSpace ℝ (Fin 3)`, and `S2 = sphere (0:E3) 1`. The local finite-rank instance has the correct dimension. The disk radius is an arbitrary positive real `r`, not a hidden normalized radius or a complex maximum-norm ball.

`chart p` is the actual fixed `stereographic' 2 p`. Its source is precisely the complement of `p` and its target is all of `Plane`. `isOpenEmbedding_inverse`, `range_inverse`, and `inverse_ne_pole` are derived from those concrete chart properties. Crucially, `compactification p` is constructed by `OnePoint.equivOfIsEmbeddingOfRangeEq` using **that exact inverse chart**, its actual embedding proof, and its actual one-point complement. Consequently its finite-coordinate equality is literal, and infinity maps to `p`. The reviewer also checked the relevant Mathlib constructor: it has those finite and infinite values pointwise; this is not an unrelated abstract compactification equivalence with an untracked linear coordinate choice.

For a planar homeomorphism `F`, `transport p q F` applies the inverse compactification at **source pole `q`**, then `F.onePointCongr`, then the compactification at **target pole `p`**. The proved equations have the correct directions:

```text
transport p q F ((chart q).symm x) = (chart p).symm (F x),
transport p q F q = p.
```

The two poles may differ. The finite-coordinate formula preserves the same plane identification before and after compactification, including any choices internal to `stereographic'`, because the very same bundled chart is reused throughout.

`planarMap p e = e.trans (chart p)` has the actual composition source. `closedBall_subset_planarMap_source` derives the needed closed-disk inclusion from the stated ordinary geometric conditions: the entire disk belongs to `e.source`, and `e` avoids `p` on that disk. There is no assumption asserting a desired extension, a prescribed framing, or a previously identified ball pair.

`exists_sphere_homeomorph` invokes the reference `exists_homeomorph_eqOn_closedBall`, whose conclusion agrees with the whole planar map on the complete disk. Applying `transport_inverse` and the actual left inverse of the target stereographic chart gives `J ((chart q).symm x) = e x` for **every** point of that disk. Thus the proof preserves the complete disk marking; it does not promote an equality of ranges to pointwise agreement. The pole equation is separately retained.

`exists_ball_homeomorph` applies the proved radial/Alexander extension to this actual whole-sphere homeomorphism. Its forward equation follows from `closedBallHomeomorphExtension_apply_sphere`; its inverse equation follows from injection of the same resulting ball homeomorphism. Both statements use the original disk parameter `x`, including its boundary.

The final `exists_ball_homeomorph_between_charts` has two actual spherical disk charts `e` and `f` with the same original closed-disk parameter set. The first comparison `E` uses poles `(p,p)` and its **inverse** boundary equation; the second `F` uses poles `(q,p)` and its **forward** boundary equation. They therefore share the same standard source point `(chart p).symm x`. The composite `E.symm.trans F` maps the actual `e x` to the actual `f x` for each original parameter, with the inverse formula proved from the same homeomorphism. No unwanted reparameterization or swap of the source and target poles remains.

No mathematical blocker or source repair was found. This is a genuine general extension theorem for actual disk charts satisfying the explicit source-margin and omitted-pole conditions. Those conditions must still be derived by a geometric consumer; the theorem does not assert them for an arbitrary disk embedding without such work. It does not identify the current joining quotient with a ball, give simultaneous standard ambient position, prove ambient isotopy or Kirby zero framing, or establish Casson-handle standardness.

## Fresh independent official verification

The frozen author's final **2 / 21** verification was checked to be PASS before this peer gate started. Reproduce from the workspace root:

```text
python3 research/sphere_disk_extension_peer_review/verify.py
```

The checker deletes stale own objects, compiles the complete `StereographicCompactification` source to this review's object directory, and then compiles the complete `SphereDiskExtension` source against that fresh first object. No author object is used. Both whole-source logs have zero bytes. All **21** public declarations, including the aliases, compactification formulas, and final between-charts theorem, match the independent declaration scan and pass `#print axioms` with no warnings. The only reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The actual recursively resolved import-header closure contains **4,297** source files, with hidden package directories excluded. All **4,336** source/configuration/manifest/checker hashes are unchanged. Freeze hashes match exactly; forbidden tokens and unresolved imports are absent. Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, was used.

`evidence/verification.json`, `evidence/AxiomAudit.lean`, complete logs, environment, declarations, before/after hashes, and fresh object hashes provide the reproducible evidence. The original reference planar extension and radial extension are stable package dependencies; their separately verified reuse closure is not counted as a new source audit in this two-source batch.
