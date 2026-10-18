# Independent review: CorneredSmoothFilling

2026-10-17. Reviewer: `cell_stretching`, independent of author `root`.

**PASS.** The entire frozen source was read, independently compiled to a new peer object with official Lean 4.35.0, and its sole public theorem was queried. No source edits or repair suggestions.

- Source: `research/core_reembedding/CorneredSmoothFilling.lean`.
- SHA256: `da7c0fee89d4a8b52ead2f3a88e6692141c1f87cc85382ab0ddf3993e39c4c4e`, matching the author final record.
- Public theorem: `Poincare4D.CoreReembedding.CorneredSmoothFilling.exists_smooth_relative_filling_off_closed_set`.
- Whole-source diagnostics: 0 bytes; query exit 0; only `propext`, `Classical.choice`, `Quot.sound`.
- Forbidden tokens: none after comment removal. Public scan includes leading whitespace; there are no private helpers or additional public definitions/instances.
- 11 explicitly recorded source/object/config/checker hashes agree before and after. This is a fresh reviewed-source check with cached historical prerequisites, **not** a complete recursive dependency rebuild.
- Actual process session `51666` completed with exit 0; reproducible checker and all commands are in `verify.py` and `evidence/verification.json`.

## Mathematical contract

Lines 18–25 take an actually continuous global map `δ : ℂ → ℂ²`, a **closed** corner set Z (not necessarily finite), a compact nonsmooth interior set N contained in an open permitted region U disjoint from Z, and actual smoothness of δ off `Z ∪ N`. They produce a globally continuous d, smooth on `Zᶜ`, uniformly C0-close by the specified positive ε, and equal to δ as a full germ outside an actual compact C contained in U.

The proof does not assume the desired smoothed map. At lines 26–42, the previously proved actual compact cutoff ρ is one near N and has its closed support inside U. Thus `a = ρ · δ` is continuous globally and smooth outside N: where the cutoff is supported, U∩Z is empty; outside its support it is genuinely zero on a neighborhood. The ordinary smoothing theorem is applied to a, whose corner singularities have therefore disappeared, not to the original cornered δ.

Lines 46–58 set `d = δ + (a' − a)`. Near N, the actual equality germ ρ=1 gives d=a', hence smoothness. Off N and Z, all terms are smooth. The error is exactly `a' − a` (59–62). The original full germs outside C follow from the smoothing theorem's actual equality germs (63–66). In particular every point of Z lies outside C because C⊆U and U∩Z=∅, so its original corner germ is retained.

This resolves a real compatibility issue for a unit-circle source with genuine nonsmooth corner parameters. It does **not** force the corner map to become smooth or immersed. It also does not imply any additional geometric output beyond the statement.

## Scope that remains open

This theorem does not produce the initial Whitney filling or its normal boundary germ, remove critical points, establish finite self/intersection sets, derive protected mixed-triple avoidance, or construct the final `BoundaryData`. Those are not hidden assumptions or claimed conclusions. The input is global continuity; an initial map supplied only on the closed disk still needs its genuine continuous extension/relative source treatment.

It is compatible with, rather than a replacement for, the existing half-disk boundary-band construction. The distinction between a smooth circle source and a source that itself has corners is documented in `research/corner_boundary_consumer_audit/REPORT.md`.

## Reproduction and evidence

Run from the workspace root:

```text
python3 research/cornered_smooth_filling_peer_review/verify.py
```

The checker deletes its own old target object, places fresh peer objects first in the import path, and never adds the author's `corner-compatible-evidence/objects` directory. The axiom audit imports the newly generated peer object. Existing `ContinuousWhitneyFilling` and `RelativeWhitneyFilling` sources and cached objects are explicitly hashed and reused only as dependencies.

Files: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/whole-source.log`, `evidence/all-public-axioms.log`, `evidence/environment.json`, `evidence/scope-hashes-{before,after}.json`.
