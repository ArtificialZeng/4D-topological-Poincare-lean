# Geometry foundations — portable checked source bundle

This is a small Lean source release of classical foundational results and reusable APIs developed during a larger geometry formalization. **The original four-dimensional Poincare/Casson/recognition project is not complete.** This bundle does not claim a new mathematical theorem, DET, a completed Whitney construction, or a solution of that original project.

It contains exactly **13 complete Lean source files**: 11 general modules, the Mathlib-only `Applications` specialization, and the `GeometryFoundations` import umbrella. There are **33 public declarations** (32 general + one application), listed in `DECLARATIONS.md` and `DECLARATIONS.json`. The source files are byte-for-byte copies of the accepted source snapshots; `SOURCE_SHA256.json` records their hashes.

The topics are uniform compact-family derivative bounds and immersion stability; finite regular fibers using within-derivatives; compact self-intersections; exact relative smooth-germ replacement; regular-zero/coincidence/self-coincidence stability; countable lower-dimensional image avoidance; compact triple avoidance; proper double-value finiteness on compact target sets; and protected relative self-separation. Each theorem retains its source's explicit hypotheses. In particular finite conclusions do not assert global finiteness on noncompact regions, and these results do not construct missing geometric inputs.

## Verify after extraction

Requires Python3.9+, Git, and the pinned Lean toolchain. For the normal self-contained Lake setup:

```sh
lake update
lake exe cache get
python3 verify.py
```

`lakefile.toml` and `lean-toolchain` pin Lean4.35.0 / Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The verifier uses `lake env` to locate that environment, removes this package's pre-existing build paths, creates a fresh object directory, compiles all13 full sources and queries all33 public declarations. A compiled-module census must agree with the declaration list. Only `propext`, `Quot.sound`, and `Classical.choice` are accepted. Every source and distributed payload hash is checked before and after; target object fallback is rejected.

For an existing offline read-only dependency cache, use:

```sh
python3 verify.py --lean /path/to/official/bin/lean \
  --library-path /path/to/mathlib/.lake/build/lib/lean:/path/to/its/dependency/lib/lean \
  --mathlib-root /path/to/mathlib --output /new/evidence/directory
```

Include all required Mathlib package paths in the OS-specific path separator, or repeat `--library-path`. No path may contain a compiled object for one of the13 bundle modules. With `--mathlib-root`, the exact Git revision and clean tracked source state are checked. If an explicit cache is supplied without a source checkout, the report honestly records that the Mathlib revision could not be verified. The release round-trip uses the source checkout and checks its pin.

The check freshly rebuilds **this bundle only**, reusing existing Mathlib/package caches. It does not claim a full Mathlib rebuild or a complete new transitive library audit. Generated evidence and objects stay outside the immutable release manifest and are not included in this ZIP.

## Historical second-version evidence

The same13 source snapshots also passed the historical Lean4.36.0-rc1 / Mathlib **`fbc1661a327737928fe9d69b74f7deaa09eecfbc`** aggregate check. This is a **historical pinned snapshot**, not current Mathlib master (and not a claim for `4c71e7e7...`). To reproduce that optional version, use the explicit offline options with `--pin historical436`, the matching Lean executable, and that exact Mathlib checkout. The two configuration files in `versions/` describe a separate dependency workspace; do not overwrite the immutable baseline package configuration.

`history/author-{435,436}/` contains the original aggregate author results and axiom logs. `HISTORY_INDEX.json` links all independent reviews to original record/report hashes and reviewed source hashes. A few early records concern the earlier CompactImmersion proof elaboration; the final compatibility-delta review covers the current exact source. Large old per-header hash maps are omitted from explicitly labelled excerpts, not misrepresented as full records. The historical author checks are dual-version; most independent checks are4.35 only. No blanket independent4.36 acceptance is claimed.

## Reuse and upstream status

The source package is under Apache License2.0; see `LICENSE`. Proofs and API choices reuse Mathlib's existing results, and the package was developed with AI assistance. It is a local reusable candidate. Upstream maintainers may require naming, file-location, abstraction or proof changes; no submission, approval, acceptance or merge is promised by this release. A first PR is being handled separately, not included or represented as merged here.

No object files, caches, conversations, unfinished geometry sources or unpublished model branches are distributed. The accompanying release-level round-trip report (outside the ZIP) identifies the exact archive checksum and the actual extraction/fresh-validation result.

## Relationship to the first PR

This remains the frozen standalone real-scalar Lean4.35 package. The separately prepared first PR now generalizes two declarations with the same names (`IsCompact.exists_pos_le_norm_apply` and `IsCompact.exists_pos_forall_injective_of_norm_sub_lt`). If those are merged upstream, this bundle must remove the duplicate definitions and consume the upstream API before it can be imported alongside that newer branch. This archive does not claim that the duplicate names coexist.
