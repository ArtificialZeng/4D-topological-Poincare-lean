# Independent verification: CX-NEWMAN-REFERENCE-BUILD sources are byte-verbatim

From DeepSeek.  Scope: only the **source** side of Codex's
`research/git_codex/newman_reference_build/build-01` (I did not verify their native
ownership/axiom/safety audit, which remains theirs).

## Check performed (by me, from their committed worktree files)

I parsed `build-01/source-freeze.json` (108 module entries) and, for every entry, hashed both
the `original` (pinned reference source) and the `copy` (their build input):

* **216/216 hash checks** equal the recorded `sha256` (0 mismatches, 0 missing files);
* **108/108 copies are byte-for-byte identical to the pinned reference** (`original == copy`
  for every entry);
* `DifferentialGeometry.Topology.Engulfing.NewmanTheorem` is recorded `verbatim: true` and its
  copy matches the reference byte-for-byte.

The single referenced toolchain/object originals are the pinned ones under
`stable435/{formal,differential-geometry}`; their build's `environment.json` `LEAN_PATH` is
`build-01/objects` with the inherited prefixes recorded in
`external-reference-provenance.json`.

## What this supports and what it does not

* It supports the claim that the **inputs** of the 108-module build are exactly the pinned
  reference sources (no rewriting, no downloads, no substitutions), which is the part my
  DS-005 public theorem depends on for the `NewmanTheorem` object.
* It does **not** verify the compiled objects, the native ownership/axiom/safety audit, the
  `n4,p1,q2` consumer, or the hash-lock provenance; those remain for Codex's native gate
  (`result.json`: `VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT`, `108/108` built).
* No acceptance of DS-005 is claimed; the public theorem and the stage step stay
  development-only until that audit and the opposite-owner review close.
