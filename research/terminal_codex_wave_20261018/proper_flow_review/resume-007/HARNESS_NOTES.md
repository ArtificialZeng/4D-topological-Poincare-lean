The successful gate must use a single complete namespace overlay.

Attempt `staged-gate-001` used fresh outputs followed by a separate accepted
cache prefix.  Lean4.35 `SearchPath.findWithExt` selects the first package
directory before testing the full module filename
(`Lean/Util/Path.lean:61–66`).  After the fresh Poincare4D directory existed,
the old canonical OriginalCubeDeformation module was therefore looked up in
that partial directory.  Its accepted object existed in the second prefix
but was hidden.  ZeroHandleAdapter stopped at its first import.

This is a staging-harness failure, not a mathematical source defect.  The
first 44 source compiles succeeded with empty logs; the 45th failed on that
missing object path.  `staged-gate-001/FAILURE.json`, the original runner
snapshot, every source log and the before/after-failure input hash maps are
preserved.  All 69,981 input hashes were unchanged.  No canonical write or
mathematical source edit occurred.

The corrected runner starts a new initially empty object directory, adds
only explicitly enumerated accepted cache-family file symlinks, and compiles
all 81 candidate sources plus the umbrella in that same full namespace
union.  Fresh targets are initially absent and have no fallback.  Imported
cache symlinks are excluded from the fresh artifact census.  Native
findOLean is compared with each exact physical selection, and the symlink
map is checked before/after.  No source, cache or proof repair is used.

An earlier read-only receipt inventory also needed a schema correction:
the baseline's two latest promoted objects are fresh targets of its own
accepted gate and appear in `default-native-new-object-hashes.json`, rather
than its reused-input cache table.  The inventory now binds those exact
accepted hashes, including the umbrella object family.  That initial
inventory failure invoked no Lean compilation or canonical write.

The first provisional STAGED_FREEZE included its own redirected log before
the writer appended its final status line. The promotion guard rejected
that single hash mismatch before any canonical write. The invalid
snapshot is preserved under attempts/02-provisional-freeze-live-log.
correct_stage_freeze.py rechecks every compiled-gate input, allows only
that precise closed-log mismatch, and binds the corrected log plus this
disclosure. No mathematical source/object, compiler or verifier changed.
