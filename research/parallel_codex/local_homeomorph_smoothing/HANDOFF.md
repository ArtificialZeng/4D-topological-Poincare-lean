# Local-homeomorphism atlas bridge

One new source, `LocalHomeomorphSmoothing.lean`, two public theorems; source SHA in `source-freeze.json`. Only the existing reference `CoveringAtlas.lean` is freshly rebuilt alongside it, with the original file and proof body unchanged. The exact source contract and reuse audit are in `SOURCE_CONTRACT.md`.

Development official4.35 whole-source compiles both succeeded with zero diagnostics: reference session97957, new consumer4482. Author final fresh2 gate31885 completed exit0 and PASS: both whole sources zero diagnostics; 2 new public + 15 reference public = 17 public, all21 compiled declarations including generated/internal constants use only propext, Classical.choice and Quot.sound. The independent empty author object prefix/all-compiled-declaration gate is under `evidence/`; exact verdict in `evidence/verification.json`. No development target objects are in that gate's search path. Old native Mathlib/reference caches are reused and actual loader paths recorded; no canonical or earlier research object prefix is available or needed.

This is the same-topology source-atlas construction and proves the original map is a local diffeomorphism. The actual map-producing open-immersion theorem remains a separate unproved S2 input; this batch does not close S2 or the original Poincare theorem.
