# Fundamental-groupoid normal import support

Status: all17 actually missing pinned Mathlib modules compiled EXIT0, zero
diagnostics; the terminal Basic/CategoryWithFibrations/Equivalence/EqToHom
import smoke EXIT0. Combined KanPathLifting + Basic smoke also EXIT0.

Use the absolute private objects directory here, with the official toolchain
`lib/lean` before it if desired. Root's own ordinary output directory may be
prepended, along with `build-kan-path/objects` for KanPathLifting. Exact usable
paths are in environment.json. No shared cache changed and no already-present
source was rebuilt. This is normal import support, not a mathematical audit,
new independent acceptance or team authorship of the original references.

Fresh17 includes HomotopyCat, Path, FreeGroupoid, FreeGroupoidOfCategory,
IsoCat, Basic and their actually missing prerequisites. See source_order in
RESULT.json and per-module source/command/log/object in runs.json. Compilation
uses unchanged original pinned Mathlib sources and official Lean4.35.

The private alias namespace covers the demanded imports, including existing
native companions from each selected provider. Preparation had preserved
ordinary import-parser/namespace failures (import-all, public-meta-import and
implicit Init); no reference proof source was edited to repair these.

No all-owned census, library hashes, full-Mathlib build, Git operation or
scheduler change occurred. This support directory is now ready and stopped.
