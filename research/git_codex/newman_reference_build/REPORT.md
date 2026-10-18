# Actual Newman reference build PASS

The real reference `DifferentialGeometry.Topology.Engulfing.relative_newman_at` is available in the pinned official4.35 environment. This closes the missing theorem-object/import-closure input, not the whole DS005 assembly or Poincare theorem. No hnewman/desired homeomorphism was assumed by the actual4/1/2 checks.

## Diagnosis and realized build

The exact theorem source has five direct Engulfing imports (see direct-import-dag.json). Header-only parsing gives5206 explicit import modules, not8793. There is no import Mathlib umbrella; four reference modules import the broad Mathlib.Tactic umbrella, whose397 direct tactic imports are already cached. Using the formal contractible-enclosing-core prefix and actual pinned native/package caches, the genuinely absent mains are100DG+1Mathlib. The one absent Mathlib source is AffineIndependentUnion. Seven further cached modules lack a binding in the inherited core source/main bank, so they were freshly rebuilt too.

Result: **108 entire external reference sources freshly compiled**,102DG+6Mathlib; **all108 exit0 and empty diagnostics**. The complete new reference source size is763725bytes/15623lines for the initially missing101, plus the seven existing-but-unbound sources. There were no source/import/body changes, no narrowed theorem, no download or shared cache rebuild. Every one of the108 current source bodies exactly matches its original reference repository HEAD: DG`fd2f07fba4c6c102ba626c59153ad98da8f0d442`, Mathlib`56a005855ea17e0b0958f73ec801ae140b0a1679`. License copies and exact provenance are retained. The actual mathematical proofs are attributed to those external references; this work is compilation/provenance repair, not original authorship of Newman.

`NewmanTheorem.lean` itself (original31-line theorem) was actually compiled last with no diagnostics. Two further actual generic/complement-subtype n4,p1,q2 checks compiled without additional assumptions and no diagnostics. Complete native defining-module auditing checked **2136 declarations: 2134 reference-owned +2 API-check-owned**. Every private/generated declaration is included; no ownaxiom/unsafe/partial/implemented_by, and only propext/Classical.choice/Quot.sound occur transitively. NewmanTheorem itself owns3 compiled declarations. Native output and exact printed type/axioms are retained, not replaced by a status label.

The actual native loader has6079 modules, with5970 exact inherited source/main pairs and109 actual new objects including the test. All43494 original/copied source, old cache/compiler and control hashes stayed fixed. New regular artifacts were118720896bytes at the completed audit, safely below1GiB; the final report/manifest add only metadata. A complete private overlay prevents partial namespace or author-target fallback. Every source was compiled from a private byte-identical copy into an initially absent main object; old objects and companions are read-only links.

## Reuse and acceptance boundaries

The old6177 bank and74 formal reference objects supplied by contractible_enclosing_core were reused read-only, not recompiled. All74 reused reference mains and their source hashes were independently compared to the newly accepted distinct core-peer outputs and are byte-identical; see prior-reference74-independent-content-match.json. The overlay continues to point to the original monitored physical objects, with that exact accepted content match recorded. No DeepSeek mixed/development cache is used. This build does not redo the old library's semantic/all-owned census or claim L3/full-library acceptance.

This was a reference build, not an independent semantic review of all15623+ external proof lines. Actual source/main identity, whole-source compilation, native complete safety/axioms and the required original consumer type were checked. The prior guesses of4708 missing modules were not treated as impossibility evidence; locating actual caches and using the correct import graph sufficed.

## Downstream use

Import from the complete prefix listed in README/environment and call `relative_newman_at (Cᶜ : Set M) 4 1 2` in the actual original DS005 consumer. The subtype MetricSpace is sufficient for this reference theorem; the rest of that consumer's geometric/connectivity/source/protected-set hypotheses remain its responsibility. The API checks add no full engulfing theorem or compact-support conclusion. Root/peer acceptance of the final DS005 source and its actual nonidentity calibration is a separate gate.

No source/cache/Git mutation, public push, LLM call or shared-library download occurred. No theorem weakening, assumed Newman certificate or source patch was needed.
