# Bounded whole-boundary/integer loader diagnosis

SUCCESS: `ActualConsumerImports-002` actually compiled, exit0, with exactly:

```lean
import WholeBoundarySectionConsumers
import IntegerFramingConsumers
#check Nat
```

This is only a loader/import probe. The root target and all root mathematical sources were read-only and were NOT compiled here. No mathematical theorem was added.

## Usable environment

Use `RECOMMENDED_LEAN_PATH.txt`, prepending the root scope's own `objects` directory. It contains:

1. this probe scope's `integer_overlay`;
2. the unchanged successful C3 `actual_integer_framing_obstruction` LEAN_PATH;
3. only the ten Whole198-only module paths, appended in their original order.

The first Mathlib package is a sparse directory-alias view of the integer scope's already successful `actual_smooth_normal_frame_approximation/dependency_objects/Mathlib` bank. The only new module in that view is the already accepted canonical `Mathlib.LinearAlgebra.CrossProduct`, with ALL five existing auxiliary files. No existing module was overwritten. Unchanged directory subtrees remain directory symlinks, so native `.ir.sig` files and other auxiliary files remain available automatically. The overlay was created by listing only the root and required shallow path directories, not recursively scanning or copying the object bank. All writes are in this probe scope.

Exact working configuration: `environment/environment.json`. Source/object/success-receipt bindings for both actual consumers and CrossProduct are recorded in DIAGNOSIS.json. The base environment, added-file hashes and original Whole-only path list are in `environment/integer-overlay.json`. The compiler wrapper enforces 240 seconds and 5 GiB per probe.

## Findings and retained failures

The two successful supplier environments select different first Mathlib package roots. Whole198's canonical bank lacks NhdsSet, IsHomeomorphicTrivialBundle, PerfectlyNormal and Pullback. Integer170's bank contains all four, but lacks canonical CrossProduct. Lean chose the first package directory and did not search later roots to fill those missing submodules.

The old root v2 alias bank has the same RefinedDiscrTree `.olean`, `.ir`, `.olean.server`, `.olean.private` bytes as the successful bank, but omits its 176-byte `.ir.sig`. Both successful supplier trees retain that file. This is a concrete incomplete-native-auxiliary-layout difference consistent with the root's native external-symbol error. The experiment does NOT isolate it as the sole cause of that crash; the recommended environment avoids the lossy alias bank altogether.

The retained old three-import probes failed on IsHomeomorphicTrivialBundle and then PerfectlyNormal while adding only named missing modules. After root replaced the old Lens import with its actual whole-boundary consumer, the unmodified Whole198 environment still failed on NhdsSet (`ActualConsumerImports-001`). Thus removal of LensBoundaryFacts alone was insufficient. Reversing the base to Integer170 and supplying just CrossProduct produced the actual successful two-consumer probe. Old alias candidates and every failed receipt remain intact. No repeated identical failure loop was used.

No dependency recompilation, foreign configuration/source modification, Git write, GUI operation or model launch occurred. This finding supplies a usable loader environment; it does not claim that the root target or proof has passed.

## Root adoption after handoff

Root subsequently adopted the working environment and `WholeBoundaryIntegerTarget-008` exited 0. Its exact receipt and author commit are pinned in ROOT_ADOPTION.json. This is root-owned compilation evidence, separate from the import probe; no additional compilation was performed to seal this diagnostic.
