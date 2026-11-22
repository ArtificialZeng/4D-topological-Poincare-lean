# A2 and SmoothStage — complete at their frozen targets, 2026-11-18

`Poincare4D.ParentCollarLead.smoothStageTarget_holds_nov18 : SmoothStageLead.smoothStageTarget`
now supplies actual smooth stages for every existing LevelTree and stage index. There is no geometric hypothesis on this theorem.

The codex-4 proof separates the local-interior core from the strict cone annulus by pairing a genuine open annular image with the negative-depth fixed-normal column that approaches the core. Noncore injectivity separates those images. The new assembly applies the accepted outside-gamma theorem (`901be93048`) and actual cone/local theorem (`8adebcac49`) to supply the last injection case. The certified parent collar follows from `PCTSFinal` (`ae976a1bd1`), and `SBA5R4Close3` (`8ddcc30c99`) produces SmoothStage.

The official build `build/Nov18SmoothStageClosed-001.json` exited 0. The four exported theorems list exactly `propext`, `Classical.choice`, and `Quot.sound`. The upstream codex-4 audit checked 16 declarations and passed. Source/receipt/log/object hashes were checked in the author worktrees. The first import probe disclosed one missing A5 supplier (`SSRimRounding`); the next used its existing pinned object. No supplier was rebuilt or replaced.

B7a still needs the smoothness and rank of the specific `into Q a m` map into the given ambient-stage atlas; the separate existence of some child-stage atlas does not furnish that compatibility. The original Freedman theorem remains incomplete.
