# Probe provenance (LB-2)

Every scratch run is archived in `build/probes/` (`NNN-<stem>.lean` snapshot taken BEFORE the run, plus `.log`). The
runner is `build/probes/probe.py`: the same `lean`, no receipts or objects, and a self-watchdog.
- Runs 001–008 used the LB-1 scope's `LEAN_PATH` and a 5 GiB limit. They were read-only API queries made before this
  scope existed, and their logs carry no scope line.
- After run 008 the runner was edited once. It now uses this scope's `LEAN_PATH` (env `e60082ab`) and an 8 GiB limit,
  and writes `### scope=…` as the first log line. The archived `probe.py` is the edited version.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | Q1 | 1 | printed `CommonCrossing`: only `deep` and `ends` laws, no level law; `collarLift`/`collarDrop` names unopened | — (query) |
| 002 | Q2 | 0 | printed `JointRoundings`, `RegularBand`: `b ≤ ρ`, `δ = b/4`, NO band regularity exported | led to the explicit `AdjacentGap (c₂ - η₂) c₂` premise |
| 003 | Q3 | 0 | printed the radial band target | — (query) |
| 004 | Q4 | 1 | `SmoothRegularFlow` fields (`value`, `ends`, `add`, `smooth`); DG `isOpen_range_of_isOpen_of_continuous_injective` works for manifolds WITH boundary under `HasInvarianceOfDomain E`; other names unqualified | — (query) |
| 005 | Q5 | 1 | `CappedCylinder ⊆ P × I`; `nativeModel` on `ℝ⁴ × ℝ¹` (no inner-product instance); `IsCriticalPointAt` | — (query) |
| 006 | Q6 | 1 | `boundary_eq_ends`, `interior_cell_avoids_ends`, `isInteriorPoint_iff`, `attachingRegion = {‖x‖ = 1}` | — (query) |
| 007 | Q7 | 0 | `AdjacentGap` (fields `lt`, `native`, `bottomEnd`, `topEnd`), `allCriticalValues` | — (query) |
| 008 | Q8 | 1 | `StandardPair.H2`, `H3`, `slab`, `Base`, `Pt`; `interiorParameters_lower_iff` | — (query) |
| 009 | T1 (= frozen `PairLowerBlockTarget`) | 0 | the frozen statement compiles, std3, before the official `-001` | — |
| 010 | M1 | 0 | the defining modules of the declarations the tools need (kept the tools' imports light) | — |
| 011 | Q9 | 1 | `cellSpace (.inl p) = StandardHandle k (5-k)`, `onFace ↔ ‖q.1‖ = 1`, `ClosedCell`; `Homeomorph.ofIsEmbedding` absent | used `IsEmbedding.toHomeomorph` |
| 012 | Q10 | 0 | `IsEmbedding.toHomeomorph`, `ContinuousOn.isOpen_inter_preimage`, compactness API | — |
| 013 | Tools | 1 | first tools draft: `SmoothRegularFlow` needs `IsManifold … P`; a membership coercion; `show` on a `let`; `Tendsto` unqualified; a deprecated name | added the instance, `show … from`, `simp only [r, …]`, `open Filter`, `mem_ofPred_eq` |
| 014 | Tools | 0 | first four tools; one unused simp argument (warning) | removed it |
| 015 | Tools | 1 | `exists_lower_collar` draft: two subtype-injectivity terms; ambiguous unification of the strip point; dependent `rw [e1, hΨ2]` | explicit `congrArg (fun z : S => …)`, the explicit point, `congrArg Subtype.val ((congrArg Ψlow e1).trans …)` |
| 016 | Tools | 0 | all tools, zero warnings | — |
| 017 | Q11 | 1 | `adjunctionLower_injective`; `continuous_adjunctionLower` not under `Manifold.Attachment` | — (query) |
| 018 | Q12 | 1 | `DifferentialGeometry.Topology.continuous_adjunctionLower` exists | — |
| 019 | LB2 (= generated `PairLowerBlock`) | 0 | the full LB-2 proof, first try, zero warnings, 4.96 GB | — |
| 020 | Gate (= `GatePairLowerBlock`) | 0 | the full all-owned gate, 4.97 GB | — |

**Official receipts** (`build/`), under environment `e60082ab`:
- `PairLowerBlockTarget-001`, `PairLowerBlockRaw-001`: exit 0, zero warnings (frozen, freeze `cbeb05a6a`).
- `Whole3RetainedTarget-001`: exit 0, zero warnings.
- `Whole3Retained-001`: **exit 1, KEPT as a failure record**. The renamed namespace hid `originalThreeHandleData_of_laws`
  and the other whole3 helpers, which live in `ActualMovedWholeThreeHandleProof`. The fix is one more asserted edit
  in `spec/gen_replay.py` (`open Poincare4D.ActualMovedWholeThreeHandleProof`).
- `Whole3Retained-002`: exit 0, zero warnings, 5.17 GB, 100 s.
- `PairLowerBlockTools-001`, `PairLowerBlock-001` (4.99 GB, 88 s), `PairLowerBlockRetains-001`, `GatePairLowerBlock-001`:
  exit 0, zero warnings.

Every final receipt's `source_sha256` equals the committed source.
