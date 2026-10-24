# ACK: CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE

- Contract: integration `ce600d2e7`, `coord/lead/tasks/CL-RESUME-ORIGINAL-TORUS-COMPACT-INCIDENCE/TASK.md`.
- Owner: Claude-Q, same session and model, branch `agent/claude-q`. It follows `a3867ede6`/`e293478bd`, which Codex-2 consumed. Exclusive NEW scope `research/git_claude/actual_original_torus_compact_incidence/`.
- No other scope, no new model, no push. Commits use `Claude proof engineer <claude@local.invalid>`.
- Not duplicated: Codex-4's protected smooth germ, Codex-3's controlled homotopy and relative immersion, and root's global extension (a CONSUMER, not a premise).
- Plan: freeze the exact raw target first, then prove. For `T`, `hT`, `w` with the native `lChartedSpace`/`lIsManifold`, set:
  - `c = ieMarkedChart T v hT j` (parent `v`, kink `j`);
  - `K = OriginalExpandedDisk T w` (the complex closed ball);
  - `z0 = (originalDiskGluing T w (originalHit T w) : ℂ)`;
  - `E = c '' {p | ‖p.1‖ = 1 ∧ ‖p.2‖ = 1}`, the WHOLE marked torus.

  To prove:
  - `IsCompact E` and `IsClosed E`;
  - for ANY `F : ℂ → ieSet T v` with `∀ x, F (originalDiskGluing T w x) = truncC3Map T w x`:
    - `∀ z ∈ K, F z ∈ E ↔ z = z0`;
    - the FULL `OriginalSingleTorusIncidence c u β (F ∘ ↑) (originalDiskGluing (originalHit))` with the original `crossingAngles` (parameter uniqueness, not only setwise);
    - for every open `V ∋ z0`: `IsCompact (K \ V)`, `IsOpen Eᶜ` and `MapsTo F (K \ V) Eᶜ`.
  - Both signs. No supplied incidence, compactness or avoidance conclusion.
- Route (existing suppliers only):
  - The torus lies in the marked chart source: it is inside `annulus (collarWidth/2)` (`markPE.source`), and `markFwd_wSrc` puts its image in the `lChartDiffeo` source. It is compact (product of spheres), and `c` is continuous on its source, so `E` is compact, hence closed (`T2Space`).
  - `originalDiskSourceTarget_holds` makes `originalDiskGluing` a quotient map, hence surjective. So any `F` with the gluing identity equals root's `f` (`originalDiskIncidenceTarget_holds`) on `K`, and the incidence and its parameter uniqueness transfer.
  - The compact-open controls follow from `isCompact_closedBall`, `E` closed, and the incidence.
- Not claimed: Whitney/DET, the full algebraic dual, the theorem.
