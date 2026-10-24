# ACK: CL-RESUME-FULL-LOCAL-ARC-FORMULA

- Contract: integration `7c07d4fa4`, `coord/lead/tasks/CL-RESUME-FULL-LOCAL-ARC-FORMULA/TASK.md`.
- Owner: Claude-Q, same session and model. It starts after my compact-chart piece cover (`235b98763`/`2f918fa16`), whose producer root has consumed. Exclusive NEW scope `research/git_claude/actual_full_local_arc_track_formula/`.
- No new model, no other author's scope, no push. Commits use `Claude proof engineer <claude@local.invalid>`.
- Not duplicated: Codex-4's positive time-zero cross-chart image cover, and Codex-3's same-sphere reflection enumeration.
- Plan: freeze the raw target first, then prove. For every original `T`, `w`, EVERY `τ ∈ Icc 0 (1/2)` (closed arc, endpoints included) and EVERY `t : I` (`t = 0` and `t = 1` included), set:
  - `s` = the parent port sign;
  - `L = lineMap (leftParameter s) (rightParameter s) (2τ)`;
  - `(σ, θ₁, θ₂) = BoundaryPeriodicLocal.localCoordinates s (L, 0, 0)`;
  - `ρ = (1 - t)/8`.
  Then `∃ p : LocalPatch s` with:
  - `thirdCoreTrack T w t ((circleCoordinate m).symm (τ : loopCircle)) = blockIn T 1 v (localInclusion (parent sign) j p)`;
  - `closedRealization s p = ((ρ + (1+t) max σ 0) • e^{iθ₁}, (ρ + (1+t) max (-σ) 0) • e^{iθ₂})`.
  There is no readout, realization or polar-form premise. BOTH signs are covered.
- Route (reusing my `CornerFormula`/`NegativeCorner` chain, with σ generic):
  1. Attach: `explicitAttach_core_eq_block`. Then the core circle via `periodicFamily_interval` and `closedPath = Path.trans`. For `τ ≤ 1/2`, including `τ = 1/2`, this is the FIRST half at `2τ`, i.e. `localBoundaryPoint` at `longitudinal (2τ) = L`.
  2. Polar map: `polarMap (σ, θ₁, θ₂)` has radii `(1/8 + max σ 0, 1/8 + max (-σ) 0)` and ARBITRARY circle phases.
  3. SDR: `homotopyFun_local`/`localHomotopy`/`homotopyAmbient C`. One generic-σ lemma, needing `|σ| ≤ gap = 1/8`, gives the coefficients `(2σ/(1/8+σ), 0)` or `(0, -2σ/(1/8-σ))`, and hence the displayed radii.
  4. The bound `|σ| ≤ 1/8` on the whole arc is proved for each sign from the ORIGINAL definitions.
  5. The negative sign is listed in three actual longitudinal pieces, `left L ≤ π/2`, `middle π/2 ≤ L ≤ 3π/2` and `right L ≥ 3π/2`, each with its actual `(σ, θ₁, θ₂)` from the original graph branches. The whole negative arc is NOT assumed to be the right corner.
- Not claimed: a full smooth immersion, a global cover, Whitney/DET, the original theorem.
