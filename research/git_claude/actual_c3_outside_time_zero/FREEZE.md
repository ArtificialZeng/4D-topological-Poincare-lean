# Freeze — CL-RESUME-C3-OUTSIDE-TIME-ZERO

- `source/OutsideSeamTarget.lean`: built into `build/OutsideSeamTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. BOTH targets are committed BEFORE any proof.
- **Index.** `outsideSeamIndex T w = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨w, rfl⟩))))`. The compiler confirms it has type `FIndex T (T.children 1 w).1`. Its route is `FIndex → SIndex → LIndex → OSIndex → ChildOf`, so it is the OLD outside seam chart.
- **Box and parameter.** `outsideBox = {-1/64 < x.1 < 1/64, 1/2 < x.2 < 1}` with `x = (d, τ)`, and `seamQ x = (Complex.mk x.2 x.1, 0)`, i.e. `(τ + i d, 0)`.
- **`outsideSeamReadoutTarget`.** This is the contract's raw first target: `∃ hm`, the child clause for `d ≥ 0` (`∃ hz`, the original core at `(R - d) • eArg τ`), and the parent clause for `d ≤ 0` (`∃ h0 h1`, the original track at time `-d/normalRadius`, circle point `(circleCoordinate m).symm τ`).
- **`outsideSeamImmersionTarget`.** There is `g` with `g = lChartDiffeo outsideSeamIndex ∘ seamQ` on the box, `ContMDiffAt`/`MDifferentiableAt`/injective `mfderiv` at every box point, and BOTH original-piece equalities for the same `g`.
- No quantifier was weakened and no original track was replaced. The syntax is exactly as compiled.

## Re-freeze under a unique module name (defect found by me after the first freeze)

- **Defect.** The module name `OutsideSeamTarget` COLLIDES with the existing atlas-library module `OutsideSeamTarget` (`claude/…/actual_three_stage_smooth_atlas`, imported by `OutsideSeamAtlas`).
  - My objects directory is first on LEAN_PATH, so after `OutsideSeamTarget.olean` was built, every import of `TruncatedC3Incidence`/`IncomingAtlas` loaded MY module in place of the library one.
  - My module imports `TruncatedC3Incidence`, so this created an import cycle, and every probe was killed by the RSS watchdog (6.5 GB to 13 GB+). The probe runs `002`–`004`, the Bisect runs and the 12 GB diagnostic are all kept.
  - The cause was confirmed by moving the olean aside: the same import then peaked at 4.03 GB.
- **Repair.**
  - The source file is renamed `C3OutsideTimeZeroTarget.lean` with BYTE-IDENTICAL content, so the source sha256 is equal to `OutsideSeamTarget-001`'s (`df3518ed…`).
  - It is rebuilt as `build/C3OutsideTimeZeroTarget-001.json`: exit 0, zero warnings, std3.
  - The shadowing `objects/OutsideSeamTarget.olean` is removed; the old receipt is kept as history.
  - All new module names (`C3OutsideTimeZero*`) were checked unused on the whole LEAN_PATH.
- The frozen statements are unchanged.
