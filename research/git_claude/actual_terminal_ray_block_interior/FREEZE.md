# Freeze — CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms.
- Hashes: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Imports: root's sealed `TerminalShadowSmoothMain` (`7f21f0039`) and the canonical
  `Poincare4D.FinitePhysicalInteriorCover`. There are no new definitions.

## The target `terminalRayBlockInteriorTarget`

It has NO interior, location or chart premise; the only hypotheses are bounds on the times.

1. **The EXACT contract law.** For all `n`, `sign`, `k`, `z : loopCircle` and `0 < t < 1`:
   `homotopyFun sign (symm t, ExplicitFiniteGeneratorTubes.coreCircle sign k z) ∉ FiniteKinkBoundary.boundarySet sign`.
2. The same law for EVERY `t < 1`, including `t = 0`, the core.
3. **Sharpness.** At `t = 1` the point IS in `boundarySet`.
4. **Exact physical radii** of root's actual representatives:
   - `min ‖(localPhysicalRay negative s t).1‖ ‖(localPhysicalRay negative s t).2‖ = t * normalRadius`;
   - `‖(outsidePhysicalRay negative k s t).2‖ = t * normalRadius`;
   - `‖(outsidePhysicalRay negative k s t).1‖ < outerRadius n`.
5. **Both half representatives** `localInclusion (localRayPoint ..)` and `outsideInclusion (outsideRayPoint ..)` are
   in `boundarySet` iff `t = 1`.
6. **Canonical chart coordinates** `∃ i p, chartMap sign i p = …` for every `t < 1`.
7. **SAME original Stage.**
   - `actualRay T N (originalCircle T N i z, t) = stageBlock T N N le_rfl i.1 (chartMap (T.sign N i.1) c p)` for
     some canonical `c`, `p`, for every `t < 1`;
   - the same for every point of `shadow T N (originalCircle T N i) r s` when `r, s < 1`.

**NOT claimed:** compact parameter / chart refinement (root's consumer), changed `C_j` arcs, localization, framing,
Whitney, DET. The original theorem is OPEN.
