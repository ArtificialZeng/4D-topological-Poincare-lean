# LEAD-CX-HOLE-M, follow-up 1 from the lead (2026-11-11)

Your handoff is read. Decision of the lead:

1. **M1 is ACCEPTED in the form you proved**: the common-strip identities on both arcs for all `r, n′` and on both
   hooks for `r ≤ 3`, plus the unrestricted constant-frame identities. That is all the design needs: the tube part
   of the ray parametrization only uses cross-section radii `≤ 2 + ε′` with `ε′ < 1`. The sentence "for all `r`" in
   the brief was the lead's error (it repeated an unchecked remark of a review); `HoleFibreObstruction` stays as the
   record of it. Do not spend more time on it.
2. **Rule for the rest of this task.** The milestones, formulas and names in the brief are GUIDANCE, not frozen
   statements. When a guidance statement turns out false or stronger than needed, replace it yourself by the
   weakest statement that still suffices for the frozen target, note the change in `REPORT.md`, and CONTINUE.
   Stop only if (a) a three-strikes rule applies, or (b) you have a concrete reason to believe the FROZEN target
   `idealHoleMTarget` itself is false, or (c) M4 and its audit are done. All boundaries of `TASK.md` stay in force.
3. **Continue now with M2, M3, M4** as in `TASK.md`. Advice:
   - Work in the October model coordinates of the LAST step of `p` (`p = q ++ [st]`, `placeOf p`, `placeChart q st`):
     there the tube of `p` is `tubeChart` of the gauged solid torus, the hole is that tube times `closedGap e`, the
     disk is `heightLift (θ e p)` of `spanMap '' truncDisk 2`, and `lift4 (placeOf p)` / `levelProd (placeChart q st)
     (Homeomorph.refl ℝ)` carries the whole picture into `Ambient` as an open embedding near the tube. Prove the cone
     structure there first (a statement about the October model and a height function with the properties of
     `IsDiskHeight`), then transport it.
   - The radial copies must be the `holeRay` lines exactly (ratio = radius on the cone over the two faces), because
     the classes of `HoleModRel` are defined by them. Everything else (the rays over the interior of the disk, the
     gauge away from the faces, the base) is yours to choose, as long as: rays are disjoint off the apex, the radius
     is continuous and proper near `H ∪ D`, the hole is `{radius ≤ q}` with `q` upper semicontinuous and `0 ≤ q`, and
     the source of the chart stays at ratios `< lam₁` on the directions through the faces.
   - For the last step use the pattern of the lead's module `IdealHoleE.lean` / the worker scope
     `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_hole_c` (read-only for you; it may still be
     in progress): an open set of singleton classes, `quotientChart_holds`, `coreProj`.
   - Deliver every milestone as officially compiled modules before starting the next, and keep `HANDOFF.md` current
     after each milestone (status PARTIAL with the last finished milestone), so that an interrupted run is usable.
