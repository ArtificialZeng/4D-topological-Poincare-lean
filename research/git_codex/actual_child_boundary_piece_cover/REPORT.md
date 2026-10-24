# Original child boundary collar: finite smooth image cover

AUTHOR_IMPLEMENTATION_VERIFIED. Contract: integration `7a88add2b`, task
`CX-RESUME-CHILD-BOUNDARY-PIECE-COVER`. Target freeze commit `cfdd28a08`.
This is an actual new geometric producer, not a cover-preserving wrapper.

## Supplied theorem and exact scope

`Poincare4D.ActualChildBoundaryPieceCover.childBoundaryPieceCoverTarget_holds`
has exactly the frozen type `childBoundaryPieceCoverTarget`.
`childBoundaryPieceCover_raw` states its literal quantified conclusion.
For the original `T`, `hT`, `w`, they produce a uniform `η > 0`, `η < R`,
and a finite family `e i : ℂ → Incoming.ieSet T (parent w)` of globally
`ContMDiff IPlane JFour ∞` maps, with compact `K i`, covering every ORIGINAL
`truncC3Map T w (Sum.inl z)` with `R-η ≤ ‖z‖`. The source is the original
closed child disk. The atlas is exactly `lChartedSpace (ieFamily T (parent w))`.
No smoothness, chart, finite-cover, or containment witness is an input.

The whole boundary circle and a positive inward collar are covered, including
angles `0 = 1` and `1/2`, and all points at depth zero. In fact this proof does
not need the nonterminal assumption, though the frozen consumer retains it.

## Actual geometry and constructive proof

1. `outside_eq_child` identifies an outside representative with base
   `(R-d) • eArg τ` and normal coordinate zero with the ORIGINAL child-core
   summand, using `FiniteKinkCore.core_on_outerPiece` and `truncC3Map_inl`.
2. `cross_child_readout`, `junction_child_readout`, and `outside_child_readout`
   prove the exact equality in the SAME native `ieSet` at `q=(τ+i*d,0)` for
   the respective real depth-1↔2 chart, `d≥0` including zero. They use only
   the CHILD branches of the original chart definitions. None of the
   auxiliary parent collar branches is identified with `thirdCoreTrack`.
3. `chart_at_angle` supplies a true chart at every `τ∈[0,1]`: local crossing
   for `(0,1/2)`, outside seam for `(1/2,1)`, junctions at `0` and `1/2`, and
   the junction at zero after the exact period shift for `τ=1`.
4. `complexClamp` is a global smooth map into an open complex ball, equal to
   the identity on its half-radius closed ball. `local_piece` composes that
   clamp, the affine child plane and the actual `lChartDiffeo`. Its entire
   range remains in the true open chart source, proving GLOBAL smoothness.
5. Compactness of `[0,1]` supplies finitely many actual angular neighborhoods.
   `finite_width` takes a common positive radial width, and `polar_angle`
   represents every nonzero complex source point by an angle in `[0,1]`.
   The resulting finite pieces cover the entire original outer collar.

## Direct suppliers

- `claude/research/git_claude/actual_three_stage_smooth_atlas/source/`:
  `LocalArcCrossing.lean` (`crossChart_child`), `LocalArcCrossingAtlas.lean`
  (`lcData`, `centre_mem`), `JunctionChart.lean` (`jChart_child`),
  `SeamChart.lean` (`seamChart_child`, `child_base_mem`), `SeamAtlas.lean`.
- `claude/research/git_claude/actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean`:
  exact `FIndex`, `fSrc`, `fMap`, and `ieFamily`.
- `claude-q/research/git_claude/actual_c3_outside_time_zero/source/C3OutsideTimeZeroTarget.lean`:
  `outsideSeamIndex`, the old depth-1↔2 chart index.
- `claude-q/research/git_claude/actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean`:
  original `truncC3Map` and `truncC3Map_inl`.
- The smooth clamp method follows the existing scalar-clamp pattern in
  `actual_c3_negative_piece_cover`; this module proves the required complex
  clamp directly. No supplied cover is assumed.

The gate checks transitive use of the three original child chart equalities,
`truncC3Map_inl`, `lChartDiffeo_apply`, the new clamp smoothness theorem, and
`IsCompact.elim_finite_subcover`. It checks all declarations owned by the six
new modules, including generated/private declarations, standard axioms only,
no owned axiom/unsafe/partial/implementedBy, no unsafe producer dependency,
and the exact frozen producer type. Both the named producer and literal raw
conclusion discharge the frozen target. This is author verification, not
independent review or human semantic acceptance.

## Builds and bounded failures

Final source-bound receipts: Target002, Readout003, LocalPieces001, Core002,
Main001, Audit002. Every final module exits zero with zero warnings.
The official Lean 4.35.0 and pinned existing oleans were reused; no frozen
library was rebuilt. The watchdog limits each invocation to 240 seconds and
5 GiB RSS. `Readout` has local `maxHeartbeats=400000`; other modules use the
inherited builder ceiling of 8,000,000.

Target001 lacked an explicit outside-time-zero objects path; the exact path
was added before Target002. Readout001 hit the time watchdog. Readout002's
400k diagnostic identified overloaded old/incoming chart names causing the
elaborator to try the wrong depth; restricting the Incoming namespace fixed
it, and the final Readout003 contains no traces. Core001 had three ordinary
elaboration errors (substitution binder, sphere membership, real smul), fixed
in Core002. Audit001 passed; Audit002 additionally gives the literal raw
statement an explicit frozen-target consumer. Failed receipts and source
snapshots are retained, without committing huge diagnostic traces.

Environment descriptive metadata inherited stale old task labels; it was
corrected after Main001. `lean`, `LEAN_PATH`, and watchdog settings are
unchanged. Every receipt retains its immutable original environment snapshot;
verification checks that all final snapshots are operationally equivalent.

## Remaining genuine work

This closes the child OUTER COLLAR only. The arbitrary compact child-interior
cover is owned independently by Claude. To combine, take the interior compact
source disk of radius `R-η`, which lies strictly inside `R`; it and this collar
cover the whole child source. Original parent-cylinder/track coverage remains
root's separate task. No global original C3 smoothness or immersion, cap
genericity, Whitney/DET theorem, or topological Poincaré completion follows
from this milestone alone. The full theorem remains incomplete.
