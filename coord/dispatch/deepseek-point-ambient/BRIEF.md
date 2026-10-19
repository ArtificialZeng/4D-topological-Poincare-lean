# DS-034 — finish the actual point-neighborhood ambient realization

Owner: existing DeepSeek author, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek. Start after DS033 full-source handoff ffd7a7ee. The previous Codex author has stopped with a resource error and its source is preserved in 141b40bdfce9c0e0bb0dc053fb4e83ca57401a5f. This transfers only the exact module below; no active source is overwritten, no duplicate worker is launched.

## Exact Lean target

Copy the exact theorem signature of `LashofPointAmbientExtension.exists_ambient_realization` from the fixed checkpoint, into your new namespace DS034. For a real finite-dimensional normed E of dimension four, k, an original open U, actual regular family g over Cube k × I, and x₀∈U, produce an actual open W around x₀ with W≤U and an actual parameter-preserving total homeomorphism K such that

    (K (p, g.eval ((0,0), ⟨x.val, hWU x.property⟩))).2
      = g.eval (p, ⟨x.val, hWU x.property⟩)

for every p and x:W. No ambient-extension certificate, whole-face normalization or target regularity is added as a premise. Theorem C is already proved and may be imported; do not prove it again. This target is normalized at the zero vertex only; later front normalization is a different consumer.

Source and provenance: Lashof Theorem C, existing proved CubeExtension.cubical_extension, plus compact-parameter common-neighborhood embedding. This is a constructive specialization, not a new global smoothing theorem. The upcoming consumer is the fixed EuclideanPointRestrictionLift.lean front-normalization and original regular disk→point fibration. Do not claim that consumer or S2 complete from this producer alone.

## Minimal fixed context (read-only)

Under /Users/zeng/Lean4D-worktrees/codex:
- research/git_codex/regular_disk_point_fibration/PointAmbientExtension.lean (draft, two errors; checkpoint141b40bd)
- same directory UniformPointEmbedding.lean (actual author exit0, build-uniform/run-003.json, standard three)
- same directory environment.json, compile.py, build/PointAmbientExtension-002.log
- research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean (actual base-change and RegularFamily.reparam APIs).
Only inspect the particular CubeExtension signature or direct Mathlib API needed by compiler errors. Do not read the project/history/whole library. Read EuclideanPointRestrictionLift only for the consumer signature if necessary.

## Concrete two-error guidance

1. IsLocalHomeomorph.fiber_of_prod is not an available name. `LashofRegularTimePasting.localHomeomorph_parameterPullback` and RegularFamily.reparam are available. Pull back the parameter to a singleton and conjugate by unit-product homeomorphisms to obtain the true spatial-slice local homeomorphism; or derive slice openness directly from the parameter-preserving total open map and combine with known slice injectivity. Prove the slice fact, never assume it or replace total regularity by joint continuity.
2. Final convert/congr uses Subtype.ext at the wrong expression. `hyx` is the equality of underlying source points. First package the corresponding equality in W or U, then rewrite the evaluations of g using that equality. Do not feed a point equality where an equality of g-values is expected. Preserve the arbitrary p,x conclusion and original W.

## Write/build boundary

Write only research/git_deepseek/DS-034-point-ambient/ and coord/handoffs/DS-034-POINT-AMBIENT-HANDOFF.md. Main module DS034PointAmbientExtension.lean, namespace DS034. Preserve the Codex draft byte-for-byte in its original location; use a new module with joint attribution to the checkpoint and your completion. Reuse UniformPointEmbedding's compiled object read-only (or an exact fixed input copy if needed).

Use official435 tool and inherited LEAN_PATH recorded in the checkpoint. Prepend OWN object directory; set OWN cwd, objects, logs and module root. Do NOT invoke its compile.py in place, which writes to the Codex directory: copy/adapt it inside your scope. Keep inherited object banks read-only. Capture exact successful command, final source SHA, exit code, terminal #print axioms and bounded failure log. Commit the full proof, then Git handoff. No unchanged-library rebuild/hash census.

Bound: at most 24 new compiles or 30 minutes, then report exact residual. Do not alter or resume the 256-round Goal, change accounts/permissions or use an overlapping worker. Stop at the producer; regular disk fibration remains the coordinator's next separate assembly task. Author-compiled candidates are usable immediately, independent review at the assembled geometric milestone.
