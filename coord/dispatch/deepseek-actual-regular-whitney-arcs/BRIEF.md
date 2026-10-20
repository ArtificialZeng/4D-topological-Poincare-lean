# DS098 — actual original two-sphere regular Whitney boundary pieces

Owner: DeepSeek, existing isolated `/Users/zeng/Lean4D-worktrees/deepseek-4`, branch `agent/deepseek-4`. Exclusive NEW writable scope `research/git_deepseek/DS-098-actual-regular-whitney-arcs/`. DS097 is author compiled at5b38e52b852f67a8653716ac98d76df46375c07a. Do not reprove signed pairing or edit any old task, Codex source, or Claude source. One mathematical module plus all-owned Audit suffices. No whole-project survey.

## Real consumer and exact dependencies

This strengthens the actual original DS094 geometric assembly, rather than adding a lemma about arbitrary already-chosen paths. It supplies the regular smooth source pieces needed before surface-switching corner rounding and Whitney disk production. Those later conclusions remain open.

1. `092c064dfbefb211c0269b308c12633e1794730e`: `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-094-actual-whitney-boundary-consumer/ActualWhitneyBoundaryConsumer.lean`, theorem `Poincare4D.WhitneyBoundaryArcs.exists_actual_parallel_whitney_boundary_arcs`. Read only this200-line source for exact original input telescope, finite meeting sets Fγ/Fδ, coordinate distinctness, and endpoint-only crossing proof.
2. `9f7be77ff9b1a74ef46e7488a734234c5141f065`: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_sphere_arcs_takeover/RegularSphereArcs.lean`, theorem `Poincare4D.RegularSphereArcsTakeover.exists_regular_smooth_sphere_arc_avoiding_finset`. Already proved, official435 source and all8-owned audit exit0. DO NOT redo stereographic projection, planar polynomial, smoothness, nonzero derivative, or sphere infinitude. Its objects bank is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_sphere_arcs_takeover/objects`.

Use DS094's EXACT original inputs and actual DS092 producer internally. No supplied a, finite meetings, desired arcs, or crossing certificate. New name `exists_actual_regular_parallel_whitney_boundary_arcs`, fresh namespace `Poincare4D.ActualRegularWhitneyBoundaryArcs`.

Exact output, with `E3 := EuclideanSpace ℝ (Fin 3)` (spell out if necessary):
```lean
∃ a : NormalBall r, ‖a.val‖ < ε ∧
 (∀ i u v (h : normalSlice O T a u = f i v),
   MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
 (∀ i, {q : CellBoundary 3 × CellBoundary 3 |
   normalSlice O T a q.1 = f i q.2}.Finite) ∧
 (∀ i, (Set.range (normalSlice O T a) ∩ Set.range (f i)).Finite) ∧
 (∀ i (p q : CellBoundary 3 × CellBoundary 3),
   normalSlice O T a p.1 = f i p.2 →
   normalSlice O T a q.1 = f i q.2 → p ≠ q →
   ∃ Γ Δ : ℝ → CellBoundary 3,
     Γ 0 = p.1 ∧ Γ 1 = q.1 ∧ Δ 0 = p.2 ∧ Δ 1 = q.2 ∧
     Function.Injective Γ ∧ Function.Injective Δ ∧
     ContDiff ℝ ∞ (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) ∧
     ContDiff ℝ ∞ (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) ∧
     (∀ t : ℝ, deriv (fun t => (Γ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
     (∀ t : ℝ, deriv (fun t => (Δ t : EuclideanSpace ℝ (Fin 3))) t ≠ 0) ∧
     (∀ s t : unitInterval,
       normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) ↔
         ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))))
```

## Short proof route

Keep DS094 original a/htrans/hfinParam/hfinPoint, hp1/hp2 and Fγ/Fδ construction. Call the new regular sphere theorem TWICE on those literal forbidden sets, taking Γ/Δ globally. Preserve all returned endpoint/smooth/regular data. Adapt its crossing argument only: avoidance now takes `(s:ℝ)` and `s.property : (s:ℝ)∈Icc0 1`. From `Γ(s:ℝ)=p.1=Γ0`, injectivity gives `(s:ℝ)=0`; `Subtype.ext` gives s=0. Analogous at1. Reverse directions rewrite the four explicit real endpoint equations. The previous Path theorem alone cannot prove smoothness; do not select its paths and add desired properties as hypotheses.

No need to redo DS095 quotient-circle construction. Its generic existing theorem can later consume interval restrictions of these curves. Full smooth loop at corners, nullhomotopy, locally flat/framed disks, moves, actual orientation signs/algebraic zero, cancellation, DET and Poincare are NOT conclusions here.

## Actual build and handoff

Use official4.35 environment `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-095-actual-whitney-circle/environment.json`. Prepend your NEW objects then the Codex regular sphere objects bank to its existing LEAN_PATH; retain all current original reference banks. Import `ActualWhitneyBoundaryConsumer` and `RegularSphereArcs`. Reuse DS097 build.py/audit pattern rather than environment inventory. Write source early, compile the main theorem, all-owned std3/safety Audit. No unchanged-library rebuild. Source/receipts/logs must match.

Create local .gitignore with objects/cache excluded and build/*.log/build/*.json allowed, but DO NOT LIST .gitignore in READY_FOR_COMMIT.files: trusted host manifest accepts code/document/log suffixes only. Manifest MUST contain actual build.command, cwd, exit_code0, finished_at, log_path, log_sha256, all changed .lean hashes, exact relative file list and next_step. No Git/index mutation by worker. No sorry/admit/unsafe/partial/custom axioms, no hidden strengthened premise. Stop after actual main+Audit+manifest; author candidate immediately usable, review is a separate milestone.
