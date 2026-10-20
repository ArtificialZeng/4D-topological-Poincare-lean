# DS104 — actual mixed-coordinate derivative injectivity

Task ID DS-104-MIXED-COORDINATE-DERIVATIVE. Owner DeepSeek, existing isolated worktree /Users/zeng/Lean4D-worktrees/deepseek-4, branch agent/deepseek-4. Exact exclusive NEW scope research/git_deepseek/DS-104-mixed-coordinate-derivative/. This is a smaller genuine component consumed by Codex's actual DS103 manifold immersion proof, not a claim that DS103 is complete. The two previous DS103 contexts are dead; both logs/cumulative call accounting remain, no math source from them exists. DS103 actual manifold/coordinate proof has transferred to Codex in separate research/git_codex/actual_prescribed_corner_immersion/. DO NOT prove/repeat it or read that active scope.

Prove exactly this normed-space mathematical lemma, in ONE math module MixedCoordinateDerivative.lean, namespace Poincare4D.MixedCoordinateDerivative:

```lean
import Mathlib.Analysis.Calculus.FDeriv.Prod
noncomputable section
set_option autoImplicit false
open Function
namespace Poincare4D.MixedCoordinateDerivative
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
theorem mixed_fderiv_injective (α : ℝ→E) (β : ℝ→F) (z : ℝ×ℝ)
    (hα : DifferentiableAt ℝ α z.1) (hβ : DifferentiableAt ℝ β z.2)
    (hαv : fderiv ℝ α z.1 (1:ℝ)≠0)
    (hβv : fderiv ℝ β z.2 (1:ℝ)≠0) :
    Injective (fderiv ℝ (fun w : ℝ×ℝ => (β w.2,α w.1)) z) := by
  -- actual proof
end Poincare4D.MixedCoordinateDerivative
```

You may add one small helper for the actual off-diagonal derivative formula if needed. No third math module/atlas/chart/Whitney/circle/normalframe theorem. No new derivative certificate, topological-injectivity-to-derivative implication, or weaker conclusion. E/F may be zero-dimensional only if premises have no witness; generic actual E2/E2 application supplies true nonzero velocities in Codex's consumer. This lemma does not itself prove those actual manifold velocities.

Proof route: hβ.hasFDerivAt composed with actual snd projection and hα.hasFDerivAt with actual fst projection, then product derivative. The actual mixed derivative evaluated at (u,v) is (v•fderiv β z.2 1, u•fderiv α z.1 1). The equality f(r)=r•f(1) for a real-source CLM follows by map_smul and real smul_eq_mul. Equality of two derivative images gives each coordinate difference scalar times a nonzero vector=0; smul_eq_zero gives coordinate equality; Prod.ext finishes. Use actual normed FDeriv, not manifold MFDeriv. A library API name uncertainty is resolved by compiling the source first; no pre-implementation API census.

FIRST tool call should create OWN source/build environment (you may copy the existing environment/build script within that SAME tool call) and write the actual proof draft immediately. First compile must follow that source write. Do not read the whole BRIEF repeatedly, make a plan-only/probe-only file, or read references before source exists. At most TWO narrow API reads, only after actual Lean compiler errors. Compile only OWN changed modules, no unchanged dependency rebuild. Preserve actual draft/error if blocked by step24 and make honest handoff; no40-step API-only loop. This smaller producer should fit a short actual Lean proof.

Use exact official4.35 compiler and existing DS102 environment: /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-102-prescribed-local-corner-patch/environment.json. Prefix only own objects and retain inherited paths; copy its successful build.py and adapt own cwd/purpose. Only Mathlib import above is needed. No prerequisite source edits, package/toolchain changes, Git/index/state/task writes or other worker launches.

After mathematical compile, own Audit.lean imports MixedCoordinateDerivative and Lean. Audit EVERY declaration owned by MixedCoordinateDerivative, including private/generated; standard propext/Classical.choice/Quot.sound only, reject ownaxiom/unsafe/partial/implementedBy/sorry. Record current successful math+Audit source-before/after hashes, actual argv/cwd/exit0/source_stable/observed finished_at/log_path/log_sha256 in final receipts. Finish REPORT.md, verification.json and READY_FOR_COMMIT.json. Manifest source_files must include ALL own Lean files; files must include successful final math+Audit logs+receipts, sources, environment/build script, report/verification; no objects/cache, .gitignore or unrelated files. Keep own .gitignore unignore !build/, !build/*.log,!build/*.json, plus objects/cache ignores, but exclude .gitignore from manifest. Root guarded host commits only after writer exits. Do not fabricate compilation/success/semanticacceptance.

This real consumer is Codex's exact DS103 H immersion theorem: for each z the actual chart-coordinate velocities supply the premises; mfderiv of normed identity model equals fderiv, then chart∘H chainrule yields dH injective. No global Whitney disk/framing/DET/move/cancellation/product/Poincare claim follows from this helper.
