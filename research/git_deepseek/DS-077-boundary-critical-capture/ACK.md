# DS-077 ACK

Task: integration `2524a604`, `coord/dispatch/deepseek-boundary-critical-capture/`.  Owner: DeepSeek
Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.  NEW exclusive scope
`research/git_deepseek/DS-077-boundary-critical-capture/`, module `BoundaryCriticalCapture.lean`.
DS076 (`ba70f91b`) is retained; root `ActualJointPatch` (`5f67fa59`) and Codex on-support regularity
(`fa28cc10`) are not redone.

Obligation, three checkpoints:
1. boundary critical-end capture: for `hc : c ∈ Icc u v`, every original critical point of `f₀` (resp.
   `f₁`) at value `c` maps into `allKernels A` under `bottom U` (resp. `top U`), via the literal
   `BottomAt`/`TopAt` index, `F.bottom/top.center`, `χ.map_zero`, the original `closedHandle` at zero and
   time `0` inside `parameterKernel`;
2. for bottom/top points outside `allKernels A`, the derivative of `jointFunction A (bottom U ·, s)`
   (resp. top) equals that of `g ∘ bottom U` (resp. `g ∘ top`) on the ORIGINAL `E4` model, for every real
   `s`, by pulling the spatial off-support neighbourhood back through the continuous end maps;
3. given an actual isolated band for `f₀`/`f₁`, the explicit original baseline end identity
   `hend : ∀ x, g (bottom U x) = f₀ x` (top analog), and the same global moving strip as DS076, derive
   off-support boundary noncriticality by CP1 contradicting `x ∉ allKernels A` (never from a false strip
   contradiction).

Official Lean 4.35 compile, std3 audit, commit and handoff; no account/model/permission changes.
