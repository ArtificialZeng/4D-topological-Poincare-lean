Source-interface analysis snapshot 2026-10-22T03:06:34.054918+00:00
Source SHA256 17779651e01970958455400de312ec86355937cfc8d3b991f7dd6965f07b5621
NOT a newly Lean-checked lemma; Claude must independently verify.

# Actual free-face isotopy: next producer diagnosis

Status: interim source-interface finding, 2026-10-22. Read-only analysis of W11; no Lean source edits, no builds, no Git, no model launches. The original `fullTubeCorrectionTarget` remains OPEN. The following obstruction concerns a proposed method, not that original existential theorem. Further producer obligations will be appended in this same exclusive report.

## Immediate finding for W11

Do not project the entire suspension family `E_t` through the already produced above-critical regular band `B` for all `t ∈ [0,1]`. The initial free face is not contained in `g > c`.

Write `ε = (A.qI p).ε = A.b/4`, `r = (A.qI p).r`, `δ = (A.qI p).δ`, and `χ = (A.DI p).χ = (indexTwoChart F p hk2).χ`. For a free-face point `(x,y)` with `‖x‖ = ‖y‖ = 1`, W11's actual formula is

`m₀ = recombine (sqrt(2ε+r²) • x) (sqrt(smoothCap ε r δ (2ε+r²)) • y)`.

By the literal definition, `smoothCap ε r δ (2ε+r²) = r²` (the coefficient of `smoothTransition` is zero). The Morse normal-form formula therefore gives

`g (χ m₀) = c + (r² − (2ε+r²))/2 = c − ε = c − A.b/4 < c`.

This is an exact algebraic consequence of the source definitions, not a numerical experiment or a separately compiled new lemma. CP1 supplies membership in the actual chart ball. Since a suspension path starts at identity, its initial rim has this height. The target explicitly requires `Icc lo hi ⊆ Ioo c c₃`, so its existing regular-band value/flow-to-level laws cannot be applied there. Smooth complete `B.flow` is defined on all points, but the formula `flow x (g x − s)` is not proved to land at level `s` outside the band.

Source anchors:

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_free_face_tube_correction/source/TubeCorrectionTarget.lean:57`: `freeFaceModel`; lines 188 onward retain existential `A,S,E,e,a,B,ψ,H` and the above-critical band.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Attachment/ModelCell.lean:2728`: literal `smoothCap`; line 679: `morseNormalForm_split`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_joint_rounding_contract/ActualJointRoundingContract.lean:19`: actual ratios `ε=b/4`, `r=sqrt b/2`, `δ=b/20`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_regular_level_smooth_transport/NativeSmoothRegularFlow.lean:47`: actual field/flow record; `value` only applies when both starting and target heights are in the regular band.

## Concrete producer direction under investigation

The original raw target is existential in `S` and `B`. It permits producing those fields with compatible local coordinate laws in this SAME original chart; it does not require proving a universal theorem about arbitrary independently chosen tubes. A promising stronger output is literal equality of the produced free-face image with `domeSubtube D₂ κ`, which would allow the level isotopy `K_t = id`. This equality is not yet proved.

For `a = ‖u‖² ∈ [0,2ε+r²]`, put `C(a)=smoothCap ε r δ a` and propose

`Q_t(u,y) = recombine u (sqrt((1−t) C(a) + t(a+2ε)) • y)`, `‖y‖=1`.

On the inner rounding region this is precisely the zero set of the normalized model family. Its endpoint keeps the negative coordinate and positive direction, and lies at `g=c+ε`. A band field with local coordinate value `(0,−v/‖v‖²)` has `dg(V)=-1`; its upward flow from `c+ε` to `s=c+R²/2` would send the endpoint to `χ(recombine u (sqrt(a+R²) • y))`, the intended original belt-tube formula. The same-chart type/coordinate and field-patching obligations are still being checked.

The cutoff boundary is a real obligation. Actual ratios give `r²=ε=b/4`, `a≤3b/4`, and candidate `‖Q_t‖²≤2b`, with equality at `t=1`, `a=3b/4`. The existing numerical construction locally sets `R₀=sqrt(2b)` (`UniformClusterRounding.lean:43`, with the square identity at line 55). Thus the candidate touches the inner cutoff boundary exactly at the terminal rim; it does not lie in the strictly smaller open ball. Further, the exported `exists_roundingData_with_scales` at line 208 does not retain that equality. A new producer must retain the actual stronger numerical witness or prove sufficient new bounds, and must prove the radial derivative formula at the cutoff seam before constructing an open positive-rate neighborhood. Do not replace these obligations with an assumed successful local flow, isotopy, or tube matching.

Numerical supplier: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/terminal_codex_wave_20261018/proper_joint_handles/resume-010/UniformClusterRounding.lean`.

Human certification of the original full Freedman theorem: NOT_REVIEWED. No framing/DET or full-theorem completion is claimed.
