# CL-003-LEVELLOOPPARAM author receipt

- Terminal: `Poincare4D.BingShrinking.Whitehead.exists_levelLoop_param :
  ∃ γ : ContinuousMap Real.Angle (Real.Angle × ℂ), Function.Injective γ ∧ Set.range γ = levelLoop`.
- Source: `research/git_claude/shrinking/LevelLoopParam.lean` (819 lines), sha256
  `0f9074a5554c02ada756f8faaf78a0a99a28cb07f279461d837c75c1b4562d68`; imports only `LevelLoop`
  (sha256 `dd2f122a…ea8ed`, unchanged, checked by the helper).
- Command: `python3 /Users/zeng/Lean4D-worktrees/codex/coord/dispatch/claude-level-tube/compile-author.py`
  (official Lean 4.35.0, packet `environment.json`); receipt `run-01.json`, log `run-01.log`: exit 0, 5.5 s.
  The log contains `#print axioms exists_levelLoop_param`: `[propext, Classical.choice, Quot.sound]`.
- Construction: the packet's twelve-piece traversal from `(1/8, lq)`, affine pieces `P1 … P12` on `[j-1, j]`,
  continuous chain `gL` (pasting with `continuous_if_le`, eleven endpoint identities including both `±π` seams and
  `P12 12 = P1 0`), `γL = AddCircle.liftIco (2π) 0 (u ↦ gL (6u/π))`. Range: `gL_image : gL '' Ico 0 12 = levelLoop`
  (every point of each of the twelve original pieces is hit). Injectivity: explicit left inverse `hInv`
  (`hInv_gL : ∀ σ ∈ Ico 0 12, hInv (gL σ) = σ`).
- No replacement curve, assumed parametrization, sorry or custom axiom. The four pinned inputs were not edited.
- Not claimed: tube width, frames, threading disks, Cantor iteration, the CH design (as stated in the packet).
  The object `LevelLoopParam.olean` is retained locally in this directory and not committed.
