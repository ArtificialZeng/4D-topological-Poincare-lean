# H1 I3, actual finite side homotopies, 2026-11-18

Human resumed the no-sorry Freedman project with coordinated Codex CLI workers. This is the first bounded I3 leaf from the lead's 2026-11-16 restart queue §5. Your exclusive new scope is /Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i3_finite_deformation, author base 8ddcc30c99673ad9fc1385a0d56bf70697d67862. Integration math baseline 45bfc863c0 and accepted round 15 1cca3d4883. Statement provider agent/claude-q 7c7bcc5a95a80667ee79296a9734d604c56aa091, H1HandleTargetR2. Preflight import probe passed in the existing official Lean 4.35 environment. Preserve all prior files and Git state. Write only inside this scope, no Git mutations, no push, no other agents or network, no environment revision or upstream rebuild.

First write ACK-20261118.md with your scope, base SHA and exact target. Then prove the first real controlled homotopy producer for Freedman 1982 §10, p.441, research/sources/freedman1982.txt lines 3501–3509. Its data feeds the relative transverse homotopy in I3b for `i3GeometryW` (consumer `improveTarget_two_of_W`). Let R be the original OriginalRealization U, m h : ℕ, a finite type ι, s : ι → Side, p q : ι → W U and γ : ∀ i, Path (p i) (q i). Hypotheses: both endpoints lie in their selected side and ∀ i t, R.inputs.level (m+1) < R.function (γ i t). Write a proved theorem `finite_original_side_homotopies_in_band` with conclusion:
```lean
∃ b : ℕ, h ≤ b ∧
  ∃ δ : ∀ i, Path (p i) (q i), ∃ Δ : ∀ i, (γ i).Homotopy (δ i),
    (∀ i t, δ i t ∈ sideSet U (s i)) ∧
    (∀ i z, Δ i z ∈ H1.band R m b) ∧
    (∀ i z, Δ i z = match s i with
      | .bottom => R.bottom_deformation (z.1, γ i z.2)
      | .top => R.top_deformation (z.1, γ i z.2))
```
Here b is one shared upper level, and the finite family may be empty. Use `R.control m` for strict exclusion of `R.exhaustion m`, with source exclusion via `R.exhaustion_eq`. Build the fixed-endpoints path homotopies of the chosen deformation, including the side condition on the terminal paths. Bound the finite union of compact square images using exhaustion cofinality, then enlarge one level for a strict upper bound. Use Mathlib's Path.Homotopy and HomotopyRel.eq_fst. The proved finite *path* bound in accepted H1I2R3GenericBand is a source reference only; do not import the active H1 I2 worker scope or reprove the whole path network. Do not assume smoothness/embedding, which is a later problem, or injectivity of the entire square: the vertical source edges are collapsed.

Probe first with `python3 dev/probe/run.py dev/probe/<name>.lean`, then official compile `python3 environment/build.py <new-module>` (240 s, 8 GiB, 8M maxHeartbeats, ≤3 official strikes per new module). Preserve every attempt and report. Add an audit for the exact target and #print axioms. Only standard propext, Classical.choice, Quot.sound; no sorry/admit/sorryAx, new axioms, unsafe or concealed geometric inputs. No proof of smooth relative I3b, finite exchanges or i3GeometryW is implied. REPORT-20261118.md should give exact theorem, official receipt, audit and remaining dependency. This continuation is bounded at 40 minutes.
