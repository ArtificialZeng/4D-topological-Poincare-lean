# DS-LEAD-010: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-010-birth-orbit` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/BirthOrbit.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the imports or the
names. You may add helper lemmas ABOVE the theorem inside the namespace. The target is a `def … : Prop`; start with `unfold <its name>` or `intro`.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/BirthOrbit.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer): IMMEDIATELY
copy the file to `source/BirthOrbit.lean` and run `python3 environment/build.py BirthOrbit` (must print `exit_code=0`). Then write `HANDOFF.md` with one
line: DONE or FAILED, and the last error if FAILED.

Statement: `WBirthOrbit : ∀ r, 0 < r → ∃ gamma : ℝ → E5, (∀ t, HasDerivAt gamma (birthVector (3*r^2) (gamma t)) t) ∧
Tendsto gamma atBot (nhds (axis (-r))) ∧ Tendsto gamma atTop (nhds (axis r))`.
Proof plan (hints from the worker who needs it):
1. `intro r hr`; candidate `gamma t := axis (r * Real.tanh (3 * r * t))` (read `axis` and `birthVector` in `B2SBirthCore`: `axis s` has first
   coordinate `s` and the others `0`; check with `#check`/`unfold` which sign `birthVector` has on the first coordinate — if the derivative
   comes out with the opposite sign, use `r * Real.tanh (-(3 * r * t))` or adjust, the limits must be `-r` at `-∞` and `r` at `+∞`).
2. Derivative coordinate by coordinate (`hasDerivAt_pi`): the first coordinate needs `Real.hasDerivAt_tanh` (derivative `1 - tanh²`; if the
   name differs search `tanh`), the others are constants `0`. Match with `birthVector (3*r^2) (axis s)`, whose first coordinate should be
   `3*r^2 - 3*s^2` up to sign and whose other coordinates vanish on the axis.
3. Limits: `Real.tendsto_tanh_atTop`, `Real.tendsto_tanh_atBot` (search the exact names), composed with `t ↦ 3*r*t` (tends to `±∞` since
   `r > 0`), then continuity of `axis` (`tendsto_pi_nhds`).
If the hyperbolic lemmas are not importable from this file's imports, add the needed `import Mathlib.…` line ABOVE the namespace (that is
the one allowed change to the header) and say so in `HANDOFF.md`.

If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
