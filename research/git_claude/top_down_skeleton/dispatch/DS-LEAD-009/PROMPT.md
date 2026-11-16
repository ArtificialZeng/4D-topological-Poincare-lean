# DS-LEAD-009: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-009-birth-nondegenerate` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/BirthNondegenerate.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the imports or the
names. You may add helper lemmas ABOVE the theorem inside the namespace. The target is a `def … : Prop`; start with `unfold <its name>` or `intro`.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/BirthNondegenerate.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer): IMMEDIATELY
copy the file to `source/BirthNondegenerate.lean` and run `python3 environment/build.py BirthNondegenerate` (must print `exit_code=0`). Then write `HANDOFF.md` with one
line: DONE or FAILED, and the last error if FAILED.

Statement: `WBirthNondegenerate : ∀ r, 0 < r → IsNondegenerateCriticalPointAt 𝓘(ℝ,E5) (birth (3*r^2)) (axis r) ∧ … (axis (-r))`.
Proof plan (hints from the worker who needs it; all named lemmas are in the imported modules `B2SBirthCore`, `B2SBirthHessian`, `B2SBirthIndex`,
`B2SBirthPatch` — open them with `#check` first):
1. `intro r hr; constructor` and treat `axis r`, `axis (-r)` the same way.
2. Use `birth_critical_exact` (the critical points of `birth (3*r^2)` are exactly `axis r` and `axis (-r)`) and `birth_second` /
   `birth_hessian` (the second derivative as an explicit bilinear form), then `isNondegenerateCriticalPointAt_model_iff` (search its exact
   name and statement with `#check`; it reduces nondegeneracy on the model space to the injectivity/kernel of the Hessian map).
3. Evaluate the Hessian-map equality on the basis vectors `Pi.single i 1`: the coefficients are `6r, -2, -2, 2, 2` at `axis r` and
   `-6r, -2, -2, 2, 2` at `axis (-r)`, all nonzero since `r > 0`. Do not infer nondegeneracy from the index lemmas.

If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
