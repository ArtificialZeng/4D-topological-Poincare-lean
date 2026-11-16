# DS-LEAD-008: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-008-flat-cutoff` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/FlatCutoff.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the imports or the
names. You may add helper lemmas ABOVE the theorem inside the namespace. The target is a `def … : Prop`; start with `unfold <its name>` or `intro`.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/FlatCutoff.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer): IMMEDIATELY
copy the file to `source/FlatCutoff.lean` and run `python3 environment/build.py FlatCutoff` (must print `exit_code=0`). Then write `HANDOFF.md` with one
line: DONE or FAILED, and the last error if FAILED.

Statement: `WFlatCutoff : ∀ V : Set E5, IsOpen V → (0:E5) ∈ V → ∃ (χ : E5 → ℝ) (O K : Set E5), ContDiff ℝ ∞ χ ∧ IsOpen O ∧ (0:E5) ∈ O ∧
IsCompact K ∧ K ⊆ V ∧ EqOn χ 1 O ∧ EqOn χ 0 Kᶜ` (a smooth cutoff equal to `1` near `0` and `0` off a compact subset of `V`).
Proof plan (hints from the worker who needs it):
1. `intro V hV h0`. Get a smooth bump `b` with compact support inside `V` and `b 0 = 1`: Mathlib's `exists_contDiff_tsupport_subset`
   (check its exact statement with `#check`; it gives `f` with `tsupport f ⊆ s`, `HasCompactSupport f`, `ContDiff ℝ ∞ f`, `range f ⊆ Icc 0 1`,
   `f x = 1` from `s ∈ 𝓝 x`; use `hV.mem_nhds h0`).
2. `χ := fun x => Real.smoothTransition (4 * b x - 2)` (smooth: `Real.smoothTransition.contDiff.comp`), `O := {x | 3/4 < b x}` (open by
   continuity; contains `0` since `b 0 = 1`), `K := tsupport b` (compact, inside `V`).
3. On `O`: `4 * b x - 2 > 1`, so `Real.smoothTransition … = 1` (`Real.smoothTransition.one_of_one_le`). Off `K`: `b x = 0`
   (`image_eq_zero_of_notMem_tsupport` or `notMem_tsupport_iff_eventuallyEq`), so the argument is `-2 ≤ 0` and the value is `0`
   (`Real.smoothTransition.zero_of_nonpos`).

If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
