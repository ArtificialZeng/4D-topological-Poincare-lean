# DS-LEAD-007: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-007-radial-gap` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/RadialGap.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the imports or the
names. You may add helper lemmas ABOVE the theorem inside the namespace. The target is a `def … : Prop`; start with `unfold <its name>` or `intro`.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/RadialGap.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer): IMMEDIATELY
copy the file to `source/RadialGap.lean` and run `python3 environment/build.py RadialGap` (must print `exit_code=0`). Then write `HANDOFF.md` with one
line: DONE or FAILED, and the last error if FAILED.

Statement: `WFiniteRadialGap : ∀ (n : ℕ) (p q : Fin n → ℂ), (∀ i, ‖p i‖ ≠ ‖q i‖) → ∃ ε > 0, ∀ u v, (∀ i, dist (u i) (p i) < ε) →
(∀ i, dist (v i) (q i) < ε) → ∀ i, ‖u i‖ ≠ ‖v i‖`.
Proof plan:
1. `intro n p q h`, `classical`, `by_cases hn : n = 0`. If `n = 0`: `subst hn; exact ⟨1, one_pos, fun u v _ _ i => i.elim0⟩`.
2. Otherwise get a uniform gap: `obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i => |‖p i‖ - ‖q i‖|) ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩`;
   let `δ := |‖p i0‖ - ‖q i0‖|`; `δ > 0` by `abs_pos.mpr (sub_ne_zero.mpr (h i0))`; for every `i`, `δ ≤ |‖p i‖ - ‖q i‖|` by `hmin i (Finset.mem_univ i)`.
3. Take `ε := δ / 2`. For `u v` with the two closeness hypotheses and an index `i`, suppose `‖u i‖ = ‖v i‖`. Reverse triangle inequality:
   `abs_norm_sub_norm_le (u i) (p i) : |‖u i‖ - ‖p i‖| ≤ ‖u i - p i‖`, and `dist_eq_norm`. Then
   `|‖p i‖ - ‖q i‖| ≤ |‖p i‖ - ‖u i‖| + |‖v i‖ - ‖q i‖| < δ/2 + δ/2`, contradiction with `δ ≤ |‖p i‖ - ‖q i‖|` (`abs_sub_comm`, `abs_sub_le`, `linarith`).

If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
