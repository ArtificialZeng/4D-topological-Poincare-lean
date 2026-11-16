# DS-LEAD-010 (second attempt): fill ONE proof — use the exponential formula below, not tanh

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-010-birth-orbit` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.
File to complete: `dev/probe/BirthOrbit.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement or the names.
Compile: `python3 dev/probe/run.py dev/probe/BirthOrbit.lean` (prints `exit=0` on success). At most 14 compiles. Do not explore: follow the plan.
When it compiles with `exit=0` and `#print axioms` shows only `propext`, `Classical.choice`, `Quot.sound`: IMMEDIATELY copy the file to
`source/BirthOrbit.lean`, run `python3 environment/build.py BirthOrbit` (must print `exit_code=0`), and write `HANDOFF.md` with one line DONE.

Definitions (already imported): `E5 := Fin 5 → ℝ`; `axis s : E5 := fun i => if i = 0 then s else 0`;
`birthVector s x : E5 := fun i => if i = 0 then s - 3 * x 0 ^ 2 else if i = 1 ∨ i = 2 then 2 * x i else -2 * x i`.
Statement: `∀ r, 0 < r → ∃ gamma : ℝ → E5, (∀ t, HasDerivAt gamma (birthVector (3*r^2) (gamma t)) t) ∧
Tendsto gamma atBot (nhds (axis (-r))) ∧ Tendsto gamma atTop (nhds (axis r))`.

Plan (your first attempt found that tanh lemmas are not available; these exp lemmas ARE: `Real.hasDerivAt_exp`, `HasDerivAt.div`,
`Real.tendsto_exp_atBot`, `Real.tendsto_exp_atTop`):
1. `intro r hr`. Let `g t := r * (1 - 2 / (Real.exp (6*r*t) + 1))` and `gamma t := axis (g t)`; `refine ⟨fun t => axis (r * (1 - 2 / (Real.exp (6*r*t) + 1))), ?_, ?_, ?_⟩`.
2. Scalar derivative lemma FIRST, as a separate `have` or helper lemma above the theorem:
   `hg : ∀ t, HasDerivAt g (3*r^2 - 3 * (g t)^2) t`. Proof: `have hE : HasDerivAt (fun t => Real.exp (6*r*t)) (Real.exp (6*r*t) * (6*r)) t`
   (`(Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (6*r))`, then `simpa`/`convert … using 1; ring`); the denominator
   `Real.exp (6*r*t) + 1 > 0` (`by positivity`); use `HasDerivAt.div (hasDerivAt_const t 2) (hE.add_const 1) (ne_of_gt …)`, `.const_sub`,
   `.const_mul r`, then `convert … using 1` and close the algebraic identity with `field_simp` then `ring`
   (identity: with `E = exp(6rt)`, `r * (2 * (E * (6r)) / (E+1)^2) = 3r² − 3 (r (1 − 2/(E+1)))²`).
3. Vector derivative: `rw [hasDerivAt_pi]`; `intro i`; `by_cases hi : i = 0`. For `i = 0`: `simp [axis, birthVector, hi]` reduces to `hg t`
   (use `simpa [axis, birthVector, hi] using hg t`). For `i ≠ 0`: both sides are `0` (`axis` is `0` off coordinate `0`, and `2 * 0 = 0`,
   `-2 * 0 = 0`): `simpa [axis, birthVector, hi] using hasDerivAt_const t (0:ℝ)` (split `by_cases h12 : i = 1 ∨ i = 2` if `simp` needs it).
4. Limits: `rw [tendsto_pi_nhds]`; `intro i`; `by_cases hi : i = 0`; for `i ≠ 0` it is `tendsto_const_nhds` after `simp [axis, hi]`. For `i = 0`:
   at `+∞`: `Real.exp (6*r*t) → +∞` (`Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))`), so `2 / (E + 1) → 0`
   (`Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right _ _ h)`), so `g → r * (1 - 0) = r`; at `−∞`: `E → 0`
   (`Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity))` — if the name differs use `Filter.Tendsto.const_mul_atBot`),
   so `2/(E+1) → 2/(0+1) = 2` (continuity: `Tendsto.div tendsto_const_nhds (h.add_const 1) (by norm_num)`), so `g → r * (1 - 2) = -r`.
   Finish each with `simpa [axis, hi] using …` or `convert … using 2 <;> ring`.
If a lemma name does not exist, `#check` it in a scratch file and adapt; keep the statement.
