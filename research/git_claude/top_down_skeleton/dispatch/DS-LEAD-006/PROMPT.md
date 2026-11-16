# DS-LEAD-006: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-006-finite-incidence` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/FiniteIncidence.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the
import or the names. You may add helper lemmas ABOVE the theorem inside the namespace.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/FiniteIncidence.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer):
IMMEDIATELY copy the file to `source/FiniteIncidence.lean` and run `python3 environment/build.py FiniteIncidence` (must print
`exit_code=0`). Then write `HANDOFF.md` with one line: DONE or FAILED, and the last error if FAILED.

The record to build (already imported, do not redefine):
```
structure FiniteIntersections (F : ImmersedSurface M f) (G : ImmersedSurface M g) where
  count : ℕ
  first : Fin count → A
  second : Fin count → B
  transverse : ∀ i, TransverseAt F G (first i) (second i)
  complete : ∀ a b, f a = g b ↔ ∃! i, first i = a ∧ second i = b
```
Facts checked by the lead in this environment: `Set.Finite.fintype : s.Finite → Fintype ↑s` and `Fintype.equivFin` exist.

Proof plan (follow it):
1. `classical`
2. `haveI : Fintype {p : A × B | f p.1 = g p.2} := hfin.fintype`
3. `let e := Fintype.equivFin {p : A × B | f p.1 = g p.2}`   (an equivalence between the incidence subtype and `Fin (Fintype.card _)`)
4. `refine ⟨{ count := Fintype.card {p : A × B | f p.1 = g p.2}, first := fun i => (e.symm i).1.1, second := fun i => (e.symm i).1.2,
   transverse := ?_, complete := ?_ }⟩`
5. `transverse`: `intro i; exact htr _ _ (e.symm i).2`
6. `complete`: `intro a b; constructor`
   - forward: `intro h; refine ⟨e ⟨(a, b), h⟩, ?_, ?_⟩`; the first goal is `simp`; for uniqueness `intro i hi`, then
     `apply e.symm.injective`, `apply Subtype.ext`, `apply Prod.ext` and close both goals with `simp [hi.1]`, `simp [hi.2]`
     (or `simpa using hi.1`, `simpa using hi.2`);
   - backward: `rintro ⟨i, ⟨h1, h2⟩, -⟩`, then `have h := (e.symm i).2`, `rw [← h1, ← h2]`, `exact h`
     (if `h` is stated with set-membership, use `simpa using h` or `exact h`).
If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
