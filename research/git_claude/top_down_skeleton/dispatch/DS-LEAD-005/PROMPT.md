# DS-LEAD-005: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-005-homotopy-equiv-pi1` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/HomotopyEquivPi1.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the
imports or the names. You may add helper lemmas ABOVE the theorem inside the namespace.

Compile (about 10 seconds): `python3 dev/probe/run.py dev/probe/HomotopyEquivPi1.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer):
IMMEDIATELY copy the file to `source/HomotopyEquivPi1.lean` and run `python3 environment/build.py HomotopyEquivPi1` (must print
`exit_code=0`). Then write `HANDOFF.md` with one line: DONE or FAILED, and the last error if FAILED.

Facts checked by the lead in this environment:
- `FundamentalGroup X x` is `CategoryTheory.End (FundamentalGroupoid.mk x)`; `End` is a STRUCTURE with constructor `End.of` and field
  `asHom`, and it has an `@[ext]` lemma (two endomorphisms are equal if their `asHom` are equal).
- `FundamentalGroup.map f x = (FundamentalGroupoid.map f).mapEnd _`, and `Functor.mapEnd` sends `a` to `.of (F.map a.asHom)`.
- `(FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).functor = FundamentalGroupoid.map e.toFun` holds by `rfl`.
- `CategoryTheory.Equivalence.fullyFaithfulFunctor`, `Functor.FullyFaithful.map_injective`, `Functor.FullyFaithful.preimage`,
  `Functor.FullyFaithful.map_preimage` exist.

Proof plan (follow it):
1. `have hF : (FundamentalGroupoid.map e.toFun).FullyFaithful := (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor`
2. `constructor`
3. Injective: `intro a b hab`; get `h1 : (FundamentalGroupoid.map e.toFun).map a.asHom = (FundamentalGroupoid.map e.toFun).map b.asHom`
   from `hab` (`congrArg CategoryTheory.End.asHom hab`, after `simp only [FundamentalGroup.map, CategoryTheory.Functor.mapEnd] at hab` or
   `change` if needed); then `exact CategoryTheory.End.ext (hF.map_injective h1)` (if the ext name differs, `ext; exact …`).
4. Surjective: `intro q`; `refine ⟨.of (hF.preimage q.asHom), ?_⟩`; then `ext` (or `apply CategoryTheory.End.ext`) and
   `simp [FundamentalGroup.map, CategoryTheory.Functor.mapEnd, hF.map_preimage]` (or `exact hF.map_preimage _`).
If a name does not exist, use `#check` in a small scratch file under `dev/probe/`.
