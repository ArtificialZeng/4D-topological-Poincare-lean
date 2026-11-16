# DS-LEAD-011: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-011-changes-trans` (relative to the worktree root where you start).
Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/ChangesTrans.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the statement, the imports or the
names. You may add helper lemmas ABOVE the theorem inside the namespace. The target is a `def … : Prop`; start with `unfold <its name>` or `intro`.

Compile (about 15 seconds): `python3 dev/probe/run.py dev/probe/ChangesTrans.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer): IMMEDIATELY
copy the file to `source/ChangesTrans.lean` and run `python3 environment/build.py ChangesTrans` (must print `exit_code=0`). Then write `HANDOFF.md` with one
line: DONE or FAILED, and the last error if FAILED.

Statement: `WChangesTrans D : ∀ S T R : MorseState D, Changes S T → Changes T R → Changes S R` (read the definitions of `MorseState` and
`Changes` in the imported `B2SStatements`/`B2SData`: `grep -n "structure Changes\|def Changes\|structure MorseState" ../../../../codex/research/git_codex/lead_h2_b2_spike/source/*.lean`
from this directory, or use `#print Changes` in a scratch file).
Proof plan (hints from the worker who needs it):
1. `intro S T R hST hTR`; destructure both (`obtain ⟨K₁, …⟩ := hST`, `obtain ⟨K₂, …⟩ := hTR`).
2. The witness support is the union `K₁ ∪ K₂` of the two compact supports (`IsCompact.union`); it stays inside `interior (carrier) \ N`
   (`Set.union_subset`).
3. Off `K₁ ∪ K₂` both changes are the identity: compose the exterior function identities and the exterior field identities
   (`fun x hx => (h₁ x (fun h => hx (Or.inl h))).trans (h₂ x (fun h => hx (Or.inr h)))`, adjusting the direction of the equalities).
Every field of `Changes` is explicit; fill them one by one with `refine ⟨K₁ ∪ K₂, ?_, ?_, …⟩`.

If a name does not exist or a goal looks different, use `#check` in a small scratch file under `dev/probe/` and adapt; keep the statement.
