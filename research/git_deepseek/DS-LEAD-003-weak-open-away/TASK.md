# DS-LEAD-003: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-003-weak-open-away` (relative to the worktree root where
you start). Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/WeakOpenAway.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the
statement, the definition, the import or the names. You may add helper lemmas ABOVE the theorem inside the namespace.

Compile (about 10–20 seconds): `python3 dev/probe/run.py dev/probe/WeakOpenAway.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or
fewer): IMMEDIATELY copy the file to `source/WeakOpenAway.lean` and run `python3 environment/build.py WeakOpenAway` (must
print `exit_code=0`). Then write `HANDOFF.md` with one line: DONE or FAILED, and the last error if FAILED.

Proof plan (follow it; `import Mathlib` is NOT available, the given import supplies what is needed):
1. `intro X Y _ _ e B he hopen` (the two instance binders are anonymous: use `_`).
2. Let `f : ↥Bᶜ → Y := fun x => e x.val`. It is an embedding:
   `have hf : IsEmbedding (fun x : ↥Bᶜ => e x.val) := he.comp IsEmbedding.subtypeVal`
   (if the name differs, try `Topology.IsEmbedding.subtypeVal` or `isEmbedding_subtypeVal`; check with `#check`).
3. Its range is `e '' Bᶜ`:
   `have hr : Set.range (fun x : ↥Bᶜ => e x.val) = e '' Bᶜ := by ext y; constructor; · rintro ⟨x, rfl⟩; exact ⟨x.val, x.2, rfl⟩; · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩`
   (write it on several lines).
4. It is an open embedding: `have ho : IsOpenEmbedding (fun x : ↥Bᶜ => e x.val) := ⟨hf, by rw [hr]; exact hopen⟩`
   (if the anonymous constructor fails, use `IsOpenEmbedding.mk` or `isOpenEmbedding_iff`; check with `#check`).
5. `exact ho.isOpenMap`.
If a name does not exist, use `#check` or `exact?` in a small scratch file under `dev/probe/`.
