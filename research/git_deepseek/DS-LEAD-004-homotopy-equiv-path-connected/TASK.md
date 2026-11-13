# DS-LEAD-004: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-004-homotopy-equiv-path-connected` (relative to the worktree root where
you start). Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/HomotopyEquivPathConnected.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the
statement, the imports or the names. You may add helper lemmas ABOVE the theorem inside the namespace.

Compile (about 10 seconds): `python3 dev/probe/run.py dev/probe/HomotopyEquivPathConnected.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound` (or fewer):
IMMEDIATELY copy the file to `source/HomotopyEquivPathConnected.lean` and run
`python3 environment/build.py HomotopyEquivPathConnected` (must print `exit_code=0`). Then write `HANDOFF.md` with one line: DONE or FAILED,
and the last error if FAILED.

Facts checked by the lead in this environment (exact signatures):
- `PathConnectedSpace.mk : Nonempty X → (∀ x y : X, Joined x y) → PathConnectedSpace X`
- `e.right_inv : (e.toFun.comp e.invFun).Homotopic (ContinuousMap.id Y)`, and `Homotopic f g` is by definition `Nonempty (f.Homotopy g)`,
  so `e.right_inv.some : (e.toFun.comp e.invFun).Homotopy (ContinuousMap.id Y)`.
- For `H : f.Homotopy g`, `H.evalAt y : Path (f y) (g y)` (name `ContinuousMap.Homotopy.evalAt`).
- `Joined.symm`, `Joined.trans`, `Joined.map (h : Joined x y) (hf : Continuous f) : Joined (f x) (f y)`, `PathConnectedSpace.joined x y`.

Proof plan (follow it):
1. `obtain ⟨x0⟩ : Nonempty X := inferInstance`
2. `have back : ∀ y : Y, Joined (e.toFun (e.invFun y)) y := fun y => ⟨e.right_inv.some.evalAt y⟩`
   (if the endpoints do not match syntactically, write `fun y => by simpa using (⟨e.right_inv.some.evalAt y⟩ : Joined _ _)`).
3. `refine PathConnectedSpace.mk ⟨e.toFun x0⟩ (fun y y' => ?_)`
4. `have hx : Joined (e.invFun y) (e.invFun y') := PathConnectedSpace.joined _ _`
5. `exact ((back y).symm.trans (hx.map e.toFun.continuous)).trans (back y')`
If a name does not exist, use `#check` in a small scratch file under `dev/probe/`.
