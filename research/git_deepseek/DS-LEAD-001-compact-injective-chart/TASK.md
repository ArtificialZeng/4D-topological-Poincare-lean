# DS-LEAD-001: fill ONE proof (Mathlib only)

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-001-compact-injective-chart` (relative to the
worktree root where you start). Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/CompactInjectiveChart.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT
change the statement, the imports or the names.

Compile (about 10–30 seconds; `import QuotientChartTarget` only serves to load the needed part of Mathlib: `import Mathlib` is NOT available here, do not change the import):
`python3 dev/probe/run.py dev/probe/CompactInjectiveChart.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 12 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound`:
copy the file to `source/CompactInjectiveChart.lean` and run `python3 environment/build.py CompactInjectiveChart`
(must print `exit_code=0`). Then write `HANDOFF.md` with one line: DONE or FAILED, and the last error if FAILED.

Proof plan (follow it):
1. `haveI : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK`.
2. `g : ↥K → Y := fun x => f x` is continuous (`continuousOn_iff_continuous_restrict` or, if that name is unknown in
   this Mathlib, `continuousOn_iff_continuous_domRestrict`) and injective (from `hinj`).
3. `g` is a closed embedding: `Continuous.isClosedEmbedding hg_cont hg_inj`. So it is an embedding, and
   `e : ↥K ≃ₜ ↥(Set.range g) := hemb.toIsEmbedding.toHomeomorph` (or `Topology.IsEmbedding.toHomeomorph`).
4. Build the chart with `toFun := f`, `invFun := Function.invFunOn f K`, `source := U`, `target := f '' U`.
   Useful facts: `hinj.leftInvOn_invFunOn : Set.LeftInvOn (Function.invFunOn f K) f K`, and for `y ∈ f '' K`:
   `Function.invFunOn_mem`, `Function.invFunOn_eq`.
5. `continuousOn_toFun := hf.mono hUK`.
6. `continuousOn_invFun`: on `f '' U` the function `Function.invFunOn f K` equals `fun y => ((e.symm ⟨y, _⟩ : ↥K) : X)`.
   Prove `ContinuousOn` with `continuousOn_iff_continuous_restrict` (or `…_domRestrict`): the restricted function is
   `Subtype.val ∘ e.symm ∘ (inclusion of ↥(f '' U) into ↥(range g))`, a composition of continuous maps
   (`continuous_subtype_val`, `e.symm.continuous`, `Continuous.subtype_mk`).
If a lemma name does not exist, search Mathlib with `grep -rn "theorem NAME" <Mathlib source dir>` is NOT available;
instead try `exact?` or `#check` in a scratch file under `dev/probe/`.
