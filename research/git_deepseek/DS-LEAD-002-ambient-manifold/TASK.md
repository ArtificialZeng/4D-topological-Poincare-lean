# DS-LEAD-002: fill ONE proof

Work ONLY inside this directory: `research/git_deepseek/DS-LEAD-002-ambient-manifold` (relative to the worktree root
where you start). Do not touch anything else. No Git commands. No `sorry`, `admit`, `axiom`.

File to complete: `dev/probe/AmbientManifold.lean`. Replace the single line `PROOF_HERE` by a proof. Do NOT change the
statement, the import or the names. You may add helper lemmas ABOVE the theorem inside the namespace.

Compile (about 15–30 seconds): `python3 dev/probe/run.py dev/probe/AmbientManifold.lean`
It prints the Lean output and `exit=0` on success. Read the error, fix, compile again. At most 14 compiles.
When it compiles with `exit=0` and the `#print axioms` line shows only `propext`, `Classical.choice`, `Quot.sound`:
copy the file to `source/AmbientManifold.lean`, run `python3 environment/build.py AmbientManifold` (must print
`exit_code=0`), then write `HANDOFF.md` with one line: DONE or FAILED, and the last error if FAILED.

What is to be proved. `ambientManifoldTarget` unfolds (use `unfold ambientManifoldTarget IsFourManifold`, or `show`) to
`SecondCountableTopology Ambient ∧ ∀ x : Ambient, ∃ k : OpenPartialHomeomorph Ambient (ℂ × ℂ), x ∈ k.source`
where `Ambient` is an abbreviation of `Real.Angle × ℝ × ℂ`.

Proof plan (follow it; `import Mathlib` is NOT available, the given import supplies what is needed):
1. `refine ⟨?_, fun x => ?_⟩`.
2. Second countability: first try `infer_instance` (after `show SecondCountableTopology (Real.Angle × ℝ × ℂ)`). If the
   instance for `Real.Angle` is not found, give it first: `Real.Angle` is `AddCircle (2 * Real.pi)`; try
   `haveI : SecondCountableTopology Real.Angle := by unfold Real.Angle; infer_instance`, or use that the quotient map
   `((↑) : ℝ → Real.Angle)` is continuous, surjective and open (`QuotientAddGroup.isOpenMap_coe`,
   `QuotientAddGroup.mk_surjective`) with `IsOpenMap.secondCountableTopology`-style lemmas; check names with `#check`.
3. The chart at `x = (θ, t, w)`.
   (a) A chart of the circle: Mathlib has, for `[Fact (0 < p)]` and `a : ℝ`, an open partial homeomorphism
       `ℝ → AddCircle p` with source `Set.Ioo a (a + p)` given by the coercion. Its name is
       `AddCircle.openPartialHomeomorphCoe` (in older Mathlib `AddCircle.partialHomeomorphCoe`); find it with
       `#check @AddCircle.openPartialHomeomorphCoe` and read its simp lemmas (`…_source`, `…_apply`).
       Provide the instance by `haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩`.
       Take `a := θ.toReal - Real.pi`. Then `θ.toReal ∈ Set.Ioo a (a + 2 * Real.pi)` (from `Real.pi_pos`, by `constructor <;> linarith`)
       and `((θ.toReal : ℝ) : Real.Angle) = θ` (`Real.Angle.coe_toReal`). Let `c` be that chart and `e₁ := c.symm`, an
       `OpenPartialHomeomorph Real.Angle ℝ`; then `θ ∈ e₁.source` because `e₁.source = c.target` and
       `c.map_source h : c (θ.toReal) ∈ c.target`, where `c (θ.toReal) = θ`.
   (b) `e₂ := e₁.prod (OpenPartialHomeomorph.refl (ℝ × ℂ))`, an `OpenPartialHomeomorph (Real.Angle × ℝ × ℂ) (ℝ × ℝ × ℂ)`.
   (c) A homeomorphism `h : ℝ × ℝ × ℂ ≃ₜ ℂ × ℂ`: `(Homeomorph.prodAssoc ℝ ℝ ℂ).symm` followed by
       `Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr (Homeomorph.refl ℂ)` (check the names with `#check`).
   (d) `k := e₂.trans h.toOpenPartialHomeomorph`; show `x ∈ k.source`: unfold with
       `OpenPartialHomeomorph.trans_source`, `OpenPartialHomeomorph.prod_source`, `Homeomorph.toOpenPartialHomeomorph_source`
       and `Set.mem_prod`; the first component is step (a), the rest is `Set.mem_univ`.
If a name does not exist, use `#check`, `exact?` or `apply?` in a small scratch file under `dev/probe/` to find the
right one. Keep each step as its own `have` so that errors are local.
