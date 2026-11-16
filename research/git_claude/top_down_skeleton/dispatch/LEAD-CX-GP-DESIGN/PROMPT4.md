# LEAD-CX-GP-DESIGN, continuation 4 (lead: Claude, 2026-11-16): the relative disk statement `diskTransversalityTarget`

Accepted by the lead's gate `AcceptGPLSupported` (commit `94aec54b66`): `supportedAvoidanceTarget_holds`, `loopAvoidanceTarget_holds` (exact
frozen types), `GPLSupported`, the sanity example. Same scope, boundaries, prefix `GPL`, output cap 8 KB, probe first, strikes = official builds,
never edit an exit-0 module or the frozen `GPLStatements.lean`.
Goal: `theorem diskTransversalityTarget_holds : diskTransversalityTarget` (exact frozen type, `GPLStatements.lean` l. ~99).
## Route (check each step against the frozen definitions `SmallIsotopy`, `FixesNear`, `SheetTransverse`, `NormalOnDisk` first; `PLAN4.md`)
Notation: `U` the given open neighbourhood of `F` on which `f` is already transverse to `g`; choose open `U₁`, `U₂` with
`F ⊆ U₂`, `closure U₂ ⊆ U₁`, `closure U₁ ⊆ U` (normality of `E`; or metric thickenings using compactness of `f '' disk ∩ F`-relevant parts).
1. `GPLStable` (quantitative openness): for a compact parameter set `C ⊆ disk × disk` on which every incidence `f z = g w` is
   `SheetTransverse`, the function `(z, w) ↦ max ‖f z − g w‖ |det((fderiv f z).coprod (fderiv g w))|` has a positive minimum `m` on `C`; hence
   for every `C¹`-small perturbation `f̃` of `f` (sup-norm of `f̃ − f` and of `fderiv f̃ − fderiv f` below a bound depending on `m` and on a
   bound for `fderiv g`), every incidence `f̃ z = g w` in `C` is still transverse. State it with explicit constants.
2. `GPLBump`: the bump translation of `GPLSupported`: `H_t x = x + t • ψ x • v` with `ψ = 1` on `f '' disk \ U₁`-neighbourhood, `ψ = 0` on
   `U₂` (so `Disjoint K F`, `FixesNear H F`), `‖v‖` small (`SmallIsotopy H K ε` and your bound `‖v‖ < 1/(L+1)`).
3. `GPLDiskRegular`: on the region where `ψ ∘ f = 1` the map is `f + v`; by `exists_small_finite_transverse` / the regular-value lemma of
   `GPLRegular`, almost every small `v` makes all incidences there transverse. On the transition region (`f z ∈ closure U₁ \ U₂ ⊆ U`) apply
   step 1 with `f̃ = H_1 ∘ f` (it is `C¹`-close to `f` when `‖v‖` is small: the derivative is `Df + v ⊗ D(ψ∘f)`). On `U₂` nothing moved.
   Choose `v` small enough for step 1 and outside the measure-zero bad set of step 3.
4. Finiteness: transverse incidences are isolated (inverse function theorem / your `finite_regular_fiber`) and the incidence set is compact.
5. `GPLDisk`: assemble `diskTransversalityTarget_holds`. Audit `GPLAudit3`, `PROOF_DAG.md`, `REPORT.md` (list any self-contained 40–70-line
   Mathlib-level sub-lemma a weaker prover could do: exact statement and hints), `HANDOFF.md`.
If a clause of the frozen target is false as stated (e.g. the given `U` is too weak for the transition region), prove or argue the exact
counterexample and state the minimal corrected hypothesis; do not edit the frozen file. Final message (≤ 20 lines).
