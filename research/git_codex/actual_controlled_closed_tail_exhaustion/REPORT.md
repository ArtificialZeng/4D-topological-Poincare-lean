# CX-ACTUAL-CONTROLLED-CLOSED-TAIL-EXHAUSTION — author compiled

The SAME original realization R now produces a cofinal compact exhaustion F whose complementary-interior CLOSED tails are exactly the retained noncompact original closed Morse-tail components, with ALL FIVE original end/loop control clauses between consecutive CLOSED tails. No desired control, exhaustion, field/flow, level simple-connectivity or collar premise is supplied.

## Exact terminal and original data

Namespace `Poincare4D.ActualControlledClosedTailExhaustion`, theorem `exists_original_controlled_closed_tail_exhaustion R`. True parameters are `{P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]`, `{U : Opens P}`, and SAME `R : OriginalRealization U` only. The output has:

- A selected original index map `j : ℕ→ℕ` with j0=0, StrictMono j, and ∀m∃n,m<j(n).
- `F : CompactExhaustion W`, where `W=CappedCylinder(U:Set P)`. Thus every F(n) is actually compact. The output explicitly retains interior nesting F(n)⊆interior F(n+1), coverage ⋃n F(n)=univ, and domination R.exhaustion(n)⊆F(n).
- The exact original-stage formula F(n)=filledHull(R.exhaustion(j(n))). R, its original function and its original exhaustion are not modified. In particular the existing R.exhaustion_eq(j(n)) remains the literal sublevel `{x | R.function x≤R.inputs.level(j(n))}`.
- Actual closed tails `T : ℕ→Set W`, with BOTH exact identities T(n)=retainedSet R(j(n)) and T(n)=(interior F(n))ᶜ.
- At every n: T(n) is closed and nonempty; closure(T(n)ᶜ) is compact; its exact frontier is T(n)∩{x | R.function x=R.inputs.level(j(n))}; every actual T(n)-component is the SAME original selected closed-tail component, is noncompact, and contains actual points of BOTH original physical ends.
- The original five-clause predicate is returned unchanged:

```lean
∀n, StepControl (bottom (U:Set P)) (top (U:Set P))
  R.bottom_deformation.toHomotopy.toContinuousMap
  R.top_deformation.toHomotopy.toContinuousMap
  (interior (F n)) (interior (F (n+1)))
```

Full elaborated headers and standard axiom output are printed in `build/Audit-001.log`. The source makes the CompactExhaustion type explicit even where Lean's compact pretty-printer elides existential binder types.

## The genuine open-to-closed control repair

The existing original controlled-filled producer is invoked ONCE to construct k,E' from R. It proves E'(m)=filledHull(R.exhaustion(k(m))) and original StepControl(E'(m),E'(m+1)). Those controls concern the OPEN complements of the closed compact pieces; they cannot merely be renamed as controls on the desired closed Morse tails.

The actual proof sets j(n)=k(2*n), F(n)=E'(2*n), T(n)=retainedSet R(j(n)). Strictness/cofinality of j are proved from the original k. F is constructed as a genuine CompactExhaustion: old compactness is retained, interior nesting follows across the intervening stage, and every point in an old E'(m) is already in F(m) because m≤2*m.

For each n, the proof consumes old control at m=2*n. DS114 `stepControl_mono` is applied with the PRECISE sets

```lean
K₀ = interior (E'(2*n))
K₁ = E'(2*n)
L₀ = E'(2*n+1)
L₁ = interior (E'(2*n+2))
```

Protection shrinks by interior_subset. Exclusion enlarges using the actual compact-exhaustion interior buffer `E'.subset_interior_succ (2*n+1)`, with 2*n+2=2*(n+1). Therefore starting points/loops outside the next interior are genuinely outside the old intervening compact exclusion. The two WHOLE original deformation trajectories and all THREE original loop controls remain outside the current interior, which is exactly membership in T(n). Every clause of the existing StepControl is preserved by its proved variance theorem; no weakened substitute predicate or assumed closed-tail trajectory safety is introduced.

The exact identity `original_retained_eq_compl_interior_filledHull R(j(n))` makes these protected/excluded interiors the complements of the ACTUAL retained CLOSED original tails. Hence the final control is the needed paper-p440 closed-tail control, not a new name for the prior open-tail result. The original R.bottom_deformation and R.top_deformation are retained; they are not replaced by the auxiliary instant-push flows used to prove each stage's retention geometry.

The existing native deletion package and exact identity provide each stage's closedness, nonemptiness, compact complement closure, exact original level frontier and actual both-end noncompact components internally. No DS119/DS120 finite-frontier theorem was duplicated or assumed here. Existing `exists_original_retained_product_collar R (j n)` can separately be applied to each selected stage; this proof does not repeat its construction or require a desired collar as input.

## Provenance and actual execution

Dependencies reused unchanged:

- `ActualControlledFilledExhaustion.lean`, parent full commit `f86c49e840d3dfaec61aac694b397f63d31920b3`.
- DS114 `ControlledFilledExhaustion.lean`, including the exact `stepControl_mono` proof of ALL FIVE clauses.
- `ActualFilledRegularTailIdentity.lean`, parent full commit `6b4f449d87d18d303cc5ee73858bdd59eb0751b2`; parent reports its actual closed-tail L2 integrated at `8e6121e850ae91cfff0b4b523cdcfe03dc330283`.
- Prior actual compact-region/deletion and SAME original-R objects. Exact direct source/object hashes and first-resolved paths are in `source-manifest.json`.

Own environment starts from the current root identity environment, prepends own/old actual-control/DS114 objects, and appends only missing old-control path entries. Current original-R and native dependency precedence is preserved; no old bank or reference was modified or rebuilt.

FIRST actual math execution: `build/ActualControlledClosedTailExhaustion-001.json` / `.log`, official Lean 4.35.0. Actual process start `2026-10-20T12:46:11.773323+00:00`, completion `2026-10-20T12:46:22.955246+00:00`, elapsed11.1816s, EXIT0, EMPTY math log. This is real execution evidence, not a READY-only claim.

FIRST all-owned audit: `build/Audit-001.json` / `.log`, official4.35, EXIT0. ALL6 module-owned declarations, including five generated arithmetic proofs, pass transitive standard3 and safety checks. Only propext/Classical.choice/Quot.sound; no owned axiom, unsafe, partial or implementedBy declaration. The principal terminal #print axioms separately reports standard three.

Current source-before/after, environment, log and object hashes match BOTH successful receipts. Exact commands/cwd, actual process start/completion UTC and elapsed times are preserved. No unchanged dependency was compiled. No proof edits/rebuilds were needed after the first successful math source; the first source compiled as written.

Status: author-compiled and all-owned audited, frozen for parent use. Independent semantic milestone review remains separate. No Git/index/Engine/shared-state or other source operations occurred.

## Scope boundaries

This supplies genuine controlled CLOSED tails on the SAME original W, with compact cofinal F and all five consecutive controls. It does not create a new Morse function or rewrite R.exhaustion_eq. Compactness asserted for the deleted region is compactness of its closure, not of the open complement itself.

The next end improvements, actual boundary-component injection, back-and-forth 1-handle exchanges and subsequent relative handle/group modifications remain separate. This theorem is not a whole proper product, pi0 injection, handle exchange, Whitney/DET or cancellation theorem. No SC(W)⇒SC(level) inference is used, and the original Poincare theorem remains incomplete. The existing stage collars/finite frontier facts are neither reproved nor upgraded to those global conclusions.
