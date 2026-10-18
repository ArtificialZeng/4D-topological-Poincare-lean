# RECOVERY-PULLBACK — canonical regular-family parameter pullback

Owner: Claude CLI. Proposed independent bounded task for the recovery acceptance run.
This is disjoint from Desktop CL-003/CL-004/CL-005 and does not take over any Desktop proof.
Claude accepts the precise contract by implementing it, or reports BLOCKED with a reason.

## Exact contract

Use the existing canonical `LashofHandleContract.RegularFamily` and `AgreeNear`, not copies.
Namespace: `LashofCanonicalParameterPullback`.

```lean
variable {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]

def pullback (f : LashofHandleContract.RegularFamily P M Q) (r : C(P', P)) :
    LashofHandleContract.RegularFamily P' M Q

@[simp] theorem pullback_eval
    (f : LashofHandleContract.RegularFamily P M Q) (r : C(P', P)) (p : P') (x : M) :
    (pullback f r).eval (p, x) = f.eval (r p, x)

-- For arbitrary spaces E and Q, the SAME common open attaching germ is retained.
theorem agreeNear_pullback
    {P P' E Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
    [TopologicalSpace E] [TopologicalSpace Q]
    {A : Set E} {U V : TopologicalSpace.Opens E}
    (f : LashofHandleContract.RegularFamily P U Q)
    (g : LashofHandleContract.RegularFamily P V Q)
    (hfg : LashofHandleContract.AgreeNear A f.eval g.eval) (r : C(P', P)) :
    LashofHandleContract.AgreeNear A (pullback f r).eval (pullback g r).eval
```

The body of `pullback` must have evaluation *definitionally equal* to `f.along r` and
prove that the total map remains a local homeomorphism for arbitrary continuous `r`.
Do not add injectivity/openness/manifold assumptions on the parameter map or spaces.
Identity parameter maps and identity regular families witness nonvacuity.

Source: Lashof, Aarhus 1970 printed pp.310–311, regular families; the general
base-change lemma is elementary topology. Existing reusable implementation:
`research/parallel_codex/regular_family_time_pasting/ParameterBaseChange.lean`.
That older file imports flat provisional modules and cannot be mixed with the
canonical Contract. Reuse its proof if sound, with explicit attribution, while
this task produces a new canonically importable module and common-germ consumer.
Do not modify or import the provisional flat Contract/RegularFamilyOperations.

Dependencies: pinned canonical Contract, Mathlib; no unaccepted CX-001 assumptions.
Consumer: CX-101 local parameter reparametrization of actual `RegularFamily` and
`AgreeNear`; avoids conflating joint continuity with total local-homeomorphism regularity.
This is not a proof of Lashof B, smoothing, DET, Casson standardness or Poincare.

Write scope: `research/cli_recovery/parameter_pullback/`,
`coord/milestones/RECOVERY-PULLBACK/`, `coord/handoffs/RECOVERY-PULLBACK.md`.
Source target: `research/cli_recovery/parameter_pullback/CanonicalParameterPullback.lean`.

Compile actual source using `python3 tools/lean_check.py --task RECOVERY-PULLBACK research/cli_recovery/parameter_pullback/CanonicalParameterPullback.lean`.
Do not call Lean at an unrelated working directory. Audit all owned/private/generated
declarations, permitting only propext/Classical.choice/Quot.sound. No sorry or axiom.
Commit scoped source and evidence, then a handoff referring to actual proof SHA.
Report every changed .lean in import order (the proof before the generated audit reader).
Completion: actual Claude author gate, opposite Codex semantic review, independent
candidate and assembled-tree kernel gates, then conflict-free integration. L1 only.

Commit SHA: null (unimplemented at registration). Build/axioms: NOT RUN.
