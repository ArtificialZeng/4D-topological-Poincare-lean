# B7A report — Theorem 5.1 row 4 leaf B7a

Date: 2026-11-16. Lead: Claude. Status: tree/topological half proved;
full B7a reduced to exactly the smooth input described below. No claim of an
unconditional `subTowerTarget` or a `SmoothStage` producer is made.

## Delivered modules

| Module | Unconditional result |
|---|---|
| B7ATree | Finite-fiber LevelTree above a root port; singleton root; vertex/port equivalences; exact signs, kink counts, parent/child and childCount agreement |
| B7AMap | Ambient first-child handle inclusion, exact blockwise naturality, continuous `into`, injectivity, `IsEmbedding`, and `range into = branchSet` |
| B7ASpines | Both frozen matching equalities, including `spine_eq` for original `BlockPin G`; local cylinder/attaching seam lemma and exact root-region classification |
| B7AReduce | Canonical pinned tower from a supplied SmoothStage; `subTower_of_smoothInput`; exact frozen-target family reduction |
| B7AAudit | Throwing gate for all four mathematical modules, their transitive axioms, recursive auxiliary names, input-field list and frozen statement hash |

Source files are in `source/`, official objects in `objects/`, and source
snapshots, logs and JSON receipts in `build/`. Every new recursive mathematical
argument is a proof by induction; no new recursive definitions were needed.

## Construction and semantic checks

At depth d, the tree vertices enumerate
`{v : Vertex Q (d+1) // rootPortOf Q d v = a}` by `Fintype.equivFin`.
`fiberChildren` restricts Q.children to these fibers, including its inverse.
`children_comm` and `child_vertex` prove the exact incidence diagrams.

The ambient carrier is the standard compact root handle. Its first-child
`ArbitraryTree.nodeEmbedding` maps the subtree handle into Q's handle. Choosing
that child through the subtree root enumeration makes the source type agree
definitionally, so the construction avoids a quotient-descending choice and a
cast-dependent continuity argument. `handleIn_node` proves compatibility with
every higher node embedding; `into_block` proves the requested blockwise map.
Finite union membership then proves the exact branch range. The source is
compact, the target Hausdorff, and injectivity is inherited from the original
node embedding; these supply the embedding result.

The canonical finite spines restrict G's pinned block spines. For the connecting
maps, `edge_eq` identifies the boundary parameter pointwise and `BlockPin G`
identifies the block cylinder; no additional edge compatibility is assumed.
`connecting_local` encapsulates child-circle counts so parameter transports do
not require changing topology instances inside dependent ContinuousMap types.

## Verdict on the two questioned frozen fields

Both are PROVED; the frozen R4DStatements file is unchanged.

`root_eq` follows from `node_trace` and `block_outer`. The range of an explicit
attaching map is the range of its complete product tube, independently of the
child-circle parametrization. `range_attach` handles that reparametrization.
The result is the full closed attaching solid torus, not just its central circle.

For `spine_eq`, every positive-level block belongs to the first-level region
specified by its root port (`node_above_mem`). Disjoint first-level regions
therefore force every relevant positive-level spine piece into the chosen
fiber. The preceding root core misses the child region (`root_core_not_region`).
For the preceding connecting cylinders, the pinned cylinder height is time t,
while every point on an attaching torus has height 1. Hence an intersection
forces t=1. Disjoint attaching tubes force the same port; attaching-map
injectivity forces child normal coordinate zero
(`connecting_attach_normal_zero`). By the corrected outer marking and
`FiniteKinkCore.core_outerCircle`, these points are already in the first child
core (`root_cylinder_in_core`). This proves the reverse inclusion in
`image_modelSpine_eq`; `spine_eq` transfers it to G's pinned spines.

## Exact remaining input

```lean
structure SubTowerSmoothInput {Q : LevelTree} {m : ℕ}
    (G : GeometricTower Q (m+1)) (a : PortIndex Q 0) where
  smoothStage : SmoothStage (tree Q a) m
  smooth : letI := smoothStage.charts; letI := G.smoothStage.charts;
    SmoothEmbedding4 (into Q a m)
```

This is a Type with exactly two fields. `SmoothStage` retains every frozen field:
charts, manifold property, exact physical boundary, and block charts. The second
field is the library's actual smooth full-rank embedding predicate with the
supplied charts and G's charts. It is not replaced by continuity or IsEmbedding.
No tree, pin, range, root, spine or nonterminal obligation is included in this input.

```lean
subTower_of_smoothInput (G : GeometricTower Q (m+1))
    (hp : BlockPin G) (a : PortIndex Q 0) :
    SubTowerSmoothInput G a → Nonempty (SubTower G a)
```

`hp` is precisely the original frozen target assumption. `tower.nonterminal`
is supplied by G at shifted levels, `calibration` is G.calibration, `spines`
are the canonical restricted spines, and `tower_pin` is definitional. The family
version `subTowerTarget_of_smoothInput` has conclusion the exact frozen target.
Smooth-stage and smooth-inclusion producers remain the lead's open obligation.

## Verification and boundaries

All five official builds (B7ATree, B7AMap, B7ASpines, B7AReduce, B7AAudit)
exited 0 on attempt 001. The final official receipts are listed in HANDOFF.md
and B7A_MANIFEST.json. The audit reports 117 owned declarations, 86 theorems
and a dependency closure of 81,586 declarations.
Every mathematical module passed its probe before its first official build.
No failed official attempts were used. Development probes include retained
failed elaborations, and runs 029 and 030 were deliberately terminated while
localizing a slow elaboration; they are not successful proof evidence.
The final spine probe 034 and reduction probe 035 passed. The final audit probe
038 passed. The isolated Mathlib lemma below passed probe 037.

The throwing audit checks every owned declaration for new axioms, unsafe,
partial and implemented-by flags, and rejects `_unsafe_rec` auxiliary names.
It computes all transitive axioms and permits only `propext`, `Classical.choice`
and `Quot.sound`. A dependency traversal also rejects `sorryAx` and
`_unsafe_rec` names. It checks the smooth input's exact two field names and the
frozen R4DStatements SHA256:
`25b5ce6751e65bd6fd5eebb92639abeb5d0872f78819d1c9ba9637317ee335a7`.
This is an author kernel/audit result; independent acceptance remains with Claude.

All writes were inside this task directory. No Git mutations, installs,
environment changes, subagents, network calls or frozen-statement edits were
used. Lean ran only through the supplied probe and official build scripts,
with the configured 240-second / 8-GiB per-process caps. Environment/configuration
and dependency builds were left unchanged. The official compiler is the
configured Lean 4.35.0. No new mathematical axioms or bypass declarations occur.

## Standalone Mathlib-level sub-lemma for a weaker prover

The following 44-line standalone snippet is also saved at
`dev/probe/B7AFiberSigma.lean`; it imports only a Mathlib module and has a passing
probe (not an additional official mathematical module). Its exact statement
abstracts the restricted-children bijection used in B7ATree. A weaker prover can
work on it without any tower or geometry dependencies.

Hints: apply e to send a restricted child to its parent and port. Apply e.symm
to the underlying sigma pair to define the inverse. Use `Subtype.ext` for the
left inverse. For the right inverse, use `Sigma.ext`; the second component is a
heterogeneous equality furnished by `(Sigma.mk.inj h).2`. Fixing the predicate
on the parent index is essential; no decidability or nonempty hypothesis is needed.

```lean
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false
universe u v w
namespace B7AReview

/-- Restrict a sigma equivalence to a predicate on the parent index. -/
def fiberSigmaEquiv
    {A : Type u}
    {B : Type v}
    {C : B → Type w}
    (e : A ≃ Sigma C)
    (P : B → Prop) :
    {a : A // P (e a).1} ≃
      (Σ b : {b : B // P b}, C b.val) where
  toFun a :=
    ⟨⟨(e a.val).1,a.property⟩,(e a.val).2⟩
  invFun p :=
    ⟨e.symm ⟨p.1.val,p.2⟩,by
      have h := e.apply_symm_apply ⟨p.1.val,p.2⟩
      change P (e (e.symm ⟨p.1.val,p.2⟩)).1
      rw [h]
      exact p.1.property⟩
  left_inv a := by
    apply Subtype.ext
    exact e.symm_apply_apply a.val
  right_inv p := by
    apply Sigma.ext
    · apply Subtype.ext
      exact congrArg Sigma.fst
        (e.apply_symm_apply ⟨p.1.val,p.2⟩)
    · have h := e.apply_symm_apply ⟨p.1.val,p.2⟩
      exact (Sigma.mk.inj h).2

@[simp] theorem fiberSigmaEquiv_parent
    {A : Type u}
    {B : Type v}
    {C : B → Type w}
    (e : A ≃ Sigma C)
    (P : B → Prop)
    (a : {a : A // P (e a).1}) :
    ((fiberSigmaEquiv e P a).1 : B) = (e a.val).1 := rfl

end B7AReview
```
