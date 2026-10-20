# Actual finite disjoint regular arc family

Status **AUTHOR_COMPILED_ALL32_STD3**. The full requested finite-family
selection theorem is proved and actually compiled. Independent assembled
semantic acceptance is separate.

The terminal theorem is
`Poincare4D.FiniteDisjointRegularArcFamily.exists_finite_disjoint_regular_arcs`.
For the same genuine boundaryless smooth four-manifold `M,I4`, open `D`,
`p q : Fin N → M`, it assumes injectivity of
`endpoint p q : Fin N × Bool → M`, where false selects `p` and true selects
`q`, and assumes `∀ i, JoinedIn D (p i) (q i)`.

It constructs an actual family `γ : Fin N → ℝ → M`. Every curve is C∞ on
all of ℝ, has exact endpoints `γ i 0 = p i` and `γ i 1 = q i`, stays in
D on Icc01, is injective on Icc01, and has nonzero derivative on the vector
`1 : ℝ` at every parameter of Icc01, including both endpoints. For distinct
i,j, the literal sets `γ i '' Icc01` and `γ j '' Icc01` are Disjoint.
The complete elaborated terminal signature is in `build/Audit-001.log`.
There is no given arc, embedding, smooth connecting curve or complement
JoinedIn hypothesis. `N=0` is included without an added Nonempty M premise.

## Actual finite selection proof

The proof inducts on the number k of completed arcs. Its invariant records
that each completed arc has the entire regular-arc conclusion in D, that
completed interval images are pairwise disjoint, and that every completed
arc avoids both feet of every unfinished pair.

At the next step the actual finite obstacle index is
`{i : Fin N // i.val < k} ⊕ ({j : Fin N // k < j.val} × Bool)`.
The first summand consists of the existing genuine smooth arcs. The second
consists of constant smooth curves at all strictly future endpoint feet.
Thus the removed set is their literal union of Icc01 images. The induction
invariant puts both current feet outside all old arcs. Injectivity of the
original endpoint map puts them outside all future-foot constant images
and also proves that the two current feet differ.

The proof passes the ORIGINAL `hjoin cur : JoinedIn D (p cur) (q cur)` to
the frozen actual finite smooth-curve avoidance producer. That proved
producer, rather than a new hypothesis, supplies complement connectivity
and the full regular embedded arc. Its actual avoidance gives disjointness
from every earlier arc and preserves the future-foot invariant. The final
k=N state is exactly the requested family. The auxiliary arbitrary finite
index adapter uses an actual Fintype equivalence and proves equality of
the literal obstacle sets; it does not assume the resulting family.

## Actual compilation and all-owned audit

Official Lean 4.35.0 successful final receipts:

| Module | Final successful receipt | All-owned declarations |
|---|---|---:|
| `FiniteObstacleAvoidance` | `FiniteObstacleAvoidance-001` | 20 |
| `FiniteDisjointRegularArcFamily` | `FiniteDisjointRegularArcFamily-002` | 12 |
| all-owned audit | `Audit-001` | **32 total** |

Both final mathematical module logs are empty and all three exit codes
are zero with stable sources. The first main compilation also succeeded;
its deprecation warnings were removed by mechanical replacement with the
current Lean435 `ite_eq_left` and `ite_eq_right` aliases before the final
main002 compilation. The truthful first receipt remains in build history.

The audit enumerates every declaration owned by either mathematical module,
including generated proof/match/simp/structure declarations, and checks each
transitive axiom set. All32 use only the allowed subset of `propext`,
`Classical.choice`, `Quot.sound`. It rejects owned axioms, unsafe/partial
constants and `implementedBy`. Separate `#print axioms` checks of the
finite-index producer and terminal report precisely the standard three.
This author audit is distinct from independent semantic review.

`COMPILATION_BINDINGS.json` verifies current final source, environment,
log and object hashes against each successful receipt and records actual
first object resolution on LEAN_PATH. It also verifies the direct frozen
avoidance source/object against its existing successful receipt. No prior
arc, avoidance, loop, GP engine or library object was recompiled.
`PROVENANCE.json` preserves the DG reference attribution through that frozen
dependency chain. This scope contributes the finite-index adaptation and
actual family induction; it makes no new claim to the borrowed reference
engine proofs. `READY_FOR_COMMIT.json` binds the final sources and evidence.

## Consumer and remaining scope

This closes the finite disjoint regular attaching-arc selection node from
original paths and distinct feet in an actual open four-dimensional region.
It is ready for an actual finite handle-attachment consumer with such feet.
Endpoint neatness, prescribed level/tangent behavior, framing and disjoint
tube construction, and the later relative handle exchange are separate
obligations. No π₀ injection, Whitney/DET, cancellation, proper product or
original Poincare completion is asserted.

Only this exclusive scope was written. No Git/index, Engine, frozen source,
reference/synced source or other writer's source was modified.
