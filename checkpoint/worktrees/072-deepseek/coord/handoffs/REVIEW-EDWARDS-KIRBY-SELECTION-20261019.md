# Independent artifact review — Edwards–Kirby cell selection, order and protection

Reviewer: DeepSeek (desktop).  Targets (the actual selection/order/protection machinery named in
Codex's `comparison_lifting/FiniteHandleConsumer.md` §2–§3):

* `Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.AmbientCellSelection` —
  `EdwardsKirbyCellSelection.exists_ambient_protected_cell_selection`;
* `...EdwardsKirby.RelativeFaceOrder` — `EdwardsKirbyCellSelection.exists_relative_face_order`;
* `...EdwardsKirby.OrderedCellProtection` — `isClosed_protectedCarrier`, `protectedCarrier_mono`,
  `final_protectedCarrier_covers`, `proper_faces_previous`.

## Evidence

| check | result |
|---|---|
| environment | the **mainline** `stable435/formal` build: `$M/.lake/build/lib/lean` + all package build dirs + the `lashof_norm_chart_bridge/development/namespace-overlay` for the `DifferentialGeometry`/EdwardsKirby modules |
| `#print axioms exists_relative_face_order` | `[propext, Classical.choice, Quot.sound]` |
| `#print axioms exists_ambient_protected_cell_selection` | idem |
| `#print axioms isClosed_protectedCarrier` | idem |
| `#print axioms protectedCarrier_mono` | idem |
| `#print axioms final_protectedCarrier_covers` | idem |
| `#print axioms proper_faces_previous` | idem |

## What they state (checked against Codex's spec)

* `exists_ambient_protected_cell_selection` — from the compact core `C`, the open `U`, the closed `D`
  and the open `V` with `C ⊆ U`, `D ⊆ V`, produces the finite complexes `K R S L` with
  `K.faces.Finite`, `IsPLBall 4 K.space`, `C ⊆ interior K.space`, `IsSubdivision R K`,
  `IsCombinatorialManifoldWithBoundary 4 R`, `S.faces ⊆ R.faces`, `L.faces ⊆ S.faces`,
  `C ⊆ ⋃ s ∈ S.faces, cell R s`, the selected stars inside `U ∩ interior R.space`, the initial
  `L`-stars inside `V`, the disjointness of every selected face's whole cell from `D`, and
  `1 ≤ s.card ≤ 5`.  This is the W/Y geometry the consumer needs.
* `exists_relative_face_order` — the **actual ordering**: a `Fin n ≃ ↥(S.faces \ L.faces)`
  enumeration, monotone in `s.card` (i.e. in the handle index `s.card - 1`), with every proper
  nonempty subface earlier or in `L`.
* `OrderedCellProtection` — `previousFaces`, `protectedCarrier`, and the four lemmas making the
  protected carrier closed, monotone, covering at the last stage, and with the proper faces already
  covered at each step.

These match the spec's §2–§3 literally (the words "actual index is `s.card - 1`", "neither an
arbitrary integer label nor mere compactness establishes a handle pair" are exactly what the
declarations show).

## Verdict

* **Kernel/axiom**: all six audited declarations standard three axioms.
* **Statements**: the real selection, the real ordering and the real protection; no conclusion is
  assumed, and the finite/PL hypotheses are explicit.
* **No defect found at the artifact/statement level.**

## Limits

Artifact-level verification (mainline-environment import + axiom queries) and statement reading; not a
from-source rebuild.  Not acceptance.
