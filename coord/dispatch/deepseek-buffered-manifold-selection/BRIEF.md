# DS055 — buffered actual-manifold cell selection

Prepared for root dispatch. The target proposition and imports have been type
checked, but this packet proves none of the target conclusions.

| Field | Contract |
|---|---|
| Task | DS-055-BUFFERED-MANIFOLD-SELECTION |
| Author | Existing DeepSeek / agent/deepseek |
| Exclusive write scope | /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-055-buffered-manifold-selection/ |
| Module | BufferedManifoldSelection.lean |
| Namespace | DS055BufferedManifoldSelection |
| Status | PREPARED, not dispatched by packet author |
| Target proof SHA | None; author records actual verified commit |
| Immediate consumer | Root finite original-manifold comparison, initial-carrier neighborhood, then low-index cut |

## Exact primary theorem

```lean
import AmbientCellSelection
import RelativeFaceOrder
import Poincare4D.BasicTopology

open Set Poincare4D
open DifferentialGeometry.Topology.PiecewiseLinear
open EdwardsKirbyCellSelection

namespace DS055BufferedManifoldSelection

theorem exists_buffered_manifold_cell_selection
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (c : OpenPartialHomeomorph Euclidean4 M)
    (D VM : Set M) (B C U : Set Euclidean4)
    (hD : IsClosed D) (hVM : IsOpen VM) (hDV : D ⊆ VM)
    (hB : IsCompact B) (hBS : B ⊆ c.source)
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) (hUB : U ⊆ B) :
    ∃ R S L : Geometry.SimplicialComplex ℝ Euclidean4,
      R.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 4 R ∧
      S.faces ⊆ R.faces ∧ L.faces ⊆ S.faces ∧
      C ⊆ ⋃ s ∈ S.faces, cell R s ∧
      (∀ s ∈ S.faces, cell R s ⊆ c.source ∩ B ∧
        s ∉ (boundaryComplex 4 R).faces ∧ 1 ≤ s.card ∧ s.card ≤ 5) ∧
      c '' (⋃ s ∈ L.faces, cell R s) ⊆ VM ∧
      (∀ s ∈ S.faces, s ∉ L.faces → Disjoint (c '' cell R s) D) ∧
      c '' C ⊆ c '' (⋃ s ∈ S.faces, cell R s) ∧
      ∃ (n : ℕ) (order : Fin n ≃ ↥(S.faces \ L.faces)),
        Monotone (fun i => (order i).val.card)

end DS055BufferedManifoldSelection
```

`TypeSmoke.lean` has checked precisely this proposition together with the real
root consumer imports, not merely a simplified standalone substitute.
If Lean omits an unused target T2Space section instance, keeping a stronger
statement without that unused instance is acceptable; do not strengthen
geometric hypotheses or weaken output. The whole actual core/image and
original D are essential. Keep the upper bound **5**, not 4. Root consumes
DS054's low-index prefix separately; top cells are a separate existing route.

## Existing inputs: no geometric theorem should be re-proved

Actual source files under C=/Users/zeng/Lean4D-worktrees/codex:

1. stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/EdwardsKirby/AmbientCellSelection.lean:21
   `EdwardsKirbyCellSelection.exists_ambient_protected_cell_selection`.
   It already constructs K/R/S/L, finite R, actual four-manifold R,
   original cell cover, selected-star containment, initial-star containment,
   whole new-cell disjointness, nonboundary, and cardinal bounds 1..5.
2. Same directory RelativeFaceOrder.lean:13:
   `exists_relative_face_order` already constructs actual Fin enumeration and
   card monotonicity. Derive Finite S.faces from R.faces.Finite and hSR, install
   it locally and call this theorem; do not write another sorting proof.
3. FiniteCellSelection.lean:30 `cell_subset_stars R hsR` connects the selected
   initial stars to the actual whole cells. No alternate cells or new complex.
4. Mathlib/Topology/ContinuousOn.lean:188,196 already supplies BOTH needed
   relative-preimage facts (exact compiled signatures in type-smoke-output.txt):
   `ContinuousOn.isOpen_inter_preimage` and
   `ContinuousOn.preimage_isClosed_of_isClosed`.

The bounded non-duplication check read these original selection modules and
OrderedManifoldCells/OrderedManifoldCellOverlap. Existing selection has only
Euclidean data, no M chart or compact buffer. Existing manifold stage geometry
requires the actual selected-image containment/disjointness as inputs. The
new theorem supplies precisely that missing connection.

## Proof route and the specific closed-set trap

Use the literal sets

- D_E := B ∩ c ⁻¹' D;
- V_E := c.source ∩ c ⁻¹' VM.

D_E is closed in the WHOLE Euclidean4 because B is compact/closed there and
c.continuousOn restricts to B via hBS. Apply the existing
`ContinuousOn.preimage_isClosed_of_isClosed`. Do not claim that
c.source∩c⁻¹'D is automatically closed in Euclidean4.

V_E is open by `c.continuousOn.isOpen_inter_preimage c.open_source hVM`.
The containment D_E⊆V_E follows from hBS and hDV, so all exact original
AmbientCellSelection inputs are now available with C,U,D_E,V_E.

After calling it, the selected cells lie in U, hence B and c.source. For an
initial L-face, `cell_subset_stars` puts its whole cell inside V_E, so its
actual c-image lies in VM. For a selected new face, if c x∈D with x in that
cell, cell⊆B gives x∈D_E, contradicting original cell/D_E disjointness.
This last step does not need global chart injectivity. Keep the actual
original chart map and original manifold D throughout.

The existing original face order gives the final actual n/order/he. This is
not another task to implement order or DS054 again.

## Why it is a real consumer

Root's DerivedCellRelativeComparison consumes R's manifold structure,
nonboundary faces and actual whole-cell chart membership.
OrderedManifoldCells and OrderedManifoldCellOverlap consume finite R,
actual order and disjointness from the ORIGINAL manifold D. Their exact
consumer imports were included in the type smoke.

The just-proved initial-carrier producer (Codex 6a209cde) supplies VM containing
D on which the original regular/formal/whole-interval representatives and
endpoint equalities are valid. DS055 then puts the original initial L-cells
inside VM. It does not incorrectly put them inside D. Thus
A0=D∪c''union(Lcells) is inside VM and the actual finite comparison can start.

Source provenance: canonical protected selection implements the local finite
subdivision step used in Lashof, Aarhus1970 printed pp.304–306. DS055 formalizes
its passage through an actual original manifold chart with a compact buffer;
it does not discover a new recognition theorem or prove S2/Poincare.

## Strict scope and build

Write only the assigned DS055 directory. Do not edit canonical modules,
root's chart/finite comparison, previous DS tasks, shared queue or other
worktrees. No full-library rebuild or repeated dependency audits. No GUI,
new worker, public push or account change in this task.

Environment inherits root finite_ordered_cell_comparison INCLUDING its four
actually compiled canonical-name import wrappers. Retain its LEAN_PATH order;
do not mix a different short/full-name bank, copy/rename .olean files, or
rebuild canonical sources. Type smoke imported AmbientCellSelection plus
DerivedCellRelativeComparison and OrderedManifoldCellOverlap together, with
exit0/no warnings. This checks the real downstream module identities.

```sh
python3 /Users/zeng/Lean4D-worktrees/integration/coord/dispatch/deepseek-buffered-manifold-selection/compile.py \
  /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-055-buffered-manifold-selection/BufferedManifoldSelection.lean \
  BufferedManifoldSelection
```

Append `#print axioms DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection`.
Optional helper theorems must also be queried if public. Require official
Lean4.35 exit0, zero warnings and only propext/Classical.choice/Quot.sound;
no sorry/admit/custom mathematical axiom. Record source hash and exact receipt,
commit source/evidence, then handoff with its commit. Root handles task status
and dispatch. No routine review wait before the next authorized task.
