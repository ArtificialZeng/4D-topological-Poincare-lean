# CX-ORDERED-MANIFOLD-CELL-GEOMETRY

Owner: Codex /root/actual_boundary_rlp. Status: AUTHOR_VERIFIED.

Proof commits:
- Stage geometry: d33c7f330e01c06d538d67ff9ada77dd4050a4e2.
- Original manifold overlap: f3131f8f415c07773a553ec653cf1d7e8aa1bbb7.
- Consumed DeepSeek DS053: 95a01ee58f29403bb6bd75c21ed3d450dd661617.

## Imports and exact contract

Prepend this directory's objects plus the already compiled DS053 objects.
Import OrderedManifoldCellOverlap (includes OrderedManifoldCells).
Namespace LashofOrderedManifoldCells.

Given original Euclidean4 complexes R,S,L, order:Fin n≃(S.faces\L.faces),
actual c:OpenPartialHomeomorph Euclidean4 M and original D:Set M:

manifoldCarrier R S L order c D m =
D ∪ c''(⋃t∈previousFaces S L order m, cell R t).

The principal functions are:

- isClosed_manifoldCarrier R S L order c D hSR hLS hCell hD m.
  Needs [Finite R.faces] and [T2Space M].
- manifoldCarrier_succ R S L order c D i.
  Gives A_(i+1)=A_i∪c''cell R(order i).
- manifoldCarrier_inter_cell R S L order c D hSR hLS he hCell i hDisj.
  Gives A_i∩c''cell R(order i)=c''lowerTrace R(order i).
- image_lowerTrace_subset_manifoldCarrier with the same arguments.
- manifoldCarrier_zero / manifoldCarrier_zero_of_initial;
  manifoldCarrier_last; manifoldCarrier_mono;
  final_manifoldCarrier_covers.

Here hSR:S.faces⊆R.faces; hLS:L.faces⊆S.faces;
he:Monotone(fun j=>(order j).val.card);
hCell:∀t∈S.faces,cell R t⊆c.source;
hD:IsClosed D; hDisj:Disjoint(c''cell R(order i).val)D.
The coverage theorem maps an original C⊆⋃t∈S.faces,cell R t into A_n.
No manifold condition on R, regular/formal comparison or desired spatial
intersection certificate is an input to these theorems.

## Proof linkage

Canonical isCompact_cell supplies finite-cell compactness. Restricted chart
continuity makes the finite previous-cell image compact; its union with D is
closed. The old D is not assumed compact or a chart image. Exact prefix and
end formulas reuse canonical previousFaces/protectedCarrier facts.

DeepSeek's actual DS053 ordered-cell equality is instantiated with Euclidean
D=∅. Its intersection is transported by the original chart, using c.injOn
with BOTH original-source memberships proved from hCell. Actual manifold
D is adjoined separately; hDisj removes exactly its new-cell intersection.
There is no duplication of the DS053 combinatorial proof and no assumption
that arbitrary closed-set images are closed.

## Verification

Official Lean4.35.0 Darwin aarch64. Accepted receipts:
OrderedManifoldCells-001 and OrderedManifoldCellOverlap-002, exit0, no warnings,
13 public theorem queries using only propext/Classical.choice/Quot.sound.
Source snapshots, commands, exact hashes and acceptance are in build/ and
author-verification.json. Failed first overlap development receipt (missing
section includes) is retained and excluded from acceptance.

The mathematical source is the existing canonical OrderedCellProtection,
FiniteCellSelection and DerivedHandlePair chain, with DS053's precise
connection. Consumer is the actual finite Lashof relative handle argument,
Aarhus1970 pp.312–313. This package does not implement root's finite comparison
induction and does not claim exhaustion, global Lashof B, S2, DET or Poincare.
No other source scope was changed. No public push. Author acceptance only.
