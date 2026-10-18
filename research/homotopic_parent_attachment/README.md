# Homotopic parent attaching maps — actual relative Span equivalence

The three proof sources are frozen. The official Lean 4.35.0 author gate passed: all three complete sources compiled to fresh objects with empty diagnostics, all 80 public declarations use only the standard three axioms, and all 4,099 recursive import-closure source hashes and configurations remained unchanged. Full evidence is in `evidence/verification.json`. Independent review is required before integration.

The earlier `HANDOFF.md` and `handoff-status.json` are historical records of the unfinished draft shipped in the Claude ZIP. The ZIP is unchanged. They do not describe the present proof state.

## Exact result and scope

For arbitrary topological spaces `A`, `B`, `P`, continuous maps `i : C(A,B)`, `f0 f1 : C(A,P)`, and an actual jointly continuous homotopy `H : f0.Homotopy f1`,

```lean
Poincare4D.HomotopicParentAttachment.spanEquiv i H :
  DoubleCylinderHomotopyEquiv.Span i f0 ≃ₕ
    DoubleCylinderHomotopyEquiv.Span i f1
```

Here `Span i f = AdjunctionSpace (MappingCylinderHomotopy.freeEnd i) f`, the actual double mapping cylinder. There is no assumption that `i` or either `f` is injective, a cofibration or a homotopy equivalence. No separation, compactness, local compactness of `A`, or CW hypothesis is assumed.

The forward map is `map i H`; the inverse is `map i H.symm`. `spanEquiv_child`, `spanEquiv_parent`, `spanEquiv_symm_child`, and `spanEquiv_symm_parent` identify these maps exactly on every original child point `cell(mappingCylinderOriginal b)` and every parent point `lower p`. These formulas are pointwise equalities. The cylinder interior generally moves.

`returnHomotopy i H` is an actual `HomotopyRel` from the inverse composite to the identity, relative to the union of the whole original B image and whole P image. Applying the same construction to `H.symm` supplies the other inverse homotopy.

This is the homotopic-attachment step for parent replacement. It is not a proof that an arbitrary ordinary pushout preserves arbitrary homotopy equivalences. Child collar absorption and the separate seam-fixed parent SDR theorem are still needed when applying this result to ordinary plumbing adjunctions. No Casson standardness, zero framing or final 4D identification is claimed.

## Actual construction

- `JointRetracing.lean` (34 public declarations): jointly cancels `((C.trans K).trans K.symm)` to `C`, relative to both time endpoints, retaining all parameters in arbitrary `A`. The first stage fixes the C segment and contracts the retraced K excursion by an explicit scalar time; the second stage removes the stationary tail. Both stages are continuous in the homotopy time, the cylinder time and `A` together.
- `ParametricAdjunction.lean` (7 declarations): descends actual interval-parametric continuous maps satisfying pointwise seam equality through the ordinary quotient. Product-quotient continuity uses the genuine compact interval parameter and makes no local compactness assumption on the seam domain.
- `HomotopicParentAttachment.lean` (39 declarations): defines the actual quotient maps. The forward cylinder traverses the target cylinder and then the reverse parent homotopy. Its composite with the backward map is exactly the retracing family. Two applications of parametric descent give the relative return homotopy on the actual Span.

In particular, the proof does not choose a path homotopy separately for each `a : A`, and does not assume compatibility of unrelated chosen homotopies.

## Reproduction

From the workspace root:

```sh
python3 research/homotopic_parent_attachment/verify.py
```

This uses the official bundled `toolchains/lean-4.35.0-darwin_aarch64/bin/lean` and the stable Lake environment. It compiles all three complete sources, in order, into fresh `evidence/objects`, then checks all 80 public declarations using those objects first in `LEAN_PATH`. It records the actual recursive import-header closure and configuration hashes before and after, all compiler commands and logs, the exact declaration list (including leading whitespace), forbidden-token checks, unresolved imports, and standard-axiom checks. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Frozen source hashes are in `source-freeze.json`; the independent peer should use a distinct evidence directory and must not edit the proof sources.
