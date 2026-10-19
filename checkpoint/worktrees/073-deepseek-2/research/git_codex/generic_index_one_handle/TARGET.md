# Genuine p1 cubical lifting for any Hausdorff target

Sole write directory: this directory. Old p1/p2/p3 mathematics and evidence,
other worktrees and Git are read-only/no-operation. Source: Lashof, Aarhus1970,
printedpp312–317; this closes the arbitrary-target single-index-one-handle
consumer described in three_handle_after_consumer/REPORT.md §§4–5, not fullB.

Use the UNCHANGED flat LashofHandleContract identity and Euclidean4 source,
original expanded, collar, handleCore, attaching, outerAttaching, Cube/front,
RegularFamily and AgreeNear. No replacement chart, geometry or germ definition.
The original geometric framing x0/transverse is unchanged. Pure compression,
CompactModelWindow/W₀, model self-compression and the Q-generic normalized
special theorem are reused, not reproved or modified.

Public terminal, namespace LashofGenericIndexOne:

```lean
theorem exists_original_cubical_handle_extension
    {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (k : ℕ) (U : TopologicalSpace.Opens Euclidean4)
    (hUE : (U : Set Euclidean4) ⊆ expanded) (houter : outerAttaching ⊆ U)
    (f : RegularFamily (Cube k) expanded Q)
    (g : RegularFamily (Cube k × unitInterval) U Q)
    (hfg : AgreeNear attaching f.eval (g.along (front k))) :
    ∃ (N : TopologicalSpace.Opens Euclidean4) (_hMN : handleCore ⊆ N)
      (hNE : (N : Set Euclidean4) ⊆ expanded)
      (F : RegularFamily (Cube k × unitInterval) N Q),
      (∀ (p : Cube k) (x : N), F.eval ((p,0),x) =
        f.eval (p,⟨x.val,hNE x.property⟩)) ∧
      AgreeNear attaching F.eval g.eval
```

Also define CubicalIndexOneHandleInput Q with that literal quantification and
prove cubical_index_one_handle Q without hmodel. Instantiate Euclidean4 to the
exact old public Prop as a backwards-compatibility consumer. Nonvacuity is the
existing literal all-k inclusion input with U=collar and nonempty attaching;
k=0 is retained, not an excluded base case.

Construction order is essential. First, on the straightened original whole
g:RegularFamily P collar Q, use GenericFiniteFactorizationCover to produce
finite centered charts. Fix its compact C to the ACTUAL attaching set (already
compact inside collar). Each chart's V, wholecollar R/inverse, center, τ and
open L⊃attaching are produced BEFORE any future shrinking front D/germ A.
After a chart and future D/A are given, model self-compression sends the ENTIRE
closureW₀ into A∩L and closureM₁ into D, preserving core/expanded/collar exact
images and fixing attaching. Thus no desired large source/germ is assumed.
Normalize only R(a(0,0)), not the whole original front, invoke the real Q-generic
special theorem, then restore the same chart and original source.

Use existing incoming-face pair homeomorphism and finite-grid/closed-parameter
pasting primitives, with fresh generic-Q Stage/fold consumers preserving whole
original front and common same-g germ under finite spatial shrinkings. Produce
the chart cover and subordinate mesh; finite cover/future stage/total regularity
or a wanted model extension cannot be final inputs. Actual source compression
and inverse finally restore the SAME original U/f/g and original attaching germ.
No assumption that the original immersion image lies in one target chart or
that original g/base fibre is globally injective is allowed.

Generic factorization3 author source/objects come from the auto-codex-3 frozen
33825281c0a1451c7cc07a3e5f12e0c7bc0feda3 package and its exact author gate.
It is author/provenance verified, pending opposite acceptance; do not upgrade it.
Old p1 flat compatibility/native caches retain their existing receipt boundaries.
This new package needs official4.35 whole fresh/all-owned/std3/safety, exact
source/object/actual loader hashes and author FINAL for later independent review.
No arbitrary-source germ Kan fibration, spatial exhaustion, fullB, S2 or
Poincaré is asserted.
