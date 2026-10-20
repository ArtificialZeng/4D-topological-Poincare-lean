# Actual opposite two-marked closed collar patches

Task `CX-ACTUAL-OPPOSITE-CLOSED-COLLAR-DATA`. This is a new proof-author packet,
not an independent review. The mathematical source compiled on its first
official Lean4.35.0 run with an empty log. The ONE final all-owned axiom/safety
audit is recorded in the packet receipts. Another engineer owns independent
semantic acceptance of the new source.

## Exact actual output

Namespace `Poincare4D.ActualOppositeClosedCollarData`; module
`ActualOppositeClosedCollarData`. The theorem
`exists_actual_closed_opposite_physical_collar_patch` has only explicit inputs

```
(F : CofinalFamily R) (n : ℕ) (x : frontier (oppositePhysicalTail F n)).
```

It supplies ONE actual record

```
d : ClosedCollarPatch (oppositePhysicalTail F n)
      (oppositePhysicalTail_isClosed F n) (actualBand F n) x
```

and all three whole-closed-product laws together:

```
d.collar z ∈ range (frontierInA (oppositePhysicalTail_isClosed F n))
  ↔ (z.2:ℝ)=0

(d.collar z : W) ∈ range bottom ↔ (z.1 : W) ∈ range bottom
(d.collar z : W) ∈ range top    ↔ (z.1 : W) ∈ range top.
```

Here W is the literal original capped cylinder. The base on the right is the
original actual frontier point in d.carrier. Both physical markings concern
the SAME d, rather than separately selected collar witnesses. The existing
record includes compact carrier, open inner patch containing x, inner⊆carrier,
closed embeddedness of the actual map into C, the original zero section,
whole-product control in O, and the genuinely open inner image in C.

## Actual construction and same-object binding

The side is precisely DS158's
`C = oppositePhysicalTail F n = closure ((physicalTail F (n+1))ᶜ)`.
Its closedness is the already proved `oppositePhysicalTail_isClosed F n`.
The support is precisely `O = actualBand F n`, with no replacement F, side,
support band, Q, exhaustion or index chosen.

The proof internally supplies O's openness from `actualBand_isOpen F n`.
It transports x's actual C-frontier membership through
`oppositePhysicalTail_frontier F n`, and then uses
`physicalFrontier_next_subset_actualBand F n` to prove x∈O. These are outputs
of the existing geometric chain, not added hypotheses of the patch theorem.

The compiled complete actual opposite pair atlas supplies one of three
branches: away from both ends, at the bottom, or at the top. The existing
`exists_two_marked_closed_patch_at_frontier` then directly produces the actual
closed patch. No generic band or one-sided collar is reconstructed here.

At a physical end the original fixed model
`((ℝ × (Fin 3→ℝ)) × Ici (0:ℝ))` is regrouped by the SAME
`Homeomorph.prodAssoc ℝ (Fin 3→ℝ) (Ici (0:ℝ))`, using the existing genuine
`changeSource` chart operation. The independent physical halfline coordinate
is unchanged. Its local compactness is supplied internally from closedness of
`Ici (0:ℝ)`. In the bottom branch the marked transverse sets are the literal
physical zero-clock locus and ∅; at the top they are ∅ and that zero-clock
locus. Away from both ends both sets are ∅. Thus both physical laws are
retained on the same controlled closed collar product.

The final boundary law is stated for `range (frontierInA Cclosed)`. The generic
constructor's continuous `frontierInclusion Cclosed` is definitionally this
same function. No new boundary map or weaker ambient boundary set is used.

## Validation and dependencies

`ActualOppositeClosedCollarData-001` is an official Lean4.35.0 exit0 primary
receipt with an empty log and identical source before/after. The ONE final
`Audit-001` enumerates every declaration owned by the one mathematical module,
rejects owned axioms/unsafe/partial/implementedBy declarations, and makes an
explicit axiom query for the terminal theorem. Final counts and source/log/
object/command identities are in REPORT.json and the frozen local manifests.

The existing opposite pair atlas is consumed through its already compiled
object. The actual C-frontier and compact-side API is external DeepSeek DS158
`37fe72be98cd40166f1d7b5ac13d12215e740aab`. The actual protected band API is
existing DS156. The original two-marked closed patch constructor belongs to
the Codex `c10d3399ee2c74fee53f5be4688e983d1b65ee6a` packet. None of those
sources or objects was modified or rebuilt. The exact opposite-atlas host
commit is recorded in the frozen provenance when supplied by root.

## Scope and handoff

DS159's next consumer is ONLY the actual finite compact cover and SAME-index
peaked cutoffs obtained from these pointwise patches. This packet does not
duplicate that proof. Subsequent actual outside-global Connelly collaring and
ambient two-collar gluing remain separate consumers.

No global outside collar, ambient bicollar or extension, smooth rounding,
relative exchange, Whitney/DET, Casson standardness, proper product or original
Freedman/Poincaré completion is claimed. Only this directory was written; no
Git, Engine, UI, frozen atlas, earlier review report, other author scope,
dependency object or synced source was modified.
