# Shared associated design and α/β meeting

LEAD-CX-JOINT-ASSOC, phase 1, 2026-11-13. The original
`poincare_4d_topological` remains INCOMPLETE. This package freezes interfaces
and proves elementary readout/representation checks. Geometric production is open.

## Source association

F denotes the supplied Freedman 1982 text, SHA256
`c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf`.

| Datum | Printed page and F lines | Frozen representation |
|---|---|---|
| Original signed, infinitely extendable tree T and S–B compactification | pp.394–395, F1573–1642 | Existing R2 `SBDefiningData T`, with its explicit projection to the ancestor type accepted by β |
| Words encode distinct edges, even when their real endpoints agree | pp.398–399, F1753–1760,1771–1773 | `List Bool`, with false/true representing ternary 0/2 |
| Ordered finite family of six-stage packages on each edge | p.399, F1774–1784 | Ordered component indices, local complete trees whose first six stages are read, root correspondence, and signed port-path equations |
| Ordered sixth-stage standard generators | p.399, F1775–1782 | A finite generator order equivalent to the sigma of actual `PortIndex packageTree 5` |
| Child components correspond to the parent generators | p.399, F1778–1787 | Explicit equivalence for each digit and terminal-path/child-root equations |
| All-two branch represents T | p.399, F1788–1789 | Finite-prefix equality with T on `List.replicate n true` |
| Lower sibling's eventually-all-two tail embeds into upper sibling package | p.399, F1790–1797 | R2 `SourcePlacement` for each upper package, with its actual embedding, boundary and spine controls, and all-depth tail-path equations |
| Labels produced by controlled reembedding | pp.399–400, F1801–1821 | Named open geometric producer from a supplied source placement |
| Nested compact branch embeddings, common initial six-stage blocks and negative marking | p.400, F1822–1832 | Continuous whole-compactification embeddings, finite-stage comparisons, range nesting and marked negative equations |
| Frontier overlap controlled through the common finite part | p.401, F1862–1872 | Explicit overlap containment in the common finite-stage image. The exact printed frontier identity needs the forthcoming open next-attaching-face model |
| Realization of the compact design, followed by its open restriction | pp.401–405, F1873–1917,1954–1989,2022–2051 | Open `g : DesignSpace S → D.Retained`, its image equation, and disk/gap boundary binding. Compact design extension remains an additional open geometric obligation |
| Chosen transported disks | pp.406–409, F2062–2085,2121–2128,2216–2230 | One theta, bijective disk indexing, parameter maps and pointwise transport, with hole/gap-frontier equations including the central hole |
| Protected collar and relative approximation | pp.412–414, F2297–2349,2354–2374; p.421 F2681–2692 | The same prescribed collar maps and positive-majorant β obligation, with one selected r |

## Shared data consumed by the two packages

The source record has a combinatorial layer `OrderedAssociation T`. Its readout
is a literal `ActualAlphaDesign.CantorTreeCode`. Its fields specify six-stage
local paths and incidence. The elementary readout theorem proves the existing
`IsCantorTreeCode` finite-prefix predicate. Geometric association adds actual
R2 sibling-tail placements and continuous compact branch embeddings. These data
have no recognition or common-quotient field.

The meeting layer chooses the SAME readout S, admissible theta, ancestor-type B,
metric Y, exact alpha quotient qA, continuous design descent f, embedded g, quotient
coordinate r and collar maps. Its disk indexing uses the literal model
`placedDisk p (theta e p)`. A separate gap indexing includes the central type-III
hole as well as the disk-bearing holes. The old β record's independent Nat-indexed
disks are bound to these choices by actual parameter maps and pointwise equations.

The frozen alpha target accepts T, S, theta, Y and qA. It returns f with quotient
and properness certificates. The joint record stores f as a continuous map. Descent uniqueness transfers the
alpha quotient and properness certificates to that same stored map. The meeting
equation uses that f. The beta target accepts
EXACTLY `DesignSpace S`, f and the new design collar. A compiled adapter verifies
this substitution against the frozen beta definition. The chosen r also appears
in the separately named β recognition obligation. The joint producer is an
unproved proposition with existential output. No association or meeting record is
silently assumed inhabited.

## Collar binding

For the consumer tower Q, supply a marked model map
`model : P.X ≃ₜ D.Retained`, a factor-radius normalization
`nu : OpenHandle Q ≃ₜ IdealHandleModel.Handle`, a design collar c and a transport
`delta : OpenCollar Q F.cut → OpenCollar T B.cut`. The required equations are

```
g(c(v)) = B.collar(v)
r(B.q(g(z))) = f(z)
model(P.collar(u)) = B.collar(delta(u))
f(c(delta(u))) = qA(nu(u.val))
nu(u.val) ∈ protectedCollar
```

The normalization has BOTH coordinate equations, multiplying base by 4/R_Q and
normal by 4/normalRadius. This yields the quantitative base threshold 7R_Q/8.
The consumer cut must support the displayed inclusion or a separately justified
collar normalization. These data do not follow from an arbitrary radial cut.
The selected beta r is reused in `actualBetaRecognitionTarget B r` and in the
whole-consumer output. The named target keeps properness and arbitrary positive
source-majorant approximation explicit.

## Scope correction for item 3

A genuine geometric instance contains actual `SourcePlacement` values and
infinite compactification/branch embedding data. Constructing even the unary
example would require geometric input that this statement-only task leaves open.
We provide a nonempty finite ordered readout example and keep its geometric
extension as a named open statement. The report records this as PARTIAL for the
requested full geometric non-vacuity instance.

The alpha package proves `repeatedCode_valid` for EVERY nonterminal T. Repetition
across Cantor words imposes no uniformity across levels of T. A varying-sign unary
example compiles with that witness. Consequently a universal rejection “unless T
is uniform” cannot follow from the frozen alpha definitions. The sanity module
checks that the repeated-code proof alone cannot provide the additional ordered
package/geometric record, and exhibits the nonuniform valid code explicitly.
Any stronger rejection must specify a fixed package/tail law first.

## Unified dependency boundary

All new modules import both frozen halves in the lead-prepared unified environment.
The audit walks the full constant closure of EVERY delivered declaration, including
its type and value, and throws when a referenced constant is absent. It then checks
safety and the three permitted axioms. This addresses the missing-constant behavior
of `collectAxioms`. Environment and frozen dependencies remain read-only.

## Final implementation and verification

The frozen modules are `JointAssociationTarget` and `JointMeetingTarget`.
`JointMeetingChecks` compiles the alpha specialization, uniqueness of the selected
continuous descent, the beta design identification, and the conditional beta
consumer with the selected r. `JointAssociationSanity` supplies `unaryOrdered`,
its valid readout, and the explicit varying-sign repeated-code checks.

The geometric record binds sibling source placements to their lower eventually-
all-two tails by full signed path sets at every six-stage depth. Actual package,
sibling and branch maps commute in D.K. The overlap containment applies at the
FIRST differing digit, with equality of the preceding words. Continuous branch
maps specify their behavior at compactification points.

`BranchBinding` identifies the model's central Cantor-height slices with selected
subsets of those same actual positive frontiers. The model uses the inherited
radius-3 base disk and the ternary coordinate
`sum_n (if c n then 2/3^(n+1) else 0)`. The slice domain is explicitly required
to lie in the actual positive frontier and the retained ambient part. Its image
and pointwise equations bind it to Meeting.g. Completing the full compact design
extension, all collar pieces of the frontiers, and Freedman's exact frontier
intersection identity remains DESIGN-OPEN. The current overlap containment is a
necessary control condition. It does not replace the printed identity in a future
full Theorem 5.3 formalization.

The release status is PARTIAL for item 3's full geometric non-vacuity request.
The finite ordered association and both frozen-interface instantiations compile.
All five final official builds exit 0. The official throwing audit covers 217
roots and 49,797 constants, including the accepted `idealTheorem81_holds` in this
unified environment. It traverses type and value references, rejects absent
constants, and checks transitive axioms. Delivered implementations receive the
implementation-alias check as well. Imported core implementation aliases occur
in this closure. The first audit probe overapplied that last check to
`Lean.Name.anonymous`, and the final gate corrects its scope. Unsafe and partial
constants still fail the walk. The negative unknown-root probe fails at the
intended explicit lookup.
