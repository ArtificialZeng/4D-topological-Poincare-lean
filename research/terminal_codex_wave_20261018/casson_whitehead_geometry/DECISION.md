# Decision on the next Casson geometric producer

This is a bounded source-level decision, not a new geometric theorem. The
accepted arbitrary-finite marked pair and infinite corrected block quotient
remain proved. No Whitehead recognition or Casson standardness is claimed.
`ContractCheck.lean` only checks the exact types of accepted results; none of
its declarations is a new mathematical producer.

## What the primary source requires

I read the complete text and inspected rendered pages 394 and 395, including
footnote 8, and Diagrams 2.2, 2.3, 2.4, 2.5 and 2.7 on printed pages 376-378
and 380 of Michael H. Freedman, *The topology of four-dimensional manifolds*,
J. Differential Geometry 17 (1982), 357-453, DOI
[10.4310/jdg/1214437136](https://doi.org/10.4310/jdg/1214437136).
The local primary PDF is `research/sources/freedman1982.pdf` under the project
root; the inspected page images are in `evidence/primary/` here. The web
publisher endpoint was inaccessible; the mathematical reading uses that
local primary PDF, not a secondary summary.

1. Page 394 constructs the signed ramified Whitehead circles in the other
   boundary solid torus of a standard handle, thickens them smoothly, and
   uses their preferred zero-linking normal framings for subsequent stages.
2. Footnote 8 characterizes the attaching framings by the filled **ball pair
   with an unknotted retained solid torus**. It does not prescribe a
   diffeomorphism at every point of a previously selected solid-torus chart.
3. Page 395 chooses the relatively embedded handles as standard slices of
   the whole unlink, up to isotopy. The theorem really is printed as
   **Theorem 2.2** on this page. It asserts a diffeomorphism of pairs. Its proof
   identifies the link consisting of the dot-bearing circles **together with
   the retained attaching region** after cancellation.
4. Diagram 2.5 records both the clasped component and the generator's zero
   framing. Diagram 2.7's cancellation rule transports all material through
   its disks, including marked regions and framings. These are relative
   geometric requirements, not just a computation of a generator's homotopy
   class or a local crossing sign.
5. The caution on p.377 explicitly distinguishes the preferred zero parallel
   from the original self-plumbing product parameterization: the latter has
   linking number twice the signed self-plumbing count. This supports keeping
   the actual normal correction and checking its independent framing meaning,
   even when only the torus's range enters a pair statement.

Thus the paper's statement is smooth, but **setwise as a pair**; the framing
class is additional geometric content. It does not demand an ambient isotopy
of our literal quotient fixed on both whole ports and the retained torus,
followed by a smooth map satisfying prescribed formulas for every original
normal parameter. That stronger package in `NEXT_GEOMETRIC_CERTIFICATION.md`
is one possible sufficient implementation, not a necessity established by
pp.394-395. I do not adopt it as the next mandatory task.

The explicit corrected model can instead be compared topologically, with
the relevant framing and gluing compatibility proved, to a separately
constructed smooth standard model. That would not assert smoothness of the
old coordinate maps. It would allow smooth geometric operations to be done
on the independent model and transported topologically, subject to proving
the needed finite-stage compatibility. It is a proposed route for the
topological formalization, not a claim that the printed smooth theorem has
already been formalized.

## The exact accepted frontier

All paths in this section are relative to `stable435/formal`.

| Existing source | Actual content relevant here |
|---|---|
| `Poincare4D/Freedman/Casson/FiniteCancellation/FiniteMarkedPair.lean:286,309` | `finitePair sign` constructs the homeomorphism from the literal corrected filling to `CompactHandle n`. `finitePair_outer` fixes every outer parameter, including normal zero and rim. Only the finite sign data are inputs. This supplies the **topological finite-pair calibration** analogous to footnote 8. |
| `Poincare4D/Freedman/Casson/TreeRealization/ActualFiniteCaps.lean:25,58` | `cap` is the actual zero-child inclusion transported by that proved pair. `cap_trace` identifies its entire original attaching solid torus with the explicit parent tube. It is not a standard-slice certificate. |
| `Poincare4D/Freedman/Casson/TreeRealization/ActualTreeRegions.lean:24,117` | `nodeEmbedding` composes those actual caps; `node_trace` retains the full seam at every depth. |
| `Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockRelation.lean:19` | `Edge.seam` is defined independently from the original corrected child mark and explicit parent attachment, with the same whole parameter. It is not defined as an evaluation kernel. |
| `Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockQuotient.lean:77,83,88` | `homeomorph T : BlockUnion T ≃ₜ Complement T` has only the tree as input; it preserves each original block point and the entire root torus. It retains physical boundary and removes the whole cap limit. |
| `Poincare4D/Freedman/Casson/FiniteCancellation/SingleKinkCancellation.lean:124,129,145` | A constructed `parentComparison` to the independent `StandardDottedComplement.Space (1/2)`, the exact restricted-generator equation, and `filledToReference` already exist. There is no independent Whitehead formula for the retained torus in these signatures. |
| `Poincare4D/FiniteCorrectedOuterMark.lean:39,81` | The corrected normal phase is explicit, while the **range** of the corrected solid torus is exactly the raw torus's range. Setwise recognition alone therefore cannot detect that normal correction. |
| `Poincare4D/FiniteKinkBoundaryAtlas.lean:80` | The actual boundary atlas proves `IsManifold ... 0`. This is not a compatible smooth-atlas theorem. This fact forbids relabelling the existing maps smooth, but does not require a smooth-atlas overhaul for a topological comparison route. |

Neither `finitePair` nor `InfiniteCorrected.homeomorph` has a remaining
Whitehead hypothesis to fill. They are closed results, not pending consumers
of a missing certificate. A new result must identify their **geometric
interpretation**, rather than reprove their nested-set or quotient machinery.
The tree theorem even allows terminal vertices; the paper's Casson handle
also requires indefinitely extendible branches and the stated boundary
deletion. Those distinctions are not removed by a one-block result.

## One concrete next producer, with a direct existing consumer

The next producer should be **topological relative recognition of the
independent framed Whitehead one-block pair**. Here is a precise sufficient
interface. It deliberately does not demand a smooth ambient isotopy of the
old charts. It is a sufficient implementation choice, not a claim that the
paper forces this particular normalization.

Fix `b : Bool`, put `s : Fin 1 → Bool := fun _ => b`, and use the actual finite
tube radius

```
r := ExplicitFiniteGeneratorTubes.radius s 0.
```

Its positivity and `r ≤ ExplicitPeriodicTube.radius b` are already proved
by `FiniteSingleCancellation.tubeRadius_pos` and `tubeRadius_le`. Let

```
P_b := GlobalSelfPlumbing.Space b
K   := StandardDottedComplement.Space (1/2)
O   := FiniteKinkPorts.OuterTorus 1
O_b(a) := GlobalSelfPlumbing.outerMark b
  (FiniteSingleCancellation.outerCoordinates
    (FiniteCorrectedOuterMark.markingTwist s a))
F_b := SingleKinkCancellation.parentComparison b
R(theta,w) := StandardDottedComplement.referenceTube ... (theta,w)
```

**Independent target that must first be constructed:** fix the standard
dotted disk in the standard four-ball and the signed Whitehead clasped
component of Diagram 2.5. Take a small smooth solid-torus neighborhood of
that component with its Seifert zero-linking parallel, and identify the
complement of the standard disk neighborhood with the explicit `K`. This
gives a fixed embedding `W_b : O → K`. Its construction, sign/mirror
convention, smoothness, disjointness from `R`, and preferred parallel must
come from that diagram/standard-ball construction. `W_b` must be defined
**before and independently of** `F_b`, `finitePair`, or the actual cap images.
Defining it as `F_b ∘ O_b`, or as an image of `cap`, would not solve this task.
No such independent `W_b` is supplied by the targeted accepted sources.

The proposed producer then constructs, from this actual sign data, maps
`A_b : K ≃ₜ K` and `e_b : O ≃ₜ O` with:

```
A_b (R(theta,w)) = R(theta,w)                       for every closed-disk parameter;
A_b (F_b (O_b(a))) = W_b (e_b(a))                   for every a : O;
e_b is isotopic to id through homeomorphisms of O.
```

Here the last clause is a precise sufficient way to preserve the longitude
and meridian classes, hence the independently specified framing. It allows
reparameterization of the retained torus. The isotopy is only on this
abstract solid torus, and is not asserted smooth, or extended to the old
parent relative to its ports. Requiring `A_b` to fix `R` pointwise reuses a
normalization the accepted generator comparison already supplies. A proof
could use a more general generator reparameterization, but would then have
to construct its extension over the attached handle; a bare range equality
is not enough for the current gluing API.

This target is noncircular: neither the ambient relative comparison nor the
framed isotopy is an input; they are the missing outputs. The independent
link has a fixed geometric definition. The displayed specification is a
mathematical next task, **not a compiled Lean declaration**: `W_b` and this
recognition have not been constructed in the present deliverable.

The direct existing consumer is
`DifferentialGeometry.Topology.adjunctionHomeomorph` in
`stable435/differential-geometry/DifferentialGeometry/Topology/Attachment/Homeomorph.lean:38`,
already used by `SingleKinkCancellation.filledToReference` at line 145.
For clarity its two essential hypotheses are literally

```
hi : ∀ u, B (i u) = j (a u)
hφ : ∀ u, F (φ u) = ψ (a u)
```

To consume the proposed producer, apply it to the *reference filling* with
`i=j=attachingInclusion r`, `φ=ψ=R`, seam equivalence `a=id`, cell
homeomorphism `B=id`, and parent homeomorphism `F=A_b`. The first equation is
reflexive and the second is the producer's whole-`R` fixed equation. This
constructs `A_b⁺` on the reference filling. Composing the **existing**
`filledToReference b hr hle` with `A_b⁺` gives a comparison of the actual
filled parent that also carries its retained marked torus to the independent
`W_b ∘ e_b`. The original generator shift and complete normal disk survive.
This is a concrete use of an existing Casson gluing construction, not a new
record assuming the desired comparison.

The downstream existing objects remain `cap`, `nodeEmbedding`, `Edge.seam`
and `InfiniteCorrected.homeomorph`. Extending the one-block result to their
arbitrary-finite, recursively compatible geometry still needs construction;
one must keep both legs of each original seam coherent. Nothing here asserts
that arbitrary per-node setwise homeomorphisms automatically descend through
the original parameterwise edge relation. Nor does this target alone certify
all standard-slice choices, boundary deletion, mapping-cylinder arrangement,
mitosis, engulfing, or shrinking.

## Why a small Hopf/gauge calculation is not the missing producer

The useful local calculations already exist. With `epsilon(b)=1` for
`b=false`, `epsilon(b)=-1` for `b=true`, and `c_b=pi` or `0` respectively,
`GeneratorHopfBand.actual_local_hopfProduct` proves

```
z1 * planeTwist b z2 = (rho1 * rho2) * exp(i * (c_b + epsilon(b)*v))
```

on the original local coordinates. `full_port_hopfProduct` proves at **both**
complete original ports, including `w=0` and the normal rim,

```
hopfProduct b (if side then signedSwap b (z,w) else (z,w))
  = z * planeTwist b w.
```

`GeneratorSeifertSurface.condition_port_iff` already descends the surface
condition through these whole ports. Its restricted-tube theorem reads the
complete small tube by `Im w=0`. `ExplicitFiniteGeneratorTubes` retains
`u=Re w` and `v=Im w`, not just the central circle.

For completeness the two local endpoint formulas in
`BoundaryPeriodicLocal.coordinates_left/right` are

```
left:  (gap, pi/2+u/2, pi/2-epsilon(b)*u/2+v)
right, b=false: (-gap, pi/2+u/2+v, pi/2-u/2)
right, b=true:  (-gap, 3*pi/2+u/2-v, 3*pi/2+u/2).
```

They hold for `|u|<gap` and every real `v`, hence for the entire sufficiently
small closed normal disk. The accepted generator comparison is

```
F_b(tau_original(theta,w)) = R(theta-3/4,w).
```

The shift extends over the whole attaching disk by `diskShift`; its normal
coordinate is unchanged. The corrected outer marking multiplies its normal
coordinate by `phase(theta)^correction(s)`, with `correction(s)=-2` for
`b=false` and `+2` for `b=true`. These data are retained, not discarded by
taking centers or identifying with historical weak chosen tubes.

Replacing the clipped phase weight by a smooth endpoint-constant weight
would preserve the Hopf combination algebraically. It would **not** identify
the retained torus relative to the independent dotted disk and generator.
The global attaching curve outside those local ports is not determined by
the displayed Hopf identity. Similarly, the already proved unknotted retained
torus *after filling* does not by itself recognize its two-component position
relative to the deleted slice. There is no outstanding local angle identity
in the cited gluing signatures which, once proved, produces `W_b` or `A_b`.

Accordingly I constructed **zero new geometric producers**, and did not add
an irrelevant gauge lemma or a conditional Whitehead theorem. The precise
source-level gap is the independent signed Whitehead solid-torus model and
its framed relative recognition above. The existing Hopf/whole-port facts
are genuine inputs for that construction, but do not discharge it.

## Verification scope

`ContractCheck.lean` contains seven explicitly labelled checks of accepted
contracts; their parameters are only the original finite sign data, tree,
port points, or allowed radii. They introduce no geometric hypotheses. Both
that complete source and `Audit.lean` are compiled with the official native
Lean, with explicit output paths here. The auditor imports the compiled
modules and uses native `collectAxioms` on every declaration belonging to
either module, including the auditor's generated/private declarations.

The final results, actual loader map, logs, source/object hashes, and exact
environment are recorded in `verification.json` and `evidence/`. Accepted
native dependencies are reused read-only; they are not newly rebuilt or
independently reproved. The checks validate this report's accepted source
contracts. They do **not** prove its proposed producer or the original
Poincare theorem.
