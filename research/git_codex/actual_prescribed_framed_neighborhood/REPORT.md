# Actual prescribed-framing native normal neighborhood

Dispatch `e2fb3368d4`; task bytes and reported host predecessor
`bcc480cfbed0718bf0b5b368d2c5178fe271dcd5` are recorded under `environment/`.
This packet's writes are confined to `actual_prescribed_framed_neighborhood/`.
The preceding embedded-neighborhood packet is sealed and unchanged: all 160
manifest entries were rehashed. No Git, model/subagent dispatch, foreign writes
or plumbing work was performed.

## Proved raw contracts

Both frozen raw generic targets are proved. They take the same smooth native
`d : ℂ → X`, an arbitrary compact `S`, an open `O ⊇ S`, native source rank and
target interiority along `S`, and two GIVEN actual tangent sections `v 0`, `v 1`
along `d`, smooth on `O`. The only normal-frame algebraic hypothesis is linear
independence of their actual classes in
`TangentSpace JFour (d z) / range (mfderiv IPlane JFour d z)` for `z ∈ S`.

There is **no `ContractibleSpace S` hypothesis**, no normal-family/local-inverse
input, and no desired full-jet continuous-linear equivalence input. The output
contains open `Ω ⊇ S` with `Ω ⊆ O`, positive `ρ`, and an actual family `H` jointly
native smooth on `Ω ×ˢ ball 0 ρ`. On the whole produced `Ω`, not merely on `S`:

* `H (z,0) = d z`;
* its full actual native differential is a constructed continuous-linear
  equivalence `L`;
* `L (a,0) = mfderiv IPlane JFour d z a`;
* `L (0,w) = w.re • v 0 z + w.im • v 1 z`, with exactly the supplied sections.

The actual derivative has full rank throughout the product, and `H` is locally
a native smooth diffeomorphism throughout it. The separate embedded target adds
genuine `InjOn d S` and produces `IsOpenEmbedding` of the entire restricted
product into the SAME native half-space target `X`. It preserves the SAME
constructed `H`, sections, and prescribed jet by shrinking their room.

Public entry points in namespace
`Poincare4D.ActualPrescribedFramedNeighborhood`:

| Module | Theorem |
| --- | --- |
| `PrescribedImmersiveConsumers` | `prescribedFramedImmersiveFinal` |
| `PrescribedEmbeddedConsumers` | `prescribedFramedEmbeddedFinal` |
| `PrescribedImageInverseConsumer` | `rawPrescribedFramedWithImageInverseConsumer` |
| `OriginalPrescribedFramedConsumers` | `originalPrescribedFramedConditionalFinal` |

The image-inverse consumer has the same raw prescribed inputs and adds an actual
homeomorphism from the product onto its full image, with forward map exactly
`H`. The image is open by the accompanying open embedding. Native smooth local
inverses are present as actual partial diffeomorphisms in the local-diffeomorphism
conclusion.

## Core construction

`PrescribedBlock.lean` proves injection of the actual block
`D.coprod (frameColumn v)` from injection of `D` and the GIVEN quotient-column
independence. Applying the actual quotient map kills the horizontal term;
independence forces equality of the two real normal coordinates; injection of
`D` then forces equality of horizontal coordinates. Finite dimension four gives
surjectivity and the genuine continuous-linear equivalence. No full-jet success
data or quotient basis is assumed.

`PrescribedProductJet.lean` identifies the actual full derivative with that block
using native chain rules for the horizontal and vertical restrictions. This
identity is established before any invertibility conclusion.

`PrescribedFramedImmersiveCore.lean` uses the existing raw subordinate-atlas
producer to construct actual finite charts, weights and cutoffs. It feeds the
GIVEN sections directly to `rawConstructedNormalFamilyConsumer` and
`weighted_master_normal_first_jet`. It never calls the global free-frame chooser.
The quotient argument establishes the actual zero-section rank on `S`; native
rank openness and compact tube shrinking extend the rank uniformly. Actual
native interior-chart inverse-function suppliers produce local inverses at
`S × {0}`. Their open local-diffeomorphism room is included in a final compact
product shrink. The actual block identity plus full rank supplies the exact
prescribed invertible jet at every point of the produced `Ω`.

`PrescribedFramedEmbeddedCore.lean` starts from that same immersive producer.
Actual `InjOn d S` gives injection of `H` on `S × {0}`. The sealed compact
bad-pair-separation lemma gives a single open injective room. A further product
restriction preserves the family, prescribed jet, rank and local diffeomorphisms;
local openness plus the independently proved injection gives the open embedding.
The inverse-function theorem is never treated as a global injection theorem.

`FreeFrameCorollaries.lean` proves BOTH older free-frame immersive and embedded
targets from these new prescribed producers. Global free-frame selection occurs
only in these corollaries. The primary construction works with the original
arbitrary given sections and does not reselect or identify a new frame.

`EmptyCoreConsumer.lean` applies the general embedded theorem to the actual empty
core with arbitrary supplied smooth sections and no contractibility instance.
All rank/independence/injection conditions on that core are discharged vacuously.
The primary proof also permits empty `S`; the true finite-atlas supplier already
handles it with its zero-chart construction.

## Original A/D connection and its explicit conditions

`OriginalPrescribedFramedCore.lean` preserves the same actual original disk `β`,
whole collar, boundary comparison, signed arcs, boundary-clean finite isolated
double-point packet, protected compact collar and relative homotopy. For that
very `β`, it proves the prescribed embedded neighborhood conclusion only under
all of the following actual inputs:

1. An open source neighborhood `V` of `planeCoordinates ⁻¹' lens`.
2. The actual prescribed tangent sections along that `β`, smoothly bundled on
   `V`, with genuine quotient independence on the entire core.
3. Genuine `InjOn β (planeCoordinates ⁻¹' lens)`.

None of these framing or injection conditions is inferred from finite double
points, absence of triple points, or a newly chosen free frame. In particular,
this connection does not produce an extension of prescribed Whitney boundary
framing or prove its obstruction vanishes.

## Actual compilation evidence

| Checkpoint | Audited declarations | Receipt |
| --- | ---: | --- |
| Actual quotient block and full native jet identity | 8 | `CP1_ACTUAL_PRESCRIBED_BLOCK_AND_JET.json` |
| Exact raw prescribed immersive producer | 11 | `CP2_RAW_PRESCRIBED_IMMERSIVE.json` |
| Exact raw prescribed embedded producer | 14 | `CP3_RAW_PRESCRIBED_EMBEDDED.json` |
| Original conditional consumer and all owned modules | 26 | `CP4_ORIGINAL_CONDITIONAL_AND_ALL_OWNED.json` |

The final gate covers all 16 owned proof modules, including private/generated
declarations, and all four declaration-free audit modules. Every owned
declaration has transitive axioms contained in
`{propext, Classical.choice, Quot.sound}`. The gate rejects owned axioms,
unsafe/partial declarations and implementation substitutions. Both Target files
were frozen and compiled before their respective Cores and are byte-identical
to their freezes. All three full raw consumers were text-compared against their
frozen propositions.

Official Lean 4.35.0 Release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` was actually
queried; its executable hash is pinned. Twenty of 24 build attempts passed.
All four failures remain with their exact source snapshots and logs: two
product-jet tangent/coercion normalization failures and two immersive-Core
elaboration/coercion failures. No watchdog failure occurred. The wrapper retains
the 240-second and 5-GiB limits and binds each attempt to its exact source,
archived environment, log and successful object when applicable.

Eighteen used supplier source/object/success-receipt triples are pinned with
snapshots. `environment/verify.py` checks those live pins and their first-resolved
objects, all build histories, current successful source/object matches, both
freezes, exact consumers, all-owned gate coverage, and all 160 sealed predecessor
manifest entries. `RECEIPTS.json` indexes every attempt. `MANIFEST.json` hashes
every packet file except itself.

## Honest remaining scoped DAG

The assigned generic prescribed immersive and embedded contracts and required
conditional original connection are complete. The original geometric route
still needs these separate nodes:

```text
actual prescribed Whitney boundary framing
  + proof/correction of its obstruction and a genuine smooth global extension
  → actual sections satisfying this packet's raw framing conditions

genuine embedding of the SAME relevant original core
  → this packet's explicit InjOn input

those actual framing and embedding inputs
  → this packet's prescribed native embedded normal neighborhood [PROVED]
  → actual boundary-compatible Whitney move and controlled geometric cancellation
    [NOT PRODUCED HERE]
```

A self-intersecting original `β` need not satisfy injection; finite self-pairs
and no triple points cannot replace it. This packet supplies no new embedded
DET core, no semantic upgrade from a locally-flat topological disk to a globally
smooth embedded disk, and no original framing-obstruction-zero theorem.
Compatibility with finite double-point plumbing remains CLI1's separate
allocation and is not claimed here. All-pair selection, actual geometric
cancellation, proper infinite assembly, the same-`W` product, and the original
4D topological Poincare theorem remain uncompleted by this packet.
