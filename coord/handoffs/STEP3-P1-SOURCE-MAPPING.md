# Step 3 / P1: source mapping and the smallest missing geometric producer

Date: 2026-10-19. Codex `boundary_consumer_packet`. Read-only source/specification
work; no Lean proof, mathematical source edit, queue mutation or commit.

Target proposal: `71032646ffb5c590a9c40b49ae8c779012896074`.

**Conclusion:** the existing `DesignTree` and root/high-child disk family do
not yet supply the source identification needed to call a constructed family
the actual diagonal boxes `B_k^j` of Freedman, or to identify the existing
selected disks with their attached spanning disks. The model supplies enough
explicit geometry to construct a useful **single middle slab between its two
standard children**. That is a bounded next producer. It must remain labelled
as model geometry until the gap/component and disk-incidence identifications
are proved. This is a missing formalized geometric interface, not an assertion
that Freedman's theorem is open or that the established proof is unreachable.

## Source read and notation

Read `research/sources/freedman1982.txt`, the end of printed pp.397–403 and
§6 pp.404–413 (approximately lines 1680–2350), and the necessary restatement
of the three stages on pp.425–431 (lines 2855–3090). Checked
`DesignTree.lean` and `DesignThreadDisks.lean`, with the directly imported
stage-chart descriptions. No whole-library search or rebuild was performed.

The OCR corrupts bars, script B, superscripts and one displayed cross-section
coordinate. Below `mathcal B` means the open removed middle-third boxes and
`B_k^j` their closed components, distinguished from a Cantor branch `B_c`.
The exact printed rational in the displayed cross-section level on p.406 must
be checked in the PDF before copying it into a literal coordinate contract;
none of the conclusions here depends on guessing that damaged formula.

## 1. What the original boxes and disks actually are

### The design before the holes

Printed pp.398–401, lines 1740–1893: the dyadic bookkeeping tree has finite
words in `{0,2}` and a single unbranched initial edge. Its edge labels are
ordered finite unions of **six-stage towers**, with their ordered fundamental
group generators. The two outgoing labels have component counts prescribed
by those generators; the labels also obey the embedding/re-embedding
constraints. Matching Cantor prefixes give matching first `6(n+1)` stages,
including the frontier compatibility in the addendum to Theorem 5.3.

Printed p.402, lines 1897–1917: after reindexing in six-stage blocks, the
coherent three-dimensional solid-torus stages over Cantor levels are thickened
in the radial collar coordinate to produce four-dimensional `X_k`.
The first stage occupies the whole collar interval; the second occupies its
two outer thirds, with the deeper solid-torus stages. The paper defines

`mathcal B_k = interior(X_k) ∩ {radial coordinate in the kth open middle thirds}`,

and `mathcal B = ⋃ k mathcal B_k`. The closed design domain is the standard
closed handle with these open boxes and the interior of `D' × D'` removed.
The union of generalized Whitehead continua is the limiting decomposition
associated to the nested `X_k`.

### Diagonal and upper-diagonal boxes

Printed pp.405–406, lines 2046–2051 and 2077–2098:

- The nonexceptional **holes** are the closures of components of `mathcal B`.
  The exceptional hole is `D' × D'`.
- A diagonal `B_k^j` is at depth k in the nesting and in a kth middle-third
  radial gap. The superscript j enumerates the ramified components; it is
  not just a depth or a Boolean bit.
- The upper-diagonal `B_{k-1,k}^j` uses the **same closed kth middle-third
  radial gap**, but `X_{k-1}` instead of `X_k`.
- Each box has the topology of `S¹ × D³`, equivalently the displayed
  `S¹ × D² × I` with corners. A distinguished interior level intersects it
  in a three-dimensional solid torus `b_k^j` or `b_{k-1,k}^j`.
- Within an upper-diagonal cross-section, the smaller `b_k^j` form a
  ramified iterated Whitehead link, not an arbitrary collection of disjoint
  Euclidean cylinders.

A precise future Lean index may use a positive layer k, a finite Cantor-gap
address, and a component of the corresponding solid-torus stage. The paper
packages these choices into k and j. It must include an actual enumeration
of the components, not assume that `ThreadDiskIndex` already is one.

### The attached disks are constructed relative to these holes

Printed pp.406–409, lines 2077–2128 and 2130–2224: the boundary circles of
`d_k^j` are assigned bijectively to the relevant hole frontiers. The construction
starts with an immersed spanning disk for the **core circle** of `b_k^j`
inside its upper-diagonal parent. The inclusion of that solid torus is
null-homotopic; the immersed disk is arranged to have only clasps. Removing
its boundary collar and adding a radial-height graph produces the embedded
disk attached at the boundary of the box. The limiting height functions keep
the boundary fixed and separate the intersections with the Whitehead limit.

The four source conditions are substantive: disks stay in the design and
leave the specified later upper-diagonal regions available; disks are
pairwise disjoint; a disk meets a Whitehead continuum in at most one point;
and a continuum does not meet two of the disks constructed through any finite
stage. The last two support injectivity of the transported disk family after
the first quotient. Flatness of the original graph disks is established
there; flatness of their quotient images is a later §8 result.

The exact local pair needed in §8, printed p.425, lines 2861–2872, is

`B ≅ S¹ × D² × I`, with `B ∩ d = ∂d ≅ S¹ × {boundary point} × {1/2}`.

Thus the attaching circle runs in the **longitudinal S¹ direction of B**.
It is not the entire frontier of B. Both end caps `S¹ × D² × {0,1}` retain
the Whitehead decompositions that enter the Step 3 cone-base construction.

### Gaps-plus and nullity are not definitions on the model alone

Printed pp.405–409: a gap in CH is the closure of a component of
`CH \ g(Φ)`. `holes+` and `gaps+` are the components after adjoining the
corresponding disks on the two sides. Their relation uses the actual design
embedding `g : Φ → CH` and the actual first quotient. It cannot be obtained
from the word "gap" or a new local torus definition alone.

Printed pp.412–413, lines 2308–2338: the source geometric control makes the
gaps small, and the disks are carried in upper-diagonal blocks whose diameters
tend to zero. These **shared carriers** give nullity of the enlarged pieces.
Separate nullity of some already selected flat disks does not identify these
pieces or provide the required common upper-diagonal control.

## 2. What the current model provides, and the precise missing information

`DesignTree.lean:316–340` has finite `N k`, a unique root, ramification `r`,
signs, and an injective

`parent : N (k+1) → (Σ a : N k, Fin (r k a)) × Bool`.

The actual charts are recursively composed from `childD`, `place`, and the
ancestor chart. `childD` uses `levelProd tubeChart (lvlMap c)` followed by the
original strand shift. This supplies genuine explicit children, nesting,
disjointness, and a family of standard model decompositions. It is valuable
existing geometry and should be reused.

It does **not** yet record or prove the following source interfaces:

1. **Gap addresses and coherent radial product pieces.** There is no exposed
   family of common radial Cantor intervals/gaps and stage components with
   proved identification to the paper's removed `mathcal B_k`. `parent_inj`
   alone does not even ensure that both children occur for each prescribed
   ramification position; an admissible abstract model may omit them. Source
   admissibility or any needed surjectivity must be a separately explicit
   geometric/combinatorial condition, not silently inferred from injectivity.
   Do not retrospectively strengthen `DesignTree` and break already proved
   model theorems.

2. **Actual complementary components and their boundary faces.** No theorem
   identifies a candidate box as the closure of the corresponding removed
   component, identifies its two end caps with the correct limiting
   decompositions, or identifies the containing upper-diagonal box. The
   strand shift must be retained when deriving these pieces; raw intervals
   in the final ambient coordinate are not automatically coherent products.

3. **Spanning-disk incidence and framing.** `DesignThreadDisks.lean:70–80`
   uses the root planar disk and the planar disks of high children. They were
   selected to make the per-disk quotient and disjointness proofs work.
   No supplied map identifies their index with the actual holes, or their
   boundaries with the longitudinal circles of those holes. In the **same
   chart**, the current plane disk fixes the Angle coordinate and varies the
   complex coordinate; the source attaching longitude varies the S¹ coordinate
   of B. Therefore taking the existing parent/child torus itself as B does
   not give the required pair by mere naming. A new compatible box chart,
   pair identification, or the actual source spanning-disk construction is
   required. This observation does not rule out constructing such geometry.

4. **Source embeddings and limit control.** Six-stage labels and their
   controlled re-embedding/frontier data, the actual design embedding into
   arbitrary CH, and shared upper-diagonal carriers for the new type-II
   families are not fields of these two model modules. They are not
   consequences of the already proved model absolute near-homeomorphism.

In particular, an arbitrary tubular neighbourhood around a selected disk
boundary would prove a local construction but would not identify a source
hole, its Whitehead end decompositions, or the final fibre relation. P1(1)
through P1(5) in the proposal are several distinct milestones; they must not
be dispatched as one small theorem.

## 3. Smallest nonduplicate production packet

**Recommended owner: Claude; exact scope: one new single-box model module.**
Reuse `DesignTree`, `childD`, `levelProd`, `tubeChart`, the original `shiftMap`,
and existing source/parent containment lemmas. Do not edit the tree or disk
definitions and do not reopen the already proved null quotient or flatness.

First construct the closed middle slab between the two standard children of
one ramification position, before any global tree indexing. Put

`L := lvlMap (lvlC false) 2`,
`U := lvlMap (lvlC true) (-2)`.

Prove `L < U` from the existing strict separation `lvlMap_lt`. On the reference
domain

`C := {p : Ambient | 0 ≤ p.2.1 ∧ p.2.1 ≤ 1 ∧ ‖p.2.2‖ ≤ 2}`,

construct the actual chart β by applying `tubeChart` to the Angle/complex
coordinates, the affine level map `t ↦ L + (U-L)*t`, and finally **the same
shiftMap used by childD**. Define `B := β '' C`, and prove only:

1. `C ⊆ β.source` and `B ⊆ solidTorus 2`, with the actual product chart;
2. the exact lower-cap equation
   `B ∩ childD (lvlC false) '' solidTorus 2 =
    childD (lvlC false) '' {p ∈ solidTorus 2 | p.2.1 = 2}`;
3. the exact upper-cap equation
   `B ∩ childD (lvlC true) '' solidTorus 2 =
    childD (lvlC true) '' {p ∈ solidTorus 2 | p.2.1 = -2}`.

These equations preserve the actual two existing children and their correct
faces. The affine chart gives the `S¹ × D² × I` local model; compactness can
be obtained directly from it if required by its immediate consumer. This
packet asks for neither disks nor Whitehead endpoint identification, global
pairwise disjointness/nullity, nor any quotient fibre law. It is an actual
finite geometric producer, not a conditional restatement of all of P1.

The next separate packet may transport this one box through an existing
`D.ξ k i` and the root chart e, preserving the exact cap equations. **Only
afterwards** should source gap indexing/realization and disk incidence be
specified. The existing root/high-child disks must not be asserted to attach
to this slab without an explicit proof. If that incidence is false for the
chosen model, preserve the delivered model chain and construct a distinct
source-facing disk family or a proved pair transport; do not weaken the
original target or redefine its boundary.

DeepSeek can take the explicit affine-level/cap algebra as a separately
scoped helper if the coordinator chooses to split this packet, but should
not independently create a second box definition. Publishing one agreed
definition and file boundary first avoids another duplicate producer.

## 4. Boundary data that must survive every later packet

- Keep the exact longitude `B ∩ d = ∂d`, its normal/flat pair structure,
  and the parameterization of the circle; setwise touching alone is not enough.
- Keep both end caps and the actual restricted Whitehead equivalence
  relations on them. These determine the quotient cone base in Step 3.
- Keep the disk inside its correct upper-diagonal carrier and the room left
  for later disks. This is the source of the eventual nullity/control, not
  an optional size estimate after the construction.
- Keep the actual attaching collar `∂⁻H = ∂D² × D²` disjoint from the enlarged
  holes/gaps. Printed p.412 explicitly uses the product collar disjoint from
  gaps-plus. Empty relative control cannot establish this pair statement.
- Keep the exceptional `D' × D'` piece and the deletion of the outgoing
  frontier separate from the interior type-II construction. The compact K
  used by the current model approximation is not automatically the original
  closed handle with these distinguished boundary pieces.

The quoted proposal's broad direction is useful, but P1 must first acquire
these source-facing definitions and identifications. No part of this report
claims that defining a box completes the source threading-disk construction
or the Step 3 star-like neighbourhood theorem.
