# ACK — CL-003-THREADDISKS

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Model ID visible in this session:
`claude-opus-5-5`; reasoning effort visible: `max`.

Packet `coord/dispatch/claude-thread-disks/BRIEF.md` (integration `b5b3cf0f`) received and accepted, as relayed
by the user in chat. Scope: only `research/git_claude/shrinking/DesignThreadDisks.lean` and this directory. The
family and index are exactly the packet's `ThreadDiskIndex` and `threadDisk`. Nullity is the next item and is not
claimed here. The root chart `e` is not assumed Lipschitz.

## Geometric core (model, any design tree)

`disjoint_relPlane_highTorus`: if `(D.parent m b).2 = true`, then
`Disjoint (relPlane ∩ solidTorus 2) (D.χ (m+1) b '' solidTorus 2)`. The root plane disk avoids the whole torus of
every high child. Proof:
- `χ_plane` and `χ_injOn` at the parent reduce a common point to `childD (lvlC true) q ∈ relPlane` with
  `q ∈ solidTorus 2`;
- `mem_relPlane_of_childD` gives `q ∈ relPlane`;
- `childD_apply_of_slice` then puts the image at level `lvlC true = -1/256`, which is not `cz = -1/64`.

## Target 1: `threadDisk_pairwise_disjoint`

- Root disk versus high child: the core lemma, through `e.injOn` on `solidTorus 2`.
- Two high children at the same depth: `torus_disjoint`.
- Shallower `a` at depth `k+1` versus deeper `a'`:
  - if the ancestor of `a'` at depth `k+1` is not `a`, use `torus_subset_anc` and `torus_disjoint`;
  - if it is `a`, apply the core lemma to the subtree `D.sub (k+1) a` with root chart `(D.χ (k+1) a).trans e`
    (`sub_root_source`), transported by `sub_torus` (`b19cbca5`).
- No separation field or premise is assumed. The root case and empty ramification are covered, since the index
  set is the packet's and there are no premises.

## Target 2: explicit branch/fibre contract, stated before implementation

- Fibre relation used, unchanged in statement since `a9d37700`:
  `designQuotMap_eq_iff : D.designQuotMap e he x = D.designQuotMap e he y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`.
- `threadDisk_fiber_unique (hx : x ∈ D.threadDisk e i) (hy : y ∈ D.threadDisk e j) (h : D.designQuotMap e he x =
  D.designQuotMap e he y) : i = j`. If `x = y`, use Target 1. Otherwise take `sameTorus` at the depth of the deeper
  selected disk. It places the other point in that disk's high torus, which the shallower disk avoids by the
  core lemma or its subtree form; at equal depth the two tori coincide.
- Corollary `threadDisk_image_pairwise_disjoint : Pairwise fun i j => Disjoint (D.designQuotMap e he ''
  D.threadDisk e i) (D.designQuotMap e he '' D.threadDisk e j)`, the `hdisj₂`-type input. Image disjointness is
  derived, not assumed, and neither the quotient nor the family is redefined.
