# CL-003-THREADDISKS — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `275ca081`. Proof commit `78fda8a4`.
Model ID `claude-opus-5-5`, reasoning effort `max`, both as shown in this session.

## Source and commands

- Source: `research/git_claude/shrinking/DesignThreadDisks.lean` (180 lines), sha256
  `f5a7326ec2ef41a907b27cf1ba9134c2caffb096c6f70fb4e2345bef12d38744`. It imports only `DesignDiskLemma81`
  (`1473870d`), which transitively provides `DesignSubtree` and the design quotient. No dependency changed.
- Author compile: `leancheck.sh` (official Lean 4.35.0, pinned LEAN_PATH), exit 0, zero errors, zero warnings,
  first run (`compile-run-01.txt`). One compile used out of the packet's budget of 12.
- Independent audit: `axcheck-source.lean.txt` checks the packet text verbatim. `ThreadDiskIndex` and both defining
  equations of `threadDisk` hold by `rfl`, and the packet's exact `threadDisk_pairwise_disjoint` statement is proved
  by the committed theorem. Result: exit 0, no `sorryAx`, standard three axioms (`axcheck-run-01.txt`).

## Terminals (namespace `Poincare4D.BingShrinking.Whitehead.DesignTree`, only `[MetricSpace X]`, `e`, `he`)

- `ThreadDiskIndex`, `threadDisk`: exactly the packet's definitions.
- `threadDisk_pairwise_disjoint`: the packet's first target.
- `threadDisk_fiber_unique (hx : x ∈ D.threadDisk e i) (hy : y ∈ D.threadDisk e j)
  (h : D.designQuotMap e he x = D.designQuotMap e he y) : i = j`. This uses the actual fibre relation
  `designQuotMap_eq_iff`, as stated in the ACK.
- `threadDisk_image_pairwise_disjoint`: pairwise disjoint images under the actual `designQuotMap`, the
  `hdisj₂`-type input. It is derived, not assumed.
- Core geometry:
  - `childD_true_notMem_relPlane`: a high child sends slice plane points to level `-1/256 ≠ cz`;
  - `disjoint_relPlane_highTorus`, model, and `disjoint_rootDisk_highTorus`, in `X`: the root plane disk avoids the
    whole torus of every high child;
  - `threadDisk_disjoint_torus_of_lt`: through the subtree `D.sub (k+1) a` and `sub_torus` when `a` is the ancestor,
    and through `torus_subset_anc` and `torus_disjoint` otherwise.
- No separation field, premise, or redefinition of the family or the quotient. The family of all plane disks is not
  used.

## Not claimed

Nullity, the next item. The root chart `e` is not Lipschitz, so the route is uniform continuity of `e` on the compact
`solidTorus 2` together with the model contraction, not uniform exponential decay in `X`. Also not claimed: flatness
of the images, identification with the actual `α`, arbitrary Casson standardness, Theorem 8.1, DET, the main theorem.

## Update — nullity, the next item named in root's chat message (proof commit `f4ed17e7`)

- Source now 289 lines, sha256 `e74d22e952c3d9f0c048130bd3560c021388da00a20710059dda72ffcc27d311`. It adds
  `import Theorem81Assembly` for the project's `NullFamily`. Same authorized file.
- Author compile: exit 0, zero errors, zero warnings (`compile-run-03.txt`). Run 02 failed on an auto-included
  unused `he` and an unused binder; both were fixed. Three of the packet's twelve compiles are used.
- Independent audit (`axcheck-source-02.lean.txt`): the packet's verbatim checks again plus the nullity statements.
  Exit 0, no `sorryAx`, standard three axioms (`axcheck-run-02.txt`).
- New terminals:
  - `threadDisk_diam_le`: every selected disk is `e` of model points in `solidTorus 2` at model distance at most
    `4 * wtr ^ threadDepth i`, by `χ_slice`;
  - `threadDisk_null : NullFamily (D.threadDisk e)`, using only uniform continuity of `e` on the compact
    `solidTorus 2` and `finite_threadDepth_lt`; `e` is not assumed Lipschitz, and no uniform rate in `X` is claimed;
  - `threadDisk_image_null : NullFamily (fun i => D.designQuotMap e he '' D.threadDisk e i)`, using uniform
    continuity of the actual quotient map on the compact core (`threadDisk_subset_core`).
- Still not claimed: flatness of the images, the Step 2 quotient `α₂` and its `LargeFiberValues` finiteness,
  identification with the actual `α`, arbitrary Casson standardness, Theorem 8.1.
