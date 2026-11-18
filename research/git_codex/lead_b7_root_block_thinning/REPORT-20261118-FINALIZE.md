# B7 actual original root-block thinning finalization

The existing exact gate passed on pinned Lean 4.35.0. The single Lean source change replaces the private structural definition `composeList` with `List.foldr (fun i g => g.trans (F i)) (Homeomorph.refl _) L`. At a cons cell this applies the head motion after the suffix motion, preserving the original order. The original `composeList_off` and `composeList_on` proofs compile byte for byte. The closure audit still checks every private and compiler-generated owned declaration. The rejected `composeList._unsafe_rec` from probe 019 is absent from the new module inventory. [Source](source/B7RootMotion.lean) · [Original diagnostic](dev/probe/runs/019-B7RootThinningAudit/log.txt)

## Exact results carried forward

- The original angular cylinder motion fixes the quotient bottom, and the vertical embedding's free-end range is exactly the scale-one locus. The original root attachment, literal stage inclusion, and pairwise disjoint positive-face supports remain the inputs. [Cylinder motion](source/B7CylinderMotion.lean) · [Root boundary](source/B7RootBoundary.lean) · [Root patches](source/B7RootPatchFamily.lean)
- `rootThinning` uses the original pinned `G.spines.block 0 (rootVertex Q)` cylinder. It gives a continuous embedding into the original stage with pointwise full `compressMark` attachment equations, the unchanged full negative mark, and pointwise fixed original core and connecting rays. Its positive-face range is exactly the union of the compressed closed attaching disks and the negative corner. [Root producer](source/B7RootThinning.lean) · [Stage equations](source/B7RootOverlap.lean)
- `RootThinning.old_overlap` gives the exact compressed disk in the overlap with each full original attaching disk. `RootThinning.boundary_overlap` gives exactly `range (rootMark Q 3)` for the host physical-boundary overlap. `theorem42_root_matches_children` gives, at every original port, the exact intersection with the actual selected adjusted child range by the literal `blockIn` of the original `explicitAttachMap` at `compressMark (lam a) p`. The preimage of the thinned parent range under that adjusted child map is exactly the original child's full `rootMark` range. [Overlap and consumer](source/B7RootOverlap.lean)

## Source and build evidence

The sources of `B7CylinderMotion`, `B7RootBoundary`, and `B7RootPatchFamily` match the SHA-256 hashes in their original official `001` receipts, and their existing objects match those receipts. The `B7RootThinning` and `B7RootOverlap` sources also match their original official `001` receipts. The audit source matches the archived source of probe `019` byte for byte. The 18 supplier source, object, and receipt hashes still match their recorded bindings. Git HEAD remains `a5e840d428f9836b49318048139993d24903c4f0`. [Supplier bindings](environment/supplier-bindings.json) · [Cylinder receipt](build/B7CylinderMotion-001.json) · [Root boundary receipt](build/B7RootBoundary-001.json) · [Root patches receipt](build/B7RootPatchFamily-001.json)

| Module | Passing probe | Official receipt | Wall time | Peak RSS |
| --- | --- | --- | ---: | ---: |
| `B7RootMotion` | `020` | [002](build/B7RootMotion-002.json) | 33.1 s | 4,469,136 KiB |
| `B7RootThinning` | `021` | [002](build/B7RootThinning-002.json) | 32.2 s | 4,499,808 KiB |
| `B7RootOverlap` | `022` | [002](build/B7RootOverlap-002.json) | 34.7 s | 4,500,272 KiB |
| `B7RootThinningAudit` | `023` | [001](build/B7RootThinningAudit-001.json) | 37.4 s | 4,970,576 KiB |

The four runs exited 0 with the original 240-second, 8-GiB, and 8-million-heartbeat limits and native Darwin RSS measurements. Each passing probe snapshot matches its official source and precedes its official run. The official source, log, environment, and resulting object hashes were rechecked. The original ACK, probes, logs, and attempts are retained. [Finalize ACK](ACK-20261118-FINALIZE.md) · [Build environment](environment/environment.json)

The unchanged audit passed 21 exact-type checks and 3 literal-definition checks. It accepted all 264 owned declarations across the six proof modules, including their private and generated declarations, with zero owned unsafe, partial, axiom, or runtime-override declarations. Its closure traversal checked 85,939 constants for safety and found exactly `propext`, `Classical.choice`, and `Quot.sound` as axioms. [Exact audit source](source/B7RootThinningAudit.lean) · [Official audit log](build/B7RootThinningAudit-001.log)

The original `Row4Design.theorem42Strong` remains incomplete. Whole-tower assembly, relative smooth matching, and based complement and π₁ conclusions remain downstream.
