# CL-003-THREADDISKS — the actual selected threading disk family

Existing Claude Desktop worktree /Users/zeng/Lean4D-worktrees/claude, branch agent/claude. Accepted for DEVELOPMENT: subtree b19cbca5 and actual per-disk1473870d, handoffs8341428d/632a3713. No routine review wait. This is item4 of your proposal8973c9a0.

ONLY new research/git_claude/shrinking/DesignThreadDisks.lean and design-thread-disks-build/, own ACK/handoff. Reuse compiled dependencies. Read DesignTree, DesignSubtree, DesignDiskLemma81 and actual quotient fiber relation as needed. Do not repeat shrinking results or rescan project.

Define original selected family in namespace Poincare4D.BingShrinking.Whitehead.DesignTree:
```lean
def ThreadDiskIndex (D : DesignTree) :=
  Unit ⊕ (Σ k : ℕ, {a : D.N (k+1) // (D.parent k a).2 = true})
```
`D.threadDisk e (Sum.inl ()) = e '' (relPlane ∩ solidTorus 2)`;
`D.threadDisk e (Sum.inr ⟨k,a⟩) = ((D.χ (k+1) a.val).trans e) '' (relPlane ∩ solidTorus 2)`.

Prove under only original `[MetricSpace X]`, e and `he : solidTorus 2 ⊆ e.source`:
```lean
theorem threadDisk_pairwise_disjoint (D : DesignTree) {X : Type*} [MetricSpace X]
 (e : OpenPartialHomeomorph Ambient X) (he : solidTorus 2 ⊆ e.source) :
 Pairwise (fun i j : D.ThreadDiskIndex => Disjoint (D.threadDisk e i) (D.threadDisk e j))
```
Use actual high-level-bit plane separation + ancestor nesting, not an assumed separation field. Root and empty-ramification cases included. Do NOT use the false family of all node plane disks, since low child disks nest inside their parent.

Next preauthorized in SAME file after first target: prove every actual branch-equivalence class meets at most one selected disk, using the original quotient fiber relation; then derive pairwise disjointness of `designQuotMap D e he '' D.threadDisk e i`. This is the real hdisj₂ input; disjoint source disks alone do not imply disjoint quotient images. State the branch/fiber contract explicitly before implementation; do not assume image disjointness or redefine quotient/family. If actual source geometry refutes the proposed family, preserve the exact counterexample and stop only that target.

Source: Freedman1982 pp425–427 (threading disks/Step2), model translation in your committed proposal8973c9a0. Model-side theorem only; actual α identification, flatness/nullity and arbitrary Casson standardness are not claimed. Other models handle unrelated regular-germ RLP.

Immediate ACK, first source/compile promptly. Actual official435 build + terminal std3 audit, proof commit then SHA handoff; usable candidates can continue next stated companion without waiting for root. Up to12 meaningful compiles/45minutes then exact diagnostic if blocked. Scope authorization is granted now for listed code/Bash/Lean/Git. No need to ask root apply for these newfiles. New changes outside scope need concrete diff, not indefinite wait; root handles them. No public push, paid API or global permission/account changes.
