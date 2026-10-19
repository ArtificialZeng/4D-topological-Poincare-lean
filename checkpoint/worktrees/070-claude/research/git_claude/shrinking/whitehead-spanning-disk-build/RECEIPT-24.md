# Compile and axiom receipt 24 — WhiteheadOuterInduction.lean (prototype outer induction, properties (1)–(4))

- Source: `research/git_claude/shrinking/WhiteheadOuterInduction.lean`, 307 lines, sha256
  `4405235a3a1f6f4af5c8aa6c87a2791e7f7ef58a598d97fab2d5fdfcf3182401`. It has 12 theorems, the structure
  `OuterData`, and the definitions `OuterGood`, `outerSeq`, `outerW`, `outerθ`, `outerε` and `outerκ`.
- This is Claude's own proposal from handoff 23 (`0b81db1e`). Root has not yet dispatched it; root may redirect.
- Import: frozen `WhiteheadRadialRange` (`05c73007`), and through it `WhiteheadUpperDiagonal` (`99bfc7f3`) and DS063
  (read-only). No earlier file was edited.
- Compiler: official Lean 4.35.0, `leancheck-upper-diagonal-path.sh`. Result: exit 0, empty output.
  - Repairs before success:
    - two `linarith` goals needed the placed height written as `θ p`;
    - one `min_eq` rewrite had to apply to the goal too;
    - an unused binder was removed;
    - the deprecated `if_pos`/`if_neg` were replaced by `ite_eq_left`/`ite_eq_right`.
- Control: a copy whose cross-depth contradiction is replaced fails with an error and exit 1.
- Axioms (`AxCheckWOI.lean.txt`, output `axioms-run-24.txt`): 18 entries, each exactly
  `[propext, Classical.choice, Quot.sound]`. There is no `sorryAx`, and the source contains no `sorry`, `admit` or
  `axiom`. The output also shows the elaborated type of `exists_outer_family`.
- Main theorem `exists_outer_family (I : List Bool → Type*) [∀ v, Finite (I v)]` gives `W θ ε κ` with:
  - every gap's complete `TaggedOutput`, with `ε v + κ v < (1/3)^(|v|+1)`;
  - (1) every placed disk is radially in `(0, 1)`, outside `middleThirdBoxes` and outside `futureUpperBoxes v`;
  - (2) placed disks of distinct gaps are disjoint;
  - (3)/(4) `InjOn (fun x => θ x.1.1 x.1.2 x.2) {x | x.2 ∈ hatchLimitSet}` over all gaps and tags.
- Construction:
  - `outerSeq` treats depth `d` with the common tolerance `min (ρ/4) ((1/3)^(d+1)/4)`;
  - `ρ` is the minimum of the finite-layer clearances (DS063 via `exists_finite_layer_clearance`) of the finitely
    many shallower families at level `d`;
  - `outerSeq_agree` shows that treated gaps never change.
