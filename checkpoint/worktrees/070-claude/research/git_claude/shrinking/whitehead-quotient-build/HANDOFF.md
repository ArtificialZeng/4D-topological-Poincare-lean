# CL-003-WHQUOTIENT — build record and handoff (first exact output)

- Source: `research/git_claude/shrinking/WhiteheadQuotient.lean` (143 lines), sha256 `afd8459967bcf117d0c83264b1a04ff58e3ececc1e359e1718308d023cef4ce8`; imports
  `WhiteheadDefining` (`cd036f85`, unchanged).
- Command: `bash leancheck.sh <abs path>` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`): exit 0, zero errors, zero warnings (log `compile-run-01.txt`).
- Axioms (in-source `#print axioms`): `whQuotMap_eq_iff`, `definingSequenceData_whQuotMap`, `shrinkableRel_whQuotMap`:
  `propext`, `Classical.choice`, `Quot.sound` only.
- Construction (generic, any metric `X`, any closed nonempty `K`): `collapseDist K x y = min (dist x y)
  (infDist x K + infDist y K)` with `collapseDist_self/comm/triangle` proved; `CollapsePre K` (type synonym with
  this pseudometric), `Collapse K = SeparationQuotient (CollapsePre K)` (Mathlib metric instance);
  `collapseMap K` is 1-Lipschitz, surjective, and `collapseMap_eq_iff : collapseMap K x = collapseMap K y ↔ x = y ∨
  (x ∈ K ∧ y ∈ K)`.
- Instance: `WhQuot = Collapse whiteheadContinuum`, `whQuotMap : Ambient → WhQuot` with Continuous, Surjective and
  exactly `whQuotMap_eq_iff`; then `definingSequenceData_whQuotMap : DefiningSequenceData whQuotMap wStage` and
  `shrinkableRel_whQuotMap : ShrinkableRel whQuotMap relPlane` — no hypothesis left.
- Not claimed: near-homeomorphism (Ambient noncompact; needs localization); the ramified design quotient (next).

## Second consumer — the actual quotient of the full ramified design (`DesignQuotient.lean`)

- Source: `research/git_claude/shrinking/DesignQuotient.lean` (185 lines), sha256 `d83d4ba72792dcb11009cd1f2c870d2cbcd4055351976007884b3d026787cb4b`; imports
  `DesignDefining` (`8006ff3c`, unchanged), `WhiteheadQuotient` (`29d7dd61`, unchanged) and Mathlib's
  `Topology.MetricSpace.PiNat`.
- Command: same `leancheck.sh` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`): exit 0, zero errors, zero warnings (log `compile-run-02.txt`). Run 1 of this file
  failed at one `tauto` (propositional reassociation); replaced by an explicit case split, nothing else changed.
- Axioms (in-source `#print axioms`): `exists_finiteCollapse`, `designProd_topology`, `continuous_designQuotMap`,
  `surjective_designQuotMap`, `designQuotMap_eq_iff`, `definingSequenceData_designQuotMap`,
  `shrinkableRel_designQuotMap`: `propext`, `Classical.choice`, `Quot.sound` only.
- Construction.
  1. `exists_finiteCollapse`: a list of pairwise disjoint nonempty compact sets in a metric space collapses, each set
     to its own point, by a 1-Lipschitz surjection onto a metric space with fibres exactly `x = y ∨ ∃ C ∈ l, x ∈ C ∧
     y ∈ C` (induction on the list, one `collapseMap` per set).
  2. For each depth `k`, collapse the `k`-th tori (disjoint by `torus_disjoint`, compact by `isCompact_torus`):
     `depthMap k` with fibres `x = y ∨ D.sameTorus e k x y`.
  3. `DesignProd = ∀ k : ℕ, depthY k` with Mathlib's `PiCountable.metricSpace`; `designProd_topology` proves by
     `rfl` that its topology is the product topology. `DesignQuot` is the range of `prodMap` (subspace metric);
     `designQuotMap` is the corestriction.
- Terminals (for every `D : DesignTree`, metric `X`, chart `e : OpenPartialHomeomorph Ambient X` with
  `he : solidTorus 2 ⊆ e.source`; nothing else assumed):
  - `designQuotMap_eq_iff : D.designQuotMap e he x = D.designQuotMap e he y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`
    (the packet's exact relation, argument order of `8006ff3c`);
  - `definingSequenceData_designQuotMap : DefiningSequenceData (D.designQuotMap e he) (D.stage e)`;
  - `shrinkableRel_designQuotMap : ShrinkableRel (D.designQuotMap e he) (e '' (relPlane ∩ solidTorus 2))`.
- Scope statement (as the packet asks). Both are discharged: the single continuum (`29d7dd61`) and the full ramified
  design branch decomposition (this file), each for an actual metric quotient map with no remaining hypothesis.
- Not claimed: a near-homeomorphism conclusion (needs compactness or the localization route); threading disks below
  the root disk (Freedman §6 properties (1)–(4)); Steps 2–3; Theorem 8.1 for the actual α; any final-theorem status.
