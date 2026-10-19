# CL-003-DESIGNQUOTIENT — build record and handoff

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `fd59a1cf`. Proof commit `a9d37700`.

## Source and commands

- Source: `research/git_claude/shrinking/DesignQuotient.lean` (216 lines), sha256
  `91ca3d07b2bedc4895fbb347f1704075a5ed846d8103cb3f0d0daaeec9fad179`. Imports `DesignDefining` (`8006ff3c`),
  `WhiteheadQuotient` (`29d7dd61`), Mathlib `Topology.MetricSpace.PiNat`; none of them changed.
- Author compile: `leancheck.sh <abs path>` (official Lean 4.35.0, pinned read-only LEAN_PATH, `-DautoImplicit=false
  -DmaxHeartbeats=8000000`): exit 0, zero errors, zero warnings. Log `compile-run-01.txt`.
- Independent audit: a separate file importing the compiled `DesignQuotient` object (`#check` of the two main
  statements, `#print axioms` of six terminals), same LEAN_PATH: exit 0, no `sorryAx`. Log `axcheck-run-01.txt`.
- Axioms of every terminal: `propext`, `Classical.choice`, `Quot.sound` only.
- History: `ec3a6c09` is the earlier compiled version of the same file (no `Ambient` form yet), recorded in
  `whitehead-quotient-build/HANDOFF.md`; `a9d37700` supersedes it.

## Terminals

For every `D : DesignTree`, every metric space `X` and chart `e : OpenPartialHomeomorph Ambient X` with
`he : solidTorus 2 ⊆ e.source`, nothing else assumed:

- `DesignTree.designQuotMap_eq_iff : D.designQuotMap e he x = D.designQuotMap e he y ↔ x = y ∨ ∀ k, D.sameTorus e k x y`
- `DesignTree.continuous_designQuotMap`, `DesignTree.surjective_designQuotMap`; the target `D.DesignQuot e he` is a
  `MetricSpace` built here.
- `DesignTree.definingSequenceData_designQuotMap : DefiningSequenceData (D.designQuotMap e he) (D.stage e)`
- `DesignTree.shrinkableRel_designQuotMap : ShrinkableRel (D.designQuotMap e he) (e '' (relPlane ∩ solidTorus 2))`
- Packet's literal form, `exists_designQuotient_ambient (D) (e : OpenPartialHomeomorph Ambient Ambient) (he)`:
  `∃ (Y : Type) (_ : MetricSpace Y) (π : Ambient → Y), Continuous π ∧ Surjective π ∧ (∀ x y, π x = π y ↔ x = y ∨
  ∀ k, D.sameTorus e k x y) ∧ DefiningSequenceData π (D.stage e) ∧ ShrinkableRel π (e '' (relPlane ∩ solidTorus 2))`.
- Nonvacuity: `exists_designQuotient_uniformTree_model r s` (identity chart, `uniformTree r s` of `d07d4d52`).

## Construction

1. `exists_finiteCollapse`: pairwise disjoint nonempty compact sets `l` in a metric space collapse, each to its own
   point, by a 1-Lipschitz surjection onto a metric space with fibres exactly `x = y ∨ ∃ C ∈ l, x ∈ C ∧ y ∈ C`. Proof
   by induction on `l`, one single-set `collapseMap` (`29d7dd61`, triangle and zero-fibre law proved there) per set;
   disjointness gives `π x ∈ π '' C ↔ x ∈ C`. No multi-set distance formula is used.
2. Depth `k`: the tori `D.torus e k a` (compact `isCompact_torus`, disjoint `torus_disjoint`) give `depthMap k` with
   fibres `x = y ∨ D.sameTorus e k x y`.
3. `DesignProd = ∀ k : ℕ, depthY k` with Mathlib's `PiCountable.metricSpace`; `designProd_topology` proves by `rfl`
   that its topology is the product topology, so `prodMap` is continuous by `continuous_pi`. `DesignQuot` is the
   range of `prodMap` with the subspace metric, and `designQuotMap` is the corestriction.

The optional generic `CompactDecompositionQuotient.lean` was not needed and was not written.

## Scope (stated exactly)

- Discharged: the modeled single Whitehead continuum (`29d7dd61`) and the modeled full ramified design branch
  decomposition (this file, for the actual `D.stage e` of `8006ff3c`), each through an actual metric quotient map
  with no supplied metric, no supplied fibre law and no diameter premise (the branches may have positive diameter).
- Not claimed: identification of a `DesignTree` and root chart with an arbitrary Casson handle (CH-side datum); any
  near-homeomorphism conclusion on noncompact `Ambient`; threading disks below the root disk (Freedman 1982 §6,
  properties (1)–(4)); Steps 2–3; Theorem 8.1 for the actual α; any main-theorem status.

## Exact residuals for the next consumer

1. Near-homeomorphism: `nearHomeomorphismRel_of_definingSequence` needs compact domain and target. The localization
   lemma `nearHomeomorphism_of_nearHomeomorphismRel_subtype` needs `IsClosedMap π`, `SupportedIn π K` and the relative
   statement for `restrictPiece π K` on a compact piece `K` (for example `K = e '' solidTorus 2`). None of these is
   proved yet for `designQuotMap`.
2. Threading disks one level down, nullity and standard position (Steps 2–3), then Theorem 8.1 for α.
3. CH-side identification of the actual design with `D` and `e`.
