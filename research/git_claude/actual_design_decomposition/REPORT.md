# CL-ACTUAL-DESIGN-DECOMPOSITION: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, scope `research/git_claude/actual_design_decomposition/`.
The user authorized this lane in this Desktop session on 2026-11-06 (接手标准性线, 继续标准性线). It is the first
leaf of the infinite Casson standardness lane. `SPEC.md` maps that lane: Freedman 1982 §§5–9 onto the library, with
status and dependencies.

## Result

All three frozen targets in `source/DesignDecompositionTarget.lean` are proved with official Lean 4.35. The axioms
are only `propext`, `Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `decompositionHomeomorphTarget` (generic) | `decompositionHomeomorph_holds` (`DesignDecomposition`) |
| `rootDecompositionTarget` (original root boundary sphere) | `rootDecomposition_holds` (`DesignDecompositionRoot`) |
| `parameterDecompositionTarget` (parameter family) | `parameterDecomposition_holds` (`DesignDecompositionRoot`) |

**Mathematical content.** This is an actual-geometry form of Freedman's Theorem 5.3 (p. 395) on the frontier.

On the ORIGINAL root boundary sphere, the actual tubes are `range (actualPoint T D w)` (the original `nodeEmbedding`
cofaces) and the standard tubes are `range (standardPoint T D w)`. In each case, identify two points when both lie in
the residual set and in the same tube at every depth. The two quotient spaces are then homeomorphic, by a map with
these properties:
- it equals the proved `rootExteriorHomeomorph` off the residual set;
- it sends each actual residual class to the standard class with the same tube path;
- every class on either side has such a partner.

The generic theorem works for any supported family with indexed tube data on Hausdorff spaces.

**No pointwise extension.** The residual classes are Whitehead-type continua and do not shrink, so the result is the
quotient (Freedman's `K_Q`), not a pointwise extension. No nullity, diameter decay, Theorem 5.1 geometric control,
reembedding, shrinking or standardness input is used.

## Proof

**Paths and standard points.** Disjointness gives each residual point `x` a unique tube at each depth, so a
parent-compatible path `pathA`. The standard tubes along that path are nested, compact and nonempty (each contains
`G D x`), so their intersection contains a point `stdPt x` with exactly the same memberships. `fwdQ` is the exterior
homeomorphism off the residual set, and the class of `stdPt` on it. It respects the actual decomposition.

**Continuity off the residual set.** There `fwdQ` is locally `Quot.mk ∘ G D`.

**Continuity at a residual point.** Let `U` be an open neighbourhood of the standard class. Its preimage contains the
whole standard intersection along the path. By `exists_subset_nhds_of_isCompact'`, it then contains one standard tube
`S_D` of the path. Take the neighbourhood `G D ⁻¹' preimage(U)` minus the other depth-`D` tubes; this is a finite
union of compact sets, hence closed. For a point `z` of this neighbourhood:
- if `z` is residual, its standard point lies in `S_D`;
- if `z` is exterior and lies in the depth-`D` tube, then `fwd z = G D' z` for a later escape depth `D'`, which lies
  in `S_D` by the per-tube image law at depth `D ≤ D'`;
- otherwise `fwd z = G D z`.

**Inverse.** `invFamily` (inverse maps, tubes swapped) is again a supported family with tube data. The two lifted maps
are mutually inverse:
- off the residual sets this uses the escape-depth formulas;
- on them it uses the path matching.

**Applications.** The original tube data come from:
- `designMap_design`'s setwise law at all depths `d ≤ D`;
- `disjoint_stdPath`, and actual disjointness transported by the injective `designMap`;
- `actPath_succ` for nesting;
- compactness of `Parameters`;
- on the boundary sphere, everything transported by the injective continuous `rootCoface` and `rootMap_coface`.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt. Every log is empty or
contains only `#print axioms` output (zero warnings).

| module | receipt | peak RSS |
|---|---|---|
| DesignDecompositionTarget (frozen, `TARGET_FREEZE.sha256` `81903fdf…`, rechecked OK) | `-001` | 3.72 GB |
| DesignDecomposition | `-001` | 3.80 GB |
| DesignDecompositionRoot | `-001` | 3.74 GB |
| AuditDesignDecomposition | `-001` | 4.55 GB |

**Development probe.** The proofs were developed in a scratch probe using the same `lean` and `LEAN_PATH`. All 13
probe runs, including the 7 failed ones, are archived with source and log in `dev/probe-runs/`. They are not
evidence. The failures were:
- 001: wrong namespaces in an instance check;
- 005–008: a nonexistent `Homeomorph.symm_image_image`, decidability of `x ∈ endsA`, a filter-map membership,
  subtype-annotation mismatches for the inverse family's exterior points, and `omit` placed after a docstring;
- 011–012: an audit closure exclusion that was too broad.

The final `DesignDecompositionRoot` source changes one binder (`w w'` to `_ _`) after probe run 010. That change was
compiled only by the official build.

## Audit (`AuditDesignDecomposition-001`)

- **Origin of names.** The frozen targets and 23 consumed original declarations come from their original modules:
  `ExteriorStabilization`, `DesignComplement`, `DepthDesignContract`, `DepthTubes`, `DepthPasting` and
  `DepthRootLift`.
- **std3 and safety.** All 68 owned declarations pass std3 with no unsafe/partial/implementedBy. 4 of them are
  private or generated.
- **Exact types.** All three proofs have exactly the frozen target types.
- **Direct consumption.** 15 pairs are checked, following generated auxiliary proofs. They include
  `exists_subset_nhds_of_isCompact'`, `designMap_design`, `rootMap_comp`, `actualPoint_eq` and `disjoint_stdPath`.
- **Owned supplier frontier.** These are all the non-library modules that the owned declarations reference directly:
  - `ExteriorStabilization`, `DesignComplement`;
  - `DepthDesignContract`, `DepthTubes`, `DepthPasting`, `DepthRootLift`;
  - `ActualMultiChildPattern`, `ActualSignedCofaceContract`, `WhiteheadModel`;
  - `Poincare4D.BranchingData`, `Poincare4D.FiniteKinkPorts`, `Poincare4D.GlobalSelfPlumbing`,
    `FiniteMarkedPairBase`.

  None is a shrinking, reembedding, nullity or standardness module (gate marker
  `OWNED_PROOFS_CONSUME_NO_SHRINKING_REEMBEDDING_NULLITY_OR_STANDARDNESS_MODULE`).
- **Full transitive closure.** It has 87338 names and 987 project modules. Three modules with "Shrink" in their name
  are reached only inside the frozen supplied geometry, not through any owned step:
  - `DifferentialGeometry.Topology.Cellular.CellularShrinking` (DG library);
  - `Poincare4D.Freedman.Casson.FiniteCancellation.ActualOuterShrink`;
  - `BoxShrink`.

  They are reported, not hidden. `WhiteheadSpanningDisk` and `WhiteheadSlice` are Whitehead geometry of the supplied
  patterns.
- **Raw consumer.** `exact_raw_root_decomposition` writes both decompositions as literal relations on
  `BoundarySphere (rootN T)`, using `⋂ D, ⋃ w, range (actualPoint T D w)` and its standard counterpart.

## Commits

| commit | content |
|---|---|
| `22dcf72cf` | ACK, `SPEC.md`, environment, frozen targets with receipt `-001` |
| `773be261d` | The two proof modules with their `-001` receipts |
| (this commit) | Audit, REPORT, MANIFEST and the probe archive |

## Not claimed; next leaves

Not claimed:
- that the standard end classes are literally Freedman's `Wh_Q` (S4);
- the 4D decomposition `K_Q` (S5);
- Theorem 5.1 geometric control;
- the design `𝒟`/`g`, `{gaps+}`, `α`/`β` ABH;
- Casson standardness, DET or Poincaré.

The original 4D topological Poincaré theorem remains INCOMPLETE.

(Corrected 2026-11-06 in `actual_design_components/ACK.md`.) `WhiteheadModel` appears in the supplier frontier only as model infrastructure: `Real.Angle` instances and the solid-torus model. It defines no Whitehead curves, so it does not bear on the knot type in S4. Per
`SPEC.md`, the next leaves are:
1. S4: identify the standard classes with `Wh_Q`;
2. S10: Edwards Step 3 and Theorem 8.1 in the model;
3. S5, once the 4D finite family's API has been read.
