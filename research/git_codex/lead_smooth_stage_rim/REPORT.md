# LEAD-CX-SMOOTH-RIM — author-verified completion

All five requested items are complete in this scope. The frozen result is:

```lean
Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds :
  Poincare4D.SmoothStageLead.singleSeamRoundingTarget
```

No hypothesis remains beyond the literal quantifiers and `SeamCollar B s` input
of that frozen target. The stored declaration type is checked by expression
identity with the frozen target constant, so no extra parameters are hidden.

## Proved content

1. **S3 / SSRimCharts.** Actual `rimChart C τ θ : OpenPartialHomeomorph (Stage T m) H4`.
   `rimChart_source`, `rimChart_target`, `rimChart_apply_val`, `rimChart_symm_apply`,
   and `rimChart_inverse_continuous` prove the exact source, open target, formulas,
   inverse and continuity, including the sector vertex. `rimSrc_covers_rim` covers
   the entire model rim with phase and slit-plane angular windows.
2. **S4 / SSRimCompat.** `rim_compat` compares arbitrary phase/angular windows;
   the angular transition uses the unit circle and is smooth even at the normal
   vertex. `crossing_rim_compat` compares crossing and rim charts.
   `crossing_rim_branches` proves both complex-power inputs avoid their singularities.
3. **S5 / SSRimBase.** Crossing and rim charts are compatible with every supplied
   parent and child piece chart. `rim_base` and `rim_canon_compat` give base and
   canonical compatibility. `crossing_canon_compat` handles the child canonical
   chart, including the positive-depth normal axis. It uses the existing windowed
   `ThreeStageSmoothAtlas.childInvJ`, with its phase and radius bounds proved here.
   `crossing_canon_coord` identifies the actual coordinate through `C.child_interior`.
4. **M / SSRimRounding.** `rim_height` proves the full boundary/height-zero equivalence,
   including both rays and zero; `rim_reads` reads the physical boundary.
   All inputs of the accepted `SSLeafFields.roundedSeam_of_charts` are discharged.
   `roundedSeam C` and the exact frozen target follow.
5. **SSRimAudit.** Exact-type contracts and the stored target-type check throw on failure.
   All owned mathematical constants, including generated declarations, are scanned.
   The explicit transitive constant walk inspects types, theorem/definition values,
   and inductive constructors, and throws on unknown constants, unsafe/partial
   constants, nonstandard axioms, or an unfinished walk.

## Official Lean 4.35.0 receipts

Commands are `python3 environment/build.py <Module>`, from this scope.
All eight official attempts exited 0; 001 versions of Compat and Base were
intermediate partial checkpoints, and Audit 001 preceded the direct stored-type check.
Only the final receipts below identify the delivered sources and objects.

| Module | Final receipt in build/ | Exit | Owned constants |
|---|---|---:|---:|
| SSRimCharts | SSRimCharts-001.json | 0 | 81 |
| SSRimCompat | SSRimCompat-002.json | 0 | 41 |
| SSRimBase | SSRimBase-002.json | 0 | 75 |
| SSRimRounding | SSRimRounding-001.json | 0 | 21 |
| SSRimAudit | SSRimAudit-002.json | 0 | 9 |

The audit checks **218 constants from the four mathematical modules and 9 exact-type
contracts**, and traverses **81,910 constants**. The only axioms encountered are
`propext`, `Classical.choice`, and `Quot.sound`. All constants in that closure pass
the safety/partiality check. No unknown constant is skipped.

Final source hashes, source snapshots, logs, and object hashes were compared with
the receipts. All match. Every official attempt respected the 240-second / 8-GiB
caps; the supplied environment file hash remained identical throughout. No forbidden
proof form was found in the delivered source files.

Probe failures: Charts 8 (including the API probe), Compat 6, Base 5, Rounding 1,
Audit 0. No module reached a strike limit. Probe evidence stays under dev/probe/;
only official compilation receipts are under build/.

## Scope and remaining project boundary

This proves the single-seam rounding target M. It does not construct `StageBase`
or the seam collars required by the wider geometric route. It does not prove the
unconditional `smoothStageTarget` or `poincare_4d_topological`.
**The original Poincare theorem remains INCOMPLETE.**

Claude remains the lead. No independent acceptance, Git mutation, network access,
sub-agent dispatch, frozen-source edit, or environment/configuration edit was performed.
