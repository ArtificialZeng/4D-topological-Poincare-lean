# Ambient straightening consumer checkpoint

Saved on the instruction to deliver the current checkpoint to Claude. This directory is a **work in progress**, is not independently reviewed, and is **not part of canonical 511 / 8571**. No canonical, reference, configuration, or previously frozen source was edited. No compiler remains running for this directory.

## Current source and actual verification

- `WholeChartStraightening.lean`, SHA256 `aa06e8c761a2cbee49c79ca253cb61490580d722b1fb6a7ed3e1eddc4003ec46`.
- Six public declarations: the `E3` / `S3` abbreviations and four theorems listed below.
- One complete direct check with the official local Lean 4.35.0 toolchain returned exit code 0; `direct.log` is empty. The `.olean` here is only that development object.
- **Not yet run:** final fresh-source author gate, all-public `#print axioms`, recursive import/config before/after hash gate, and independent peer review. The direct compilation must not be described as those stronger checks.
- No actual dumbbell-instance source has been written yet.

## Exact proved draft statements

In namespace `Poincare4D.WholeChartStraightening`, for a genuine entire-space open embedding `φ : E3 → S3`:

1. `frontier_chart_closedBall`: the full frontier of `φ '' closedBall 0 1` is `φ '' sphere 0 1`.
2. `exists_complementary_disk`: Brown's actual height-collar theorem constructs a closed embedded `Disk 3` whose whole range is `(interior (φ '' closedBall 0 1))ᶜ` and whose boundary image is exactly `φ '' sphere 0 1`.
3. `exists_chart_straightening`: constructs `H : S3 ≃ₜ S3` satisfying `∀ d : Disk 3, H (φ d.1) = lowerHemisphere 2 d`.
4. `exists_chart_straightening_with_images`: the same full parameter formula together with exact complete cell and boundary images.

The complementary disk and ambient homeomorphism are conclusions, not hypotheses. The source consumes canonical `FlatSphereStraightening`, its actual radial `FlatCellHeightCollar`, and the reference `exists_side_disks_of_height_collar` at `m = 2`. The complete relevant source proofs were read in this task. Full first-cell parameters are retained by `exists_two_cell_straightening`.

## Shortest remaining actual consumer

The other agent owns `research/dumbbell_whole_chart`, namespace `Poincare4D.DumbbellWholeChart`. Its reported stable interfaces are:

- `wholeChart negative : C(E3, S3)`;
- `isOpenEmbedding_wholeChart negative`;
- `wholeChart_closedBall negative (d : closedBall (0:E3) 1)` giving pointwise equality with `CutDumbbell.sphereBall negative d`;
- `image_closedBall` and `image_sphere` identifying complete images.

After that batch's final author / peer / canonical status has been checked, apply `exists_chart_straightening (isOpenEmbedding_wholeChart negative)` and rewrite by `wholeChart_closedBall`. This gives the actual target:

```lean
∃ H : S3 ≃ₜ S3, ∀ d : Disk 3,
  H (CutDumbbell.sphereBall negative d) = lowerHemisphere 2 d
```

Likewise, `exists_complementary_disk` and the reported image lemmas identify the genuine complementary disk of the same actual dumbbell. These actual instantiations are **not yet implemented here**.

Use normal canonical imports after promotion, or carefully isolated raw dependencies before promotion; never import both copies of the same namespace. Then complete the fresh official source / all-public standard-axiom / full-header hash author gate and independent review.

## Honest geometric scope

Full first-ball marking also transports the original feet and tube via the existing `sphereBall_feet` and `sphereBall_tube` formulas. Their targets retain the original `ballHomeomorph` parameters inside the standard lower hemisphere. This does **not** by itself identify those feet and tube with a separately specified standard Kirby configuration, supply the parent Kirby-zero framing comparison, or prove the complete original four-dimensional theorem.

The checkpoint is now stable; no extra source or long check was started after the packaging request.
