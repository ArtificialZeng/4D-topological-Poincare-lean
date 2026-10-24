# REVIEW — CL-ACTUAL-FINITE-REGULAR-ATLAS-REVIEW

Contract: integration `e0be3e1ed`, plus TRANSITION-ADDENDUM at `623782883` and its API correction at `412d17425`.
Reviewer: Claude-Q (`agent/claude-q`), scope `research/git_claude/actual_finite_regular_atlas_review/`, ACK `d54b3ac64`.

Reviewed (root, codex-desk), with every receipt re-hashed against its commit:

| scope | commit | modules | receipts vs commit | audit |
|---|---|---|---|---|
| `actual_finite_regular_boundary_atlas` | proof `2c4d9ba5d`, handoff `9b70a1ee5` | 7 | all match, 0 warnings | ALL97, std3 |
| `actual_boundary_piece_inverses` | proof `0790df73e` | 4 | all match, 0 warnings | ALL9, std3 |
| `actual_finite_boundary_transitions` | freeze `37cd0955a`, proof `1b90d576c`, handoff `d5da9ccf1` | 6 | all match, 0 warnings; Target/Raw unchanged since freeze | ALL37, std3 |

**Disclosure.** I authored upstream suppliers used here:
- the closed-normal seam `977e69632`;
- the fourth family `057141356`;
- the closed-port transitions `5c0cb5b04`;
- the readout relation `769544b3d`, consumed by `refinement_covers`.

This review is independent of ROOT's assembly only. It is not independent of the dependency tree, and it is not
human-expert acceptance.

## Verdict: **PASS_WITH_SCOPE** (no defect)

1. **Same objects.** `RegularChart` maps into the SAME `FiniteKinkPlumbing.Space sign` with its quotient topology.
   - `open_map : IsOpenEmbedding`, `open_domain : IsOpen` in `H = Ici 0 × ℝ³`.
   - `boundary_iff` uses the original `FiniteKinkBoundary.boundarySet` at height `= 0`.
   - Every field of the four families is built from proven supplier lemmas: concave/outer by the coordinate
     permutation, outside sheets, and my seam (`RegularBoundaryFamilies`, `RegularBoundarySeam`). There is no
     assumed chart, readout, rank or coverage.
2. **Coverage.** `every_boundary_point` is exhaustive by `Quot.ind` over both adjunction pieces
   (`FiniteBoundaryRegularCover.every_original_boundary_point`). The four cases are:
   - local boundary points: root's `complete_local_boundary_cover`, giving the concave chart or a closed port;
   - outside points: the outer rim (`ActualFiniteOuterCornerPS`), outside sheets `true`/`false`, or a port at
     distance `portRadius` with `‖w‖ = r`;
   - ports: `port_hit` on my half-space seam charts.

   This includes closed-normal ports and rims, and all `n`, including `n = 0` (no labels, outside cases only).
3. **Permutation.** `cornerHomeo` keeps `p.1.val` as the corner height. `cornerPiece b` tests `θ = p.2.1`, which is
   `(reorder (raw p)).1.1`, the coordinate root's `onPiece` reads. This type-checks through `extension_agrees … hp`.
   `rank_reorder` composes with the injective `reorder`. Labels and heights are preserved.
4. **`relative_transition`** (`BoundaryInverse.lean:32–45`):
   - hypotheses: `ContinuousWithinAt T s a`, the exact identity `f (T x) = g x` on `s`, `SmoothInverseAt f (T a)` and
     `ContDiffAt ∞ g a`;
   - conclusion: only `ContDiffWithinAt ∞ T s a`, via `T = e.symm ∘ g` near `a` on `s`;
   - no smoothness across creases is inferred.

   `smoothInverseAt_of_injective` promotes the ACTUAL derivative. `regularChart_inverse` applies it on each closed
   piece, edges included.
5. **Transitions** (`1b90d576c`):
   - `coordChange` is the genuine `param D ∘ D.map⁻¹ ∘ C.map ∘ param C⁻¹`; the `invFun` defaults matter only off the
     overlap, and every clause is stated on the overlap;
   - continuity holds on the overlap (`continuousOn_invFun_range` over embeddings);
   - `MapsTo` and the inverse law hold;
   - `refinement_covers` uses `pieces_cover` and my `readout_relation` on the actual readouts, with no success
     premise;
   - `refinement_closed` is closed in the OVERLAP SUBTYPE (relative closedness, boundary included);
   - `refinement_smooth` applies `relative_transition` with `regularChart_inverse` at the target point,
     `g = change ∘ C.extension` (globally smooth), and the refinement's literal equality.

   The finite refinement covers the overlap, and each piece is relatively closed.
6. **Is closed-piece C∞ enough for the dimension consumer? Yes.**
   - Pinned Mathlib `HausdorffDimension.lean:580` `DifferentiableOn.dimH_image_le` needs only
     `DifferentiableOn 𝕜 f t` on an ARBITRARY set.
   - `refinement_smooth` gives `DifferentiableWithinAt` at every point of each refinement, so
     `dimH (coordChange '' t) ≤ dimH t` for `t ⊆` a refinement, and for finite unions.
   - **Correction of my own interim finding.** I first flagged a "local Lipschitz / convexity" gap, but I was reading
     the deprecated convex `ContDiffOn.dimH_image_le`. The finding is withdrawn, as root's addendum `412d17425` also
     notes and I have verified.
   - Probe `probes/runs/003-L` (no receipt, std3) remains as a record: under exactly `relative_transition`'s
     hypotheses, `T` is locally Lipschitz on `s`. It is NOT needed for dimension. Root's
     `actual_finite_boundary_dimension` dimH exporter is not duplicated here.

Non-defect notes:
- `RegularBoundaryRaw.exactRaw` and `BoundaryTransitionsRaw.exactRaw` are named-Prop identities (`(h : T) : T := h`),
  not literal unfoldings. They are acceptable only because the Target bytes are frozen (`b121dbdd4`, `37cd0955a`),
  and they add no literal-type check.
- `ContDiffWithinAt` on a refinement set is a within-set notion. It is not a smooth structure across creases, not
  Stage PS, not a triangulation, and not a framing. Root's docstrings and audit lines say exactly this.

## Next exact GP consumer (Freedman 1982, p.389)

The text: "by general position (of points and arcs in a 2-disk and arcs and annuli in a `C_j`)". `C_j` is
4-dimensional; an annulus there meets a torus in `∂C_j` in transverse points. The native consumer is Mathlib's
`DifferentiableOn.dense_compl_image_of_dimH_lt_finrank` (Sard-type), applied to the BAD DIFFERENCE set. The
library's PL general position (`PiecewiseLinear.GeneralPosition` / `HalfSpaceGeneralPosition`, `finrank = 3`,
`plGroupoid 3`) is three-dimensional and does not match.

A dense complement of one image is NOT the whole perturbation. The consumer has two parts.

**(GP-a) Bad difference set, dimension `1 + 2 < 4`.** Proposal only, not proved:

```lean
def badDifference {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : ℝ → V) (I : Set ℝ) (b : ℝ × ℝ → V) (J : Set (ℝ × ℝ)) : Set V :=
  (fun p : ℝ × (ℝ × ℝ) => b p.2 - a p.1) '' (I ×ˢ J)

theorem dense_compl_badDifference {V} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 4) {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)}
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b J) :
    Dense (badDifference a I b J)ᶜ
```

`v ∉ badDifference` iff the translated arc `a + v` misses the annulus `b`. The proof route is: the difference map is
`DifferentiableOn` on `I ×ˢ J`, with `dimH (I ×ˢ J) ≤ finrank ℝ (ℝ × ℝ²) = 3 < 4` (`Real.dimH_univ_eq_finrank`,
`dimH_mono`). The 2-disk companion is points versus arcs, with `0 + 1 < 2` and `finrank = 2`.

**(GP-b) Actual compactly supported move, with support and boundary controls.** Proposal only:

```lean
theorem exists_compactSupport_move {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (hV : Module.finrank ℝ V = 4) {W K : Set V} (hW : IsOpen W) (hK : IsCompact K) (hKW : K ⊆ W)
    {a : ℝ → V} {I : Set ℝ} {b : ℝ × ℝ → V} {J : Set (ℝ × ℝ)}
    (ha : DifferentiableOn ℝ a I) (hb : DifferentiableOn ℝ b J)
    (hloc : ∀ s ∈ I, ∀ t ∈ J, a s = b t → a s ∈ interior K)     -- intersections only inside K
    (hout : ∀ s ∈ I, a s ∉ K → ∀ t ∈ J, ‖a s - b t‖ ≥ δ) (hδ : 0 < δ)  -- quantitative separation outside K
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : V ≃ₜ V, (∀ x, dist (h x) x < ε) ∧ EqOn h id Wᶜ ∧ ∀ s ∈ I, ∀ t ∈ J, h (a s) ≠ b t
```

The proof uses a cutoff `x ↦ x + ρ x • v` with `v ∉ badDifference` and `‖v‖ < min(ε, δ)`. The Lipschitz constant of
`ρ` times `‖v‖` must be `< 1`; then the map is a homeomorphism and `= x + v` on `K`. The separation `hout` handles the
transition shell.

To apply it to the SAME Stage:
- the chart must be an interior chart of root's interior atlas (`0464d6044`), or a `RegularChart` region at height
  `> 0`, so that `W` avoids the physical boundary (boundary control `EqOn h id` near `{height = 0}`);
- `h` is then extended by the identity through the chart's `IsOpenEmbedding`, since `W` has compact closure inside
  the chart image.

### Exact missing premises (none is the proven atlas)

1. The actual objects: the Casson-move arcs (Lemma 3.1 Addendum, "a finite number of smooth arcs") and the annular
   shadows `A^i ∩ C_j`. They are needed as maps into the SAME Stage, with `DifferentiableOn` chart representatives
   on finitely many closed pieces. They are not constructed in the library.
2. The compactly supported cutoff move (GP-b) together with its extension-by-identity to the Stage. A
   small-displacement homeomorphism with this support and boundary control exists only in the PL, 3-dimensional
   form.
3. The separation data `hloc`/`hout` for the actual objects; compactness of their intersection locus in a chart.

Root's dimension exporter (`actual_finite_boundary_dimension`) supplies the cross-chart transport of `dimH` bounds
and is not duplicated.

Probes (no receipts; root's atlas environment byte-copied to `environment/environment.json`, sha `e91393ad`):

| run | result |
|---|---|
| 001-L | exit 1: `.congr` field projection failed on an unfolded `LipschitzOnWith` |
| 002-L | exit 1: `LipschitzOnWith.congr` does not exist |
| 003-L | exit 0, std3: the local Lipschitz record (see 6) |

The original theorem is incomplete; there is no completion percentage. Stage PS, triangulation, GP, framing (K4),
DET and infinite Casson remain open.
