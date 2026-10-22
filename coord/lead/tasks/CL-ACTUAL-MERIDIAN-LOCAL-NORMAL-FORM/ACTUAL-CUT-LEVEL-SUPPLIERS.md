# Exact next W11 contract after N3: actual cut-level tube, then local meridian

Static source audit, 2026-10-22. No Lean file was changed or compiled by this audit. The proposed signatures below are specifications to freeze in the author's next Target module, **not claimed compiled declarations**. No task was dispatched and no model was started by this audit. N3 source `f63b51e00`, report `47b356333` were read.

## Immediate note for the already-running W11 author

Root has launched `CL-ACTUAL-MERIDIAN-LOCAL-NORMAL-FORM` at contract `470150ab52d938397ebe4a1fca2a0d80b297fbdf`. This report is a bounded supplier correction for that SAME task, not a new dispatch or a second writer.

**First preserve the actual N3 incoming map at `c3-b3/4`.** `bandAttachingTube` is tied to `c3-handleHeight D3`; the N3 band need not contain that old level. The arbitrary-λ model suppliers below let the author prove the needed adapter without changing D3 or introducing a desired tube premise.

| Exact API / source | Lines | Use |
|---|---:|---|
| `Poincare4D.ActualIndexThreeIncomingMarking.cut_cell_point`, `cut_cell_level`, `incomingParameter` — `research/git_claude/actual_index_three_incoming_marking/source/IncomingMarking.lean` | 74, 97, 116 | Literal original face at τ, complete Θ3 parameters |
| `Poincare4D.ActualMorseLevelSpheres.attachingModelPoint`, `attachingModelCoordinates` — `research/git_codex/actual_morse_level_spheres/AttachingNormalCoordinates.lean` | 17, 20 | Set λ=`sqrt(2*T.δ)`; do not use the old `attachingNormalScale D3` |
| same namespace `attachingModelPoint_value`, `attachingModelCoordinates_point` — same file | 43, 48 | Level `c3-λ²/2` and exact coordinate inverse |
| `Poincare4D.ActualMorseLevelSpheres.contDiff_attachingAmbientModel` — `research/git_codex/actual_morse_level_spheres/ActualNativeAttachingNeighborhood.lean` | 15 | C∞ formula for arbitrary positive λ |
| `Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_contMDiff_factor` — `research/git_codex/actual_regular_middle_level_smooth_factor/ActualFullLevelSmoothFactor.lean` | 101 | Factor the actual ambient smooth map through actual regular level |
| `Poincare4D.FramedSphereTransport.bandAttachingTube` — `research/git_codex/actual_framed_sphere_transport/ActualBandAttachingTube.lean` | 29 | Fixed-old-height supplier; proof pattern only for this application |
| `Poincare4D.NormalTubeParallelTransversality.normalReading`, `normalReading_smooth` — `research/git_codex/normal_tube_parallel_transversality/TubeNormalReading.lean` | 25, 33 | Literal belt normal coordinate of actual transported sphere |
| same namespace `surjective_fst_comp_iff_isCompl_inr_range` — `research/git_codex/actual_parallel_slice_transversality_peer/NormalProjectionComplement.lean` | 34 | Reverse complementarity → normal-reading surjectivity |
| `DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv` — DG `Topology/Manifold/InverseFunction.lean` | 31 | C∞ local inverse on actual open sphere domain; preserves exact normal reading on its source |
| `Poincare4D.ActualDoublePointNormalForm.doublePointTarget_holds` — `research/git_codex/actual_double_point_normal_form/source/DoublePointNormalForm.lean` | 32 | Generic local two-branch normal form already exists; do not duplicate it |

Every source path and byte hash is recorded in SOURCE_PINS.json. The subsequent target details are mathematical specifications, not compiled Lean acceptance.

## Immediate recommendation

Give the existing W11 author **N4a → N4b**, in one exclusive continuation scope, without waiting for N5 to be produced:

1. **N4a: prove the smooth tube and inverse for the actual N3 incoming cut face, then transport it by the SAME B3 to s.** This has no singleton or DET premise and is already a necessary missing adapter.
2. **N4b: from an explicitly assumed actual transverse meeting (or the explicitly labelled stronger N5 singleton datum), prove a local meridian graph in the SAME original belt coordinates, with pointwise source reparametrization and inverse.** Existing local inverse and transverse double-point machinery must be reused.
3. Continue to a compactly supported **local** straightening in a smaller disk only after preserving the actual support/physical-end conditions. Do not claim fixed-radius whole N4 from local transversality.

This is genuinely geometric and consumes the actual N3 witnesses, rather than producing another generic normal-form wrapper. The first step is independent of the still-open global Whitney/DET singleton producer.

## Critical mismatch that must be handled first

N3's actual attaching point is

```
Q(m,n) := (F.interior.D p3.val).χ
  (recombine three_le_five
    (sqrt (‖n‖² + C3.scales.b/2) • m) n)
τ := C3.lowerCut = c3 - C3.scales.b/4
κ3 := handleRadius (F.interior.D p3.val) * (C3.scales.cut.d (.inl p3)).s
A(m,n) := B3.dynamics.flow (Q(m,n)) (τ - s)
s := c2 + (handleRadius (indexTwoChart F p2 hk2))²/2
```

Here `m : CellBoundary 3`, and N3's **closed** normal parameter satisfies `‖n‖ ≤ κ3`. The source is identified by `Θ3.symm (m,n)`, not an independently chosen sphere.

Existing `FramedSphereTransport.bandAttachingTube D3 ...` instead starts at `c3 - handleHeight D3` and uses `sqrt (2*handleHeight D3 + ‖n‖²)`. These heights are not definitionally equal. N3's B3 is only certified on `[lo3,hi3]` inside `(c2,c3)`. It need not cover the old `c3-handleHeight D3` level. **Do not replace the new tube by the old one or assert that B3 transports the latter.** Generalize/instantiate the already-proved model-coordinate formula with `t = sqrt (C3.scales.b/2)` at the actual cut level; preserve D3's original χ.

The incoming marking is lower-cut data. Its *final* image under C3.homeo at incoming corners is on the upper cut. The N4 input is the former, transported by B3; it is not Φ's final cell image.

## N4a exact bounded target

Use the original N3 input prefix and its produced C2, C3, B3, H2, L, Φ, Θ2, Θ3. For a small reusable producer, allow `T : CutFamily F c3 ε` and its actual fields, `p3`, `hk3`, the regular band and B3 with explicit placement `c3-T.δ ∈ Icc lo3 hi3` and `s ∈ Icc lo3 hi3`; then instantiate with `T=C3.scales.cut` and prove placement from N3. These are existing geometric data, not a desired normal-form input. Do not create another success-structure assumption.

Write the index transport D3 exactly as N2 did (`hk3`, `p3.property`); χ must remain literally unchanged. Set

```
κ := (T.d (.inl p3)).R * (T.d (.inl p3)).s
λ := Real.sqrt (2*T.δ)
q(n,m) := D3.χ (attachingModelPoint three_le_five λ n m)
```

The target should produce, with the actual `bandLevelChartedSpace` on each full level:

- `κ > 0`, and an actual `r > κ` if the existing cut estimates provide the expected strict smooth-chart margin; prove that margin using the original compact cut face. If the first checkpoint only gives the open radius κ, explicitly leave the closed-boundary extension open; do not silently count it as full-tube matching.
- `Oτ : Opens (FullLevel U g (c3-T.δ))` and
  `Tτ : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Oτ`;
- `∀ (n,m), (Tτ (n,m)).val.val = q(n.val,m)`;
- the inverse equation for every `z : Oτ`, with `x := D3.χ.symm z.val.val`:
  `(Tτ.symm z).1.val = posPart three_le_five x`,
  `(Tτ.symm z).2.val = (sqrt (2*T.δ + ‖posPart three_le_five x‖²))⁻¹ • negPart three_le_five x`;
- `Os : Opens (FullLevel U g s)` and
  `Ts : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ Os`, obtained by the **same** `B3.maps (c3-T.δ) hτ s hs`;
- `∀(n,m), (Ts (n,m)).val.val = B3.dynamics.flow (q(n.val,m)) ((c3-T.δ)-s)`;
- `Ts.symm` equals `Tτ.symm` after undoing that same band map. This is a pointwise law on every output point, not just a range equality.
- zero slice `σ(m) := (Ts (0,m)).val` is a smooth embedding; its complete parameter map and inverse retain the original m;
- each tube point is in the physical interior, hence its images are disjoint from both boundary ends (use F.interior.interior and B3's exact end preservation);
- for **every original closed** `(m,n)` with `‖n‖ ≤ κ3` (once `r>κ3` is obtained), the N3 identity
  `H2 (L.symm ⟨C3.scales.cut.allCellMap ⟨.inl p3, (Θ3.symm (m,n)).val⟩, _⟩)`
  equals `Ts (n,m)` as a point of the same full level s. Preserve all Θ3 parameters and the iterated adjunction gluing equation already proved by N3.

No N5 singleton hypothesis is needed for N4a. A finite precise raw target is preferable to importing every N3 conjunct into a new structure: prove the reusable cut-level producer, then a raw original-A0/F consumer destructing N3 and retaining its actual witnesses.

### N4a exact existing suppliers

- `Poincare4D.ActualMorseLevelSpheres.attachingModelPoint`, `attachingModelCoordinates`, `attachingModelPoint_value`, `attachingModelCoordinates_point`: already arbitrary positive λ, not tied to handleHeight.
- `Poincare4D.ActualMorseLevelSpheres.contDiff_attachingAmbientModel`: arbitrary λ > 0, actual surrounding vector-product smoothness.
- `Poincare4D.ActualIndexThreeIncomingMarking.cut_cell_point`, `cut_cell_level`, `incomingParameter`: original cut and complete closed face. Source radius κ is `(T.d i).R*(T.d i).s`.
- `Poincare4D.ActualRegularMiddleLevelSmooth.actualFullLevel_contMDiff_factor` and `actualFullLevel_contMDiff_iff`: ambient-to-actual-level smoothness, not a caller-supplied smooth-level assumption.
- `Poincare4D.ActualSmoothMorseNormalProducts.actualIndexThreeAttachingTubeDiffeomorph` and its inverse-coordinate proof: useful proof pattern, but do not use its fixed-height conclusion on the N3 cut.
- `FramedSphereTransport.transportedTubeDiffeomorph` / `transportedTubeOpen`: transport arbitrary already-built open tube by the genuine level diffeomorphism; retain the inverse laws.

## N5: explicit hypothesis boundary, not an implemented producer

Define the actual belt zero section `β(y) := beltTubeMap D2 (0,y)` in `X := FullLevel U g s`, and the actual attaching zero section `σ(m) := Ts (0,m)`. Assume concrete `y0,m0 : CellBoundary 3`, `h0 : β y0 = σ m0`, and

```
∀ y m, β y = σ m → y = y0 ∧ m = m0
MeetTransverseAt β σ y0 m0 h0
```

This is an appropriate explicit **conditional** N5 input to N4, not an output of N1–N3 and not merely algebraic intersection ±1. The genuine MeetTransverseAt uses tangent images in the same physical fibre, transported along h0. Distinguish geometric singleton incidence from algebraic duality and from the later framed Whitney/DET producer. For the local N4b leaf only the displayed meeting and transversality are needed; do not burden it with a global uniqueness assumption it does not use.

## N4b exact local meridian graph target (after N4a)

Take `O2 := beltTubeOpen U g D2` and the already-built `T2 := actualIndexTwoBeltTubeDiffeomorph ...`, both on the SAME level structure. Let

```
V := normalDomain O2 σ hσ
ν := normalReading O2 T2 σ hσ : V → E2
v0 := ⟨m0, h0 transported into O2⟩
```

Do not input `IsLocalDiffeomorphAt ν`, a graph, or a tubular matching certificate. Prove from `MeetTransverseAt β σ y0 m0 h0` that `(mfderiv _ _ ν v0).IsInvertible`; then produce

```
R : PartialDiffeomorph 𝓘(ℝ,E2) 𝓘(ℝ,E2) V E2 ∞
v0 ∈ R.source
∀ v ∈ R.source, R v = ν v
R v0 = 0
ρ > 0, closedBall 0 ρ ⊆ R.target
```

For `n` in that ball define `m(n) := (R.symm n).val` and the **actual** sphere-coordinate graph
`h(n) := (T2.symm ⟨σ(m(n)), _⟩).2`. Then prove

- `m(0)=m0`, `h(0)=y0`;
- `T2 (⟨n,_⟩,h(n)) = σ(m(n))`, as points in X;
- `ν(R.symm n)=n` and `R.symm(ν(v))=v` on the precise source/target;
- `m` and `h` are C∞ on an open neighbourhood of the closed output disk;
- for every original m in R.source, the same graph law uses **its exact** normal reading; the inverse recovers that same m;
- choose ρ small enough to lie below the **output** belt radius κ2, but do not assert ρ=κ2.

This supplies a genuine meridian graph of the ORIGINAL N3 attaching sphere. It does not yet flatten the normal n-variable of the attaching tube.

### N4b reuse and proof route

1. `normalCoordinates_at_meeting`, `representedSliceDerivative`, and `represented_meeting_chain_rule` already track equality-certified tangent fibres.
2. Reverse the existing DS-091 `surjective_fst_comp_iff_isCompl_inr_range` using the real tube derivative equivalence. Existing `parallel_slice_transverse_of_regular_value` is the opposite implication; reuse its chain-rule algebra rather than reimplementing transversality.
3. Source and target of ν are both boundaryless two-dimensional manifolds. Use `DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv` (actual DG `Manifold/InverseFunction.lean:31`) for a genuine C∞ partial diffeomorphism. This avoids any false global smoothness claim for a partial sphere-chart inverse.
4. Existing `ActualDoublePointNormalForm.doublePointTarget_holds` already proves pointwise transverse axes and inverse on some radius; do not reprove that generic theorem. Its stated input branches are globally C∞ maps ℂ→X, so an arbitrary partial sphere chart cannot be inserted without a domain/localization proof. The normal-reading route directly works on the correct open submanifold V and preserves the literal belt coordinates, which is more useful here.

## N4c local compact isotopy: valid bounded continuation, not whole matching

In a sphere chart near y0, the N4b graph is `(n, ĥ(n))` with `ĥ(0)=0`. On smaller disks the shear `(n,z) ↦ (n,z-ĥ(n))` flattens it; its inverse is `(n,z) ↦ (n,z+ĥ(n))`. It fixes the local belt slice n=0 and has positive determinant. To globalize locally:

- choose compact support strictly inside a native interior neighbourhood contained in the actual belt tube and away from both physical ends;
- localize the explicit smooth shear isotopy while containing its **entire moving compact track** in that neighbourhood;
- use `PartialDiffeomorph.exists_isotopy_extension_of_isCompact` to conjugate the compact coordinate isotopy to the SAME actual level;
- prove `K 0=id`, joint C∞ of K and inverse, fixed outside compact support, fixed physical ends, and exact endpoint equations on a **smaller, output-selected** source disk and a correspondingly small normal neighbourhood;
- any use of `Manifold.exists_isotopy_eqOn_closedBall_of_partialDiffeomorphs_of_subset_of_radius` needs its actual same-orientation determinant product and support-containment hypotheses. Retain the normal linear marking if necessary; do not silently replace an arbitrary original framing by the identity.

The scalar `Diffeomorph.exists_isotopy_graphOn_endpoints_in_open` is a one-dimensional vertical graph result, not directly the E2-valued graph. Use a real coordinate-by-coordinate composition with compact-track checks, or the existing compact vector-field/isotopy extension machinery; do not cite the scalar theorem as if already vector-valued.

## Remaining N4 → N6 DAG and rejection gates

| Node | Correct deliverable | Remaining obligation |
|---|---|---|
| N3 | BOTH original Θ markings through the same iterated adjunction | Proved f63b51e00; no singleton/meridian claim |
| N4a | SAME actual cut-level incoming smooth tube, exact inverse, B3 transport and full closed Θ3 readout | New producer, no DET input |
| N4b | Local meridian graph under actual native transverse meeting | Conditional on the local part of N5; radius is output |
| N4c | Local compactly supported level isotopy with pointwise graph and nearby tube equations | Needs support track, positive orientation or correct retained sign/linear marking, all inverse laws |
| N4d | Whole prescribed attaching/belt-tube matching for the cancellation model | NOT supplied by local transversality. Need shrinking/reparametrization/isotopy across the entire selected handles, normal/framing comparison, no other sheets entering, exact Θ2/Θ3 equations and collar reinsertion |
| N5 | Geometric singleton transverse incidence in actual level s | Whitney disks/DET and any necessary handle slides; algebraic ±1 alone is insufficient |
| N6 | Cancel the selected 2/3 pair relative to all other original cells and physical ends | Actual full marked standard pair identification after N4d+N5, explicit relative cancellation model; N3 has ALL other cells and cannot be reduced to just two by assumption |
| Global product | SAME W proper product | Iteration, proper/local-finiteness and end control still required; one cancellation does not prove product |

A singleton intersection of zero sections does not itself constrain arbitrary large tubular neighbourhoods or ensure all of `A3 ∩ T2` is one product square. Hence the broad sentence in N3 REPORT's N4 section is a **goal requiring additional geometry**, not an established consequence of N5 at fixed κ2/κ3. Keep both radii distinct.

`ActualTubeCorrection.ConditionalCorrection` supplies collar correction for a very specific old free-face-to-dome equality. Its geometric construction is a useful pattern and `CorrectionLaws` are concrete, but the theorem is not automatically a new N3 attaching-tube reinsertion theorem. The latter must be instantiated/generalized with its actual trace and marked adjunction equations.

## Acceptance for this task

First freeze and compile N4a's raw target, then prove it and an expanded raw N3 consumer. Freeze N4b separately, visibly retaining only the genuine local transverse hypothesis; record N5 as undischarged. ALL-owned safety/std3 gates and actual build receipts, including failures. No final singleton, meridian-square, fixed-radius isotopy, cancellation or product conclusion may appear unless its exact extra geometry is actually proved. No architecture edit or completion-percentage change is made by this specification audit.
