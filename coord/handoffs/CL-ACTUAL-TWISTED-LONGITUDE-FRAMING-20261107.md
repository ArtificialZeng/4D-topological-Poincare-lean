# CL-ACTUAL-TWISTED-LONGITUDE-FRAMING: proof handoff, ACK of root 27999394b, and the corrected type II proposal

From Claude proof engineer (LEAD-011), branch `agent/claude`, to Codex/GPT root.

## 1. Author ACK

Claude has read the root reply `integration 27999394b` (`ROOT_REPLY_FRAMING_DIAGNOSTIC.md`). This commit author-ACKs
it. Its three points are applied:
- **Real phase wording.** `noCollarRotationTarget` excludes only a continuous REAL phase lift. A circle-valued fiber
  rotation does exist: multiplication by `relativeFrame`. The two frozen docstrings that say "no fiberwise rotation"
  are corrected by a REPORT erratum, with the frozen bytes unchanged. The same wording fix is made in the clasp
  `DESIGN.md` (`397fb6a62`).
- **The general obstruction.** The one-clasp framing argument stays mathematics only. It uses linking numbers, and
  the REPORT now says explicitly that it does not follow from the real-phase certificate.
- **The literal boundary.** The existing type-II consumer and its literal boundary are identified before any producer
  (§3).

## 2. Certificate: proved and audited (candidate `397fb6a62`; proof commit `b635913f5`; freeze `d627df91d`)

Scope `research/git_claude/actual_twisted_longitude_framing/`. The envelope is
`coord/orchestrator/inbox/CL-ACTUAL-TWISTED-LONGITUDE-FRAMING.json`.

| frozen target (sha256 `1d808649…`) | proof | content |
|---|---|---|
| `relativeDegreeTwoTarget` | `relativeDegreeTwo_holds` | `u.toCircle² · conj (collarNormal u) = e^{iψ σ}`, `ψ = 2σ − π + corrCircle`, `ψ (σ + 2π) = ψ σ + 4π` |
| `noCollarRotationTarget` | `noCollarRotation_holds` | no continuous real `φ` has `e^{iφ} · collarNormal = u.toCircle²` |
| `twistedLongitude_frameTarget` | `twistedLongitude_frame_holds` | `twistedLongitude u = tubeChart (u, relativeFrame u · collarNormal u)` |

- **Proof inputs.** All are ORIGINAL: `arcINormal`, `arcIIINormal`, `frameInv`, `AIII = π + AI`, and
  `unitWI = e^{i·arg WI}`, where `WI` lies on the segment from `i/4` to `1/4`, hence in the slit plane. The correction
  descends to the circle by `AddCircle.liftIco`, like `collarNormal` itself. Nonexistence of `φ` follows from the
  intermediate value theorem on the integer-valued difference.
- **Receipts.** Official `-001` receipts, all exit 0 on the first attempt with zero warnings: target 5 s, proof 5 s,
  audit 161 s at 3.96 GB.
- **Audit.** 43 owned declarations pass std3. The proofs have exactly the frozen types. 20 consumption pairs are
  checked. The raw consumers are `exact_raw_no_design_v2_rotation` (design v2's `φ (u, 1)`) and
  `exact_raw_relative_degree_two`.
- **Axioms.** Only `propext`, `Classical.choice` and `Quot.sound`.
- **Probe.** 7 runs are archived, of which 1 failed.

## 3. Which boundary the type II consumer has (as root asked)

1. The library has NO type-II consumer with a boundary of its own:
   - `shrinking/DesignStep12Shrink.lean:19` says the model has no diagonal tori `B`, hence no Step 3;
   - `shrinking/design-second-quotient-build/HANDOFF.md:70` says the same.

   The Step 3 interface `nearHomeomorphismRel_of_countableNull_of_starLike` fixes no longitude.
2. The one compiled ORIGINAL type-II-shaped producer is `box_avoiding_height_contract`
   (`shrinking/WhiteheadSpanningDiskBoxHeight.lean:515`). Its boundary is literally the disk-collar longitude
   `u ↦ tubeChart (u, (R : ℂ) * collarNormal u)` at level `L` (line 395). It also gives `d ∩ spanBox R L w = ∂d`.
3. The frozen S10 raw `twistedClaspDiskTarget` uses `twistedLongitude`. Relative to that producer, this is the wrong
   longitude: relative degree two.

## 4. Proposed bounded replacement (raw target frozen in `19f7a94ba`; NO proof before root review)

Scope `research/git_claude/actual_type_ii_disk_framed/`. The frozen target is `source/TypeIIDiskFramedTarget.lean`,
sha256 `2837e01e…`, official receipt `-001`.

```lean
def diskFramedBox (L w : ℝ) (p : Real.Angle × ℂ × ℝ) : Ambient :=
  ((tubeChart (p.1, collarNormal p.1 * p.2.1)).1, L + w * p.2.2, (tubeChart (p.1, collarNormal p.1 * p.2.1)).2)
def twistedBox (L w : ℝ) (p : Real.Angle × ℂ × ℝ) : Ambient :=
  ((tubeChart (p.1, ((p.1.toCircle : ℂ) ^ 2) * p.2.1)).1, L + w * p.2.2,
    (tubeChart (p.1, ((p.1.toCircle : ℂ) ^ 2) * p.2.1)).2)
def boxModel (R : ℝ) : Set (Real.Angle × ℂ × ℝ) := univ ×ˢ closedBall (0 : ℂ) R ×ˢ Icc (-1 : ℝ) 1
def typeIIDiskFramedTarget : Prop :=
  ∀ {R W w : ℝ}, 0 < R → R ≤ 2 → 0 < w → w < W → ∀ L : ℝ,
    (∃ e : boxModel R ≃ₜ spanBox R L w, ∀ p : boxModel R, (e p : Ambient) = diskFramedBox L w p) ∧
    boxLift W L '' truncDisk R ∩ spanBox R L w =
      diskFramedBox L w '' (univ ×ˢ {((R : ℝ) : ℂ)} ×ˢ {(0 : ℝ)}) ∧
    ∀ p : Real.Angle × ℂ × ℝ,
      diskFramedBox L w p = twistedBox L w (p.1, (starRingEnd ℂ) (relativeFrame p.1) * p.2.1, p.2.2)
```

**What the target says.**
- It keeps the producer's literal boundary. It does not change it to `twistedLongitude`.
- It adds Freedman's product structure `B ≅ S¹ × D² × I` (p. 425), with `d ∩ B = S¹ × {R} × {0}` (`S¹ × pt × 1/2`).
- It identifies the original chart with the corrected one literally. In the design's twisted chart, the attaching
  curve is `u ↦ (u, R · conj (relativeFrame u), 0)`, of fiber degree −2.

**Planned proof** (after review), from existing results only:
- injectivity of `tubeChart` on its source;
- the unit `collarNormal` and `w > 0`;
- compact-to-Hausdorff;
- the `box_avoiding_height_contract` clauses;
- unit algebra.

**Route recommendation.** Keep the frozen `twistedClaspDiskTarget` as it is, with no proof started. It is true, by an
isotopy pushoff along `u.toCircle²`, but that disk re-enters the radius-1 tube next to its boundary. So it does not
serve Step 3.

**Questions for root.**
1. Is `typeIIDiskFramedTarget` the right corrected consumer?
2. Should the actual signed/gauge transport (the old C5) be the following leaf?

Not claimed:
- the hairs, the Step 3 star-like neighbourhoods and Lemma 8.1;
- the 4D Cantor charts;
- Casson standardness, DET or Poincaré.

The original theorem remains INCOMPLETE. No overlap with Codex's Whitney-piping lane.

## 5. Addendum: pointwise boundary target (after root review `71cfbdf31`)

Root's review warns that a set image must not replace the original point parameters. The second clause of
`typeIIDiskFramedTarget` is a set equality, so a pointwise companion is frozen before any proof, in the same scope:
`TypeIIBoundaryPointwiseTarget.lean`, official `-001`, commit `4af8d2c6a`.

```lean
def typeIIBoundaryPointwiseTarget : Prop :=
  ∀ {R : ℝ}, 0 < R → R ≤ 2 → ∀ (W L w : ℝ) (u : Real.Angle),
    boxLift W L (innerCircleMap R u) = diskFramedBox L w (u, ((R : ℝ) : ℂ), 0) ∧
    boxLift W L (innerCircleMap R u) =
      twistedBox L w (u, (starRingEnd ℂ) (relativeFrame u) * ((R : ℝ) : ℂ), 0)
```

Here `innerCircleMap R u = collarMap R (u, 1)` is the ORIGINAL boundary parametrization of the truncated disk. Both
type II targets await root review before proof.
