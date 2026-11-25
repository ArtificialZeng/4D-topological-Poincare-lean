# Truth Audit — LEAD-R18-E (H2 row B1 on layout R2)

Date: 2026-11-25  
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r18_h2_b1_c`

## 1. Summary of Verdicts on `jointLayoutR2 O B X`

| Item | Constant / Statement | Truth Verdict | Build Class | Evidence |
|---|---|---|---|---|
| Graded (a) | `Poincare4D.H2N.faceMaps_on_jointR2` | **SURVIVES** | **PROVED** | `source/H2PFaceMapsR2.lean` (`build/H2PFaceMapsR2-003.json`, `exit_code = 0`), all `O, B, X` and all `i : ℕ` (including `i = 0`) |
| Graded (d) | `Poincare4D.H2N.b1_on_jointR2_of` | **SURVIVES** | **PROVED** | `source/H2PFaceMapsR2.lean` (`build/H2PFaceMapsR2-003.json`, `exit_code = 0`), discharging window `π₁` and all three `Pi1ZeroMapR2` clauses on `canonicalWindows O` |
| Slab / union reduction | `yplus_pi1Data_iff_chamber`, `qplus_pi1Data_iff_chamber` | **SURVIVES** | **PROVED** | `source/H2PChamberPi1R2.lean` (`build/H2PChamberPi1R2-001.json`, `exit_code = 0`), proving `Pi1Data` unconditionally on all short slabs of `designedFitR2` (including `i = 0` and two-ball `yAway` for `i > 0`) |
| Graded (b) | `Poincare4D.H2N.yplus_pi1Data_on_jointR2` | **FALSE mathematically** (refutation **NOT BUILT**) | **NOT BUILT** | Reduced officially to `Pi1Data (yChamber O i)`; mathematically false at `i = 0` for general `O : AnchoredOutput seed` (uncompiled refutation draft in `dev/probe/H2PPocket*_probe.lean`, `dev/probe/H2PRefuteB1R2_probe.lean`) |
| Graded (c) | `Poincare4D.H2N.qplus_pi1Data_on_jointR2` | **FALSE mathematically** (refutation **NOT BUILT**) | **NOT BUILT** | Reduced officially to `Pi1Data (qChamber O i)`; mathematically false at `i = 0` for general `O : AnchoredOutput seed` (uncompiled refutation draft in `dev/probe/H2PPocket*_probe.lean`, `dev/probe/H2PRefuteB1R2_probe.lean`) |
| Gate root T1 | `Poincare4D.H2N.b1_on_jointR2` | **FALSE mathematically** (refutation **NOT BUILT**) | **REDUCED** (via (d) + (a)) | Officially reduced to `∀ i, Pi1Data (yChamber O i)` and `∀ i, Pi1Data (qChamber O i)`; mathematically false as quantified over `O : AnchoredOutput seed` |

Note on elaboration of T1, (b), and (c): the target statement
```lean
theorem b1_on_jointR2 (O : AnchoredOutput seed) (B X : ℕ → RelTriad U) :
    ∃ I : ∀ i, SlabFaceMapsR2 (jointPushR2 O B X i), B1TargetR2 (jointLayoutR2 O B X) I
```
and clauses (b) and (c) elaborate cleanly without modification in the variable and instance context of `H2NA2R2` (verified in `dev/probe/AuditB1R2.lean`).

---

## 2. What Was Attacked

1. **Index `0` and corner/face domains (`faceMaps_on_jointR2` — SURVIVES, PROVED)**:
   - At `i = 0`, `(canonicalWindows O).first 0 = 0`, `tail 0 = univ`, `frontier (tail 0) = ∅`, `(ySpec O 0).highBand` is `emptySideBand`, and `(designedFitR2 O 0).bottomExtra = none`.
   - Unlike the earlier layout `a2Layout h` (where `B1X.actual_upper_escapes_slab_region` obstructed `SlabFaceMapsR2` when only the slab collar was used as retraction region), every `Z : RelTriad U` carries a global side product `Z.side_chart : Z.side ≃ₜ Z.edge × unitInterval` identifying `Z.side ∩ Z.lower` with `t = 0` and `Z.side ∩ Z.upper` with `t = 1`.
   - Retracting `Z.lower ∪ Z.side` to `Z.lower` and `Z.upper ∪ Z.side` to `Z.upper` along `Z.side_chart` gives universal `CornerRetractionR2`s (`triadLowerRetraction`, `triadUpperRetraction`), and inside `jointLayoutR2 O B X` every point of `w.Ylower i` (resp. `w.Yupper i`) is pushed by `jointPushR2 O B X i` into `(yChamber O i).lower ∪ (yChamber O i).side` (resp. `upper ∪ side`), including inside the bevel crops `lowBand.crop` and `highBand.crop` and at `i = 0`. Thus **(a) holds unconditionally** (`H2PFaceMapsR2`).

2. **Canonical window `π₁` and three zero maps (`b1_on_jointR2_of` — SURVIVES, PROVED)**:
   - `B1X.raw_Y_groups` is general in `(h : E1SelectionR2 w)` and applies directly to `canonical_selection O : E1SelectionR2 (canonicalWindows O)`, proving `Subsingleton (FundamentalGroup ((canonicalWindows O).Y i) y)` for all `i` (including `i = 0`).
   - Combined with `B1X.b1_iff_marked_groups` (general in `L` and `S`), `B1TargetR2 (jointLayoutR2 O B X) I` reduces cleanly to `(hf)`, `(hy)`, `(hq)`. Thus **(d) holds unconditionally** (`H2PFaceMapsR2`).

3. **Disjoint short slabs vs. raw chambers (`H2PChamberPi1R2` — SURVIVES, PROVED)**:
   - Attacked both `i = 0` (single-ball `yAway` via `designedFitR2_zero_no_extra`) and `i > 0` (two-ball `yAway` via `fit_positive_away_clearance`), and all four `SlabRole`s.
   - Proved `pi1Iso_disjoint_union` and `pi1Data_disjointTriadUnion`: for disjoint compact triads `A, B`, `Pi1Data (disjointTriadUnion A B hd) ↔ Pi1Data A ∧ Pi1Data B`.
   - Every short slab component is homeomorphic to `Ball4 × unitInterval` (`ballSlabHomeo`), with `lower` and `upper` slices homeomorphic to `Ball4`, so `ySlabMarksR2_pi1Data` and `qSlabMarksR2_pi1Data` hold unconditionally.
   - Consequently `Pi1Data ((jointLayoutR2 O B X).Yplus i) ↔ Pi1Data (yChamber O i)` and `Pi1Data ((jointLayoutR2 O B X).Qplus i) ↔ Pi1Data (qChamber O i)`.

4. **Both chambers `Y` and `Q`, disconnected shell components, and disjoint slabs (why (b), (c), and T1 are mathematically FALSE as stated)**:
   - Attacked `(b)` and `(c)` by testing whether `O : AnchoredOutput seed` (`H1Output (anchoredOriginalRealization seed)`) forces every connected component of `yChamber O i` (equivalently `w.Y i`) to meet `(yChamber O i).lower`, and every connected component of `qChamber O i` (equivalently `w.Q i`) to meet `(qChamber O i).lower`.
   - **Obstruction 1 (missing `H_1(tail n, ∂⁻ tail n) = 0` in `H1Output`, isolated boundary pockets at `i = 0`)**:
     - `H1Output` only records `Inv1` (compact components), `Inv2` (`π₀(tail n ∩ end) ≅ π₀(tail n)`), `Inv3` (relative `π₁ = 0` on ends), `Inv4` (`H_2(tail n, ∂⁻ tail n) = 0`), and `Inv5` (simply connected frontier components). It omits relative `H_1 = 0`.
     - Given any `O0 : AnchoredOutput seed`, thinning by `n ↦ 3 * n` with widened bands `(lo (3*n), hi (3*n + 2))` and carving open boundary half-5-ball pockets `K_n.openPocket` (`Half5Open`) on `bottomFace U` for odd `n` and `topFace U` for even `n` preserves `BandProvenance`, `NeatFrontier`, and `Inv1`–`Inv5` (since removing a boundary half-5-ball deformation-retracts `A` onto `A \ K_n.openPocket`, replaces `frontier A` by `frontier A ⊔ Hemi4`, detours paths along `Hemi4` / `S^3`, and sits off the alternating minus-end `V` so relative `H_2` is unchanged by open excision).
     - For `w := canonicalWindows O`, `w.first 0 = 0`, `f := w.finish 0 = w.first 1` is odd, and `m := w.middle 0` is positive even. Because `interior (A \ K.openPocket) = interior A \ K.closedPocket`, `K_m.closedPocket` becomes a nonempty clopen `Half5` component of `w.Y 0` near `topFace U` disjoint from `bottomFace U` (violating `Pi1Data.lower_meets` on `yChamber O 0`), while `K_f.closedPocket` becomes a nonempty clopen `Half5` component of `w.Q 0` inside `interior (tail m)` near `bottomFace U` disjoint from `frontier (tail m) ∪ topFace U` (violating `Pi1Data.lower_meets` on `qChamber O 0`).
     - *Honest build status*: A 7-file formalization of this counterexample (`dev/probe/H2PPocket*_probe.lean`, `dev/probe/H2PRefuteB1R2_probe.lean`, ~1,885 lines; `H2PPocketEuclidean` and `H2PPocketRetract` reached 0 probe errors in `013-AllPocket_probe`) did not finish probing/building before the 80% / 180-minute time box and is therefore reported as **NOT BUILT** (not `REFUTED`).
   - **Obstruction 2 (disjoint short slabs in `jointLayoutR2` vs. attached `π₁`-killing slabs in Freedman §10)**:
     - Even if `H1Output` is strengthened with `H_1(tail n, ∂⁻ tail n) = 0` (ruling out isolated pocket components), in Freedman §10 (pp. 442–443, `F:3651–3661`, `F:3687–3690`) the horizontal end-faces of `Y` and `Q` do **not** have trivial `π₁` on their own; Freedman glues thickened compact submanifolds along `V` and `V'` to kill `π₁` of those faces.
     - In `jointLayoutR2` (`H2NLayoutOf.lean`, `H2NA2R2.lean`), `Yplus i` and `Qplus i` are `disjointTriadUnion`s of `yChamber O i` / `qChamber O i` (squeezed into `freeBand O i`) with disjoint `BallCyl` slabs (`freeBand_off_slabsOf`). By our proved equivalences `yplus_pi1Data_iff_chamber` and `qplus_pi1Data_iff_chamber` (`H2PChamberPi1R2`), disjoint `BallCyl` slabs leave `Pi1Data` of the `yChamber O i` and `qChamber O i` components completely unchanged.

---

## 3. Repaired Statements and Downstream Consumers

### Consumers
1. **Row B1 (`B1TargetR2`, `H2FStatementsR2.lean`)**: requires `Pi1Data (L.Yplus i)` and `Pi1Data (L.Qplus i)` directly; via `faceMaps_on_jointR2` + `b1_on_jointR2_of` (`H2PFaceMapsR2`) and `yplus_pi1Data_iff_chamber` + `qplus_pi1Data_iff_chamber` (`H2PChamberPi1R2`), all of `B1TargetR2` on `jointLayoutR2` reduces to `∀ i, Pi1Data (yChamber O i)` and `∀ i, Pi1Data (qChamber O i)`.
2. **Row B2 (`B2S.StandaloneR3b.b2R3b_of_leaves`, `B2CStatementsR3b.lean:105`)**: consumes `(hdata : Pi1Data Z)` on `Z = L.Yplus i` and `Z = L.Qplus i` (used for `lower_meets`, `upper_meets`, and face `π₁` bijectivity in low/high handle cancellation).
3. **Frame assembly (`FrameDataR2`, `H2FFrameR2.lean`)**: bundles `A2TargetR2`, `A3Target`, `B1TargetR2`, `B2Target` on one common `Layout w`.

### Candidate Repairs (Lead Decision)
1. **Geometrically faithful repair (`AnchoredOutputR2` + `jointLayoutR3`)**:
   - Strengthen `H1Output` (`AnchoredOutputR2`) to include `H_1(tail n, ∂⁻ tail n) = 0` (so relative duality / exactness eliminates isolated pocket components in `tail a \ interior (tail b)` and ensures every shell component meets both faces).
   - Revise `jointLayoutR2` to `jointLayoutR3` where slabs are **attached** along the squeezed horizontal end caps with footprints chosen to kill `π₁` of the horizontal chamber faces (Freedman §10, pp. 442–443), and re-prove `A2TargetR2`, `A3Target`, and `SlabFaceMapsR2` on `jointLayoutR3`.
2. **Alternative (strengthen H1/window contract on `jointLayoutR2`)**:
   - If `jointLayoutR2` (with A2 and A3 already closed) is retained unchanged, H1 / window selection would itself have to supply `Pi1Data (yChamber O i)` and `Pi1Data (qChamber O i)` (requiring 1-handle exchanges in H1 to make horizontal shell-end intersections simply connected before H2); our `H2PFaceMapsR2` + `H2PChamberPi1R2` then close `B1TargetR2` immediately.
