# CL-003-LEVELCRIT: independent semantic intake

Status: **CONDITIONAL CRITERION — no semantic defect found in the stated implication. NOT an actual Andrews–Rubin/Whitehead realization. Independent kernel gate NOT RUN.**

Reviewer: Codex, nonauthor of this source. This is an opposite-engineer, read-only source review, not a scheduler acceptance or a replacement for its exact-SHA native gate. No author, integration, reference, cache or Git data were changed. All writes are in this new review directory.

## Exact selection

- Proof: `0daba7a47ea70207eb5a82682c60de7b6ee0b7a1`.
- Handoff: `38d7a7940fca2502547b599f2df63102e6f74563`.
- Mathematical source: `research/git_claude/shrinking/LevelStages.lean`, 231 lines, SHA256 `e4f1c765ae4af7601aeddfd9bde1d1cd8d1bf08d022380bc8b880bd4feef8166`.
- The exact source, full contract, handoff, D7 design note, nine inherited flat mathematical sources and author verification/reader are captured under `snapshots/`. `SNAPSHOT_AND_DEPENDENCIES.json` records commit/blob identities and byte hashes.
- Commit and handoff metadata attribute authorship to Claude and report Fable 5.1. I did not independently inspect model execution identity.

Line references below are to these frozen snapshots, not a moving branch.

## What is proved, and where the real geometry is assumed

`WhiteheadModel.lean:42–59` defines the existing four-dimensional ambient space as `Real.Angle × (ℝ × ℂ)`. Its compact `solidTorus 1` is the max-norm cylinder `S¹ × [-1,1] × closedDisk(1)`. In the new source, `levelProj` and `levelSet` (`LevelStages.lean:53–60`) correctly separate the three-dimensional `(θ,w)` coordinates from the real level `p.2.1`. This is not a new Whitehead continuum or decomposition construction.

`LevelMoveData` (`68–79`) accepts an arbitrary family of sets `tube r ⊂ S¹ × ℂ`, monotonicity and a complex-norm bound. Despite its documentation, its type does **not** assert that the sets are closed metric tubes, solid tori, nonempty, neighborhoods of a specified clasped loop, or related to a nested Whitehead decomposition. Most importantly, `move` **takes as data** homeomorphisms that simultaneously make every horizontal projection of every level of a fixed small tube arbitrarily small, while moving the level by at most `s` and fixing the complement of the model torus. The quantifier order is essential: `s > 0` fixes a positive `r₀` **before** arbitrary `ρ > 0`. A producer choosing the radius after `ρ`, shrinking just one level, or having uncontrolled vertical displacement will not discharge this field.

The main theorem (`120–132`) concerns an arbitrary continuous surjection between **compact metric** spaces. It assumes all of the following for actual stage charts:

| Input | Exact content / outstanding producer |
|---|---|
| `hsrc`, `hdisj` (`123–124`) | Finitely many actual open partial charts containing the entire compact model torus, with pairwise disjoint torus images at each stage. |
| `hr`, `hcomp` (`125–127`) | At every stage every nontrivial fibre of the same original `f` is contained in a single charted level set of `D.tube (r k)`, with `r k → 0`. No particular quotient `f`, Whitehead set, nesting or actual stage parametrization is constructed. |
| `hvert` (`128–129`) | One vertical equicontinuity modulus works for **all stages and components**. Compactness of each individual chart only gives a separate modulus; it does not supply this uniform assertion. |
| `hslab` (`130–131`) | At all sufficiently deep stages, **every pair of points in the whole model torus** with nearby levels has nearby `f`-images. At equal levels this controls the entire cross-section, regardless of angle or complex coordinate. It is stronger than fibre containment or smallness just on the chosen tube; it is a genuine geometric/quotient-control obligation. |

Neither `NearHomeomorphism f` nor `Shrinkable f` is itself an input. The main theorem does real work combining these local quantitative hypotheses into the compact Bing shrinking criterion. It is nevertheless a **conditional reduction**: the decisive new level-unclasping geometry resides in `D.move`, and the actual quotient/stage/control geometry resides in `hcomp`, `hvert` and `hslab`. No such concrete nontrivial instance is produced in this commit.

The only new instance (`93–98`) has empty tubes and identity moves. It honestly witnesses consistency only. Under this instance, `hcomp` forbids a nontrivial fibre, so a continuous surjection here is a compact-space homeomorphism. Likewise `n k = 0` forces no nontrivial fibres. These are not nondegenerate Whitehead calibrations. The contract explicitly recognizes this (`78–79`). This is not a logical counterexample to the implication; it limits what its present witnesses establish.

## Full proof check

I read all 231 lines. The proof selects the level tolerance using `hvert (ε/3)` and `hslab ε`, and obtains `r₀` before selecting a sufficiently deep stage (`135–147`). It then takes the minimum of the finitely many chart moduli, including the empty finite-index case (`102–112`, `149–158`). The model homeomorphism is transported by the existing compact-support partial-chart theorem and combined on genuinely disjoint supports (`160–170`).

For a nontrivial fibre, the two representatives really have the same original level `t` by `hcomp`; monotonicity places both in the chosen model tube. The intermediate point has the projected coordinates of one image and the level of the other (`175–209`). Its membership in the torus follows from the product max norm, not from an unproved convexity of arbitrary charts. The triangle bound gives fibre diameter `< ε` (`210–213`). Singleton fibres are handled separately. The final displacement estimate uses `hslab` on the **original representative and its image under the model move**, both in the torus, at the selected deep stage (`218–229`). This matches `BingShrinking.Shrinkable` exactly (`BingShrinking.lean:43–45`). No switch of `f`, output-image premise or hidden inverse-map conclusion was found.

The inherited transport (`StandardStages.lean:48–77`) and disjoint-support composition (`BoxChartShrinking.lean:137–156`) have the hypotheses the proof actually supplies. I did not re-review their entire historical mathematical closures.

## Comparison with the primary theorem and remaining obligations

I read the local full primary text, Freedman 1982, printed pp. 413–415, 422–425 and 429–430; exact relevant excerpts and the full text hash are recorded. Printed p. 422 states the actual quotient theorem on `(D² × S¹/Wh) × ℝ`, with `Wh` a nested solid-torus Whitehead continuum. P. 423 describes the actual lift/twist and broadens to finite branching decompositions; p. 424–425 gives the relative pair forms. P. 429–430 uses Addenda C/E and genuine mapping-cylinder/product neighborhoods in the design.

The present source is not literally that theorem: its spaces are compact and generic, its finite-support model uses only levels `|t| ≤ 1/2`, and it has neither the original Whitehead quotient nor all real levels as its output. The contract's faithfulness section (`62–74`), handoff (`18–24`) and D7 note (`190–201`) make this limitation explicit. Thus the qualifier **“chart criterion”** must remain in any accepted title/status.

The outstanding producers are substantive:

1. Define a genuine three-dimensional level Whitehead model and its actual tube, then prove the full `LevelMoveData.move` quantifiers and identification with that model. Existing `Unclasp.exists_unclasp_tube` (`Unclasp.lean:614–633`) treats a tube around a loop in the **four-dimensional** ambient model and entry into one fixed half-box. It is not the required simultaneous family of levels with arbitrary prescribed vertical tolerance.
2. Supply the actual original quotient and its stage charts/fibre identification and prove **both** uniform controls above. Generic compactness/nesting, or merely naming the stages “standard,” cannot substitute for them. A standard self-similar instance alone would not establish the whole generality of Addendum A for all inessential nested inclusions without a further realization/transport argument.
3. Prove a proper/majorant or equivalent rigorous localization/compactification bridge for the literal noncompact product with `ℝ`. The existing compact criterion cannot simply be applied to that space.
4. Supply the needed relative/pair forms and their preservation of the specified closed level and neighborhoods, then the actual design mapping-cylinder data. This commit does not prove actual Freedman `α₁`, Addenda C/E, star-likeness of the original `Q_i`, or Whitehead × ℝ/homeomorphism of the original model.

The comments identifying a standard tube, and the heuristic that thin slabs are quotient-small, are explanatory intentions; the missing identifications/producers above are not compiled conclusions. I found no reason to reject the stated conditional criterion on this ground, and no basis to promote it to the advertised original geometric theorem.

## Exact dependency and evidence boundary

At the captured state, all four named prerequisites are actually `MERGED`, with opposite-owner Codex `PASS`, exact candidate binding, `semantic_checked = true`, and both candidate and union kernel/all-owned receipts:

| Task | Author candidate | Integration SHA | Accepted all-owned count |
|---|---|---|---:|
| CL-003 | `41d36531cb04d9ea60978fd9f4761e921e773585` | `e4f4ce821f5c5dd86fd3e9cd1f0ef99b43360619` | 18 |
| CL-003-STDSTAGES | `82ff733af021d65facf36e2ea0398ee2fb8705e1` | `774b5e95ed25aec73d848aa0650396bf03793ee7` | 453 across its selected closure |
| CL-003-BOXCHART | `1671775c27610b152263db8bf3247efbebfe0959` | `cda1407ac93f337685f6797038a5fe1eaf5c3395` | 232 across its selected closure |
| CL-003-TWISTS | `4de7be6e3310f19169b1f73eabd36aaf7cde0e25` | `b1a19e86fc24b0791bf9527d6e0397d57315c728` | 44 |

I read and hashed all eight authoritative receipts against their state anchors. All **nine** older source blobs selected by LEVELCRIT match current integration and the exact source hashes in the accepted STDSTAGES union receipt. All nine corresponding accepted physical main objects match that receipt's artifact hashes, and all nine are byte-identical to the author's nine reused/rebuilt main objects for LEVELCRIT. The exact mapping is in `SNAPSHOT_AND_DEPENDENCIES.json`. This confirms the narrow inherited source/object identity and the historical acceptance range; it is not a claim to have freshly rebuilt all legacy native dependencies.

The author's exact committed verification reports official Lean 4.35.0, ten mathematical source runs with empty diagnostics, and 458 all-owned declarations. I parsed the committed raw audit: 458 total is correct, of which **31** belong to the new `LevelStages` module and 427 to the older nine modules. Its reader enumerates actual module ownership, including private/generated declarations, and rejects axioms, unsafe/partial/implemented-by declarations before checking the standard three axioms. These remain **author** results. The author verification explicitly provides no full dependency cache hash lock; I have not silently converted it into a fresh independent loader/cache certificate.

No independent compiler or native audit was launched in this bounded semantic task. LEVELCRIT was captured as `SUBMITTED`, `spec_approved = false`. Root may proceed with an exact-SHA gate **for this conditional criterion**; actual Andrews–Rubin/design acceptance remains unsupported by this result.
