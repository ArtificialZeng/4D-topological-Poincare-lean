# Actual unchanged STRICT-INTERIOR frontier — ambient IFT halfspace

Task CX-ACTUAL-UNCHANGED-INTERIOR-FRONTIER. Author: Codex. Status: two mathematical modules author compiled on official Lean4.35.0, ONE ALL9 std3/safety audit PASS, frozen for root Git. No previous source, architecture, active other-agent source, Git or Engine was changed; no dependency was rebuilt.

## The actual ambient IFT output is retained

The old `PointwiseLevelCharts.exists_actual_interior_level_chart` calls `RegularLevel.exists_product_coordinates_of_contMDiffOn (m:=4)` then passes its actual product coordinates into a level-only construction. This checkpoint DOES NOT infer an ambient chart from that resulting level-only chart. Instead, `exists_actual_interior_ambient_coordinates` directly calls the SAME actual product-coordinate IFT using the already-proved `actualInteriorAtlas`, `interiorModel`, `interiorFunction_smooth`, `interiorFunction_noncritical`, and preserves the actual returned ambient partial diffeomorphism Φ.

The IFT is applied on the genuine open native `ActualInterior U`, with its real interior manifold structure and boundaryless interior model. NO boundaryless structure is asserted on the whole capped W. The genuine open-subtype inclusion is an open partial homeomorphism; composing it with Φ.symm yields an actual ambient chart `(ℝ × Euclidean4) → literal W`, with an open W target. True Φ inverse laws prove the height is exactly the given actual function and the original x lies in the target. Its ENTIRE source lands in actual native interior; its inverse center height is the original function value.

`strict_clock_interior` derives actual native interior from the real physical-clock inequalities via the existing literal boundary=bottom-range∪top-range theorem. `interior_excludes_ends` uses that same genuine boundary theorem to exclude both literal physical ends. Neither is a redefinition of interior or an added certificate.

## Final producer has ONLY original R and geometric point/obstacle inputs

The main exact result is `Poincare4D.ActualUnchangedInteriorFrontier.exists_actual_unchanged_interior_chart`:

    {U : Opens P} (R : OriginalRealization U) (n : ℕ) (x : literal W)
    (hret : x∈retainedSet R n)
    (hlevel : R.function x=R.inputs.level n)
    (hclock : 0<physicalClock x ∧ physicalClock x<1)
    (C : Set W) (hC : IsClosed C) (hxC : x∉C)
      → ∃φ : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin4)) W,
        x∈φ.target ∧ (φ.symm x).1=0 ∧ ∀y∈φ.source,
          (φ y∈retainedSet R n ↔ 0≤y.1) ∧
          R.function (φ y)=R.inputs.level n+y.1 ∧
          φ y∉C ∧ φ y∉range bottom ∧ φ y∉range top.

The derivative/noncritical condition is internally derived from `R.inputs.regular n` on the original real regular band, using the actual level equality and original buffer bound. Smoothness is `R.data.smooth`; the actual interior atlas and manifold transport are supplied internally. There is no final chart, derivative, retraction, global boundaryless-W assumption, local-retention certificate or desired halfspace premise.

An explicit height translation centers coordinate1 at zero while preserving all four transverse coordinates. The REAL existing `exists_actual_retention_neighborhood R n` internally supplies open V containing x, on which raw superlevel iff actual retained membership. Target restriction to `V ∩ Cᶜ` preserves that ambient chart/map/inverse and the center, producing the exact retained iff nonnegative-height formula. Thus the proof never infers retained membership from raw≥level outside the proven V, and it does not ignore deleted compact components.

## How this supplies the finite Aplus consumer, without duplication

C can later be the existing closed union of whole images, at an actual unchanged point outside all of them; the existing finite-union/isolation package supplies that closedness and the Aplus-old equivalence off C. This task proves only the needed genuine ambient R-only geometry and arbitrary closed-obstacle avoidance. Root owns that finite adapter and the separate physical-end producer; neither is duplicated here.

ALL-frontier classification, matching all local-chart coordinate conventions, a complete codim0 atlas/global collar, rounding, relative smooth exchange, cancellation, globalpi0, DET/product and original Poincare completion are NOT claimed. The result concerns actual strict-clock retained regular-level points only, as explicitly stated.

## Actual validation / pins

Official Lean4.35.0 successful primary receipts: ActualInteriorAmbientCoordinates-002 (two unused-IsManifold-section lint warnings), ActualUnchangedInteriorFrontier-001 (EMPTY log). ONE Audit-001 covers ALL9 owned declarations (3/6), including generated height-translation inverse/continuity proofs. Every transitive axiom set is contained in propext/Classical.choice/Quot.sound; owned axioms, unsafe, partial and implementedBy are rejected. Five main declarations have exact #print axioms output. No cosmetic recompilation or old-library build/hash census.

Exact NativeInteriorLevel source pin: 17c3f98384ef63523619a4b37a10efb31b6779a5 (the source commit, not current branch HEAD); localization/target restriction chain baf578eb8690087ea239bc44bf5be1e175386ee8. Root owns guarded Git and independent semantic milestone review; author compilation alone does not assert final mathematical acceptance. Exact host allowlist is host-files.txt.
