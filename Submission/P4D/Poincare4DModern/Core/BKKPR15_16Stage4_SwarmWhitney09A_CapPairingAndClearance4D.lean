import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney08_Clause6AndCanon4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07A_CliffordAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney06C_ExplicitHomeo4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 09A — Frontier #2 v4 Integration Bridge: Geometric Cap Pairing, Homotopy Filling Discs, Clearances & Canonical Assembly

Discharges every upstream bridge obligation listed in `SWARM_W08_REPORT.md` §3 so that the moment
Module 04F (`Stage3CleanDualOutput`) and Module 07 (`SwarmW07` regular meridian-tubed caps) land,
Frontier #2 (`P1AWhitneyCompletionHyp_v4_canon`) snaps straight into `Accept/Swarm_P1A_Stage4.lean`:

1. **Section 1 — Disjoint-Union Opposite-Sign Involution Composition (Part 1C) & Parallel-Sheet Homotopy Filling Engine (Part 1B)**:
   - `swarmW09_compose_disjoint_involution`: combines two fixed-point-free opposite-sign involutions
     on a disjoint partition `A ∪ B = Set.univ` while preserving any symmetric pair property `R x (inv x)`.
   - `swarmW09_distinct_fill_of_segHomotopy` & `swarmW09_self_fill_of_segHomotopy`: applies
     `swarmW08_fillingDisc_of_segHomotopy` to convert continuous endpoint-preserving parallel-sheet /
     contraction-neck homotopies `H : C(Icc 0 1 × Icc 0 1, M)` avoiding `Q.bodyObstacle_v4` into exact
     `whitneySegLoop` filling discs with `Disjoint (Set.range D) Q.bodyObstacle_v4` and
     `HasControlDiameter r η_fill (Set.range D)`.
   - `swarmW09_signedDistinct_of_segHomotopy` & `swarmW09_signedSelf_of_segHomotopy`: pairs
     `swarmW08_signedDistinct_of_involution` / `swarmW08_signedSelf_of_involution` with homotopy-built
     `bodyObstacle_v4`-avoiding filling discs.
   - `swarmW09_distinctPairFill_of_disjoint_split` & `swarmW09_selfPairFill_of_disjoint_split`:
     unifies a `G'–G'` opposite-sign involution on `A` and a parallel-sheet / contraction-neck
     opposite-sign involution on `B` into a single Clause-6 witness for `swarmW08_upgrade_piece_to_v4_canon`.

2. **Section 2 — Pre-Clifford `G'–G'` Filling Discs & Shrunk Corner Charts Avoiding `bodyObstacle_v4` (Part 1A)**:
   - `swarmW09_one_connected_compl_Oext`: builds `IsDeltaEtaOneConnected` on `M \ O_ext` directly from
     `S : Stage3CleanDualOutput` + `excision : P1ARelativeCollarExcision` (before any corner charts or
     Clifford tori are constructed).
   - `swarmW09_exists_Oext_fillingDiscs_lf` & `swarmW09_exists_G'_fillingDiscs_lf`: builds a locally
     finite family of `η_fill`-controlled filling discs in `M \ O_ext` anchored on a locally finite
     family (in particular `S.G'`) via `swarmW08_locallyFinite_fillingDiscs_of_anchors`.
   - `SwarmW07CleanCornerChart.swarmW09Shrink` & `swarmW09_exists_w07CleanCharts_avoid_fillingDiscs`:
     shrinks any `SwarmW07CleanCornerChart` strictly inside the open complement of a locally finite
     family of filling discs in `M \ stage3WhitneyObstacle`, preserving all `SwarmW07CleanCornerChart`
     fields, `ModelWhitneyQuarter` normal form, and foreign-Whitney clearance.
   - `swarmW09_w05_cleanCharts_avoid_G'_fillingDiscs` & `swarmW09_G'_fill_avoid_bodyObstacle_v4`:
     applies `swarmW08_exists_cleanCharts_avoid_fillingDiscs` (and the `SwarmW07` counterpart) to prove
     unconditionally `Disjoint (Set.range D) Q.bodyObstacle_v4` for ALL `G'–G'` pairs!
   - `swarmW09_exists_G'_involution_and_bodyObstacle_fill_distinct` & `_self`: from vanishing signed
     sum on a `G'–G'` coincidence subset + pre-Clifford chart avoidance, builds the opposite-sign
     involution and `bodyObstacle_v4`-avoiding filling discs via `swarmW08_exists_whitneySegLoop_fill_avoid_Oext`.

3. **Section 3 — `PreparedFramedPipeReplacement` Central-Ball Collar Preservation & Clauses 2–3, 5, `cap_inter_central` Clearances**:
   - `swarmW09_pipeReplacement_eq_outer`, `swarmW09_pipeChain_eq_outer`: Method (a) from
     `SWARM_W08_REPORT.md` §3.2 — whenever every pipe ball satisfies `‖T.x₀‖ + T.ρ₀ ≤ 1 / 2`, the
     outer collar `{1 / 2 ≤ ‖u‖}` is preserved verbatim across the entire pipe chain!
   - `swarmW09_pipeReplacement_range_subset` & `swarmW09_pipeChain_range_subset`: explicit global
     range containment `Set.range D'.framing ⊆ Set.range D.framing ∪ T.pipeChart.imgBall ∪ Set.range g.framing`.
   - `swarmW09_clearances_of_cliffordPackage_and_centralPipes`: proves all seven Clauses 2–3 & 5
     clearances (`torusPuncture_collar_clear`, `torusPuncture_foreign_clear`, `cap_foreign_body_clear`,
     `cap_puncture_clear`, `body_foreign_whitney_clear`, `body_own_whitney_model`,
     `capB_matches_model_collar`) AND `cap_inter_central` directly from `SwarmW07CliffordPackage` +
     Method (a) central pipe balls!

4. **Section 4 — Master Canonical Assembly (`swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps`)**:
   - Packages `SwarmW09Stage3Package` (04F + 06C + 07A) and `SwarmW09TubedCapsPackage` (07B/07 regular
     meridian-tubed caps with Method (a) central pipes and disjoint-split `G'` / homotopy pairings).
   - `swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps`: constructs the complete
     `{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S ∧ SwarmCliffordModelLiftEq Qv}`!
   - `swarmW09_p1aWhitneyCompletionHyp_v4_canon_of_stage3_and_tubedCaps`: reduces literal
     `P1AWhitneyCompletionHyp_v4_canon` strictly to `(Stage3CleanDualOutput from 04F/06C/07A) +
     (regular meridian-tubed caps from 07B/07)`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Disjoint-Union Opposite-Sign Pairing Composition & Homotopy Filling Discs -/

section PairingCompositionAndHomotopy

/-- **Part 1C — Abstract Disjoint-Union Opposite-Sign Involution Composition**:
Combines fixed-point-free opposite-sign involutions `invA` on `A` and `invB` on `B` (where `A ∪ B = Set.univ`
and `Disjoint A B`) into a single unified fixed-point-free opposite-sign involution `inv : α → α`,
preserving any pairing witness `R x (inv x)` (such as existence of a `bodyObstacle_v4`-avoiding
`η_fill`-controlled `whitneySegLoop` filling disc). -/
theorem swarmW09_compose_disjoint_involution {α : Type*}
    (s : α → Bool) (R : α → α → Prop)
    (A B : Set α) (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A, s (invA a).1 = !(s a.1)) (hRA : ∀ a : A, R a.1 (invA a).1)
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ b : B, invB b ≠ b)
    (hoppB : ∀ b : B, s (invB b).1 = !(s b.1)) (hRB : ∀ b : B, R b.1 (invB b).1) :
    ∃ inv : α → α, Function.Involutive inv ∧ (∀ x, inv x ≠ x) ∧
      (∀ x, s (inv x) = !(s x)) ∧ (∀ x, R x (inv x)) := by
  classical
  have hmemB : ∀ {x : α}, x ∉ A → x ∈ B := fun {x} hxA => by
    have hxU : x ∈ A ∪ B := hCov ▸ Set.mem_univ x
    exact hxU.resolve_left hxA
  let inv : α → α := fun x =>
    if hx : x ∈ A then (invA ⟨x, hx⟩).1 else (invB ⟨x, hmemB hx⟩).1
  refine ⟨inv, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only [inv]
    by_cases hx : x ∈ A
    · rw [dite_eq_left hx]
      set y := invA ⟨x, hx⟩
      rw [dite_eq_left y.2]
      have hy_eq : (⟨y.1, y.2⟩ : A) = y := Subtype.ext rfl
      rw [hy_eq]
      exact congrArg Subtype.val (hinvA ⟨x, hx⟩)
    · rw [dite_eq_right hx]
      set y := invB ⟨x, hmemB hx⟩
      have hyA : y.1 ∉ A := Set.disjoint_right.mp hDisj y.2
      rw [dite_eq_right hyA]
      have hy_eq : (⟨y.1, hmemB hyA⟩ : B) = y := Subtype.ext rfl
      rw [hy_eq]
      exact congrArg Subtype.val (hinvB ⟨x, hmemB hx⟩)
  · intro x hfix
    dsimp only [inv] at hfix
    by_cases hx : x ∈ A
    · rw [dite_eq_left hx] at hfix
      exact hnofixA ⟨x, hx⟩ (Subtype.ext hfix)
    · rw [dite_eq_right hx] at hfix
      exact hnofixB ⟨x, hmemB hx⟩ (Subtype.ext hfix)
  · intro x
    dsimp only [inv]
    by_cases hx : x ∈ A
    · rw [dite_eq_left hx]; exact hoppA ⟨x, hx⟩
    · rw [dite_eq_right hx]; exact hoppB ⟨x, hmemB hx⟩
  · intro x
    dsimp only [inv]
    by_cases hx : x ∈ A
    · rw [dite_eq_left hx]; exact hRA ⟨x, hx⟩
    · rw [dite_eq_right hx]; exact hRB ⟨x, hmemB hx⟩

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Part 1B — Distinct-Cap Homotopy Filling Disc (`bodyObstacle_v4`-Avoiding)**:
Converts a continuous endpoint-preserving parallel-sheet / contraction-neck homotopy
`H : C(Icc 0 1 × Icc 0 1, M)` avoiding `Q.bodyObstacle_v4` with `HasControlDiameter r η_fill`
into an exact `whitneySegLoop` filling disc `D : C(ClosedD2, M)`. -/
theorem swarmW09_distinct_fill_of_segHomotopy
    (Q : P1APreparedStage3Output_piece η_fill P)
    (k l : Q.S.κ)
    (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l))
    (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : preparedCapCore (Q.transverseSurface k) j x₁ =
      preparedCapCore (Q.transverseSurface l) j' y₁)
    (h₂ : preparedCapCore (Q.transverseSurface k) j x₂ =
      preparedCapCore (Q.transverseSurface l) j' y₂)
    (H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (hTop : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
        preparedCapCore (Q.transverseSurface k) j (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hBot : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
        preparedCapCore (Q.transverseSurface l) j' (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (hLeft : ∀ s : Set.Icc (0 : ℝ) 1,
      H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        preparedCapCore (Q.transverseSurface k) j x₁)
    (hRight : ∀ s : Set.Icc (0 : ℝ) 1,
      H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
        preparedCapCore (Q.transverseSurface k) j x₂)
    (hAvoid : Disjoint (Set.range H) Q.bodyObstacle_v4)
    (hSmall : HasControlDiameter r η_fill (Set.range H)) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface l) j') x₁ x₂ y₁ y₂ h₁ h₂ z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D) := by
  obtain ⟨D, hDbdy, hDsub⟩ := swarmW08_fillingDisc_of_segHomotopy
    (preparedCapCore (Q.transverseSurface k) j)
    (preparedCapCore (Q.transverseSurface l) j')
    x₁ x₂ y₁ y₂ h₁ h₂ H hTop hBot hLeft hRight
  exact ⟨D, hDbdy, hAvoid.mono_left hDsub, hSmall.mono hDsub⟩

/-- **Part 1B — Self-Cap Homotopy Filling Disc (`bodyObstacle_v4`-Avoiding)**:
Self-intersection specialization of `swarmW09_distinct_fill_of_segHomotopy`. -/
theorem swarmW09_self_fill_of_segHomotopy
    (Q : P1APreparedStage3Output_piece η_fill P)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : preparedCapCore (Q.transverseSurface k) j x₁ =
      preparedCapCore (Q.transverseSurface k) j y₁)
    (h₂ : preparedCapCore (Q.transverseSurface k) j x₂ =
      preparedCapCore (Q.transverseSurface k) j y₂)
    (H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M))
    (hTop : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
        preparedCapCore (Q.transverseSurface k) j (closedD2Seg x₁ x₂ t.1 t.2.1 t.2.2))
    (hBot : ∀ t : Set.Icc (0 : ℝ) 1,
      H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
        preparedCapCore (Q.transverseSurface k) j (closedD2Seg y₁ y₂ t.1 t.2.1 t.2.2))
    (hLeft : ∀ s : Set.Icc (0 : ℝ) 1,
      H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
        preparedCapCore (Q.transverseSurface k) j x₁)
    (hRight : ∀ s : Set.Icc (0 : ℝ) 1,
      H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
        preparedCapCore (Q.transverseSurface k) j x₂)
    (hAvoid : Disjoint (Set.range H) Q.bodyObstacle_v4)
    (hSmall : HasControlDiameter r η_fill (Set.range H)) :
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface k) j) x₁ x₂ y₁ y₂ h₁ h₂ z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D) :=
  swarmW09_distinct_fill_of_segHomotopy Q k k j j x₁ x₂ y₁ y₂ h₁ h₂ H hTop hBot hLeft hRight
    hAvoid hSmall

/-- **Part 1B — Distinct-Cap `SignedDeltaAlgebraicallyTrivial` + `bodyObstacle_v4` Filling from
Parallel-Sheet / Contraction-Neck Homotopies**:
Combines `swarmW08_signedDistinct_of_involution` with `swarmW08_fillingDisc_of_segHomotopy` to
discharge the complete distinct-cap Clause 6 witness directly from an opposite-sign involution and
endpoint-preserving homotopies in `M \ Q.bodyObstacle_v4`. -/
theorem swarmW09_signedDistinct_of_segHomotopy
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (inv : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)))
    (hHomotopy : ∀ p : {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2},
      ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
        (∀ t : Set.Icc (0 : ℝ) 1,
          H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
            preparedCapCore (Q.transverseSurface k) j (closedD2Seg p.1.1 (inv p).1.1 t.1 t.2.1 t.2.2)) ∧
        (∀ t : Set.Icc (0 : ℝ) 1,
          H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
            preparedCapCore (Q.transverseSurface l) j' (closedD2Seg p.1.2 (inv p).1.2 t.1 t.2.1 t.2.2)) ∧
        (∀ s : Set.Icc (0 : ℝ) 1,
          H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
            preparedCapCore (Q.transverseSurface k) j p.1.1) ∧
        (∀ s : Set.Icc (0 : ℝ) 1,
          H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
            preparedCapCore (Q.transverseSurface k) j (inv p).1.1) ∧
        Disjoint (Set.range H) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range H)) :
    ∃ T : SignedDeltaAlgebraicallyTrivial r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j)
        (preparedCapCore (Q.transverseSurface l) j'),
      (∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1) ∧
      (∀ p : T.points,
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface l) j')
              p.1.1 (T.pairInvolution p).1.1 p.1.2 (T.pairInvolution p).1.2
              (by simpa [T.eq_coincidence] using p.2)
              (by simpa [T.eq_coincidence] using (T.pairInvolution p).2) z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
  refine ⟨swarmW08_signedDistinct_of_involution Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp,
    swarmW08_signedDistinct_of_involution_sign_eq Q capSmooth capSmooth_eq hTrans inv hinv hnofix hopp,
    fun p => ?_⟩
  obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomotopy p
  exact swarmW09_distinct_fill_of_segHomotopy Q k l j j' p.1.1 (inv p).1.1 p.1.2 (inv p).1.2
    p.2 (inv p).2 H hTop hBot hLeft hRight hAvoid hSmall

/-- **Part 1B — Self-Cap `SignedDiscSelfIntersectionTrivial4D` + `bodyObstacle_v4` Filling from
Parallel-Sheet / Contraction-Neck Homotopies**. -/
theorem swarmW09_signedSelf_of_segHomotopy
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hinv : Function.Involutive inv)
    (hnofix : ∀ p, inv p ≠ p)
    (hopp : ∀ p,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)))
    (hHomotopy : ∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2},
      ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
        (∀ t : Set.Icc (0 : ℝ) 1,
          H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
            preparedCapCore (Q.transverseSurface k) j (closedD2Seg p.1.1 (inv p).1.1 t.1 t.2.1 t.2.2)) ∧
        (∀ t : Set.Icc (0 : ℝ) 1,
          H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
            preparedCapCore (Q.transverseSurface k) j (closedD2Seg p.1.2 (inv p).1.2 t.1 t.2.1 t.2.2)) ∧
        (∀ s : Set.Icc (0 : ℝ) 1,
          H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
            preparedCapCore (Q.transverseSurface k) j p.1.1) ∧
        (∀ s : Set.Icc (0 : ℝ) 1,
          H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
            preparedCapCore (Q.transverseSurface k) j (inv p).1.1) ∧
        Disjoint (Set.range H) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range H)) :
    ∃ T : SignedDiscSelfIntersectionTrivial4D r (stage4PieceRadius_A3 η_fill)
        (stage3WhitneyObstacle P Q.S.F')
        (preparedCapCore (Q.transverseSurface k) j),
      (∀ p : T.points,
        (if T.sign p then (1 : ℤ) else -1) =
          manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1) ∧
      (∀ p : T.points,
        ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
              (preparedCapCore (Q.transverseSurface k) j)
              p.1.1 (T.pairInvolution p).1.1 p.1.2 (T.pairInvolution p).1.2
              ((Set.ext_iff.mp T.eq_offdiag_coincidence p.1).mp p.2).2
              ((Set.ext_iff.mp T.eq_offdiag_coincidence (T.pairInvolution p).1).mp
                (T.pairInvolution p).2).2 z) ∧
          Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
  refine ⟨swarmW08_signedSelf_of_involution Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp,
    swarmW08_signedSelf_of_involution_sign_eq Q capSmooth capSmooth_eq hTrans k j inv hinv hnofix hopp,
    fun p => ?_⟩
  obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomotopy p
  exact swarmW09_self_fill_of_segHomotopy Q k j p.1.1 (inv p).1.1 p.1.2 (inv p).1.2
    p.2.2 (inv p).2.2 H hTop hBot hLeft hRight hAvoid hSmall

/-- **Part 1C — Unified Distinct-Cap Pairing from a Disjoint `G'–G'` / Parallel-Sheet Split**:
Combines a `G'–G'` opposite-sign involution on subset `A` (with `bodyObstacle_v4`-avoiding filling
discs) and a parallel-sheet / contraction-neck opposite-sign involution on subset `B` (with
endpoint-preserving segment homotopies avoiding `bodyObstacle_v4`) into the exact `hDistinctPairFill`
witness expected by `swarmW08_upgrade_piece_to_v4_canon`! -/
theorem swarmW09_distinctPairFill_of_disjoint_split
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (k l : Q.S.κ)
    (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l))
    (A B : Set {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface l) j')
          a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ b : B, invB b ≠ b)
    (hoppB : ∀ b : B,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) (invB b).1.1.1.1 (invB b).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) b.1.1.1.1 b.1.1.2.1)))
    (hHomotopyB : ∀ b : B, ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1,
        H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
          preparedCapCore (Q.transverseSurface k) j (closedD2Seg b.1.1.1 (invB b).1.1.1 t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          preparedCapCore (Q.transverseSurface l) j' (closedD2Seg b.1.1.2 (invB b).1.1.2 t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1,
        H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
          preparedCapCore (Q.transverseSurface k) j b.1.1.1) ∧
      (∀ s : Set.Icc (0 : ℝ) 1,
        H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
          preparedCapCore (Q.transverseSurface k) j (invB b).1.1.1) ∧
      Disjoint (Set.range H) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range H)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface l) j' p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
      (∀ p : {p : ClosedD2 × ClosedD2 |
          preparedCapCore (Q.transverseSurface k) j p.1 =
          preparedCapCore (Q.transverseSurface l) j' p.2},
        ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface l) j')
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
        Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let s : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} → Bool := fun p =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
  let R : {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} →
      {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2} → Prop := fun p q =>
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface l) j')
          p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D)
  refine swarmW09_compose_disjoint_involution s R A B hDisj hCov
    invA hinvA hnofixA hoppA hFillA invB hinvB hnofixB hoppB fun b => ?_
  obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomotopyB b
  exact swarmW09_distinct_fill_of_segHomotopy Q k l j j'
    b.1.1.1 (invB b).1.1.1 b.1.1.2 (invB b).1.1.2 b.1.2 (invB b).1.2
    H hTop hBot hLeft hRight hAvoid hSmall

/-- **Part 1C — Unified Self-Cap Pairing from a Disjoint `G'–G'` / Parallel-Sheet Split**:
Combines a `G'–G'` opposite-sign involution on subset `A` (with `bodyObstacle_v4`-avoiding filling
discs) and a parallel-sheet / contraction-neck opposite-sign involution on subset `B` (with
endpoint-preserving segment homotopies avoiding `bodyObstacle_v4`) into the exact `hSelfPairFill`
witness expected by `swarmW08_upgrade_piece_to_v4_canon`! -/
theorem swarmW09_selfPairFill_of_disjoint_split
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (A B : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hDisj : Disjoint A B) (hCov : A ∪ B = Set.univ)
    (invA : A → A) (hinvA : Function.Involutive invA) (hnofixA : ∀ a : A, invA a ≠ a)
    (hoppA : ∀ a : A,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) a.1.1.1.1 a.1.1.2.1)))
    (hFillA : ∀ a : A, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface k) j)
          a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D))
    (invB : B → B) (hinvB : Function.Involutive invB) (hnofixB : ∀ b : B, invB b ≠ b)
    (hoppB : ∀ b : B,
      decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) (invB b).1.1.1.1 (invB b).1.1.2.1) =
      !(decide (0 < manifoldTransverseSign4D P.orient
        (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth k j).disc) b.1.1.1.1 b.1.1.2.1)))
    (hHomotopyB : ∀ b : B, ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
      (∀ t : Set.Icc (0 : ℝ) 1,
        H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) =
          preparedCapCore (Q.transverseSurface k) j (closedD2Seg b.1.1.1 (invB b).1.1.1 t.1 t.2.1 t.2.2)) ∧
      (∀ t : Set.Icc (0 : ℝ) 1,
        H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) =
          preparedCapCore (Q.transverseSurface k) j (closedD2Seg b.1.1.2 (invB b).1.1.2 t.1 t.2.1 t.2.2)) ∧
      (∀ s : Set.Icc (0 : ℝ) 1,
        H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) =
          preparedCapCore (Q.transverseSurface k) j b.1.1.1) ∧
      (∀ s : Set.Icc (0 : ℝ) 1,
        H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) =
          preparedCapCore (Q.transverseSurface k) j (invB b).1.1.1) ∧
      Disjoint (Set.range H) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range H)) :
    ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (Q.transverseSurface k) j p.1 =
        preparedCapCore (Q.transverseSurface k) j p.2},
      Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
      (∀ p,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
      (∀ p, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface k) j)
            p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
        Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  let s : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} → Bool := fun p =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
  let R : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2} → Prop := fun p q =>
    ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
        whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
          (preparedCapCore (Q.transverseSurface k) j)
          p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
      Disjoint (Set.range D) Q.bodyObstacle_v4 ∧
      HasControlDiameter r η_fill (Set.range D)
  refine swarmW09_compose_disjoint_involution s R A B hDisj hCov
    invA hinvA hnofixA hoppA hFillA invB hinvB hnofixB hoppB fun b => ?_
  obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomotopyB b
  exact swarmW09_self_fill_of_segHomotopy Q k j
    b.1.1.1 (invB b).1.1.1 b.1.1.2 (invB b).1.1.2 b.1.2.2 (invB b).1.2.2
    H hTop hBot hLeft hRight hAvoid hSmall

end PairingCompositionAndHomotopy

/-! ## Section 2: Pre-Clifford `G'–G'` Filling Discs & Shrunk Corner Charts Avoiding `bodyObstacle_v4` -/

section PreCliffordShrinkingAndGPrimeFill

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Pre-Clifford `O_ext` One-Connectedness**:
From `S : Stage3CleanDualOutput` and `excision : P1ARelativeCollarExcision` (Module 06C) ALONE —
strictly BEFORE choosing corner chart scales or lifting Clifford tori — `M \ O_ext` is
`(p1aRebasedOuterRadius η_fill, η_fill)`-one-connected! -/
theorem swarmW09_one_connected_compl_Oext
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (excision : P1ARelativeCollarExcision
      (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P S.F')) :
    IsDeltaEtaOneConnected
      (fun x : {y : M // y ∉ stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf} => r x.1)
      (p1aRebasedOuterRadius η_fill) η_fill :=
  excision.one_connected
    (S.one_connected_compl_cores_of_P
      (fun t => (stage4PieceRadius_le_fineStage3_A3 η_fill t).trans (p1aFineStage3Radius_le_pipe η_fill t))
      (fun t => (p1aPieceInputRadius_le_piece η_fill t).trans (stage4PieceRadius_le_outer η_fill t))
      (fun _ => le_rfl))

/-- **Pre-Clifford Locally Finite `O_ext`-Avoiding Filling Disc Family**:
Fills any family of `p1aRebasedOuterRadius η_fill`-controlled loops in `M \ O_ext` anchored with
finite fibers on a locally finite family `F` into a **locally finite** family of `η_fill`-controlled
filling discs `D : J → C(ClosedD2, M)` avoiding `O_ext`! -/
theorem swarmW09_exists_Oext_fillingDiscs_lf
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (excision : P1ARelativeCollarExcision
      (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P S.F'))
    {I J : Type*} {F : I → Set M} (hF_lf : LocallyFinite F)
    (anchor : J → I) (hfin_fiber : ∀ i : I, (anchor ⁻¹' {i}).Finite)
    (γ : J → C(BoundaryS1, M))
    (hγ_small : ∀ j : J, HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range (γ j)))
    (hγ_avoid : ∀ j : J, Disjoint (Set.range (γ j))
      (stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf))
    (hγ_meet : ∀ j : J, (Set.range (γ j) ∩ F (anchor j)).Nonempty) :
    ∃ D : J → C(ClosedD2, M),
      (∀ j z, D j (boundaryS1ToD2 z) = γ j z) ∧
      (∀ j, Disjoint (Set.range (D j))
        (stage3WhitneyObstacle P S.F' ∪
          ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf)) ∧
      (∀ j, HasControlDiameter r η_fill (Set.range (D j))) ∧
      LocallyFinite (fun j : J => Set.range (D j)) := by
  classical
  have h1c := swarmW09_one_connected_compl_Oext S excision
  have hFill : ∀ j : J, ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ j z) ∧
      Disjoint (Set.range D)
        (stage3WhitneyObstacle P S.F' ∪
          ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
      HasControlDiameter r η_fill (Set.range D) := by
    intro j
    let γSub : C(BoundaryS1, {y : M // y ∉ stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf}) :=
      ⟨fun z => ⟨γ j z, Set.disjoint_left.mp (hγ_avoid j) ⟨z, rfl⟩⟩, (γ j).continuous.subtype_mk _⟩
    have hγSub_small : HasControlDiameter (fun x : {y : M // y ∉ stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf} => r x.1)
        (p1aRebasedOuterRadius η_fill) (Set.range γSub) := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      exact hγ_small j (γ j z₁) ⟨z₁, rfl⟩ (γ j z₂) ⟨z₂, rfl⟩
    obtain ⟨Dsub, hDbdy, hDsmall⟩ := h1c γSub hγSub_small
    let D : C(ClosedD2, M) := ⟨fun u => (Dsub u).1, continuous_subtype_val.comp Dsub.continuous⟩
    refine ⟨D, fun z => congrArg Subtype.val (hDbdy z), ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ huO; exact (Dsub u).2 huO
    · rintro _ ⟨u₁, rfl⟩ _ ⟨u₂, rfl⟩; exact hDsmall (Dsub u₁) ⟨u₁, rfl⟩ (Dsub u₂) ⟨u₂, rfl⟩
  choose D hDbdy hDavoid hDsmall using hFill
  have hDmeet : ∀ j : J, (Set.range (D j) ∩ F (anchor j)).Nonempty := fun j => by
    obtain ⟨x, ⟨z, rfl⟩, hxF⟩ := hγ_meet j
    exact ⟨γ j z, ⟨boundaryS1ToD2 z, hDbdy j z⟩, hxF⟩
  exact ⟨D, hDbdy, hDavoid, hDsmall,
    swarmW08_locallyFinite_fillingDiscs_of_anchors P.continuous_r P.proper_r
      hF_lf anchor hfin_fiber D hDmeet hDsmall⟩

/-- **Pre-Clifford Locally Finite `G'–G'` Filling Disc Family**:
Specialization of `swarmW09_exists_Oext_fillingDiscs_lf` anchored on `S.G'` (`S.FG'_lf`). -/
theorem swarmW09_exists_G'_fillingDiscs_lf
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (excision : P1ARelativeCollarExcision
      (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P S.F'))
    {J : Type*} (anchor : J → ι) (hfin_fiber : ∀ i : ι, (anchor ⁻¹' {i}).Finite)
    (γ : J → C(BoundaryS1, M))
    (hγ_small : ∀ j : J, HasControlDiameter r (p1aRebasedOuterRadius η_fill) (Set.range (γ j)))
    (hγ_avoid : ∀ j : J, Disjoint (Set.range (γ j))
      (stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf))
    (hγ_meet : ∀ j : J, (Set.range (γ j) ∩ Set.range (S.G' (anchor j)).framing).Nonempty) :
    ∃ D : J → C(ClosedD2, M),
      (∀ j z, D j (boundaryS1ToD2 z) = γ j z) ∧
      (∀ j, Disjoint (Set.range (D j))
        (stage3WhitneyObstacle P S.F' ∪
          ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf)) ∧
      (∀ j, HasControlDiameter r η_fill (Set.range (D j))) ∧
      LocallyFinite (fun j : J => Set.range (D j)) :=
  swarmW09_exists_Oext_fillingDiscs_lf S excision
    (S.FG'_lf.subset fun _ => Set.subset_union_right) anchor hfin_fiber γ hγ_small hγ_avoid hγ_meet

/-- Every `P1APreparedStage3Output_piece` automatically confines `body.thickening ∪ range torusPuncture.framing`
inside `(Q.cornerChart k).chart.imgBall`! -/
theorem swarmW09_piece_bodyAndPuncture_subset_imgBall
    (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) :
    (Q.transverseSurface k).body.thickening ∪ Set.range (Q.torusPuncture k).framing ⊆
      (Q.cornerChart k).chart.imgBall := by
  have hTub : (Q.clifford k).tubNhd ⊆ (Q.cornerChart k).chart.imgBall :=
    (Q.clifford k).tubNhd_subset.trans
      ((Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Q.cornerChart k).scale_four.le)
  exact union_subset ((Q.body_chart k).trans hTub) ((Q.puncture_chart k).trans hTub)

/-- **Part 1A — Unconditional `bodyObstacle_v4`-Avoidance from `O_ext`-Avoidance + Corner-Chart
Disjointness**:
For ANY `Q : P1APreparedStage3Output_piece η_fill P`, if a filling disc `D` avoids `O_ext` AND
avoids `(Q.cornerChart m).chart.imgBall` for every corner `m`, then `D` unconditionally avoids
`Q.bodyObstacle_v4`! -/
theorem swarmW09_G'_fill_avoid_bodyObstacle_v4
    (Q : P1APreparedStage3Output_piece η_fill P) (D : C(ClosedD2, M))
    (hOext : Disjoint (Set.range D)
      (stage3WhitneyObstacle P Q.S.F' ∪
        ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf))
    (hCharts : ∀ m : Q.S.κ, Disjoint (Q.cornerChart m).chart.imgBall (Set.range D)) :
    Disjoint (Set.range D) Q.bodyObstacle_v4 := by
  rw [swarmW08_disjoint_bodyObstacle_v4_iff]
  refine ⟨hOext, fun m => ?_⟩
  exact ((hCharts m).mono_left (swarmW09_piece_bodyAndPuncture_subset_imgBall Q m)).symm

/-- **Part 1A — Pre-Clifford Shrinking of Module 05's `swarmW05CleanCornerChart` for `G'–G'` Filling Discs**:
Directly applies `swarmW08_exists_cleanCharts_avoid_fillingDiscs` to any locally finite `O_ext`-avoiding
family of filling discs `D : J → C(ClosedD2, M)`, producing shrunk clean corner charts `T k` such that
for EVERY `Q : P1APreparedStage3Output_piece η_fill P` with `Q.S = S` and `Q.cornerChart = T`, EVERY
`D j` unconditionally satisfies `Disjoint (Set.range (D j)) Q.bodyObstacle_v4`! -/
theorem swarmW09_w05_cleanCharts_avoid_G'_fillingDiscs
    (S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill))
    (cornerSide : S.κ → Bool)
    {J : Type*} (D : J → C(ClosedD2, M))
    (hD_Oext : ∀ j : J, Disjoint (Set.range (D j))
      (stage3WhitneyObstacle P S.F' ∪
        ⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf))
    (hD_lf : LocallyFinite (fun j : J => Set.range (D j))) :
    ∃ (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1),
      let T (k : S.κ) :=
        (swarmW05CleanCornerChart S (stage4PieceRadius_A3 η_fill) cornerSide k).swarmW08Shrink
          (hc0 k) (hc1 k)
      (∀ k, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        (T k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB) ∧
      (∀ k j, Disjoint (T k).chart.imgBall (Set.range (D j))) ∧
      (∀ (Q : P1APreparedStage3Output_piece η_fill P) (hS : Q.S = S),
        (∀ k : S.κ, (Q.cornerChart (hS ▸ k)).chart.imgBall ⊆ (T k).chart.imgBall) →
        ∀ j : J, Disjoint (Set.range (D j)) Q.bodyObstacle_v4) := by
  obtain ⟨c, hc0, hc1, hClean, hDisjChart, _⟩ :=
    swarmW08_exists_cleanCharts_avoid_fillingDiscs S (stage4PieceRadius_A3 η_fill) cornerSide D
      (fun j => (hD_Oext j).mono_right Set.subset_union_left) hD_lf
  refine ⟨c, hc0, hc1, hClean, hDisjChart, ?_⟩
  intro Q hS hChartSub j
  subst hS
  exact swarmW09_G'_fill_avoid_bodyObstacle_v4 Q (D j) (hD_Oext j)
    (fun m => (hDisjChart m j).mono_left (hChartSub m))

/-- Shrink an entire `SwarmW07CleanCornerChart` by `c : S.κ → ℝ` (`0 < c k ≤ 1`), preserving EVERY
field of `SwarmW07CleanCornerChart` (`clean`, `planeA`, `planeB`, `avoids_K_bdy`, `no_other_dp`,
`avoids_G`, `pairwise_disjoint`, `locally_finite`)! -/
def SwarmW07CleanCornerChart.swarmW09Shrink
    {δ_geom δ_3 : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage3CleanDualOutput P' δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide)
    (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1) :
    SwarmW07CleanCornerChart S δ cornerSide where
  chart k := (CC.chart k).swarmW08Shrink (hc0 k) (hc1 k)
  clean k := (CC.chart k).swarmW08Shrink_clean (hc0 k) (hc1 k) (CC.clean k)
  planeA k z hz hzA := by
    rw [(CC.chart k).swarmW08Shrink_scaledEmbed (hc0 k) (hc1 k)]
    refine CC.planeA k (c k • z) ?_ (swarmW05_smul_mem_planeA hzA)
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
    nlinarith [norm_nonneg z, hc1 k]
  planeB k z hz hzB := by
    rw [(CC.chart k).swarmW08Shrink_scaledEmbed (hc0 k) (hc1 k)]
    refine CC.planeB k (c k • z) ?_ (swarmW05_smul_mem_planeB hzB)
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
    nlinarith [norm_nonneg z, hc1 k]
  avoids_K_bdy k :=
    (CC.avoids_K_bdy k).mono_left ((CC.chart k).chart.swarmW08Shrink_imgBall_subset (hc0 k) (hc1 k))
  no_other_dp k z hz hz0 i j x y hne hx hy := by
    rw [(CC.chart k).swarmW08Shrink_scaledEmbed (hc0 k) (hc1 k)] at hx hy
    have hcz4 : c k • z ∈ Metric.closedBall (0 : Euc4) 4 := by
      rw [mem_closedBall_zero_iff] at hz ⊢
      rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
      nlinarith [norm_nonneg z, hc1 k]
    exact CC.no_other_dp k (c k • z) hcz4 (smul_ne_zero (hc0 k).ne' hz0) i j x y hne hx hy
  avoids_G k i :=
    (CC.avoids_G k i).mono_left ((CC.chart k).chart.swarmW08Shrink_imgBall_subset (hc0 k) (hc1 k))
  pairwise_disjoint k l hkl :=
    (CC.pairwise_disjoint hkl).mono
      ((CC.chart k).chart.swarmW08Shrink_imgBall_subset (hc0 k) (hc1 k))
      ((CC.chart l).chart.swarmW08Shrink_imgBall_subset (hc0 l) (hc1 l))
  locally_finite :=
    CC.locally_finite.subset fun k =>
      (CC.chart k).chart.swarmW08Shrink_imgBall_subset (hc0 k) (hc1 k)

lemma SwarmW07CleanCornerChart.swarmW09Shrink_quarterNormalForm
    {δ_geom δ_3 : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage3CleanDualOutput P' δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide)
    (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1)
    (k : S.κ)
    (hQNF : Set.range (S.whitney k).core ∩
        (CC.chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      (CC.chart k).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) :
    Set.range (S.whitney k).core ∩
        ((CC.swarmW09Shrink c hc0 hc1).chart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      ((CC.swarmW09Shrink c hc0 hc1).chart k).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4) :=
  (CC.chart k).swarmW08Shrink_quarterNormalForm (hc0 k) (hc1 k) hQNF

lemma SwarmW07CleanCornerChart.swarmW09Shrink_foreign_ball2
    {δ_geom δ_3 : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage3CleanDualOutput P' δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide)
    (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1)
    (k l : S.κ)
    (hFor : Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
      (Set.range (S.whitney l).core)) :
    Disjoint (((CC.swarmW09Shrink c hc0 hc1).chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
      (Set.range (S.whitney l).core) := by
  refine hFor.mono_left ?_
  rintro _ ⟨z, hz, rfl⟩
  change ((CC.chart k).swarmW08Shrink (hc0 k) (hc1 k)).chart.scaledEmbed z ∈ _
  rw [(CC.chart k).swarmW08Shrink_scaledEmbed (hc0 k) (hc1 k)]
  refine ⟨c k • z, ?_, rfl⟩
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_smul, Real.norm_of_nonneg (hc0 k).le]
  nlinarith [norm_nonneg z, hc1 k]

/-- **Part 1A — Shrinking `SwarmW07CleanCornerChart` Away from Any Locally Finite Family of Filling
Discs**:
Given ANY `CC : SwarmW07CleanCornerChart S δ cornerSide` and ANY locally finite family of filling
discs `D : J → C(ClosedD2, M)` avoiding `stage3WhitneyObstacle P S.F'`, shrinks `CC` to
`CC' := CC.swarmW09Shrink c hc0 hc1` so that EVERY `(CC'.chart k).chart.imgBall` (and hence EVERY
lifted Clifford body thickening, puncture, and raw meridian of `CC'.cliffordModel k`) is 100%
disjoint from `Set.range (D j)`! -/
theorem swarmW09_exists_w07CleanCharts_avoid_fillingDiscs
    {δ_geom δ_3 : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {S : Stage3CleanDualOutput P' δ_3} {δ : ControlRadius} {cornerSide : S.κ → Bool}
    (CC : SwarmW07CleanCornerChart S δ cornerSide)
    {J : Type*} (D : J → C(ClosedD2, M))
    (hD_obs : ∀ j : J, Disjoint (Set.range (D j)) (stage3WhitneyObstacle P' S.F'))
    (hD_lf : LocallyFinite (fun j : J => Set.range (D j))) :
    ∃ (c : S.κ → ℝ) (hc0 : ∀ k, 0 < c k) (hc1 : ∀ k, c k ≤ 1),
      let CC' := CC.swarmW09Shrink c hc0 hc1
      (∀ k j, Disjoint (CC'.chart k).chart.imgBall (Set.range (D j))) ∧
      (∀ k j, Disjoint
        ((CC'.cliffordModel k).model.toThickened.thickening ∪
          Set.range (CC'.cliffordModel k).punctureCap.disc.framing)
        (Set.range (D j))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z : Set M := ⋃ j : J, Set.range (D j)
  have hZ_closed : IsClosed Z :=
    hD_lf.isClosed_iUnion fun j => (isCompact_range (D j).continuous).isClosed
  have hEx : ∀ k : S.κ, ∃ (ck : ℝ) (h0 : 0 < ck) (h1 : ck ≤ 1),
      Disjoint ((CC.chart k).swarmW08Shrink h0 h1).chart.imgBall Z := by
    intro k
    have hp_notZ : (S.F' (S.whitneyPair k).firstDisc).core
        ((S.whitneyPair k).firstPoint (cornerSide k)) ∉ Z := by
      intro hmem
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      have hp_obs : (S.F' (S.whitneyPair k).firstDisc).core
          ((S.whitneyPair k).firstPoint (cornerSide k)) ∈ stage3WhitneyObstacle P' S.F' :=
        Or.inr (mem_iUnion.mpr ⟨_, ⟨_, rfl⟩⟩)
      exact Set.disjoint_left.mp (hD_obs j) hj hp_obs
    exact swarmW08_exists_shrink_disjoint_closed (CC.chart k) hZ_closed hp_notZ
  choose c hc0 hc1 hdisjZ using hEx
  refine ⟨c, hc0, hc1, fun k j => (hdisjZ k).mono_right (subset_iUnion (fun j => Set.range (D j)) j), fun k j => ?_⟩
  let CC' := CC.swarmW09Shrink c hc0 hc1
  let W := CC'.cliffordModel k
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hsub : W.model.toThickened.thickening ∪ Set.range W.punctureCap.disc.framing ⊆
      (CC'.chart k).chart.imgBall :=
    union_subset
      (W.body_in_ball2.trans ((Set.image_mono h24).trans
        ((CC'.chart k).chart.scaledEmbed_subset_imgBall (CC'.chart k).scale_four.le)))
      (W.puncture_in_ball2.trans ((Set.image_mono h24).trans
        ((CC'.chart k).chart.scaledEmbed_subset_imgBall (CC'.chart k).scale_four.le)))
  exact ((hdisjZ k).mono_right (subset_iUnion (fun j => Set.range (D j)) j)).mono_left hsub

/-- **Part 1A — Opposite-Sign Involution & `O_ext`-Avoiding Fillings on Any Algebraic-Sum-Zero
Distinct-Cap Subset** (built directly via `swarmW08_exists_oppositeSign_involution` and
`swarmW08_exists_whitneySegLoop_fill_avoid_Oext`). -/
theorem swarmW09_exists_G'_involution_and_Oext_fill_distinct
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    {k l : Q.S.κ} {j : PreparedCapIndex (Q.transverseSurface k)}
    {j' : PreparedCapIndex (Q.transverseSurface l)}
    (hTrans : ∀ x y : ClosedD2,
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (A : Set {p : ClosedD2 × ClosedD2 |
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface l) j' p.2})
    (hSumA :
      let hfinA : A.Finite :=
        ((swarmW08_distinct_cap_coinc_finite Q capSmooth capSmooth_eq hTrans).preimage
          Subtype.val_injective.injOn).subset (fun x _ => x.2)
      (∑ a ∈ hfinA.toFinset,
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) a.1.1.1 a.1.2.1) = 0) :
    ∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
      (∀ a : A,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) a.1.1.1.1 a.1.1.2.1))) ∧
      (∀ a : A, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface l) j')
            a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
        Disjoint (Set.range D)
          (stage3WhitneyObstacle P Q.S.F' ∪
            ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  classical
  let hfinA : A.Finite :=
    ((swarmW08_distinct_cap_coinc_finite Q capSmooth capSmooth_eq hTrans).preimage
      Subtype.val_injective.injOn).subset (fun x _ => x.2)
  let : Fintype A := hfinA.fintype
  let sA : A → Bool := fun a =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth l j').disc) a.1.1.1.1 a.1.1.2.1)
  have hsum_bool : (∑ a : A, if sA a then (1 : ℤ) else -1) = 0 := by
    have hcongr : ∀ a : A, (if sA a then (1 : ℤ) else -1) =
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth l j').disc) a.1.1.1.1 a.1.1.2.1 := fun a => by
      have hEq : discCoreMap4D (capSmooth k j).disc a.1.1.1.1 =
          discCoreMap4D (capSmooth l j').disc a.1.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
          swarmW08_preparedCapCore_eq capSmooth_eq k j,
          swarmW08_preparedCapCore_eq capSmooth_eq l j']
        exact a.1.2
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq (hTrans a.1.1.1 a.1.1.2)
    simp_rw [hcongr]
    refine (Finset.sum_bij (fun a _ => a.1)
      (fun a _ => hfinA.mem_toFinset.mpr a.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, hfinA.mem_toFinset.mp ha⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).trans hSumA
  obtain ⟨invA, hinvA, hnofixA, hoppA⟩ := swarmW08_exists_oppositeSign_involution sA hsum_bool
  exact ⟨invA, hinvA, hnofixA, hoppA, fun a =>
    swarmW08_exists_whitneySegLoop_fill_avoid_Oext Q k l j j'
      a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2⟩

/-- **Part 1A — Opposite-Sign Involution & `O_ext`-Avoiding Fillings on Any Algebraic-Sum-Zero
Self-Cap Subset**. -/
theorem swarmW09_exists_G'_involution_and_Oext_fill_self
    (Q : P1APreparedStage3Output_piece η_fill P)
    (capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j))
    (capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
      (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j)
    (hTrans : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
      (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1)
    (k : Q.S.κ) (j : PreparedCapIndex (Q.transverseSurface k))
    (A : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      preparedCapCore (Q.transverseSurface k) j p.1 =
      preparedCapCore (Q.transverseSurface k) j p.2})
    (hSumA :
      let hfinA : A.Finite :=
        ((swarmW08_self_cap_coinc_finite Q capSmooth capSmooth_eq hTrans k j).preimage
          Subtype.val_injective.injOn).subset (fun x _ => x.2)
      (∑ a ∈ hfinA.toFinset,
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) a.1.1.1 a.1.2.1) = 0) :
    ∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
      (∀ a : A,
        decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) (invA a).1.1.1.1 (invA a).1.1.2.1) =
        !(decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) a.1.1.1.1 a.1.1.2.1))) ∧
      (∀ a : A, ∃ D : C(ClosedD2, M),
        (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
          whitneySegLoop (preparedCapCore (Q.transverseSurface k) j)
            (preparedCapCore (Q.transverseSurface k) j)
            a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
        Disjoint (Set.range D)
          (stage3WhitneyObstacle P Q.S.F' ∪
            ⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
        HasControlDiameter r η_fill (Set.range D)) := by
  classical
  let hfinA : A.Finite :=
    ((swarmW08_self_cap_coinc_finite Q capSmooth capSmooth_eq hTrans k j).preimage
      Subtype.val_injective.injOn).subset (fun x _ => x.2)
  let : Fintype A := hfinA.fintype
  let sA : A → Bool := fun a =>
    decide (0 < manifoldTransverseSign4D P.orient
      (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth k j).disc) a.1.1.1.1 a.1.1.2.1)
  have hsum_bool : (∑ a : A, if sA a then (1 : ℤ) else -1) = 0 := by
    have hcongr : ∀ a : A, (if sA a then (1 : ℤ) else -1) =
        manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc)
          (discCoreMap4D (capSmooth k j).disc) a.1.1.1.1 a.1.1.2.1 := fun a => by
      have hEq : discCoreMap4D (capSmooth k j).disc a.1.1.1.1 =
          discCoreMap4D (capSmooth k j).disc a.1.1.2.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core,
          swarmW08_preparedCapCore_eq capSmooth_eq k j]
        exact a.1.2.2
      have hsig : (⟨k, (j, a.1.1.1)⟩ :
          Σ m : Q.S.κ, PreparedCapIndex (Q.transverseSurface m) × ClosedD2) ≠ ⟨k, (j, a.1.1.2)⟩ :=
        fun h => a.1.2.1 (congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      exact swarmW08_boolSign_eq_manifoldTransverseSign4D P.orient hEq
        (hTrans k k j j a.1.1.1 a.1.1.2 hsig)
    simp_rw [hcongr]
    refine (Finset.sum_bij (fun a _ => a.1)
      (fun a _ => hfinA.mem_toFinset.mpr a.2)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, hfinA.mem_toFinset.mp ha⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).trans hSumA
  obtain ⟨invA, hinvA, hnofixA, hoppA⟩ := swarmW08_exists_oppositeSign_involution sA hsum_bool
  exact ⟨invA, hinvA, hnofixA, hoppA, fun a =>
    swarmW08_exists_whitneySegLoop_fill_avoid_Oext Q k k j j
      a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2⟩

end PreCliffordShrinkingAndGPrimeFill

/-! ## Section 3: Central Pipe Balls, `PreparedFramedPipeReplacement` Range/Collar Control & Clauses 2–3, 5, `cap_inter_central` Clearances -/

section PipeCollarAndClearances

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Explicit 4D norm bound on `modelFramedTube4D`: for `0 < η ≤ 1 / 4`, `1 / 2 ≤ ‖x‖ ≤ 1`,
and `‖w‖ ≤ 1`, `modelFramedTube4D η (euc2ProdToEuc4 (x, w))` lies strictly inside `closedBall 0 2`. -/
lemma swarmW09_modelFramedTube4D_mem_closedBall2 {η : ℝ}
    (hη0 : 0 < η) (hη4 : η ≤ 1 / 4) {x w : Euc 2}
    (hx1 : 1 / 2 ≤ ‖x‖) (hx2 : ‖x‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    modelFramedTube4D η (euc2ProdToEuc4 (x, w)) ∈ Metric.closedBall (0 : Euc4) 2 := by
  set y := modelFramedTube4D η (euc2ProdToEuc4 (x, w))
  set radX := ‖x‖
  have hr_pos : 0 < radX := by linarith
  have hspd_sq : 0 < deriv tubeProfileS radX ^ 2 + deriv tubeProfileR radX ^ 2 :=
    tubeProfile_embedded_immersion.2 radX ⟨hx1, hx2⟩
  set spd := Real.sqrt (deriv tubeProfileS radX ^ 2 + deriv tubeProfileR radX ^ 2)
  have hspd_pos : 0 < spd := Real.sqrt_pos.mpr hspd_sq
  have hns_le : |deriv tubeProfileR radX / spd| ≤ 1 := by
    rw [abs_div, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |deriv tubeProfileR radX| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg (deriv tubeProfileS radX)]
    exact (sq_le_sq₀ (abs_nonneg _) hspd_pos.le).mp hsq
  have hnr_le : |-deriv tubeProfileS radX / spd| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hspd_pos, div_le_one hspd_pos]
    have hsq : |deriv tubeProfileS radX| ^ 2 ≤ spd ^ 2 := by
      rw [sq_abs, Real.sq_sqrt hspd_sq.le]; linarith [sq_nonneg (deriv tubeProfileR radX)]
    exact (sq_le_sq₀ (abs_nonneg _) hspd_pos.le).mp hsq
  have hw0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw
  have hw1 : |w 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw
  have hs_01 : 0 ≤ tubeProfileS radX ∧ tubeProfileS radX ≤ 1 := by
    unfold tubeProfileS
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      by linarith [Real.smoothTransition.nonneg ((8 / 3 : ℝ) * (radX - 9 / 16))]⟩
  have hρ_ge := tubeProfileR_ge_half hx1 hx2
  have hρ_le := tubeProfileR_le_one hx1 hx2
  have hy0 : y 0 = tubeProfileS radX + η * w 0 * (deriv tubeProfileR radX / spd) := by
    dsimp only [y, modelFramedTube4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hy1 : y 1 = η * w 1 := by
    dsimp only [y, modelFramedTube4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hy2 : (euc4ToEuc2Prod y).2 =
      ((tubeProfileR radX + η * w 0 * (-deriv tubeProfileS radX / spd)) / radX) • x := by
    dsimp only [y, modelFramedTube4D]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [radX, spd, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hterm_s : |η * w 0 * (deriv tubeProfileR radX / spd)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos hη0]
    have h1 : |w 0| * |deriv tubeProfileR radX / spd| ≤ 1 := by
      nlinarith [abs_nonneg (w 0), abs_nonneg (deriv tubeProfileR radX / spd)]
    nlinarith
  have hterm_r : |η * w 0 * (-deriv tubeProfileS radX / spd)| ≤ 1 / 4 := by
    rw [abs_mul, abs_mul, abs_of_pos hη0]
    have h1 : |w 0| * |-deriv tubeProfileS radX / spd| ≤ 1 := by
      nlinarith [abs_nonneg (w 0), abs_nonneg (-deriv tubeProfileS radX / spd)]
    nlinarith
  have hy0_abs : |y 0| ≤ 5 / 4 := by
    rw [hy0]; have := abs_le.mp hterm_s; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy1_abs : |y 1| ≤ 1 / 4 := by
    rw [hy1, abs_mul, abs_of_pos hη0]; nlinarith [abs_nonneg (w 1)]
  have hrad_abs : |tubeProfileR radX + η * w 0 * (-deriv tubeProfileS radX / spd)| ≤ 5 / 4 := by
    have := abs_le.mp hterm_r; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hy2_norm : ‖(euc4ToEuc2Prod y).2‖ ≤ 5 / 4 := by
    rw [hy2, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos, div_mul_cancel₀ _ hr_pos.ne']
    exact hrad_abs
  have hy0_sq : y 0 ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs (y 0)]; nlinarith [abs_nonneg (y 0)]
  have hy1_sq : y 1 ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs (y 1)]; nlinarith [abs_nonneg (y 1)]
  have hy2_sq : ‖(euc4ToEuc2Prod y).2‖ ^ 2 ≤ (5 / 4 : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (euc4ToEuc2Prod y).2]
  have hnorm_sq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + ‖(euc4ToEuc2Prod y).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg y]

omit [SecondCountableTopology M] in
/-- Every point of `T.pipeChart.scaledEmbed '' Metric.closedBall 0 2` lies in `T.pipeChart.imgBall`. -/
lemma swarmW09_pipeChart_scaledEmbed_mem_imgBall {K' : Set M} (C : SmoothChart4D M K')
    (hR : 2 * C.scale < C.radius) {z : Euc4} (hz : z ∈ Metric.closedBall (0 : Euc4) 2) :
    C.scaledEmbed z ∈ C.imgBall := by
  refine ⟨C.scaledAffine z, ?_, rfl⟩
  rw [Metric.mem_closedBall]
  have hdist : dist (C.scaledAffine z) C.center = C.scale * ‖z‖ := by
    change dist (C.center + C.scale • z) C.center = _
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg C.scale_pos.le]
  rw [hdist]
  have hz2 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.mp hz
  nlinarith [C.scale_pos]

/-- **Method (a) Central Pipe-Replacement Step**:
A genuine `PreparedFramedPipeReplacement D D' g` with explicit `SmoothPipeTubingData T` whose pipe
ball `Metric.closedBall T.x₀ T.ρ₀` lies inside `‖u‖ ≤ R` (in particular `R = 1 / 2`!). -/
structure SwarmW09CentralPipeStep
    {K' : Set M} {b : FramedDiskBoundary M K'}
    (R : ℝ) (D D' : CInfFramedDisc b) (g : CInfFramedSphere M K') where
  T : SmoothPipeTubingData D g
  ball_central : ‖T.x₀‖ + T.ρ₀ ≤ R
  eq_outer : ∀ p : StandardHandle, T.ρ₀ ≤ ‖(p.1 : Euc 2) - T.x₀‖ →
    D'.framing p = D.framing p
  eq_tube : ∀ p : StandardHandle,
    1 / 2 * T.ρ₀ < ‖(p.1 : Euc 2) - T.x₀‖ →
    ‖(p.1 : Euc 2) - T.x₀‖ < T.ρ₀ →
    D'.framing p = T.pipeChart.scaledEmbed (modelFramedTube4D T.η
      (euc2ProdToEuc4 (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀), (p.2 : Euc 2))))
  eq_inner : ∀ p : StandardHandle, ‖(p.1 : Euc 2) - T.x₀‖ ≤ 1 / 2 * T.ρ₀ →
    D'.framing p =
      g.extMap (sphereReflectTo T.u₀ (sphereS2HemisphereMinus
        ((2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • ((p.1 : Euc 2) - T.x₀)))),
        WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])

omit [SecondCountableTopology M] in
/-- Any `SwarmW09CentralPipeStep` directly discharges `PreparedFramedPipeReplacement`. -/
theorem SwarmW09CentralPipeStep.toPrepared
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    {D D' : CInfFramedDisc b} {g : CInfFramedSphere M K'}
    (step : SwarmW09CentralPipeStep R D D' g) :
    PreparedFramedPipeReplacement D D' g :=
  ⟨step.T, step.eq_outer, step.eq_tube, step.eq_inner⟩

omit [SecondCountableTopology M] in
/-- **Method (a) Outer-Collar Preservation**:
Whenever `‖T.x₀‖ + T.ρ₀ ≤ R`, `D'.framing` equals `D.framing` VERBATIM for every `p` with `R ≤ ‖p.1‖`! -/
theorem SwarmW09CentralPipeStep.framing_eq_of_norm_ge
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    {D D' : CInfFramedDisc b} {g : CInfFramedSphere M K'}
    (step : SwarmW09CentralPipeStep R D D' g)
    {p : StandardHandle} (hp : R ≤ ‖(p.1 : Euc 2)‖) :
    D'.framing p = D.framing p := by
  apply step.eq_outer
  have htri : ‖(p.1 : Euc 2)‖ - ‖step.T.x₀‖ ≤ ‖(p.1 : Euc 2) - step.T.x₀‖ :=
    norm_sub_norm_le (p.1 : Euc 2) step.T.x₀
  linarith [step.ball_central]

omit [SecondCountableTopology M] in
/-- **Exact Pointwise Trichotomy & Range Inclusion for a Central Pipe Step**:
Every `D'.framing p` either equals `D.framing p`, or lies in `step.T.pipeChart.imgBall`, or lies in
`Set.range g.framing`! -/
theorem SwarmW09CentralPipeStep.framing_cases
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    {D D' : CInfFramedDisc b} {g : CInfFramedSphere M K'}
    (step : SwarmW09CentralPipeStep R D D' g) (p : StandardHandle) :
    D'.framing p = D.framing p ∨
    D'.framing p ∈ step.T.pipeChart.imgBall ∨
    D'.framing p ∈ Set.range g.framing := by
  by_cases hOut : step.T.ρ₀ ≤ ‖(p.1 : Euc 2) - step.T.x₀‖
  · exact Or.inl (step.eq_outer p hOut)
  · push Not at hOut
    by_cases hIn : ‖(p.1 : Euc 2) - step.T.x₀‖ ≤ 1 / 2 * step.T.ρ₀
    · right; right
      rw [step.eq_inner p hIn]
      let u' : SphereS2 := ⟨sphereReflectTo step.T.u₀
        (sphereS2HemisphereMinus ((2 * step.T.latR)⁻¹ • (step.T.ρ₀⁻¹ • ((p.1 : Euc 2) - step.T.x₀)))),
        sphereReflectTo_mem_sphere step.T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      let v' : ClosedD2 := ⟨WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1], by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖(WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1] : Euc 2)‖ ^ 2 =
            ‖(p.2 : Euc 2)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [Real.norm_eq_abs, sq_abs]
        have hle : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [norm_nonneg (WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1] : Euc 2),
          norm_nonneg (p.2 : Euc 2)]⟩
      exact ⟨(u', v'), (g.extMap_eq u' v').symm⟩
    · push Not at hIn
      right; left
      rw [step.eq_tube p hIn hOut]
      have hxnorm : ‖step.T.ρ₀⁻¹ • ((p.1 : Euc 2) - step.T.x₀)‖ =
          ‖(p.1 : Euc 2) - step.T.x₀‖ / step.T.ρ₀ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos step.T.ρ₀_pos, inv_mul_eq_div]
      have hx1 : 1 / 2 ≤ ‖step.T.ρ₀⁻¹ • ((p.1 : Euc 2) - step.T.x₀)‖ := by
        rw [hxnorm, le_div_iff₀ step.T.ρ₀_pos]; linarith
      have hx2 : ‖step.T.ρ₀⁻¹ • ((p.1 : Euc 2) - step.T.x₀)‖ ≤ 1 := by
        rw [hxnorm, div_le_one step.T.ρ₀_pos]; linarith
      exact swarmW09_pipeChart_scaledEmbed_mem_imgBall step.T.pipeChart step.T.pipe_scale
        (swarmW09_modelFramedTube4D_mem_closedBall2 step.T.η_pos step.T.η_small hx1 hx2
          (mem_closedBall_zero_iff.mp p.2.2))

omit [SecondCountableTopology M] in
theorem SwarmW09CentralPipeStep.range_subset
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    {D D' : CInfFramedDisc b} {g : CInfFramedSphere M K'}
    (step : SwarmW09CentralPipeStep R D D' g) :
    Set.range D'.framing ⊆ Set.range D.framing ∪ step.T.pipeChart.imgBall ∪ Set.range g.framing := by
  rintro _ ⟨p, rfl⟩
  rcases step.framing_cases p with h | h | h
  · exact Or.inl (Or.inl ⟨p, h.symm⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

omit [SecondCountableTopology M] in
/-- **Iterated Central Pipe-Chain Outer-Collar Preservation**:
Across any `n`-step chain of central pipe steps with `‖T_m.x₀‖ + T_m.ρ₀ ≤ R`, `(D n).framing p = (D 0).framing p`
for every `p` with `R ≤ ‖p.1‖`! -/
theorem swarmW09_pipeChain_framing_eq_of_norm_ge
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    (n : ℕ) (D : ℕ → CInfFramedDisc b)
    (g : ∀ m < n, CInfFramedSphere M K')
    (step : ∀ m (hm : m < n), SwarmW09CentralPipeStep R (D m) (D (m + 1)) (g m hm))
    {p : StandardHandle} (hp : R ≤ ‖(p.1 : Euc 2)‖) :
    (D n).framing p = (D 0).framing p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hlast := (step m (Nat.lt_succ_self m)).framing_eq_of_norm_ge hp
    exact hlast.trans (ih (fun i hi => g i (Nat.lt_succ_of_lt hi))
      (fun i hi => step i (Nat.lt_succ_of_lt hi)))

omit [SecondCountableTopology M] in
/-- **Iterated Central Pipe-Chain Pointwise Trichotomy**:
Every `(D n).framing p` either equals `(D 0).framing p` OR lies in `pipeChart.imgBall ∪ range g.framing`
of one of the steps `m < n`! -/
theorem swarmW09_pipeChain_framing_cases
    {K' : Set M} {b : FramedDiskBoundary M K'} {R : ℝ}
    (n : ℕ) (D : ℕ → CInfFramedDisc b)
    (g : ∀ m < n, CInfFramedSphere M K')
    (step : ∀ m (hm : m < n), SwarmW09CentralPipeStep R (D m) (D (m + 1)) (g m hm))
    (p : StandardHandle) :
    (D n).framing p = (D 0).framing p ∨
    ∃ (m : ℕ) (hm : m < n),
      (D n).framing p ∈ (step m hm).T.pipeChart.imgBall ∪ Set.range (g m hm).framing := by
  induction n with
  | zero => exact Or.inl rfl
  | succ m ih =>
    rcases (step m (Nat.lt_succ_self m)).framing_cases p with hEq | hTube | hSph
    · rw [hEq]
      rcases ih (fun i hi => g i (Nat.lt_succ_of_lt hi))
          (fun i hi => step i (Nat.lt_succ_of_lt hi)) with h0 | ⟨i, hi, hmem⟩
      · exact Or.inl h0
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hmem⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inl hTube⟩
    · exact Or.inr ⟨m, Nat.lt_succ_self m, Or.inr hSph⟩

/-- Auxiliary helper: any index in `Fin n` with `n = 1` equals `(0 : Fin 1).cast hn.symm`. -/
lemma swarmW09_fin_eq_zero_cast {n : ℕ} (hn : n = 1) (i : Fin n) :
    i = (0 : Fin 1).cast hn.symm :=
  Fin.ext (by omega)

/-- The canonical `bodyObstacle_v4` determined solely by `S` and `pkg : SwarmW07CliffordPackage S cornerSide`
(matching `Q.bodyObstacle_v4` definitionally whenever `Q` is assembled from `pkg`). -/
def SwarmW07CliffordPackage.bodyObstacle_v4
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) : Set M :=
  stage3WhitneyObstacle P S.F' ∪
    (⋃ m : S.κ, (S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : S.κ, (pkg.lift m).model.toThickened.thickening ∪
      Set.range (pkg.lift m).punctureCap.disc.framing)

/-- **Raw Meridian Injectivity**: both lifted meridians `meridianA` and `meridianB` of
`pkg : SwarmW07CliffordPackage` have globally injective framings (hence globally injective cores)! -/
theorem SwarmW07CliffordPackage.meridianA_framing_injective
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) :
    Function.Injective (pkg.lift k).meridianA.framing := by
  intro p q hEq
  rw [pkg.lift_eq_canonical k] at hEq
  have hInj := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  exact swarmMeridianA_handle_injective
    (hInj (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
      (h24 (swarmModelMeridianA_framing_subset_ball2 ⟨q, rfl⟩)) hEq)

theorem SwarmW07CliffordPackage.meridianB_framing_injective
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) :
    Function.Injective (pkg.lift k).meridianB.framing := by
  intro p q hEq
  rw [pkg.lift_eq_canonical k] at hEq
  have hInj := (pkg.CC.chart k).chart.scaledEmbed_injOn (pkg.CC.chart k).scale_four.le
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  exact swarmMeridianB_handle_injective
    (hInj (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
      (h24 (swarmModelMeridianB_framing_subset_ball2 ⟨q, rfl⟩)) hEq)

/-- Raw meridian framing on `(pkg.lift k)` indexed by `Bool` (`false = A`, `true = B`). -/
def SwarmW07CliffordPackage.rawMeridianFraming
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) :
    Bool → C(StandardHandle, M)
  | false => (pkg.lift k).meridianA.framing
  | true => (pkg.lift k).meridianB.framing

lemma SwarmW07CliffordPackage.rawMeridianFraming_subset_imgBall
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) (b : Bool) :
    Set.range (pkg.rawMeridianFraming k b) ⊆ (pkg.CC.chart k).chart.imgBall := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hsub := ((Set.image_mono h24).trans
    ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le))
  cases b
  · exact (pkg.lift k).meridianA_in_ball2.trans hsub
  · exact (pkg.lift k).meridianB_in_ball2.trans hsub

lemma SwarmW07CliffordPackage.body_and_puncture_subset_imgBall
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) :
    (pkg.lift k).model.toThickened.thickening ∪ Set.range (pkg.lift k).punctureCap.disc.framing ⊆
      (pkg.CC.chart k).chart.imgBall := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall
  have hsub := ((Set.image_mono h24).trans
    ((pkg.CC.chart k).chart.scaledEmbed_subset_imgBall (pkg.CC.chart k).scale_four.le))
  exact union_subset ((pkg.lift k).body_in_ball2.trans hsub) ((pkg.lift k).puncture_in_ball2.trans hsub)

lemma SwarmW07CliffordPackage.rawMeridianB_framing_eq_model
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide) (k : S.κ) (p : StandardHandle) :
    (pkg.lift k).meridianB.framing p =
      (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := by
  rw [pkg.lift_eq_canonical k]; rfl

/-- **All Seven Clauses 2–3 & 5 Clearances + `cap_inter_central` from `SwarmW07CliffordPackage` +
Method (a) Central Pipe Chains**:
Whenever each final cap `capFraming k b` (`false = A`, `true = B`) is obtained from the canonical
raw meridian `pkg.rawMeridianFraming k b` by central pipes inside `‖u‖ ≤ 1 / 2` whose added pipe
tubes & target spheres (`added k b : Set M`) avoid:
- foreign Clifford bodies `(pkg.lift l).model.toThickened.thickening` (`l ≠ k`),
- all Clifford punctures `Set.range (pkg.lift l).punctureCap.disc.framing` (`∀ l`, including `l = k`),
- all outer raw-meridian collars `{pkg.rawMeridianFraming l b' p | 1 / 2 ≤ ‖p.1‖}` (`∀ l b'`),

then EVERY SINGLE ONE of:
1. `torusPuncture_collar_clear`,
2. `torusPuncture_foreign_clear`,
3. `cap_foreign_body_clear`,
4. `cap_puncture_clear`,
5. `body_foreign_whitney_clear`,
6. `body_own_whitney_model`,
7. `capB_matches_model_collar`,
8. AND **`cap_inter_central`** (`‖x‖ < 1 / 2 ∧ ‖y‖ < 1 / 2` at EVERY cap-cap & cap-self hit!)

holds **UNCONDITIONALLY** with zero reparametrization (preserving `PreparedFramedPipeReplacement` verbatim)! -/
theorem swarmW09_clearances_and_central_of_cliffordPackage
    {S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)}
    {cornerSide : S.κ → Bool}
    (pkg : SwarmW07CliffordPackage S cornerSide)
    (capFraming : S.κ → Bool → C(StandardHandle, M))
    (added : S.κ → Bool → Set M)
    (hOuterEq : ∀ k b (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      capFraming k b p = pkg.rawMeridianFraming k b p)
    (hCases : ∀ k b (p : StandardHandle),
      capFraming k b p = pkg.rawMeridianFraming k b p ∨ capFraming k b p ∈ added k b)
    (hAdded_foreign_body : ∀ k l, k ≠ l → ∀ b,
      Disjoint (added k b) (pkg.lift l).model.toThickened.thickening)
    (hAdded_puncture : ∀ k l b,
      Disjoint (added k b) (Set.range (pkg.lift l).punctureCap.disc.framing))
    (hAdded_outer_meridian : ∀ k l b b',
      Disjoint (added k b)
        (pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) :
    -- 1. `torusPuncture_collar_clear`
    (∀ k l, Disjoint (Set.range (pkg.lift k).punctureCap.disc.framing)
      (Set.range (S.outerCollar l).collarMap)) ∧
    -- 2. `torusPuncture_foreign_clear`
    (∀ k l, k ≠ l → Disjoint (Set.range (pkg.lift k).punctureCap.disc.framing)
      ((pkg.lift l).model.toThickened.thickening ∪
        Set.range (pkg.lift l).punctureCap.disc.framing)) ∧
    -- 3. `cap_foreign_body_clear`
    (∀ k l, k ≠ l → ∀ b,
      Disjoint (Set.range (capFraming k b)) (pkg.lift l).model.toThickened.thickening) ∧
    -- 4. `cap_puncture_clear`
    (∀ k l b,
      Disjoint (Set.range (capFraming k b)) (Set.range (pkg.lift l).punctureCap.disc.framing)) ∧
    -- 5. `body_foreign_whitney_clear`
    (∀ k l, k ≠ l →
      Disjoint (pkg.lift k).model.toThickened.thickening (Set.range (S.whitney l).core)) ∧
    -- 6. `body_own_whitney_model`
    (∀ k, Set.range (S.whitney k).core ∩
        ((pkg.lift k).model.toThickened.thickening ∪
          Set.range (pkg.lift k).punctureCap.disc.framing) ⊆
      (pkg.CC.chart k).chart.scaledEmbed ''
        (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) ∧
    -- 7. `capB_matches_model_collar`
    (∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      capFraming k true p = (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p)) ∧
    -- 8. `cap_inter_central`
    (∀ k l b b' (x y : ClosedD2),
      (k, b, x) ≠ (l, b', y) →
      capFraming k b (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
        capFraming l b' (y, ⟨0, mem_closedBall_self zero_le_one⟩) →
      ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2) := by
  have hRaw_disj : ∀ k l b b' (p q : StandardHandle),
      (k, b, p) ≠ (l, b', q) →
      pkg.rawMeridianFraming k b p ≠ pkg.rawMeridianFraming l b' q := by
    intro k l b b' p q hne hEq
    by_cases hkl : k = l
    · subst l
      by_cases hbb : b = b'
      · subst b'
        have hpq : p ≠ q := fun h => hne (by subst h; rfl)
        cases b
        · exact hpq (pkg.meridianA_framing_injective k hEq)
        · exact hpq (pkg.meridianB_framing_injective k hEq)
      · cases b <;> cases b'
        · exact hbb rfl
        · exact Set.disjoint_left.mp (pkg.lift k).meridians_disjoint ⟨p, rfl⟩ ⟨q, hEq.symm⟩
        · exact Set.disjoint_left.mp (pkg.lift k).meridians_disjoint.symm ⟨p, rfl⟩ ⟨q, hEq.symm⟩
        · exact hbb rfl
    · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
        (pkg.rawMeridianFraming_subset_imgBall k b ⟨p, rfl⟩)
        (hEq ▸ pkg.rawMeridianFraming_subset_imgBall l b' ⟨q, rfl⟩)
  have hOneSide : ∀ k l b b' (x y : ClosedD2),
      (k, b, x) ≠ (l, b', y) →
      capFraming k b (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
        capFraming l b' (y, ⟨0, mem_closedBall_self zero_le_one⟩) →
      ‖(x : Euc 2)‖ < 1 / 2 := by
    intro k l b b' x y hne hEq
    by_contra hge
    push Not at hge
    let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    let py : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hx_raw : capFraming k b px = pkg.rawMeridianFraming k b px := hOuterEq k b px hge
    rcases hCases l b' py with hy_raw | hy_add
    · have hne' : (k, b, px) ≠ (l, b', py) := fun h => by
        apply hne
        have h1 : k = l := congrArg Prod.fst h
        have h2 : b = b' := congrArg (fun t => t.2.1) h
        have h3 : x = y := congrArg (fun t => t.2.2.1) h
        rw [h1, h2, h3]
      exact hRaw_disj k l b b' px py hne' (hx_raw.symm.trans (hEq.trans hy_raw))
    · exact Set.disjoint_left.mp (hAdded_outer_meridian l k b' b) hy_add
        ⟨px, hge, hx_raw.symm.trans hEq⟩
  refine ⟨pkg.puncture_collar_clear, pkg.puncture_foreign_clear, ?_, ?_,
    pkg.body_foreign_whitney_clear, pkg.body_own_whitney_model, ?_, ?_⟩
  · -- `cap_foreign_body_clear`
    intro k l hkl b
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hBody
    rcases hCases k b p with hraw | hadd
    · rw [hraw] at hBody
      exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
        (pkg.rawMeridianFraming_subset_imgBall k b ⟨p, rfl⟩)
        ((pkg.body_and_puncture_subset_imgBall l) (Or.inl hBody))
    · exact Set.disjoint_left.mp (hAdded_foreign_body k l hkl b) hadd hBody
  · -- `cap_puncture_clear`
    intro k l b
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ hPunc
    rcases hCases k b p with hraw | hadd
    · rw [hraw] at hPunc
      by_cases hkl : k = l
      · subst l
        cases b
        · exact Set.disjoint_left.mp (pkg.lift k).meridianA_disjoint_puncture ⟨p, rfl⟩ hPunc
        · exact Set.disjoint_left.mp (pkg.lift k).meridianB_disjoint_puncture ⟨p, rfl⟩ hPunc
      · exact Set.disjoint_left.mp (pkg.CC.pairwise_disjoint hkl)
          (pkg.rawMeridianFraming_subset_imgBall k b ⟨p, rfl⟩)
          ((pkg.body_and_puncture_subset_imgBall l) (Or.inr hPunc))
    · exact Set.disjoint_left.mp (hAdded_puncture k l b) hadd hPunc
  · -- `capB_matches_model_collar`
    intro k p hp
    exact (hOuterEq k true p hp).trans (pkg.rawMeridianB_framing_eq_model k p)
  · -- `cap_inter_central`
    intro k l b b' x y hne hEq
    exact ⟨hOneSide k l b b' x y hne hEq, hOneSide l k b' b y x hne.symm hEq.symm⟩

end PipeCollarAndClearances

/-! ## Section 4: Master Frontier #2 v4 Integration Bridge (`04F + 06C + 07A + 07B/07 → P1AWhitneyCompletionHyp_v4_canon`) -/

section MasterIntegrationBridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- **Stage 3 + Clean Clifford Package (Modules 04F + 06C + 07A)**:
Captures the exact output of Module 04F (`Stage3CleanDualOutput` + smooth Whitney collars &
protected band + `CrossGeneric_v4`), Module 06C (`P1ARelativeCollarExcision`), and Module 07A
(`SwarmW07CliffordPackage`). -/
structure SwarmW09Stage3Package
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι) where
  S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill)
  pushTubes : S.Stage3FramingPushoutTubes
  charts : S.OuterCollarMatchesTwistedModel
  excision : P1ARelativeCollarExcision
    (fun k => (S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
    (stage3WhitneyObstacle P S.F')
  collarDomain : S.κ → Set Euc4
  collarExt : S.κ → Euc4 → M
  collarDomain_open : ∀ k, IsOpen (collarDomain k)
  collarDomain_contains : ∀ k (p : outerCollarAnnulus), handleToEuc4 p.1 ∈ collarDomain k
  collarExt_smooth : ∀ k, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
    (collarExt k) (collarDomain k)
  collarExt_regular : ∀ k z, z ∈ collarDomain k →
    Function.Bijective (fderiv ℝ (chartAt Euc4 (collarExt k z) ∘ collarExt k) z)
  collarExt_eq : ∀ k p, collarExt k (handleToEuc4 p.1) = (S.outerCollar k).collarMap p
  inner_match : ∀ k (p : outerCollarAnnulus) (hp : ‖(p.1.1 : Euc 2)‖ ≤ 1 / 2),
    (S.outerCollar k).collarMap p = (S.whitney k).framing (preparedInnerHandle p hp)
  central_core_clear : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (S.whitney k).core x ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  foreign_core_clear : ∀ k l, k ≠ l → Disjoint (Set.range (S.whitney k).core)
    (Set.range (S.outerCollar l).collarMap)
  bandStart : S.κ → ℝ
  bandStart_pos : ∀ k, 0 < bandStart k
  bandStart_lt_half : ∀ k, bandStart k < 1 / 2
  band_regular_injective : ∀ k (p q : StandardHandle),
    ((p.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(p.1 : Euc 2)‖) →
    ((q.2 : Euc 2) = 0 ∨ bandStart k ≤ ‖(q.1 : Euc 2)‖) →
    ((p.2 : Euc 2) ≠ 0 ∨ (q.2 : Euc 2) ≠ 0) →
    (S.whitney k).framing p = (S.whitney k).framing q → p = q
  band_own_clear : ∀ k (p : StandardHandle),
    bandStart k ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
    (S.whitney k).framing p ∉ (S.outerCollar k).collarMap '' outerCollarClosedHalf
  band_foreign_clear : ∀ k l, k ≠ l → ∀ p : StandardHandle,
    bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (S.whitney k).framing p ∉ Set.range (S.outerCollar l).collarMap
  whitney_transverse : ∀ (k l : S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
      (discCoreMap4D (S.whitney l)) x.1 y.1
  whitney_no_triple : ∀ (k l m : S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (S.whitney k).core x = (S.whitney l).core y →
    (S.whitney k).core x ≠ (S.whitney m).core z
  cornerSide : S.κ → Bool
  pkg : SwarmW07CliffordPackage S cornerSide
  private_hit_room : ∀ k, ∃ x : ClosedD2,
    (S.whitney k).core x = pkg.q k ∧ 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < bandStart k ∧
    ∀ l y, (S.whitney l).core y = pkg.q k → (l, y) = (k, x)

/-- **Regular Meridian-Tubed Caps Package (Modules 07B / 07)**:
Given `S3 : SwarmW09Stage3Package η_fill P`, supplies the regular final `SmoothCap4D` caps built
from `S3.pkg`'s raw meridians via Method (a) central pipe chains (`‖T.x₀‖ + T.ρ₀ ≤ 1 / 2`),
contraction spheres, transversality, and disjoint-split `G'–G'` + parallel-sheet homotopy pairings.

Every Clause 1, 2, 3, 4 (`BadCentral`), 5 (Clifford model + `capB_matches_model_collar` +
`SwarmCliffordModelLiftEq`), `cap_inter_central`, and Clause 6 (`SignedDeltaAlgebraicallyTrivial` /
`SignedDiscSelfIntersectionTrivial4D` + `bodyObstacle_v4`-avoiding filling discs) obligation is
discharged automatically by `swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps`! -/
structure SwarmW09TubedCapsPackage
    (S3 : SwarmW09Stage3Package η_fill P) where
  capA : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capB : ∀ k : S3.S.κ,
    SmoothCap4D ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
  capA_int_disj_core : ∀ k,
    Disjoint ((capA k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  capB_int_disj_core : ∀ k,
    Disjoint ((capB k).disc.core '' {x : ClosedD2 | ‖(x : Euc 2)‖ < 1})
      (S3.pkg.lift k).model.toThickened.coreSurface
  transverse_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    ((S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing)
  transverse_lf : LocallyFinite fun k =>
    (S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (capA k).disc.framing ∪ Set.range (capB k).disc.framing
  -- Stage 1 tubing (`meridian` → `meridian_tubed` into a `G'` pushoff via a central pipe ball in `‖u‖ ≤ 1/2`):
  meridianA_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianB_tubed : ∀ k,
    CInfFramedDisc (preparedWeakenBoundary
      ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
      (swarmW05_K_subset_obstacle S3.S))
  meridianA_dual_off : S3.S.κ → ClosedD2
  meridianA_dual_off_ne : ∀ k, (meridianA_dual_off k).1 ≠ 0
  meridianA_dual_sphere : S3.S.κ → CInfFramedSphere M K
  meridianA_dual_range : ∀ k,
    Set.range (meridianA_dual_sphere k).core =
      Set.range ((S3.S.G' (S3.S.whitneyPair k).secondDisc).parallelPushoff (meridianA_dual_off k))
  meridianA_dual_step : ∀ k,
    SwarmW09CentralPipeStep (1 / 2) (S3.pkg.lift k).meridianA (meridianA_tubed k)
      (meridianA_dual_sphere k)
  meridianA_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianA_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  meridianB_dual_off : S3.S.κ → ClosedD2
  meridianB_dual_off_ne : ∀ k, (meridianB_dual_off k).1 ≠ 0
  meridianB_dual_sphere : S3.S.κ → CInfFramedSphere M K
  meridianB_dual_range : ∀ k,
    Set.range (meridianB_dual_sphere k).core =
      Set.range ((S3.S.G' (S3.S.whitneyPair k).firstDisc).parallelPushoff (meridianB_dual_off k))
  meridianB_dual_step : ∀ k,
    SwarmW09CentralPipeStep (1 / 2) (S3.pkg.lift k).meridianB (meridianB_tubed k)
      (meridianB_dual_sphere k)
  meridianB_tubed_clear : ∀ k,
    Disjoint (Set.range (meridianB_tubed k).framing) (stage3WhitneyObstacle P S3.S.F')
  -- Contracted parallel sphere for each corner:
  contraction : S3.S.κ → CInfFramedSphere M K
  contraction_side : S3.S.κ → Bool
  contraction_offset : S3.S.κ → Bool → ClosedD2
  contraction_offset_distinct : ∀ k, contraction_offset k true ≠ contraction_offset k false
  contraction_cap_param : S3.S.κ → Bool → C(ClosedD2, SphereS2)
  contraction_param_embedding : ∀ k s, IsEmbedding (contraction_cap_param k s)
  contraction_param_disjoint : ∀ k,
    Disjoint (Set.range (contraction_cap_param k true)) (Set.range (contraction_cap_param k false))
  contraction_cap_agrees : ∀ k s x,
    (contraction k).core (contraction_cap_param k s x) =
      (if contraction_side k then (meridianB_tubed k).framing else (meridianA_tubed k).framing)
        (x, contraction_offset k s)
  contraction_neck : S3.S.κ → Set SphereS2
  contraction_neck_annulus : ∀ k,
    Nonempty (contraction_neck k ≃ₜ (Set.Icc (0 : ℝ) 1 × BoundaryS1))
  contraction_param_cover : ∀ k,
    contraction_neck k ∪ Set.range (contraction_cap_param k true) ∪
      Set.range (contraction_cap_param k false) = Set.univ
  contraction_neck_in_body : ∀ k,
    (contraction k).core '' contraction_neck k ⊆
      (S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (S3.pkg.lift k).punctureCap.disc.framing
  contraction_clear : ∀ k, Disjoint (Set.range (contraction k).framing) (stage3WhitneyObstacle P S3.S.F')
  contraction_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill)
    (Set.range (contraction k).framing)
  contraction_unique_hit : ∀ k, ∃ (x : ClosedD2) (u : SphereS2),
    (S3.S.whitney k).core x = (contraction k).core u ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S3.S.whitney k))
      (fun v : Euc 2 => (contraction k).extMap (sphereReflectTo u (sphereS2HemispherePlus v), 0))
      x.1 0 ∧
    ∀ l y v, (S3.S.whitney l).core y = (contraction k).core v → l = k ∧ y = x ∧ v = u
  -- Stage 2 tubing (`meridian_tubed` → final `capA`/`capB` via central pipe chains in `‖u‖ ≤ 1/2`):
  finalA_len : S3.S.κ → ℕ
  finalA_chain : ∀ k, ℕ → CInfFramedDisc (preparedWeakenBoundary
    ((S3.pkg.lift k).model.toThickened.basisA ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle S3.S))
  finalA_start : ∀ k, finalA_chain k 0 = meridianA_tubed k
  finalA_end : ∀ k, (finalA_chain k (finalA_len k)).framing = (capA k).disc.framing
  finalA_tgt : ∀ k m, m < finalA_len k → S3.S.κ
  finalA_off : ∀ k m, m < finalA_len k → ClosedD2
  finalA_off_ne : ∀ k m (hm : m < finalA_len k), (finalA_off k m hm).1 ≠ 0
  finalA_sphere : ∀ k m, m < finalA_len k → CInfFramedSphere M K
  finalA_sphere_range : ∀ k m (hm : m < finalA_len k),
    Set.range (finalA_sphere k m hm).core =
      Set.range ((contraction (finalA_tgt k m hm)).parallelPushoff (finalA_off k m hm))
  finalA_step : ∀ k m (hm : m < finalA_len k),
    SwarmW09CentralPipeStep (1 / 2) (finalA_chain k m) (finalA_chain k (m + 1))
      (finalA_sphere k m hm)
  finalB_len : S3.S.κ → ℕ
  finalB_chain : ∀ k, ℕ → CInfFramedDisc (preparedWeakenBoundary
    ((S3.pkg.lift k).model.toThickened.basisB ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm))
    (swarmW05_K_subset_obstacle S3.S))
  finalB_start : ∀ k, finalB_chain k 0 = meridianB_tubed k
  finalB_end : ∀ k, (finalB_chain k (finalB_len k)).framing = (capB k).disc.framing
  finalB_tgt : ∀ k m, m < finalB_len k → S3.S.κ
  finalB_off : ∀ k m, m < finalB_len k → ClosedD2
  finalB_off_ne : ∀ k m (hm : m < finalB_len k), (finalB_off k m hm).1 ≠ 0
  finalB_sphere : ∀ k m, m < finalB_len k → CInfFramedSphere M K
  finalB_sphere_range : ∀ k m (hm : m < finalB_len k),
    Set.range (finalB_sphere k m hm).core =
      Set.range ((contraction (finalB_tgt k m hm)).parallelPushoff (finalB_off k m hm))
  finalB_step : ∀ k m (hm : m < finalB_len k),
    SwarmW09CentralPipeStep (1 / 2) (finalB_chain k m) (finalB_chain k (m + 1))
      (finalB_sphere k m hm)
  -- Final cap clearances from Whitney discs, outer collars, and added-tube avoidance of bodies/punctures/outer collars:
  capA_whitney_clear : ∀ k,
    Disjoint (Set.range (capA k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capB_whitney_clear : ∀ k,
    Disjoint (Set.range (capB k).disc.framing) (⋃ l, Set.range (S3.S.whitney l).core)
  capA_collar_clear : ∀ k l,
    Disjoint (Set.range (capA k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  capB_collar_clear : ∀ k l,
    Disjoint (Set.range (capB k).disc.framing) (Set.range (S3.S.outerCollar l).collarMap)
  -- Added pipe tubes & target spheres avoid foreign bodies, all punctures, and outer raw-meridian collars:
  addedA_clear : ∀ k,
    let U := ((meridianA_dual_step k).T.pipeChart.imgBall ∪ Set.range (meridianA_dual_sphere k).framing) ∪
      ⋃ (m : Fin (finalA_len k)),
        ((finalA_step k m.1 m.2).T.pipeChart.imgBall ∪ Set.range (finalA_sphere k m.1 m.2).framing)
    (∀ l, k ≠ l → Disjoint U (S3.pkg.lift l).model.toThickened.thickening) ∧
    (∀ l, Disjoint U (Set.range (S3.pkg.lift l).punctureCap.disc.framing)) ∧
    (∀ l b', Disjoint U
      (S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}))
  addedB_clear : ∀ k,
    let U := ((meridianB_dual_step k).T.pipeChart.imgBall ∪ Set.range (meridianB_dual_sphere k).framing) ∪
      ⋃ (m : Fin (finalB_len k)),
        ((finalB_step k m.1 m.2).T.pipeChart.imgBall ∪ Set.range (finalB_sphere k m.1 m.2).framing)
    (∀ l, k ≠ l → Disjoint U (S3.pkg.lift l).model.toThickened.thickening) ∧
    (∀ l, Disjoint U (Set.range (S3.pkg.lift l).punctureCap.disc.framing)) ∧
    (∀ l b', Disjoint U
      (S3.pkg.rawMeridianFraming l b' '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}))
  -- Transversality & disjoint-split (`G'–G'` chart-avoiding + parallel-sheet homotopy) pairings on final caps:
  cap_transverse : ∀ k l (b b' : Bool) (x y : ClosedD2),
    (k, b, x) ≠ (l, b', y) →
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc)
      (if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc) x.1 y.1
  distinct_split_pairing : ∀ k l (b b' : Bool), (k, b) ≠ (l, b') →
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let g : C(ClosedD2, M) := if b' then (capB l).disc.core else (capA l).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    let gMap : Euc 2 → M := if b' then discCoreMap4D (capB l).disc else discCoreMap4D (capA l).disc
    ∃ (A B : Set {p : ClosedD2 × ClosedD2 | f p.1 = g p.2}),
      Disjoint A B ∧ A ∪ B = Set.univ ∧
      -- Part A (`G'–G'` hits): opposite-sign involution with `O_ext`- & corner-chart-avoiding `η_fill` discs
      (∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
        (∀ a : A,
          decide (0 < manifoldTransverseSign4D P.orient fMap gMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap a.1.1.1.1 a.1.1.2.1))) ∧
        (∀ a : A, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f g a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2 (invA a).1.2 z) ∧
          Disjoint (Set.range D)
            (stage3WhitneyObstacle P S3.S.F' ∪
              ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
          (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
          HasControlDiameter r η_fill (Set.range D))) ∧
      -- Part B (parallel-sheet / contraction-neck hits): opposite-sign involution with `bodyObstacle_v4`-avoiding homotopies
      (∃ invB : B → B, Function.Involutive invB ∧ (∀ c : B, invB c ≠ c) ∧
        (∀ c : B,
          decide (0 < manifoldTransverseSign4D P.orient fMap gMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap c.1.1.1.1 c.1.1.2.1))) ∧
        (∀ c : B, ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg c.1.1.1 (invB c).1.1.1 t.1 t.2.1 t.2.2)) ∧
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = g (closedD2Seg c.1.1.2 (invB c).1.1.2 t.1 t.2.1 t.2.2)) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f c.1.1.1) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f (invB c).1.1.1) ∧
          Disjoint (Set.range H) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range H)))
  self_split_pairing : ∀ k (b : Bool),
    let f : C(ClosedD2, M) := if b then (capB k).disc.core else (capA k).disc.core
    let fMap : Euc 2 → M := if b then discCoreMap4D (capB k).disc else discCoreMap4D (capA k).disc
    ∃ (A B : Set {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2}),
      Disjoint A B ∧ A ∪ B = Set.univ ∧
      (∃ invA : A → A, Function.Involutive invA ∧ (∀ a : A, invA a ≠ a) ∧
        (∀ a : A,
          decide (0 < manifoldTransverseSign4D P.orient fMap fMap (invA a).1.1.1.1 (invA a).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap a.1.1.1.1 a.1.1.2.1))) ∧
        (∀ a : A, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop f f a.1.1.1 (invA a).1.1.1 a.1.1.2 (invA a).1.1.2 a.1.2.2 (invA a).1.2.2 z) ∧
          Disjoint (Set.range D)
            (stage3WhitneyObstacle P S3.S.F' ∪
              ⋃ m : S3.S.κ, (S3.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∧
          (∀ m : S3.S.κ, Disjoint (S3.pkg.CC.chart m).chart.imgBall (Set.range D)) ∧
          HasControlDiameter r η_fill (Set.range D))) ∧
      (∃ invB : B → B, Function.Involutive invB ∧ (∀ c : B, invB c ≠ c) ∧
        (∀ c : B,
          decide (0 < manifoldTransverseSign4D P.orient fMap fMap (invB c).1.1.1.1 (invB c).1.1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap c.1.1.1.1 c.1.1.2.1))) ∧
        (∀ c : B, ∃ H : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, M),
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨0, left_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg c.1.1.1 (invB c).1.1.1 t.1 t.2.1 t.2.2)) ∧
          (∀ t : Set.Icc (0 : ℝ) 1,
            H (⟨1, right_mem_Icc.mpr zero_le_one⟩, t) = f (closedD2Seg c.1.1.2 (invB c).1.1.2 t.1 t.2.1 t.2.2)) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨0, left_mem_Icc.mpr zero_le_one⟩) = f c.1.1.1) ∧
          (∀ s : Set.Icc (0 : ℝ) 1, H (s, ⟨1, right_mem_Icc.mpr zero_le_one⟩) = f (invB c).1.1.1) ∧
          Disjoint (Set.range H) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range H)))

/-- Cast helper moving a `CInfFramedDisc` along a `Fin`-index equality `i = i'`. -/
private def swarmW09CastCapA {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) : SmoothCap4D (body.basisA i') :=
  h ▸ C

private def swarmW09CastCapB {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) : SmoothCap4D (body.basisB i') :=
  h ▸ C

omit [SecondCountableTopology M] in
private lemma swarmW09CastCapA_framing {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) :
    (swarmW09CastCapA h C).disc.framing = C.disc.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CastCapB_framing {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) :
    (swarmW09CastCapB h C).disc.framing = C.disc.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CastCapA_extMap {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisA i)) :
    (swarmW09CastCapA h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CastCapB_extMap {Obs : Set M} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (C : SmoothCap4D (body.basisB i)) :
    (swarmW09CastCapB h C).disc.extMap = C.disc.extMap := by
  subst h; rfl

private def swarmW09CastDiscA {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisA i') hK) :=
  h ▸ D

private def swarmW09CastDiscB {Obs K' : Set M} {hK : K' ⊆ Obs} {b : FramedDiskBoundary M Obs}
    {body : ThickenedSurface4D b} {i i' : Fin body.genus} (h : i = i')
    (D : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)) :
    CInfFramedDisc (preparedWeakenBoundary (body.basisB i') hK) :=
  h ▸ D

omit [SecondCountableTopology M] in
private lemma swarmW09CastDiscA_framing {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') (D : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)) :
    (swarmW09CastDiscA h D).framing = D.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CastDiscB_framing {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') (D : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)) :
    (swarmW09CastDiscB h D).framing = D.framing := by
  subst h; rfl

omit [SecondCountableTopology M] in
private lemma swarmW09CastDiscA_prepared {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') {D D' : CInfFramedDisc (preparedWeakenBoundary (body.basisA i) hK)}
    {g : CInfFramedSphere M K'} (hp : PreparedFramedPipeReplacement D D' g) :
    PreparedFramedPipeReplacement (swarmW09CastDiscA h D) (swarmW09CastDiscA h D') g := by
  subst h; exact hp

omit [SecondCountableTopology M] in
private lemma swarmW09CastDiscB_prepared {Obs K' : Set M} {hK : K' ⊆ Obs}
    {b : FramedDiskBoundary M Obs} {body : ThickenedSurface4D b} {i i' : Fin body.genus}
    (h : i = i') {D D' : CInfFramedDisc (preparedWeakenBoundary (body.basisB i) hK)}
    {g : CInfFramedSphere M K'} (hp : PreparedFramedPipeReplacement D D' g) :
    PreparedFramedPipeReplacement (swarmW09CastDiscB h D) (swarmW09CastDiscB h D') g := by
  subst h; exact hp

set_option maxHeartbeats 1600000 in
/-- **Master Frontier #2 v4 Integration Theorem**:
Assembles ANY `S3 : SwarmW09Stage3Package η_fill P` (Modules 04F + 06C + 07A) and ANY
`Caps : SwarmW09TubedCapsPackage S3` (Modules 07B / 07) into a COMPLETE
**`{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq Qv}`**!

Discharges unconditionally inside the proof:
- Full `P1APreparedStage3Output_piece` assembly (Clifford tori, punctures, meridians, tubing chains,
  contractions, collars, signed triviality),
- All 5 Clause-1 puncture fields & all 6 Clause-5 Clifford-model fields + `SwarmCliffordModelLiftEq`,
- All 7 Clauses 2–3 & 5 geometric clearances (`torusPuncture_collar_clear`,
  `torusPuncture_foreign_clear`, `cap_foreign_body_clear`, `cap_puncture_clear`,
  `body_foreign_whitney_clear`, `body_own_whitney_model`, `capB_matches_model_collar`),
- Clause 4 (`CrossGeneric_v4` & unconditional `Q.BadCentral`),
- Clause 6 (`cap_transverse`, `cap_inter_central` via Method (a) central pipe balls, genuine
  `manifoldTransverseSign4D P.orient` signs, and `bodyObstacle_v4`-avoiding filling discs combining
  Part 1A pre-Clifford `G'–G'` chart avoidance + Part 1B homotopy disc collapse + Part 1C
  disjoint-split involution composition)! -/
def swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps
    (S3 : SwarmW09Stage3Package η_fill P)
    (Caps : SwarmW09TubedCapsPackage S3) :
    {Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q.S = S3.S ∧ SwarmCliffordModelLiftEq Qv} := by
  classical
  -- Step 1: Build the `EmbeddedCappedSurface4D` at each corner `k` using `S3.pkg.lift k` and `Caps.capA/B`.
  let surf (k : S3.S.κ) : EmbeddedCappedSurface4D (S3.pkg.lift k).b_Sigma := {
    body := (S3.pkg.lift k).model.toThickened
    capA := fun i => (swarmW09CastCapA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)).disc
    capB := fun i => (swarmW09CastCapB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)).disc
    capA_int_disjoint_core := fun i => by
      have hEq : (swarmW09CastCapA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)).disc.core =
          (Caps.capA k).disc.core := by
        ext x; exact congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩))
          (swarmW09CastCapA_framing _ _)
      rw [hEq]; exact Caps.capA_int_disj_core k
    capB_int_disjoint_core := fun i => by
      have hEq : (swarmW09CastCapB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)).disc.core =
          (Caps.capB k).disc.core := by
        ext x; exact congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩))
          (swarmW09CastCapB_framing _ _)
      rw [hEq]; exact Caps.capB_int_disj_core k }
  have hSurf_carrier (k : S3.S.κ) :
      (surf k).carrier =
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing := by
    unfold EmbeddedCappedSurface4D.carrier
    have hA : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capA i).framing) =
        Set.range (Caps.capA k).disc.framing := by
      ext y; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hy⟩
        rwa [swarmW09CastCapA_framing] at hy
      · intro hy
        refine ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, ?_⟩
        rwa [swarmW09CastCapA_framing]
    have hB : (⋃ i : Fin (S3.pkg.lift k).model.toThickened.genus, Set.range ((surf k).capB i).framing) =
        Set.range (Caps.capB k).disc.framing := by
      ext y; simp only [mem_iUnion]
      constructor
      · rintro ⟨i, hy⟩
        rwa [swarmW09CastCapB_framing] at hy
      · intro hy
        refine ⟨(0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm, ?_⟩
        rwa [swarmW09CastCapB_framing]
    change (S3.pkg.lift k).model.toThickened.thickening ∪
        (⋃ i, Set.range ((surf k).capA i).framing) ∪ (⋃ i, Set.range ((surf k).capB i).framing) = _
    rw [hA, hB]
  -- Helper mapping `PreparedCapIndex (surf k)` to `Bool` (`Sum.inl _ ↦ false`, `Sum.inr _ ↦ true`).
  let idxBool {k : S3.S.κ} : PreparedCapIndex (surf k) → Bool
    | Sum.inl _ => false
    | Sum.inr _ => true
  have hIdxBool_inj : ∀ {k : S3.S.κ} {j₁ j₂ : PreparedCapIndex (surf k)},
      idxBool j₁ = idxBool j₂ → j₁ = j₂ := by
    intro k j₁ j₂ h
    rcases j₁ with i₁ | i₁ <;> rcases j₂ with i₂ | i₂
    · exact congrArg Sum.inl ((swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
    · exact Bool.noConfusion h
    · exact Bool.noConfusion h
    · exact congrArg Sum.inr ((swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₁).trans
        (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i₂).symm)
  let capFramingBool (k : S3.S.κ) : Bool → C(StandardHandle, M)
    | false => (Caps.capA k).disc.framing
    | true => (Caps.capB k).disc.framing
  let capCoreBool (k : S3.S.κ) : Bool → C(ClosedD2, M)
    | false => (Caps.capA k).disc.core
    | true => (Caps.capB k).disc.core
  have hCapFraming_eq_bool (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapFraming (surf k) j = capFramingBool k (idxBool j) := by
    rcases j with i | i
    · exact swarmW09CastCapA_framing _ _
    · exact swarmW09CastCapB_framing _ _
  have hCapCore_eq_bool (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapCore (surf k) j = capCoreBool k (idxBool j) := by
    ext x
    have hF := congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (hCapFraming_eq_bool k j)
    rcases j with i | i <;> exact hF
  -- Step 2: Apply `swarmW09_clearances_and_central_of_cliffordPackage` via the central pipe chains!
  let addedBool (k : S3.S.κ) : Bool → Set M
    | false => ((Caps.meridianA_dual_step k).T.pipeChart.imgBall ∪ Set.range (Caps.meridianA_dual_sphere k).framing) ∪
        ⋃ (m : Fin (Caps.finalA_len k)),
          ((Caps.finalA_step k m.1 m.2).T.pipeChart.imgBall ∪ Set.range (Caps.finalA_sphere k m.1 m.2).framing)
    | true => ((Caps.meridianB_dual_step k).T.pipeChart.imgBall ∪ Set.range (Caps.meridianB_dual_sphere k).framing) ∪
        ⋃ (m : Fin (Caps.finalB_len k)),
          ((Caps.finalB_step k m.1 m.2).T.pipeChart.imgBall ∪ Set.range (Caps.finalB_sphere k m.1 m.2).framing)
  have hOuterEq : ∀ k b (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      capFramingBool k b p = S3.pkg.rawMeridianFraming k b p := by
    intro k b p hp
    cases b
    · have h1 := congrArg (fun f : C(StandardHandle, M) => f p) (Caps.finalA_end k).symm
      have h2 := swarmW09_pipeChain_framing_eq_of_norm_ge (Caps.finalA_len k) (Caps.finalA_chain k)
        (Caps.finalA_sphere k) (Caps.finalA_step k) hp
      have h3 := congrArg (fun d => d.framing p) (Caps.finalA_start k)
      have h4 := (Caps.meridianA_dual_step k).framing_eq_of_norm_ge hp
      exact h1.trans (h2.trans (h3.trans h4))
    · have h1 := congrArg (fun f : C(StandardHandle, M) => f p) (Caps.finalB_end k).symm
      have h2 := swarmW09_pipeChain_framing_eq_of_norm_ge (Caps.finalB_len k) (Caps.finalB_chain k)
        (Caps.finalB_sphere k) (Caps.finalB_step k) hp
      have h3 := congrArg (fun d => d.framing p) (Caps.finalB_start k)
      have h4 := (Caps.meridianB_dual_step k).framing_eq_of_norm_ge hp
      exact h1.trans (h2.trans (h3.trans h4))
  have hCases : ∀ k b (p : StandardHandle),
      capFramingBool k b p = S3.pkg.rawMeridianFraming k b p ∨ capFramingBool k b p ∈ addedBool k b := by
    intro k b p
    cases b
    · have h1 : capFramingBool k false p = (Caps.finalA_chain k (Caps.finalA_len k)).framing p :=
        congrArg (fun f : C(StandardHandle, M) => f p) (Caps.finalA_end k).symm
      rw [h1]
      rcases swarmW09_pipeChain_framing_cases (Caps.finalA_len k) (Caps.finalA_chain k)
          (Caps.finalA_sphere k) (Caps.finalA_step k) p with h0 | ⟨m, hm, hmem⟩
      · rw [h0, Caps.finalA_start k]
        rcases (Caps.meridianA_dual_step k).framing_cases p with hraw | htube | hsph
        · exact Or.inl hraw
        · exact Or.inr (Or.inl (Or.inl htube))
        · exact Or.inr (Or.inl (Or.inr hsph))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmem⟩))
    · have h1 : capFramingBool k true p = (Caps.finalB_chain k (Caps.finalB_len k)).framing p :=
        congrArg (fun f : C(StandardHandle, M) => f p) (Caps.finalB_end k).symm
      rw [h1]
      rcases swarmW09_pipeChain_framing_cases (Caps.finalB_len k) (Caps.finalB_chain k)
          (Caps.finalB_sphere k) (Caps.finalB_step k) p with h0 | ⟨m, hm, hmem⟩
      · rw [h0, Caps.finalB_start k]
        rcases (Caps.meridianB_dual_step k).framing_cases p with hraw | htube | hsph
        · exact Or.inl hraw
        · exact Or.inr (Or.inl (Or.inl htube))
        · exact Or.inr (Or.inl (Or.inr hsph))
      · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨m, hm⟩, hmem⟩))
  obtain ⟨hPuncCollar, hPuncForeign, hCapForeignBody, hCapPunc, hBodyForW, hBodyOwnW, hCapBCollar, hCapCentral⟩ :=
    swarmW09_clearances_and_central_of_cliffordPackage S3.pkg capFramingBool addedBool
      hOuterEq hCases
      (fun k l hkl b => by cases b; exact (Caps.addedA_clear k).1 l hkl; exact (Caps.addedB_clear k).1 l hkl)
      (fun k l b => by cases b; exact (Caps.addedA_clear k).2.1 l; exact (Caps.addedB_clear k).2.1 l)
      (fun k l b b' => by cases b; exact (Caps.addedA_clear k).2.2 l b'; exact (Caps.addedB_clear k).2.2 l b')
  -- Step 3: Build `capSmooth` witnesses matching `preparedCapFraming (surf k) j` verbatim.
  let capSmooth (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      SmoothCap4D (preparedCapBoundary (surf k) j) :=
    match j with
    | Sum.inl i => swarmW09CastCapA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capA k)
    | Sum.inr i => swarmW09CastCapB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.capB k)
  have hCapSmooth_eq (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      (capSmooth k j).disc.framing = preparedCapFraming (surf k) j := by
    cases j <;> rfl
  have hCapSmooth_discCoreMap (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      discCoreMap4D (capSmooth k j).disc =
        (if idxBool j then discCoreMap4D (Caps.capB k).disc else discCoreMap4D (Caps.capA k).disc) := by
    ext u
    rcases j with i | i
    · change (swarmW09CastCapA _ (Caps.capA k)).disc.extMap (euc2ProdToEuc4 (u, 0)) = _
      rw [swarmW09CastCapA_extMap]; rfl
    · change (swarmW09CastCapB _ (Caps.capB k)).disc.extMap (euc2ProdToEuc4 (u, 0)) = _
      rw [swarmW09CastCapB_extMap]; rfl
  have hCapCore_eq_if (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      preparedCapCore (surf k) j =
        (if idxBool j then (Caps.capB k).disc.core else (Caps.capA k).disc.core) := by
    rw [hCapCore_eq_bool k j]; cases j <;> rfl
  have hCapTrans : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l))
      (x y : ClosedD2),
      (⟨k, (j, x)⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
      IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
        (discCoreMap4D (capSmooth l j').disc) x.1 y.1 := by
    intro k l j j' x y hne
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    refine Caps.cap_transverse k l (idxBool j) (idxBool j') x y fun h => hne ?_
    have hkl : k = l := congrArg Prod.fst h
    subst hkl
    have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
    have hxy : x = y := congrArg (fun t => t.2.2) h
    rw [hIdxBool_inj hbb, hxy]
  -- Step 4: Assemble the `P1APreparedStage3Output_piece`!
  -- First discharge `caps_alg_trivial_distinct` and `caps_self_trivial` from the split pairings
  -- (so `Q` can be constructed, and then upgraded via `swarmW08_upgrade_piece_to_v4_canon`).
  have hBodyObs_sub (m : S3.S.κ) :
      (S3.pkg.lift m).model.toThickened.thickening ∪ Set.range (S3.pkg.lift m).punctureCap.disc.framing ⊆
        (S3.pkg.CC.chart m).chart.imgBall := S3.pkg.body_and_puncture_subset_imgBall m
  have hDistinctPair_raw : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      ∃ inv : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2} →
          {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p : {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2},
          ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf l) j')
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k l j j' hne
    have hneB : (k, idxBool j) ≠ (l, idxBool j') := fun h => by
      apply hne
      have hkl : k = l := congrArg Prod.fst h
      subst hkl
      rw [hIdxBool_inj (congrArg Prod.snd h)]
    obtain ⟨A, B, hDisj, hCov, ⟨invA, hinvA, hnofixA, hoppA, hFillA⟩,
        ⟨invB, hinvB, hnofixB, hoppB, hHomB⟩⟩ :=
      Caps.distinct_split_pairing k l (idxBool j) (idxBool j') hneB
    rw [hCapSmooth_discCoreMap k j, hCapSmooth_discCoreMap l j']
    let f : C(ClosedD2, M) := if idxBool j then (Caps.capB k).disc.core else (Caps.capA k).disc.core
    let g : C(ClosedD2, M) := if idxBool j' then (Caps.capB l).disc.core else (Caps.capA l).disc.core
    let fMap : Euc 2 → M := if idxBool j then discCoreMap4D (Caps.capB k).disc else discCoreMap4D (Caps.capA k).disc
    let gMap : Euc 2 → M := if idxBool j' then discCoreMap4D (Caps.capB l).disc else discCoreMap4D (Caps.capA l).disc
    have hRes :
        ∃ inv : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} →
            {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
          Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
          (∀ p,
            decide (0 < manifoldTransverseSign4D P.orient fMap gMap (inv p).1.1.1 (inv p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))) ∧
          (∀ p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2},
            ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop f g p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2 (inv p).2 z) ∧
            Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D)) := by
      refine swarmW09_compose_disjoint_involution
        (fun p : {p : ClosedD2 × ClosedD2 | f p.1 = g p.2} =>
          decide (0 < manifoldTransverseSign4D P.orient fMap gMap p.1.1.1 p.1.2.1))
        (fun p q => ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f g p.1.1 q.1.1 p.1.2 q.1.2 p.2 q.2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))
        A B hDisj hCov invA hinvA hnofixA hoppA ?_ invB hinvB hnofixB hoppB ?_
      · intro a
        obtain ⟨D, hDbdy, hDOext, hDChart, hDsmall⟩ := hFillA a
        refine ⟨D, hDbdy, ?_, hDsmall⟩
        unfold SwarmW07CliffordPackage.bodyObstacle_v4
        rw [disjoint_union_right, disjoint_iUnion_right]
        exact ⟨hDOext, fun m => ((hDChart m).mono_left (hBodyObs_sub m)).symm⟩
      · intro c
        obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomB c
        obtain ⟨D, hDbdy, hDsub⟩ := swarmW08_fillingDisc_of_segHomotopy f g
          c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2 c.1.2 (invB c).1.2 H hTop hBot hLeft hRight
        exact ⟨D, hDbdy, hAvoid.mono_left hDsub, hSmall.mono hDsub⟩
    have hC1 : preparedCapCore (surf k) j = f := hCapCore_eq_if k j
    have hC2 : preparedCapCore (surf l) j' = g := hCapCore_eq_if l j'
    revert hC2; revert hC1
    generalize preparedCapCore (surf k) j = f'
    generalize preparedCapCore (surf l) j' = g'
    rintro rfl rfl
    exact hRes
  have hSelfPair_raw : ∀ k (j : PreparedCapIndex (surf k)),
      ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2} →
          {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2},
        Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
        (∀ p,
          decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) (inv p).1.1.1 (inv p).1.2.1) =
          !(decide (0 < manifoldTransverseSign4D P.orient
            (discCoreMap4D (capSmooth k j).disc)
            (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1))) ∧
        (∀ p, ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
            whitneySegLoop (preparedCapCore (surf k) j) (preparedCapCore (surf k) j)
              p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D)) := by
    intro k j
    obtain ⟨A, B, hDisj, hCov, ⟨invA, hinvA, hnofixA, hoppA, hFillA⟩,
        ⟨invB, hinvB, hnofixB, hoppB, hHomB⟩⟩ :=
      Caps.self_split_pairing k (idxBool j)
    rw [hCapSmooth_discCoreMap k j]
    let f : C(ClosedD2, M) := if idxBool j then (Caps.capB k).disc.core else (Caps.capA k).disc.core
    let fMap : Euc 2 → M := if idxBool j then discCoreMap4D (Caps.capB k).disc else discCoreMap4D (Caps.capA k).disc
    have hRes :
        ∃ inv : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} →
            {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
          Function.Involutive inv ∧ (∀ p, inv p ≠ p) ∧
          (∀ p,
            decide (0 < manifoldTransverseSign4D P.orient fMap fMap (inv p).1.1.1 (inv p).1.2.1) =
            !(decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))) ∧
          (∀ p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2},
            ∃ D : C(ClosedD2, M),
            (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
              whitneySegLoop f f p.1.1 (inv p).1.1 p.1.2 (inv p).1.2 p.2.2 (inv p).2.2 z) ∧
            Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
            HasControlDiameter r η_fill (Set.range D)) := by
      refine swarmW09_compose_disjoint_involution
        (fun p : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ f p.1 = f p.2} =>
          decide (0 < manifoldTransverseSign4D P.orient fMap fMap p.1.1.1 p.1.2.1))
        (fun p q => ∃ D : C(ClosedD2, M),
          (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = whitneySegLoop f f p.1.1 q.1.1 p.1.2 q.1.2 p.2.2 q.2.2 z) ∧
          Disjoint (Set.range D) S3.pkg.bodyObstacle_v4 ∧
          HasControlDiameter r η_fill (Set.range D))
        A B hDisj hCov invA hinvA hnofixA hoppA ?_ invB hinvB hnofixB hoppB ?_
      · intro a
        obtain ⟨D, hDbdy, hDOext, hDChart, hDsmall⟩ := hFillA a
        refine ⟨D, hDbdy, ?_, hDsmall⟩
        unfold SwarmW07CliffordPackage.bodyObstacle_v4
        rw [disjoint_union_right, disjoint_iUnion_right]
        exact ⟨hDOext, fun m => ((hDChart m).mono_left (hBodyObs_sub m)).symm⟩
      · intro c
        obtain ⟨H, hTop, hBot, hLeft, hRight, hAvoid, hSmall⟩ := hHomB c
        obtain ⟨D, hDbdy, hDsub⟩ := swarmW08_fillingDisc_of_segHomotopy f f
          c.1.1.1 (invB c).1.1.1 c.1.1.2 (invB c).1.1.2 c.1.2.2 (invB c).1.2.2 H hTop hBot hLeft hRight
        exact ⟨D, hDbdy, hAvoid.mono_left hDsub, hSmall.mono hDsub⟩
    have hC1 : preparedCapCore (surf k) j = f := hCapCore_eq_if k j
    revert hC1
    generalize preparedCapCore (surf k) j = f'
    rintro rfl
    exact hRes
  -- Build the `P1APreparedStage3Output_piece` `Q`:
  have hCapCore_sub_carr (k : S3.S.κ) (j : PreparedCapIndex (surf k)) :
      Set.range (preparedCapCore (surf k) j) ⊆ (surf k).carrier := by
    rcases j with i | i
    · exact ((surf k).capA i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capA a).framing) i).trans
          (subset_union_right.trans subset_union_left))
    · exact ((surf k).capB i).range_core_subset.trans
        ((subset_iUnion (fun a => Set.range ((surf k).capB a).framing) i).trans subset_union_right)
  have hSurf_small (k : S3.S.κ) : HasControlDiameter r (stage4PieceRadius_A3 η_fill) (surf k).carrier := by
    rw [hSurf_carrier k]; exact Caps.transverse_small k
  have hSurf_lf : LocallyFinite (fun k => (surf k).carrier) := by
    have hEq : (fun k => (surf k).carrier) = fun k =>
        (S3.pkg.lift k).model.toThickened.thickening ∪
          Set.range (Caps.capA k).disc.framing ∪ Set.range (Caps.capB k).disc.framing :=
      funext hSurf_carrier
    rw [hEq]; exact Caps.transverse_lf
  have hSurf_full_collar (k l : S3.S.κ) :
      Disjoint (surf k).carrier (Set.range (S3.S.outerCollar l).collarMap) := by
    rw [hSurf_carrier k]
    exact ((S3.pkg.body_collar_clear k l).union_left (Caps.capA_collar_clear k l)).union_left
      (Caps.capB_collar_clear k l)
  -- Helper finiteness lemmas for building `Q.caps_alg_trivial_distinct` & `Q.caps_self_trivial`:
  have hFin_distinct : ∀ k l (j : PreparedCapIndex (surf k)) (j' : PreparedCapIndex (surf l)),
      (⟨k, j⟩ : Σ k : S3.S.κ, PreparedCapIndex (surf k)) ≠ ⟨l, j'⟩ →
      {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}.Finite := by
    intro k l j j' hne
    have hfin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧
        discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth l j').disc p.2}.Finite :=
      finite_manifold_transverse_intersections (by norm_num)
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (isCompact_closedBall _ _) isOpen_univ (Set.subset_univ _)
        (swarmW03_contMDiff_discCoreMap4D _).contMDiffOn
        (fun x hx y hy => hCapTrans k l j j' ⟨x, hx⟩ ⟨y, hy⟩ fun h => hne (congrArg
          (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 =>
            (⟨z.1, z.2.1⟩ : Σ m : S3.S.κ, PreparedCapIndex (surf m))) h))
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q hpq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
    refine (hfin.preimage hf.injOn).subset ?_
    rintro ⟨x, y⟩ hEq
    refine ⟨x.2, y.2, ?_⟩
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    have h1 : (capSmooth k j).disc.core x = preparedCapCore (surf k) j x := by
      cases j <;> rfl
    have h2 : (capSmooth l j').disc.core y = preparedCapCore (surf l) j' y := by
      cases j' <;> rfl
    rw [h1, h2]; exact hEq
  have hFin_self : ∀ k (j : PreparedCapIndex (surf k)),
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
        preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}.Finite := by
    intro k j
    have hself_fin : {p : Euc 2 × Euc 2 | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
        discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}.Finite := by
      -- Local injectivity from `bij_fderiv`:
      have hloc : ∀ x ∈ ClosedD2, ∃ U ∈ 𝓝 x, Set.InjOn (discCoreMap4D (capSmooth k j).disc) U := by
        intro x hx
        let p0 : StandardHandle := (⟨x, hx⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
        let f := (capSmooth k j).disc.extMap
        let z0 := handleToEuc4 p0
        let e := chartAt Euc4 (f z0)
        have he_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (f z0) :=
          (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (e.open_source.mem_nhds (mem_chart_source Euc4 (f z0)))
        have hg_cd : ContDiffAt ℝ ∞ (e ∘ f) z0 :=
          contMDiffAt_iff_contDiffAt.mp (he_cd.comp z0 ((capSmooth k j).disc.contMDiff_extMap z0))
        let L : Euc4 ≃L[ℝ] Euc4 :=
          (LinearEquiv.ofBijective (fderiv ℝ (e ∘ f) z0).toLinearMap ((capSmooth k j).bij_fderiv p0)).toContinuousLinearEquiv
        have hg_strict : HasStrictFDerivAt (e ∘ f) (L : Euc4 →L[ℝ] Euc4) z0 := by
          have hEqL : (L : Euc4 →L[ℝ] Euc4) = fderiv ℝ (e ∘ f) z0 := by ext v; rfl
          rw [hEqL]; exact hg_cd.hasStrictFDerivAt_fderiv (by simp)
        let ph := hg_strict.toOpenPartialHomeomorph (e ∘ f)
        have hcont0 : Continuous (fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) :=
          contDiff_euc2ProdToEuc4.continuous.comp (continuous_id.prodMk continuous_const)
        refine ⟨(fun u : Euc 2 => euc2ProdToEuc4 (u, 0)) ⁻¹' ph.source,
          hcont0.continuousAt.preimage_mem_nhds
            (ph.open_source.mem_nhds hg_strict.mem_toOpenPartialHomeomorph_source), ?_⟩
        intro u₁ hu₁ u₂ hu₂ hEq
        have h4 := ph.injOn hu₁ hu₂ (congrArg e hEq)
        simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h4
      let S_off : Set (Euc 2 × Euc 2) :=
        {p | p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2 ∧ p.1 ≠ p.2 ∧
          discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2}
      have hS_cpt : IsCompact S_off := by
        have hcl : IsClosed S_off := by
          rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
          intro p hp
          by_cases hmem : p.1 ∈ ClosedD2 ∧ p.2 ∈ ClosedD2
          · by_cases hEq : discCoreMap4D (capSmooth k j).disc p.1 = discCoreMap4D (capSmooth k j).disc p.2
            · have hp12 : p.1 = p.2 := by by_contra hne; exact hp ⟨hmem.1, hmem.2, hne, hEq⟩
              obtain ⟨U, hU, hUinj⟩ := hloc p.1 hmem.1
              refine Filter.mem_of_superset (prod_mem_nhds hU (hp12 ▸ hU)) fun q hq hqS => ?_
              exact hqS.2.2.1 (hUinj hq.1 hq.2 hqS.2.2.2)
            · have hop : IsOpen {q : Euc 2 × Euc 2 |
                  discCoreMap4D (capSmooth k j).disc q.1 ≠ discCoreMap4D (capSmooth k j).disc q.2} :=
                (isClosed_eq ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_fst)
                  ((swarmW03_contMDiff_discCoreMap4D _).continuous.comp continuous_snd)).isOpen_compl
              exact Filter.mem_of_superset (hop.mem_nhds hEq) fun q hq hqS => hq hqS.2.2.2
          · have hop : IsOpen ((ClosedD2 ×ˢ ClosedD2)ᶜ : Set (Euc 2 × Euc 2)) :=
              ((isClosed_closedBall (x := (0 : Euc 2)) (ε := 1)).prod
                (isClosed_closedBall (x := (0 : Euc 2)) (ε := 1))).isOpen_compl
            exact Filter.mem_of_superset (hop.mem_nhds hmem) fun q hq hqS => hq ⟨hqS.1, hqS.2.1⟩
        exact ((isCompact_closedBall (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).of_isClosed_subset
          hcl (fun p hp => ⟨hp.1, hp.2.1⟩)
      have hiso : ∀ p ∈ S_off, ∃ V : Set (Euc 2 × Euc 2), IsOpen V ∧ p ∈ V ∧ (V ∩ S_off).Finite := by
        intro p hp
        let e := chartAt Euc4 (discCoreMap4D (capSmooth k j).disc p.1)
        have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
          (discCoreMap4D (capSmooth k j).disc p.1)
        have hsrc : discCoreMap4D (capSmooth k j).disc p.1 ∈ e.source := mem_chart_source Euc4 _
        have hsm := swarmW03_contMDiff_discCoreMap4D (capSmooth k j).disc
        let U1 : Set (Euc 2) := (discCoreMap4D (capSmooth k j).disc) ⁻¹' e.source
        have hU1_open : IsOpen U1 := e.open_source.preimage hsm.continuous
        have hp2_U1 : p.2 ∈ U1 := by change discCoreMap4D _ p.2 ∈ e.source; rw [← hp.2.2.2]; exact hsrc
        have hcd : ContDiffOn ℝ 1 (e ∘ discCoreMap4D (capSmooth k j).disc) U1 :=
          (contMDiffOn_iff_contDiffOn.mp
            ((contMDiffOn_of_mem_maximalAtlas he_max).comp hsm.contMDiffOn (fun _ hx => hx))).of_le (by simp)
        have htr_p : IsTransverseAt (e ∘ discCoreMap4D (capSmooth k j).disc)
            (e ∘ discCoreMap4D (capSmooth k j).disc) p.1 p.2 := by
          have hmt := hCapTrans k k j j ⟨p.1, hp.1⟩ ⟨p.2, hp.2.1⟩ (fun h => by
            have := congrArg (fun z : Σ m : S3.S.κ, PreparedCapIndex (surf m) × ClosedD2 => z.2.2) h
            exact hp.2.2.1 (congrArg Subtype.val this))
          exact (isManifoldTransverseAt_iff_chart (hsm p.1) (hsm p.2) he_max hsrc (hp.2.2.2 ▸ hsrc)).mp hmt
        let F : Euc4 → Euc4 := diffMap (show 2 + 2 = 4 by norm_num)
          (e ∘ discCoreMap4D (capSmooth k j).disc) (e ∘ discCoreMap4D (capSmooth k j).disc)
        let zP : Euc4 := prodEucEquiv (show 2 + 2 = 4 by norm_num) (p.1, p.2)
        have hp1_U1 : p.1 ∈ U1 := hsrc
        have hd1 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc)
            (projLeft (show 2 + 2 = 4 by norm_num) zP) := by
          simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp1_U1)).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ (e ∘ discCoreMap4D (capSmooth k j).disc)
            (projRight (show 2 + 2 = 4 by norm_num) zP) := by
          simpa [zP] using (hcd.contDiffAt (hU1_open.mem_nhds hp2_U1)).differentiableAt one_ne_zero
        have hF_cd : ContDiffAt ℝ 1 F zP := by
          have h1 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc)
              (projLeft (show 2 + 2 = 4 by norm_num) z)) zP :=
            (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp1_U1))).comp zP
              (projLeft (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
          have h2 : ContDiffAt ℝ 1 (fun z => (e ∘ discCoreMap4D (capSmooth k j).disc)
              (projRight (show 2 + 2 = 4 by norm_num) z)) zP :=
            (hcd.contDiffAt (hU1_open.mem_nhds (by simpa [zP] using hp2_U1))).comp zP
              (projRight (show 2 + 2 = 4 by norm_num)).contDiff.contDiffAt
          exact h1.sub h2
        have hdet_ne : LinearMap.det (fderiv ℝ F zP).toLinearMap ≠ 0 := by
          rw [fderiv_diffMap_det_ne_zero_iff (show 2 + 2 = 4 by norm_num) hd1 hd2]
          simpa [zP] using htr_p (congrArg e hp.2.2.2)
        have hF_bij : Function.Bijective (fderiv ℝ F zP) := by
          have hsurj : Function.Surjective (fderiv ℝ F zP).toLinearMap :=
            LinearMap.range_eq_top.mp ((det_ne_zero_iff_range_eq_top (fderiv ℝ F zP)).mp hdet_ne)
          exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩
        let LF : Euc4 ≃L[ℝ] Euc4 :=
          (LinearEquiv.ofBijective (fderiv ℝ F zP).toLinearMap hF_bij).toContinuousLinearEquiv
        have hF_strict : HasStrictFDerivAt F (LF : Euc4 →L[ℝ] Euc4) zP := by
          have hEqL : (LF : Euc4 →L[ℝ] Euc4) = fderiv ℝ F zP := by ext v; rfl
          rw [hEqL]; exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
        let phF := hF_strict.toOpenPartialHomeomorph F
        let V : Set (Euc 2 × Euc 2) := (prodEucEquiv (show 2 + 2 = 4 by norm_num)) ⁻¹' phF.source
        refine ⟨V, phF.open_source.preimage (prodEucEquiv (show 2 + 2 = 4 by norm_num)).continuous,
          hF_strict.mem_toOpenPartialHomeomorph_source, (Set.finite_singleton p).subset fun q hq => ?_⟩
        have hFq : F (prodEucEquiv (show 2 + 2 = 4 by norm_num) q) =
            F (prodEucEquiv (show 2 + 2 = 4 by norm_num) p) := by
          change e (discCoreMap4D (capSmooth k j).disc q.1) - e (discCoreMap4D (capSmooth k j).disc q.2) =
            e (discCoreMap4D (capSmooth k j).disc p.1) - e (discCoreMap4D (capSmooth k j).disc p.2)
          rw [hq.2.2.2.2, hp.2.2.2, sub_self, sub_self]
        exact Set.mem_singleton_iff.mpr ((prodEucEquiv (show 2 + 2 = 4 by norm_num)).injective
          (phF.injOn hq.1 hF_strict.mem_toOpenPartialHomeomorph_source hFq))
      choose V hV_open hpV hV_fin using fun (p : S_off) => hiso p.1 p.2
      let Ucov : (Euc 2 × Euc 2) → Set (Euc 2 × Euc 2) := fun p =>
        if hp : p ∈ S_off then V ⟨p, hp⟩ else ∅
      obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hS_cpt.elim_finite_subcover_image (c := Ucov)
        (fun p hp => by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hV_open ⟨p, hp⟩)
        (fun p hp => mem_iUnion₂.mpr ⟨p, hp, by dsimp only [Ucov]; rw [dite_eq_left hp]; exact hpV ⟨p, hp⟩⟩)
      refine (ht_fin.biUnion (t := fun p => Ucov p ∩ S_off) fun p hp => by
        dsimp only [Ucov]; rw [dite_eq_left (ht_sub hp)]; exact hV_fin ⟨p, ht_sub hp⟩).subset ?_
      intro q hq
      obtain ⟨p, hpt, hqU⟩ := mem_iUnion₂.mp (ht_cov hq)
      exact mem_iUnion₂.mpr ⟨p, hpt, hqU, hq⟩
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p => (p.1.1, p.2.1)
    have hf : Function.Injective f := fun p q hpq =>
      Prod.ext (Subtype.ext (congrArg Prod.fst hpq)) (Subtype.ext (congrArg Prod.snd hpq))
    refine (hself_fin.preimage hf.injOn).subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨x.2, y.2, fun hxy => hne (Subtype.ext hxy), ?_⟩
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    have h1 : (capSmooth k j).disc.core x = preparedCapCore (surf k) j x := by cases j <;> rfl
    have h2 : (capSmooth k j).disc.core y = preparedCapCore (surf k) j y := by cases j <;> rfl
    rw [h1, h2]; exact hEq
  let Q : P1APreparedStage3Output_piece η_fill P := {
    S := S3.S
    pushTubes := S3.pushTubes
    charts := S3.charts
    excision := S3.excision
    q := S3.pkg.q
    q_core := S3.pkg.q_core
    q_clean := S3.pkg.q_clean
    collarDomain := S3.collarDomain
    collarExt := S3.collarExt
    collarDomain_open := S3.collarDomain_open
    collarDomain_contains := S3.collarDomain_contains
    collarExt_smooth := S3.collarExt_smooth
    collarExt_regular := S3.collarExt_regular
    collarExt_eq := S3.collarExt_eq
    inner_match := S3.inner_match
    cornerSide := S3.cornerSide
    cornerChart := S3.pkg.CC.chart
    clifford := S3.pkg.clifford
    clifford_torus := S3.pkg.clifford_torus
    clifford_capA := S3.pkg.clifford_capA
    clifford_capB := S3.pkg.clifford_capB
    b_Sigma := fun k => (S3.pkg.lift k).b_Sigma
    transverseSurface := surf
    genus_one := fun k => (S3.pkg.lift k).genus_one
    torusPuncture := fun k => (S3.pkg.lift k).punctureCap.disc
    puncture_core_embedding := fun k => (S3.pkg.lift k).puncture_core_embedding
    puncture_core_in_torus := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).puncture_core_in_torus
    body_eq := fun k => by rw [S3.pkg.clifford_torus k]; exact (S3.pkg.lift k).body_eq
    puncture_avoids_whitney := S3.pkg.puncture_avoids_whitney
    puncture_avoids_basis := fun k j => by
      rcases j with i | i
      · have h := swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i
        change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisA i).map)
        rw [h]; exact (S3.pkg.lift k).puncture_avoids_basisA
      · have h := swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i
        change Disjoint _ (Set.range ((S3.pkg.lift k).model.toThickened.basisB i).map)
        rw [h]; exact (S3.pkg.lift k).puncture_avoids_basisB
    body_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).body_in_tubNhd
    puncture_chart := fun k => by rw [S3.pkg.clifford_tubNhd k]; exact (S3.pkg.lift k).puncture_in_tubNhd
    transverse_small := hSurf_small
    transverse_lf := hSurf_lf
    body_pw := S3.pkg.body_pw
    body_hit := S3.pkg.body_hit
    body_off_diag := S3.pkg.body_off_diag
    body_transverse := S3.pkg.body_transverse
    meridian := fun k j =>
      match j with
      | Sum.inl i => swarmW09CastDiscA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (S3.pkg.lift k).meridianA
      | Sum.inr i => swarmW09CastDiscB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (S3.pkg.lift k).meridianB
    meridian_radius := fun _ j => Sum.elim (fun _ => swarmMeridianRadiusA) (fun _ => swarmMeridianRadiusB) j
    meridian_normal := fun _ j => Sum.elim (fun _ => swarmMeridianNormalA) (fun _ => swarmMeridianNormalB) j
    meridian_radius_near := fun _ j => by
      cases j; exact swarmMeridianRadiusA_near; exact swarmMeridianRadiusB_near
    meridian_normal_near := fun _ j => by
      cases j; exact swarmMeridianNormalA_near; exact swarmMeridianNormalB_near
    meridian_core_eq := fun k j => by
      rcases j with i | i
      · dsimp only [preparedCapBoundary, Sum.elim]
        generalize (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        exact (S3.pkg.lift k).meridianA_core_eq
      · dsimp only [preparedCapBoundary, Sum.elim]
        generalize (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        exact (S3.pkg.lift k).meridianB_core_eq
    meridian_unique_sheet_hit := fun k j => by
      rcases j with i | i
      · dsimp only
        generalize (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        exact S3.pkg.meridianA_unique_hit k
      · dsimp only
        generalize (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm = h0
        cases h0
        exact S3.pkg.meridianB_unique_hit k
    meridian_tubed := fun k j =>
      match j with
      | Sum.inl i => swarmW09CastDiscA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianA_tubed k)
      | Sum.inr i => swarmW09CastDiscB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.meridianB_tubed k)
    meridian_dual_tube := fun k j => by
      rcases j with i | i
      · exact ⟨Caps.meridianA_dual_off k, Caps.meridianA_dual_sphere k, Caps.meridianA_dual_off_ne k,
          Caps.meridianA_dual_range k,
          swarmW09CastDiscA_prepared _ (Caps.meridianA_dual_step k).toPrepared⟩
      · exact ⟨Caps.meridianB_dual_off k, Caps.meridianB_dual_sphere k, Caps.meridianB_dual_off_ne k,
          Caps.meridianB_dual_range k,
          swarmW09CastDiscB_prepared _ (Caps.meridianB_dual_step k).toPrepared⟩
    meridian_tubed_clear := fun k j => by
      rcases j with i | i
      · dsimp only; rw [swarmW09CastDiscA_framing]; exact Caps.meridianA_tubed_clear k
      · dsimp only; rw [swarmW09CastDiscB_framing]; exact Caps.meridianB_tubed_clear k
    contraction := Caps.contraction
    contraction_cap_index := fun k =>
      if Caps.contraction_side k then
        Sum.inr ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)
      else
        Sum.inl ((0 : Fin 1).cast (S3.pkg.lift k).genus_one.symm)
    contraction_offset := Caps.contraction_offset
    contraction_offset_distinct := Caps.contraction_offset_distinct
    contraction_cap_param := Caps.contraction_cap_param
    contraction_param_embedding := Caps.contraction_param_embedding
    contraction_param_disjoint := Caps.contraction_param_disjoint
    contraction_cap_agrees := fun k s x => by
      have h := Caps.contraction_cap_agrees k s x
      cases hside : Caps.contraction_side k
      · rw [hside] at h; simpa [hside, swarmW09CastDiscA_framing] using h
      · rw [hside] at h; simpa [hside, swarmW09CastDiscB_framing] using h
    contraction_neck := Caps.contraction_neck
    contraction_neck_annulus := Caps.contraction_neck_annulus
    contraction_param_cover := Caps.contraction_param_cover
    contraction_neck_in_body := Caps.contraction_neck_in_body
    contraction_clear := Caps.contraction_clear
    contraction_small := Caps.contraction_small
    contraction_unique_hit := Caps.contraction_unique_hit
    final_tubing := fun k j => by
      rcases j with i | i
      · refine ⟨Caps.finalA_len k,
          fun m => swarmW09CastDiscA (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.finalA_chain k m),
          by dsimp only; rw [Caps.finalA_start k],
          by
            rw [swarmW09CastDiscA_framing, Caps.finalA_end k]
            exact (swarmW09CastCapA_framing _ _).symm,
          fun m hm => ⟨Caps.finalA_tgt k m hm, Caps.finalA_off k m hm, Caps.finalA_sphere k m hm,
            Caps.finalA_off_ne k m hm, Caps.finalA_sphere_range k m hm,
            swarmW09CastDiscA_prepared _ (Caps.finalA_step k m hm).toPrepared⟩⟩
      · refine ⟨Caps.finalB_len k,
          fun m => swarmW09CastDiscB (swarmW09_fin_eq_zero_cast (S3.pkg.lift k).genus_one i).symm (Caps.finalB_chain k m),
          by dsimp only; rw [Caps.finalB_start k],
          by
            rw [swarmW09CastDiscB_framing, Caps.finalB_end k]
            exact (swarmW09CastCapB_framing _ _).symm,
          fun m hm => ⟨Caps.finalB_tgt k m hm, Caps.finalB_off k m hm, Caps.finalB_sphere k m hm,
            Caps.finalB_off_ne k m hm, Caps.finalB_sphere_range k m hm,
            swarmW09CastDiscB_prepared _ (Caps.finalB_step k m hm).toPrepared⟩⟩
    final_cap_whitney_clear := fun k j => by
      rcases j with i | i
      · rw [hCapFraming_eq_bool]; exact Caps.capA_whitney_clear k
      · rw [hCapFraming_eq_bool]; exact Caps.capB_whitney_clear k
    transverse_outer_clear := fun k => by
      rw [Set.disjoint_iUnion_right]
      exact fun l => (hSurf_full_collar k l).mono_right (Set.image_subset_range _ _)
    caps_alg_trivial_distinct := fun k l j j' hne => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hDistinctPair_raw k l j j' hne
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | preparedCapCore (surf k) j p.1 = preparedCapCore (surf l) j' p.2}
        finite := hFin_distinct k l j j' hne
        eq_coincidence := rfl
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth l j').disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p =>
          ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
            ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j))
            ((hSurf_small k).mono (hCapCore_sub_carr k j)) p.1.1 (inv p).1.1⟩ }⟩
    caps_self_trivial := fun k j => by
      obtain ⟨inv, hinv, hnofix, hopp, _⟩ := hSelfPair_raw k j
      exact ⟨{
        points := {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
          preparedCapCore (surf k) j p.1 = preparedCapCore (surf k) j p.2}
        eq_offdiag_coincidence := rfl
        finite := hFin_self k j
        sign := fun p => decide (0 < manifoldTransverseSign4D P.orient
          (discCoreMap4D (capSmooth k j).disc) (discCoreMap4D (capSmooth k j).disc) p.1.1.1 p.1.2.1)
        pairInvolution := inv
        involutive := hinv
        no_fixed := hnofix
        opposite_sign := hopp
        controlled_whitney := fun p =>
          ⟨swarmW08_controlledWhitneyPairing_of_cap (preparedCapCore (surf k) j)
            ((surf k).disjoint_K.mono_left (hCapCore_sub_carr k j))
            ((hSurf_small k).mono (hCapCore_sub_carr k j)) p.1.1 (inv p).1.1⟩ }⟩
    central_core_clear := S3.central_core_clear
    foreign_core_clear := S3.foreign_core_clear
    bandStart := S3.bandStart
    bandStart_pos := S3.bandStart_pos
    bandStart_lt_half := S3.bandStart_lt_half
    band_regular_injective := S3.band_regular_injective
    band_own_clear := S3.band_own_clear
    band_foreign_clear := S3.band_foreign_clear
    private_hit_room := S3.private_hit_room
    transverse_model := fun k => (S3.pkg.lift k).model
    transverse_model_eq := fun _ => rfl
    transverse_cap_smooth := fun k j => ⟨capSmooth k j, hCapSmooth_eq k j⟩
    transverse_full_collar_clear := hSurf_full_collar }
  -- Step 5: Upgrade `Q` to `{Qv : P1APreparedStage3Output_v4 η_fill P // Qv.Q = Q ∧ SwarmCliffordModelLiftEq Qv}`!
  have hQ_bodyObs : Q.bodyObstacle_v4 = S3.pkg.bodyObstacle_v4 := rfl
  have hW_eq (k : S3.S.κ) :
      swarmLiftCliffordModel (Q.cornerChart k).chart (Q.cornerChart k).scale_four
        (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
        (swarmW08_cleanChart_body_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k))
        (swarmW08_cleanChart_puncture_clear (Q.cornerChart k).chart (S3.pkg.CC.clean k)) =
      S3.pkg.lift k := by
    rw [S3.pkg.lift_eq_canonical k]; rfl
  let res := swarmW08_upgrade_piece_to_v4_canon Q
    S3.pkg.CC.clean
    (fun k => congrArg SwarmLiftedCliffordModel.b_Sigma (hW_eq k))
    (fun k => by
      have h := hW_eq k
      exact (congr_arg_heq SwarmLiftedCliffordModel.model h))
    (fun k => by
      have h := hW_eq k
      exact congrArg (fun W => W.punctureCap.disc.framing) h)
    hPuncCollar
    hPuncForeign
    (fun k l hkl j => by rw [hCapFraming_eq_bool]; exact hCapForeignBody k l hkl (idxBool j))
    (fun k l j => by rw [hCapFraming_eq_bool]; exact hCapPunc k l (idxBool j))
    ⟨S3.whitney_transverse, S3.whitney_no_triple⟩
    hBodyForW
    hBodyOwnW
    (fun k p hp => by
      have h1 : preparedCapFraming (Q.transverseSurface k)
          (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p = capFramingBool k true p := by
        exact congrArg (fun f : C(StandardHandle, M) => f p) (hCapFraming_eq_bool k _)
      rw [h1]; exact hCapBCollar k p hp)
    capSmooth
    hCapSmooth_eq
    hCapTrans
    (fun k l j j' x y hne hHit => by
      have hneB : (k, idxBool j, x) ≠ (l, idxBool j', y) := fun h => by
        apply hne
        have hkl : k = l := congrArg Prod.fst h
        subst hkl
        have hbb : idxBool j = idxBool j' := congrArg (fun t => t.2.1) h
        have hxy : x = y := congrArg (fun t => t.2.2) h
        rw [hIdxBool_inj hbb, hxy]
      have hHit' : capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) =
          capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
        have h1 : (capSmooth k j).disc.core x = capFramingBool k (idxBool j) (x, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth k j).disc.framing _ = _
          rw [hCapSmooth_eq k j, hCapFraming_eq_bool k j]
        have h2 : (capSmooth l j').disc.core y = capFramingBool l (idxBool j') (y, ⟨0, mem_closedBall_self zero_le_one⟩) := by
          change (capSmooth l j').disc.framing _ = _
          rw [hCapSmooth_eq l j', hCapFraming_eq_bool l j']
        rw [← h1, ← h2]; exact hHit
      exact hCapCentral k l (idxBool j) (idxBool j') x y hneB hHit')
    (fun k l j j' hne => by
      rw [hQ_bodyObs]; exact hDistinctPair_raw k l j j' hne)
    (fun k j => by
      rw [hQ_bodyObs]; exact hSelfPair_raw k j)
  exact ⟨res.1, congrArg P1APreparedStage3Output_piece.S res.2.1, res.2.2⟩

/-- **Literal `P1AWhitneyCompletionHyp_v4_canon` Reduction**:
Reduces the entire Frontier #2 target `P1AWhitneyCompletionHyp_v4_canon` strictly to supplying
`(S3 : SwarmW09Stage3Package η_fill P)` (Modules 04F + 06C + 07A) with core preservation plus
`(Caps : SwarmW09TubedCapsPackage S3)` (Modules 07B / 07)! -/
theorem swarmW09_p1aWhitneyCompletionHyp_v4_canon_of_stage3_and_tubedCaps
    (hProduce :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
        (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
        ∃ (S3 : SwarmW09Stage3Package η_fill P),
          (∀ i, (S3.S.F' i).core = (A.F i).core) ∧
          (∀ i, (S3.S.G' i).core = (A.G i).core) ∧
          Nonempty (SwarmW09TubedCapsPackage S3)) :
    P1AWhitneyCompletionHyp_v4_canon := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨S3, hF, hG, ⟨Caps⟩⟩ := hProduce η_fill P A
  let res := swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps S3 Caps
  refine ⟨res.1, ?_, ?_, ⟨res.2.2⟩⟩
  · intro i
    have hS := res.2.1
    cases hS
    exact hF i
  · intro i
    have hS := res.2.1
    cases hS
    exact hG i

end MasterIntegrationBridge

#print axioms swarmW09_compose_disjoint_involution
#print axioms swarmW09_distinct_fill_of_segHomotopy
#print axioms swarmW09_self_fill_of_segHomotopy
#print axioms swarmW09_signedDistinct_of_segHomotopy
#print axioms swarmW09_signedSelf_of_segHomotopy
#print axioms swarmW09_distinctPairFill_of_disjoint_split
#print axioms swarmW09_selfPairFill_of_disjoint_split
#print axioms swarmW09_one_connected_compl_Oext
#print axioms swarmW09_exists_Oext_fillingDiscs_lf
#print axioms swarmW09_exists_G'_fillingDiscs_lf
#print axioms swarmW09_piece_bodyAndPuncture_subset_imgBall
#print axioms swarmW09_G'_fill_avoid_bodyObstacle_v4
#print axioms swarmW09_w05_cleanCharts_avoid_G'_fillingDiscs
#print axioms SwarmW07CleanCornerChart.swarmW09Shrink
#print axioms SwarmW07CleanCornerChart.swarmW09Shrink_quarterNormalForm
#print axioms SwarmW07CleanCornerChart.swarmW09Shrink_foreign_ball2
#print axioms swarmW09_exists_w07CleanCharts_avoid_fillingDiscs
#print axioms swarmW09_exists_G'_involution_and_Oext_fill_distinct
#print axioms swarmW09_exists_G'_involution_and_Oext_fill_self
#print axioms swarmW09_modelFramedTube4D_mem_closedBall2
#print axioms SwarmW09CentralPipeStep.toPrepared
#print axioms SwarmW09CentralPipeStep.framing_eq_of_norm_ge
#print axioms SwarmW09CentralPipeStep.framing_cases
#print axioms SwarmW09CentralPipeStep.range_subset
#print axioms swarmW09_pipeChain_framing_eq_of_norm_ge
#print axioms swarmW09_pipeChain_framing_cases
#print axioms SwarmW07CliffordPackage.meridianA_framing_injective
#print axioms SwarmW07CliffordPackage.meridianB_framing_injective
#print axioms swarmW09_clearances_and_central_of_cliffordPackage
#print axioms swarmW09_assemble_v4_canon_of_stage3_and_tubedCaps
#print axioms swarmW09_p1aWhitneyCompletionHyp_v4_canon_of_stage3_and_tubedCaps

end Poincare4DModern.Core
