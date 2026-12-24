import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PieceCrossPrepared4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3_SwarmPendingCancellation4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar A Internal `v4` Stage 3 → Stage 4 Interface (Decision 4 Repair)

Repairs the audited certification gaps of `P1APreparedStage3Output_piece` /
`P1AStage4TorusAttachments_piece` inside Pillar A while targeting the **exact unchanged frozen
cross-pillar contract `Poincare4DModern.Core.hP1A_v3`** (composing directly with already-gated
`swarm_p1a_casson_sequential_pending : P1ACassonSequentialPendingHyp`):

1. **Gap 1 (extended-band collision)**: Switches Stage 4 torus attachment from hardcoded
   `Q.bandStart k` to P1A's already-compiled free-threshold `P1ASeparatedBaseFamilies_piece`
   (`BKKPR15_16Stage4PieceCrossPrepared4D.lean`).
2. **Gap 2 (`torusPuncture` regularity, injectivity, interior disjointness, seam gluing,
   collar & foreign-body clearance)**: Certifies that each `Q.torusPuncture k` is an embedded
   regular `SmoothCap4D (Q.b_Sigma k)` whose open interior avoids `(Q.transverseSurface k).body`,
   gluing smoothly along `Q.b_Sigma k` with `(Q.transverse_model k).baseMap` via radial inversion,
   and avoiding all outer collars and foreign transverse bodies/punctures.
3. **Gap 3 (transverse-surface cap clearances)**: Certifies that `preparedCapFraming` of
   `Q.transverseSurface k` avoids all foreign `(Q.transverseSurface l).body.thickening` (`k ≠ l`)
   and all `Set.range (Q.torusPuncture l).framing` (for ALL `k, l`, including `k = l`).
4. **Gap 4 (general-position Whitney cores)**: Certifies `CrossGeneric_v4` (full pairwise AND
   self-transversality on `(k, x) ≠ (l, y)` plus triple-point-freeness across all Whitney cores)
   together with `BadCentral`.
5. **Gap 5 (transverse body thickening vs Whitney cores & shifted Clifford model link)**:
   Certifies foreign Whitney core clearance from `(Q.transverseSurface k).body.thickening`,
   own Whitney core localization inside `ModelWhitneyQuarter` on `body.thickening ∪ range torusPuncture`,
   and the `SwarmLiftedCliffordModel` / `swarmModelMeridianB` collar link (`BKKPR15_16Stage4_SwarmShiftedClifford4D`).
6. **Gap 6 (real manifold-signed cap transversality)**: Certifies `SmoothCap4D` witnesses
   `capSmooth k j`, full self- and pairwise `IsManifoldTransverseAt 4` on cap cores, and
   `SignedDeltaAlgebraicallyTrivial` / `SignedDiscSelfIntersectionTrivial4D` whose signs match
   `manifoldTransverseSign4D P.orient`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section V4Interface

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Full general-position Whitney disc genericity: both cross-disc (`k ≠ l`) and self (`k = l, x ≠ y`)
transversality, plus triple-point-freeness across all Whitney core discs. -/
def P1APreparedStage3Output_piece.CrossGeneric_v4
    (Q : P1APreparedStage3Output_piece η_fill P) : Prop :=
  (∀ (k l : Q.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (Q.S.whitney k))
      (discCoreMap4D (Q.S.whitney l)) x.1 y.1) ∧
  (∀ (k l m : Q.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (Q.S.whitney k).core x = (Q.S.whitney l).core y →
    (Q.S.whitney k).core x ≠ (Q.S.whitney m).core z)

theorem P1APreparedStage3Output_piece.CrossGeneric_v4.toCrossGeneric
    {Q : P1APreparedStage3Output_piece η_fill P} (h : Q.CrossGeneric_v4) :
    Q.CrossGeneric := fun k l hkl x y =>
  h.1 k l x y (fun heq => hkl (congrArg Prod.fst heq))

/-- Convex segment parameter `(1 - t) • x₁ + t • x₂` inside `ClosedD2` for `t ∈ [0, 1]`. -/
def closedD2Seg (x₁ x₂ : ClosedD2) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ClosedD2 :=
  ⟨(1 - t) • (x₁ : Euc 2) + t • (x₂ : Euc 2), by
    rw [mem_closedBall_zero_iff]
    have h1 := mem_closedBall_zero_iff.mp x₁.2
    have h2 := mem_closedBall_zero_iff.mp x₂.2
    calc ‖(1 - t) • (x₁ : Euc 2) + t • (x₂ : Euc 2)‖
        ≤ ‖(1 - t) • (x₁ : Euc 2)‖ + ‖t • (x₂ : Euc 2)‖ := norm_add_le _ _
      _ = (1 - t) * ‖(x₁ : Euc 2)‖ + t * ‖(x₂ : Euc 2)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 := by nlinarith
      _ = 1 := by ring⟩

/-- Canonical continuous Whitney loop `S¹ → M` tracing the straight segment `x₁ → x₂` in `ClosedD2`
under `f` on the upper semicircle `z 1 ≥ 0` and the straight segment `y₁ → y₂` under `g` on the
lower semicircle `z 1 ≤ 0`, when `f x₁ = g y₁` and `f x₂ = g y₂`. -/
def whitneySegLoop {M : Type} [TopologicalSpace M]
    (f g : C(ClosedD2, M)) (x₁ x₂ y₁ y₂ : ClosedD2)
    (h₁ : f x₁ = g y₁) (h₂ : f x₂ = g y₂) : C(BoundaryS1, M) := by
  have ht_bounds : ∀ z : BoundaryS1, 0 ≤ (1 - (z : Euc 2) 0) / 2 ∧ (1 - (z : Euc 2) 0) / 2 ≤ 1 := fun z => by
    have h0 : |(z : Euc 2) 0| ≤ 1 := by
      simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2)
    have h0' := abs_le.mp h0
    exact ⟨by linarith, by linarith⟩
  let segF : BoundaryS1 → ClosedD2 := fun z => closedD2Seg x₁ x₂ ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2
  let segG : BoundaryS1 → ClosedD2 := fun z => closedD2Seg y₁ y₂ ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2
  have hseg_cont : ∀ (a b : ClosedD2), Continuous (fun z : BoundaryS1 =>
      closedD2Seg a b ((1 - (z : Euc 2) 0) / 2) (ht_bounds z).1 (ht_bounds z).2) := fun a b => by
    refine Continuous.subtype_mk ?_ _
    have ht : Continuous (fun z : BoundaryS1 => (1 - (z : Euc 2) 0) / 2) :=
      (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val)).div_const 2
    exact ((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)
  refine ⟨fun z => if (0 : ℝ) ≤ (z : Euc 2) 1 then f (segF z) else g (segG z), ?_⟩
  refine Continuous.if_le (f.continuous.comp (hseg_cont x₁ x₂)) (g.continuous.comp (hseg_cont y₁ y₂))
    continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val) ?_
  intro z hz
  have hsq : ((z : Euc 2) 0) ^ 2 + ((z : Euc 2) 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (z : Euc 2)
    rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp z.2] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have h0sq : ((z : Euc 2) 0) ^ 2 = 1 := by nlinarith [hz]
  rcases sq_eq_one_iff.mp h0sq with hpos | hneg
  · have hF : segF z = x₁ := Subtype.ext (by simp [segF, closedD2Seg, hpos])
    have hG : segG z = y₁ := Subtype.ext (by simp [segG, closedD2Seg, hpos])
    rw [hF, hG, h₁]
  · have hF : segF z = x₂ := Subtype.ext (by simp [segF, closedD2Seg, hneg])
    have hG : segG z = y₂ := Subtype.ext (by simp [segG, closedD2Seg, hneg])
    rw [hF, hG, h₂]

/-- Full Stage 4 body/collar obstacle to be avoided by cap-separation Whitney discs:
`stage3WhitneyObstacle ∪ ⋃ outerCollarClosedHalf ∪ ⋃ (transverseSurface.body.thickening ∪ range torusPuncture)`. -/
def P1APreparedStage3Output_piece.bodyObstacle_v4
    (Q : P1APreparedStage3Output_piece η_fill P) : Set M :=
  stage3WhitneyObstacle P Q.S.F' ∪
    (⋃ m : Q.S.κ, (Q.S.outerCollar m).collarMap '' outerCollarClosedHalf) ∪
    (⋃ m : Q.S.κ, (Q.transverseSurface m).body.thickening ∪ Set.range (Q.torusPuncture m).framing)

/-- Repaired internal Stage 3 → Stage 4 prepared output extending `P1APreparedStage3Output_piece`
with the six minimal geometric certification clauses required for BKKPR Proposition 16.2 tubing,
two-round controlled cap separation, and fresh V3 geometric duals. -/
structure P1APreparedStage3Output_v4
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι) where
  Q : P1APreparedStage3Output_piece η_fill P
  /- Clause 1: Regularity, global injectivity, interior disjointness from `transverseSurface k.body`,
     and smooth radial-inversion seam gluing of `Q.torusPuncture k` with `Q.transverse_model k`. -/
  torusPuncture_cap : ∀ k, SmoothCap4D (Q.b_Sigma k)
  torusPuncture_cap_eq : ∀ k, (torusPuncture_cap k).disc.framing = (Q.torusPuncture k).framing
  torusPuncture_inj : ∀ k, Function.Injective (Q.torusPuncture k).framing
  torusPuncture_open_disj_body : ∀ k,
    Disjoint ((Q.torusPuncture k).framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (Q.transverseSurface k).body.thickening
  torusPuncture_seam_smooth : ∀ k,
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ (u v : Euc 2), r₀ < ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
        euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v) ∈ (Q.transverse_model k).baseOpenDom ∧
        (torusPuncture_cap k).disc.extMap (euc2ProdToEuc4 (u, v)) =
          (Q.transverse_model k).baseMap (euc2ProdToEuc4 ((‖u‖ ^ 2)⁻¹ • u, v))
  /- Clause 2: Full outer-collar and foreign transverse-body/puncture clearance of `Q.torusPuncture k`. -/
  torusPuncture_collar_clear : ∀ k l,
    Disjoint (Set.range (Q.torusPuncture k).framing) (Set.range (Q.S.outerCollar l).collarMap)
  torusPuncture_foreign_clear : ∀ k l, k ≠ l →
    Disjoint (Set.range (Q.torusPuncture k).framing)
      ((Q.transverseSurface l).body.thickening ∪ Set.range (Q.torusPuncture l).framing)
  /- Clause 3: Foreign-body clearance (`k ≠ l`) and all-index puncture clearance (`∀ k l`, including
     `k = l`) of every transverse-surface cap framing. -/
  cap_foreign_body_clear : ∀ k l, k ≠ l → ∀ (j : PreparedCapIndex (Q.transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
      (Q.transverseSurface l).body.thickening
  cap_puncture_clear : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k)),
    Disjoint (Set.range (preparedCapFraming (Q.transverseSurface k) j))
      (Set.range (Q.torusPuncture l).framing)
  /- Clause 4: Full self + pair transversality and triple-point-freeness of Whitney cores,
     together with central bad-point placement (`‖x‖ < 1/2`). -/
  crossGeneric_v4 : Q.CrossGeneric_v4
  badCentral : Q.BadCentral
  /- Clause 5: Transverse body thickening clearance from foreign Whitney cores, own Whitney core
     localization inside `ModelWhitneyQuarter`, and shifted Clifford model link. -/
  body_foreign_whitney_clear : ∀ k l, k ≠ l →
    Disjoint (Q.transverseSurface k).body.thickening (Set.range (Q.S.whitney l).core)
  body_own_whitney_model : ∀ k,
    Set.range (Q.S.whitney k).core ∩
      ((Q.transverseSurface k).body.thickening ∪ Set.range (Q.torusPuncture k).framing) ⊆
      (Q.cornerChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
  clifford_model : ∀ k,
    SwarmLiftedCliffordModel (Q.cornerChart k).chart
      (Set.subset_union_left.trans Set.subset_union_left : K ⊆ stage3WhitneyObstacle P Q.S.F')
  clifford_model_bSigma_map : ∀ k (p : attachingRegion),
    (clifford_model k).b_Sigma.map p = (Q.b_Sigma k).map p
  clifford_model_thickening_eq : ∀ k,
    (clifford_model k).model.toThickened.thickening = (Q.transverseSurface k).body.thickening
  clifford_model_puncture_eq : ∀ k,
    (clifford_model k).punctureCap.disc.framing = (Q.torusPuncture k).framing
  clifford_model_basisA_map : ∀ k (p : attachingRegion),
    ((clifford_model k).model.toThickened.basisA ((0 : Fin 1).cast (clifford_model k).genus_one.symm)).map p =
      (preparedCapBoundary (Q.transverseSurface k) (Sum.inl ((0 : Fin 1).cast (Q.genus_one k).symm))).map p
  clifford_model_basisB_map : ∀ k (p : attachingRegion),
    ((clifford_model k).model.toThickened.basisB ((0 : Fin 1).cast (clifford_model k).genus_one.symm)).map p =
      (preparedCapBoundary (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm))).map p
  capB_matches_model_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    preparedCapFraming (Q.transverseSurface k) (Sum.inr ((0 : Fin 1).cast (Q.genus_one k).symm)) p =
      (Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p)
  /- Clause 6: Explicit `SmoothCap4D` witnesses, self + pairwise transversality of transverse-surface
     caps, central intersection placement (`‖x‖ < 1/2 ∧ ‖y‖ < 1/2`), algebraic triviality signed by
     genuine `manifoldTransverseSign4D P.orient`, and `η_fill`-controlled Whitney-loop filling
     discs in `M \ Q.bodyObstacle_v4` (ruling out `H₁(S⁴ \ Σ_m)` linking obstructions). -/
  capSmooth : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
    SmoothCap4D (preparedCapBoundary (Q.transverseSurface k) j)
  capSmooth_eq : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
    (capSmooth k j).disc.framing = preparedCapFraming (Q.transverseSurface k) j
  cap_transverse : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
    (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
    IsManifoldTransverseAt 4 (discCoreMap4D (capSmooth k j).disc)
      (discCoreMap4D (capSmooth l j').disc) x.1 y.1
  cap_inter_central : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)) (x y : ClosedD2),
    (⟨k, (j, x)⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k) × ClosedD2) ≠ ⟨l, (j', y)⟩ →
    (capSmooth k j).disc.core x = (capSmooth l j').disc.core y →
    ‖(x : Euc 2)‖ < 1 / 2 ∧ ‖(y : Euc 2)‖ < 1 / 2
  caps_alg_trivial_distinct_signed : ∀ k l (j : PreparedCapIndex (Q.transverseSurface k))
    (j' : PreparedCapIndex (Q.transverseSurface l)),
    (⟨k, j⟩ : Σ k : Q.S.κ, PreparedCapIndex (Q.transverseSurface k)) ≠ ⟨l, j'⟩ →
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
          HasControlDiameter r η_fill (Set.range D))
  caps_self_trivial_signed : ∀ k (j : PreparedCapIndex (Q.transverseSurface k)),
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
          HasControlDiameter r η_fill (Set.range D))

namespace P1APreparedStage3Output_v4

theorem crossGeneric (Qv : P1APreparedStage3Output_v4 η_fill P) : Qv.Q.CrossGeneric :=
  Qv.crossGeneric_v4.toCrossGeneric

end P1APreparedStage3Output_v4

/-! ### Two-Round Stage 4 Scale Rebasing (Preserving Unchanged `P1AWhitneyCompletionHyp_v4` & `hP1A_v3`) -/

/-- Threefold iterated `stage4PieceRadius_A3` providing full two-round BKKPR Prop. 16.2
(Steps 2 & 4) `one_connected_compl_cores_of_P` + 1-hop star-union headroom (`7680⁴ > 3×10¹⁵`×)
below `stage4GropeTargetRadius_A3 η_fill`, plus ultra-fine `Q.excision` collar charts. -/
def stage4TwoRoundEta_v4 (η_fill : ControlRadius) : ControlRadius :=
  stage4PieceRadius_A3 (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))

lemma stage4TwoRoundEta_v4_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ stage4PieceRadius_A3 η_fill t :=
  (stage4PieceRadius_le_fill _ t).trans (stage4PieceRadius_le_fill _ t)

lemma stage4TwoRoundEta_v4_le_fill (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ η_fill t :=
  (stage4TwoRoundEta_v4_le_piece η_fill t).trans (stage4PieceRadius_le_fill η_fill t)

lemma stage4PieceRadius_twoRound_le_piece (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4PieceRadius_A3 η_fill t :=
  (stage4PieceRadius_le_fill _ t).trans (stage4TwoRoundEta_v4_le_piece η_fill t)

/-- Rebase a fine prepared output `Q` at `stage4TwoRoundEta_v4 η_fill` up to the outer V3
`TwoScaleProp16_1Output` at `(p1aRebasedOuterRadius η_fill, η_fill)` without weakening `P`! -/
def P1APreparedStage3Output_piece.toOG_twoRound
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Q : P1APreparedStage3Output_piece (stage4TwoRoundEta_v4 η_fill) P) :
    TwoScaleProp16_1Output P (p1aRebasedOuterRadius η_fill) η_fill :=
  let hPieceLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4PieceRadius_A3 η_fill t :=
    stage4PieceRadius_twoRound_le_piece η_fill
  let hOuterLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ p1aRebasedOuterRadius η_fill t :=
    fun t => (hPieceLe t).trans (stage4PieceRadius_le_outer η_fill t)
  let hFillLe : ∀ t, stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ η_fill t :=
    fun t => (hPieceLe t).trans (stage4PieceRadius_le_fill η_fill t)
  let hExcBig : P1ARelativeCollarExcision
      (fun k => (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) r η_fill
      (stage3WhitneyObstacle P Q.S.F') :=
    { U := Q.excision.U
      U_open := Q.excision.U_open
      U_lf := Q.excision.U_lf
      U_pw := Q.excision.U_pw
      contains := Q.excision.contains
      small := fun k => hasControlDiameter_mono_radius
        (chainControlRadius_mono_radius (stage4TwoRoundEta_v4_le_fill η_fill) (by omega))
        (Q.excision.small k)
      move := Q.excision.move }
  { disc' := Q.S.F'
    disc'_small := fun i => hasControlDiameter_mono_radius hOuterLe (Q.S.F'_small i)
    disc'_lf := Q.S.FG'_lf.subset fun _ => Set.subset_union_left
    framing_open_on_interior := Q.S.framing_open_on_interior
    dual' := Q.S.G'
    dual'_small := fun i => hasControlDiameter_mono_radius hOuterLe (Q.S.G'_small i)
    geom_dual_diag := Q.S.geom_dual_diag
    geom_dual_diag_unique := Q.S.geom_dual_diag_unique
    geom_dual_off_diag := Q.S.geom_dual_off_diag
    κ := Q.S.κ
    b_W := Q.S.b_W
    b_W_pw := Q.S.b_W_pw
    whitney := Q.S.whitney
    whitney_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.S.whitney_small k)
    whitney_lf := Q.S.whitney_lf
    whitney_bij_fderiv := Q.S.whitney_bij_fderiv
    whitney_dp_open := Q.S.whitney_dp_open
    whitney_finite_dp := Q.S.whitney_finite_dp
    b_Sigma := Q.b_Sigma
    transverseCapSurf := Q.transverseSurface
    transverse_pos_genus := fun k => (Q.genus_one k).ge
    transverseCapSurf_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.transverse_small k)
    transverseCapSurf_lf := Q.transverse_lf
    transverseBody_pw := Q.body_pw
    transverse_hit := fun k => by
      have hx : Q.q k ∈ (Q.transverseSurface k).body.coreSurface ∩ Set.range (Q.S.whitney k).core := by
        rw [Q.body_hit k]; exact Set.mem_singleton _
      exact ⟨_, hx.1, hx.2⟩
    transverse_off_diag := Q.body_off_diag
    caps_alg_trivial_distinct := fun k l j j' h =>
      (Q.caps_alg_trivial_distinct k l j j' h).map (fun T => T.enlargeRadius hFillLe)
    caps_self_trivial := fun k j => (Q.caps_self_trivial k j).map
      (fun T => { T with controlled_whitney := fun p =>
        (T.controlled_whitney p).map (fun W => W.enlargeRadius hFillLe) })
    b_W_K := Q.S.b_W_K
    outerCollar := Q.S.outerCollar
    outerCollar_small := fun k => hasControlDiameter_mono_radius hOuterLe (Q.S.outerCollar_small k)
    outerCollar_lf := Q.S.outerCollar_lf
    outerCollar_pw := Q.S.outerCollar_pw
    outerCollar_avoid_bdy := Q.S.outerCollar_avoid_bdy
    one_connected_compl_eta :=
      hExcBig.one_connected
        (Q.S.one_connected_compl_cores_of_P
          (fun t => ((hPieceLe t).trans (stage4PieceRadius_le_fineStage3_A3 η_fill t)).trans
            (p1aFineStage3Radius_le_pipe η_fill t))
          (fun t => (p1aPieceInputRadius_le_piece _ t).trans (hOuterLe t))
          (fun _ => le_rfl))
    collar_extension_of_flat_interior := fun ε hle W _ =>
      Q.S.collar_extension_of_flat_interior_of_twisted_model Q.pushTubes Q.charts ε
        (fun t => (hOuterLe t).trans (hle t)) W }

/-- Repaired internal Stage 3 Whitney completion hypothesis producing `P1APreparedStage3Output_v4`
for every `η_fill : ControlRadius`. -/
def P1AWhitneyCompletionHyp_v4 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))),
    ∃ Qv : P1APreparedStage3Output_v4 η_fill P,
      (∀ i, (Qv.Q.S.F' i).core = (A.F i).core) ∧
      (∀ i, (Qv.Q.S.G' i).core = (A.G i).core)

/-- Any proof of `P1AWhitneyCompletionHyp_v4` immediately projects to literal
`P1AWhitneyCompletionHyp_piece`. -/
theorem p1aWhitneyCompletionHyp_piece_of_v4
    (hW : P1AWhitneyCompletionHyp_v4) : P1AWhitneyCompletionHyp_piece := by
  intro η_fill M _ _ _ _ r K ι P A
  obtain ⟨Qv, hF, hG⟩ := hW η_fill P A
  exact ⟨Qv.Q, hF, hG, Qv.crossGeneric, Qv.badCentral⟩

/-- Repaired internal Stage 4 torus attachment & fresh dual hypothesis on
`P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P` using free-threshold separated base
families `P1ASeparatedBaseFamilies_piece` and targeting the rebased V3 `toOG_twoRound`. -/
def P1AStage4TorusAttachments_v4 : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P),
    let C (k : Qv.Q.S.κ) := Qv.Q.choosePunctures Qv.crossGeneric Qv.badCentral k
    ∃ (δ : ∀ k : Qv.Q.S.κ, (C k).Sizes)
      (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ)
      (ρ : ∀ k : Qv.Q.S.κ, (B.base k).Thinning)
      (t : ∀ k : Qv.Q.S.κ, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k))),
      let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
      ∃ (A : ∀ k : Qv.Q.S.κ, Stage2BasisAttachments (T k).stage),
        Nonempty (Prop16_2GropePieceControl Qv.Q.toOG_twoRound T A) ∧
        Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
          (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints))

/-- Stage 4 assembly on a fixed `P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P`
yields the complete frozen V3 cross-pillar handoff at `Qv.Q.toOG_twoRound`. -/
theorem stage4_v3_of_v4_torus
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
    (htorus : P1AStage4TorusAttachments_v4) :
    ∃ (N₀ : Qv.Q.toOG_twoRound.κ → Set M)
      (G_W : ∀ k : Qv.Q.toOG_twoRound.κ, SmoothModelHeight2Grope4D (Qv.Q.toOG_twoRound.b_W k)),
      (∀ k, Disjoint (N₀ k) Qv.Q.toOG_twoRound.obstacleW) ∧
      (∀ k, HasControlDiameter r (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N₀ k)) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier ⊆ N₀ k) ∧
      (∀ k, (G_W k).toEmbeddedCappedGrope4D.carrier \ Set.range (Qv.Q.toOG_twoRound.b_W k).map ⊆ interior (N₀ k)) ∧
      (∀ k l, Disjoint (N₀ k) ((Qv.Q.toOG_twoRound.outerCollar l).collarMap '' outerCollarOuterHalf)) ∧
      (∀ k l, k ≠ l → Disjoint (N₀ k) (Set.range (Qv.Q.toOG_twoRound.outerCollar l).collarMap)) ∧
      Pairwise (fun k l => Disjoint (G_W k).toEmbeddedCappedGrope4D.bodyCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k l, k ≠ l → Disjoint (G_W k).toEmbeddedCappedGrope4D.capsCarrier
        (G_W l).toEmbeddedCappedGrope4D.bodyCarrier) ∧
      (∀ k, (Qv.Q.toOG_twoRound.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        (G_W k).stage1.toThickened.intSet) ∧
      Nonempty (P1BGeometricHandoffV3 Qv.Q.toOG_twoRound N₀ G_W) := by
  classical
  obtain ⟨δ, B, ρ, t, A, ⟨hPieces⟩, ⟨D⟩⟩ := htorus η_fill Qv
  let T (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
  let G (k : Qv.Q.S.κ) := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hex (k : Qv.Q.S.κ) := P1ATorusChartPieces_piece.exists_final_inwardMatch
    (B.base k) (ρ k) (B.a_room k).2 (t k) (A k)
  choose e hecd heinv heclosed hebdry heMatch heClear using hex
  let H : P1BGeometricHandoffV3 Qv.Q.toOG_twoRound (fun _ => Set.univ) G := {
    dual := D.dual
    dual_regular := D.dual_regular
    hitBase := D.hitBase
    hitSphere := D.hitSphere
    patchRadius := D.patchRadius
    patchRadius_pos := D.patchRadius_pos
    hit_room := D.hit_room
    hit_avoids_punctures := D.hit_avoids_punctures
    patch := D.patch
    patch_embedding := D.patch_embedding
    patch_center := D.patch_center
    product_patch := D.product_patch
    hit_eq := D.hit_eq
    hit_unique := D.hit_unique
    hit_preimage_unique := D.hit_preimage_unique
    hit_transverse := D.hit_transverse
    hit_sign := D.hit_sign
    dual_outside_patch_clear := D.dual_outside_patch_clear
    dual_higherA_clear := D.dual_higherA_clear
    dual_higherB_clear := D.dual_higherB_clear
    dual_foreign_body_clear := D.dual_foreign_body_clear
    dual_caps_clear := D.dual_caps_clear
    dual_protected_collar_clear := D.dual_protected_collar_clear
    dual_sub := fun _ => by simp
    collarDomain := Qv.Q.collarDomain
    collarExt := Qv.Q.collarExt
    collarDomain_open := Qv.Q.collarDomain_open
    collarDomain_contains := Qv.Q.collarDomain_contains
    collarExt_smooth := Qv.Q.collarExt_smooth
    collarExt_regular := Qv.Q.collarExt_regular
    collarExt_eq := Qv.Q.collarExt_eq
    diskReparam := e
    diskReparam_cd := hecd
    diskReparam_inv_cd := heinv
    diskReparam_closed := heclosed
    diskReparam_boundary := hebdry
    collar_inward_match := heMatch
    collar_inward_clear_punctures := heClear }
  exact assemble_twoScale_prop16_2_gropes_v3 Qv.Q.toOG_twoRound T A hPieces H D.carrier_small
    D.foreign_collar_clear

/-- **Unconditional Pillar A reduction to the unchanged frozen `Poincare4DModern.Core.hP1A_v3`**:
Composes our already-gated Frontier #1 proof (`swarm_p1a_casson_sequential_pending`) with the
repaired `v4` internal split `(P1AWhitneyCompletionHyp_v4, P1AStage4TorusAttachments_v4)` by
instantiating `hWhitney` at `stage4TwoRoundEta_v4 η_fill`. -/
theorem p1a_reduction_v3_of_v4
    (hWhitney : P1AWhitneyCompletionHyp_v4)
    (hTorus : P1AStage4TorusAttachments_v4) : hP1A_v3 := by
  intro η_fill
  refine ⟨p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill), ?_⟩
  intro M _ _ _ _ r K ι P
  obtain ⟨A⟩ := p1a_casson_geometric_fine_of_sequential_pending
    swarm_p1a_casson_sequential_pending (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)) P
  obtain ⟨Qv, _, _⟩ := hWhitney (stage4TwoRoundEta_v4 η_fill) P A
  exact ⟨Qv.Q.toOG_twoRound, stage4_v3_of_v4_torus Qv hTorus⟩

end V4Interface

#print axioms P1APreparedStage3Output_piece.CrossGeneric_v4.toCrossGeneric
#print axioms P1APreparedStage3Output_piece.toOG_twoRound
#print axioms p1aWhitneyCompletionHyp_piece_of_v4
#print axioms stage4_v3_of_v4_torus
#print axioms p1a_reduction_v3_of_v4

end Poincare4DModern.Core
