import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedBase4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3WhitneyRadiusBudget4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Stage 4 Scale & Clearance Obstructions for Prepared Handover (Helper Lane A3)

Machine-checks the exact arithmetic and geometric obstructions in the current
`P1APreparedStage3Output` / `P1AStage4TubingAttachments_prepared` handover:

1. **Meridional-piping scale obstruction (`p1aFineStage3Radius_not_le_stage4PipingBudget_A3`)**:
   `p1aFineStage3Radius η t = δ_target t / 12`, whereas applying
   `Stage3CleanDualOutput.one_connected_compl_cores` inside `δ_target` requires
   `δ_3 ≤ chainControlRadius δ_target 5 _ = δ_target / 20`. Since `1/12 > 1/20`,
   the current Stage 3 radius cannot invoke `one_connected_compl_cores` to produce
   cap-separation Whitney discs inside `δ_target`.
2. **Zero chain headroom on transverse surfaces / contractions (`stage4TargetRadius_not_le_chain_A3`)**
   and **excessive cap-triviality radius (`stage4TargetRadius_lt_etaFill_A3`)**:
   `Q.transverse_small` and `Q.contraction_small` sit at `δ_target` with zero
   chaining margin, while `Q.caps_alg_trivial_distinct` / `Q.caps_self_trivial`
   use `η_fill`, which is strictly larger than `δ_target` everywhere.
3. **Fixed-base collar-clearance necessity (`stage4_fixedBase_requires_collar_clearance_A3`)**:
   Any Stage 4 tubing whose base chart is `W.extMap ∘ preparedThinMap ρ a` (as in
   `P1AStage4TorusAttachments_prepared`) forces the retained core of `Q.S.whitney k`
   to avoid its own `outerCollarClosedHalf` (on `OpenD2`) and every foreign
   `outerCollar l` (`l ≠ k`), neither of which is certified by `P1APreparedStage3Output`.
4. **Repaired Stage 4 scale ladder (`stage4CapSepRadius_A3`, `stage4LoopFillRadius_A3`,
   `stage4PieceRadius_A3`)**:
   Gives exact chain headroom below `δ_target` for both Stage 1–2 tubing and
   controlled meridional piping while remaining strictly finer than `p1aFineStage3Radius`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section ScaleObstructions

/-- The target grope control radius required by `Prop16_2GropePieceControl.small`
and `exists_stage4_grope_neighborhoods_noSphere`. -/
def stage4GropeTargetRadius_A3 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega)

lemma stage4GropeTargetRadius_one_lipschitz_A3 (η_fill : ControlRadius) :
    ∀ x y : HalfLine,
      |stage4GropeTargetRadius_A3 η_fill x - stage4GropeTargetRadius_A3 η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma p1aFineStage3Radius_eq_div_twelve_A3 (η_fill : ControlRadius) (t : HalfLine) :
    p1aFineStage3Radius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 12 := by
  unfold p1aFineStage3Radius
  change chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 3 (by omega) t = _
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num

/-- **Compiled Stage 4 Meridional-Piping Scale Obstruction**:
At EVERY control radius `η_fill` and EVERY point `t`, the current Stage 3 radius
`p1aFineStage3Radius η_fill` (`= δ_target / 12`) violates the `chainControlRadius δ_target 5`
(`= δ_target / 20`) scale premise required by `Stage3CleanDualOutput.one_connected_compl_cores`
to produce cap-separation Whitney discs inside `δ_target`. -/
theorem p1aFineStage3Radius_not_le_stage4PipingBudget_A3
    (η_fill : ControlRadius) (t : HalfLine) :
    ¬ p1aFineStage3Radius η_fill t ≤
      chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 5 (by omega) t := by
  rw [p1aFineStage3Radius_eq_div_twelve_A3,
    chainControlRadius_eq_div_of_one_lipschitz _
      (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t :=
    (stage4GropeTargetRadius_A3 η_fill).pos t
  norm_num
  linarith

/-- **Zero Chaining Headroom on `Q.transverse_small` / `Q.contraction_small`**:
A set certified only at `stage4GropeTargetRadius_A3 η_fill` cannot satisfy ANY
`N`-step chain budget (`N ≥ 1`) below `stage4GropeTargetRadius_A3 η_fill`. -/
theorem stage4TargetRadius_not_le_chain_A3
    (η_fill : ControlRadius) {N : ℕ} (hN : 1 ≤ N) (t : HalfLine) :
    ¬ stage4GropeTargetRadius_A3 η_fill t ≤
      chainControlRadius (stage4GropeTargetRadius_A3 η_fill) N hN t := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _
    (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t :=
    (stage4GropeTargetRadius_A3 η_fill).pos t
  have h4N : (4 : ℝ) ≤ 4 * (N : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hdiv : stage4GropeTargetRadius_A3 η_fill t / (4 * (N : ℝ)) ≤
      stage4GropeTargetRadius_A3 η_fill t / 4 :=
    div_le_div_of_nonneg_left hpos.le (by norm_num) h4N
  linarith

/-- **`Q.caps_alg_trivial_distinct` / `Q.caps_self_trivial` Scale Mismatch**:
The cap Whitney-disc radius `η_fill` in `P1APreparedStage3Output` is strictly larger
than `stage4GropeTargetRadius_A3 η_fill` (in fact by a factor exceeding `23040`) at
every point `t`. -/
theorem stage4TargetRadius_lt_etaFill_A3
    (η_fill : ControlRadius) (t : HalfLine) :
    stage4GropeTargetRadius_A3 η_fill t < η_fill t := by
  have h1 : stage4GropeTargetRadius_A3 η_fill t ≤
      gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill) t / 12 := by
    have hle := chainControlRadius_le (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) (N := 3)
      (by omega) t
    norm_num at hle
    exact hle
  have h2 : gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill) t ≤
      p1aRebasedOuterRadius η_fill t :=
    gropeHeightRaisingRadius_le_self _ t
  have h3 : p1aRebasedOuterRadius η_fill t ≤ η_fill t :=
    (chainControlRadius_le_self _ (by omega) t).trans
      ((chainControlRadius_le_self _ (by omega) t).trans
        (chainControlRadius_le_self _ (by omega) t))
  have hpos : 0 < gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill) t :=
    (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)).pos t
  linarith

theorem etaFill_not_le_stage4TargetRadius_A3
    (η_fill : ControlRadius) (t : HalfLine) :
    ¬ η_fill t ≤ stage4GropeTargetRadius_A3 η_fill t :=
  not_le_of_gt (stage4TargetRadius_lt_etaFill_A3 η_fill t)

end ScaleObstructions

section RepairedStage4ScaleLadder

/-- Target radius for cap-separation Whitney moves and individual Stage-2 pieces,
leaving 6-link chain headroom below `stage4GropeTargetRadius_A3`. -/
def stage4CapSepRadius_A3 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (stage4GropeTargetRadius_A3 η_fill) 6 (by omega)

/-- Filling radius for cap-separation Whitney loops inside `M \ obstacleW`
(4-link chain headroom below `stage4CapSepRadius_A3`). -/
def stage4LoopFillRadius_A3 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (stage4CapSepRadius_A3 η_fill) 4 (by omega)

/-- Repaired fine Stage-3 piece radius (`F'`, `G'`, `W`, `outerCollar`, `transverseSurface`,
`contraction`), leaving full 5-link meridional-piping headroom below `stage4LoopFillRadius_A3`. -/
def stage4PieceRadius_A3 (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (stage4LoopFillRadius_A3 η_fill) 5 (by omega)

lemma stage4CapSepRadius_le_target_A3 (η_fill : ControlRadius) (t : HalfLine) :
    stage4CapSepRadius_A3 η_fill t ≤ stage4GropeTargetRadius_A3 η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma stage4LoopFillRadius_le_capSep_A3 (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 η_fill t ≤ stage4CapSepRadius_A3 η_fill t :=
  chainControlRadius_le_self _ (by omega) t

lemma stage4PieceRadius_le_piping_A3 (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤
      chainControlRadius (stage4LoopFillRadius_A3 η_fill) 5 (by omega) t :=
  le_rfl

lemma stage4PieceRadius_eq_div_A3 (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t = stage4GropeTargetRadius_A3 η_fill t / 7680 := by
  unfold stage4PieceRadius_A3 stage4LoopFillRadius_A3 stage4CapSepRadius_A3
  rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega)),
    chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega)),
    chainControlRadius_eq_div_of_one_lipschitz _
      (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
  norm_num
  ring

/-- The repaired Stage-4 piece radius is strictly finer than `p1aFineStage3Radius η_fill`,
so any Stage-3 output at `stage4PieceRadius_A3` immediately weakens to `p1aFineStage3Radius`. -/
lemma stage4PieceRadius_le_fineStage3_A3 (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 η_fill t ≤ p1aFineStage3Radius η_fill t := by
  rw [stage4PieceRadius_eq_div_A3, p1aFineStage3Radius_eq_div_twelve_A3]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t :=
    (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

end RepairedStage4ScaleLadder

section FixedBaseClearanceNecessity

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aGeometricRadius η_fill) K ι}

/-- `preparedThinMap` fixes the core `v = 0` pointwise for every `(ρ, a)`. -/
lemma preparedThinMap_core_eq_A3 (ρ a : ℝ) (x : ClosedD2) :
    preparedThinMap ρ a (handleToEuc4 (x, ⟨0, mem_closedBall_zero_iff.mpr (by norm_num)⟩)) =
      handleToEuc4 (x, ⟨0, mem_closedBall_zero_iff.mpr (by norm_num)⟩) := by
  simp only [preparedThinMap, handleToEuc4, Function.comp_apply, affDisc4D, affDisc4DInv,
    thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, smul_zero,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

/-- **Compiled Collar-Clearance Necessity for Fixed-Base Stage 4 Tubing**:
Whenever `T, A, hPieces` realizes `Prop16_2GropePieceControl Q.toOG T A` using the
thinned Whitney base `F k = (Q.S.whitney k).extMap ∘ preparedThinMap (ρ k) (a k)` (as
required by `P1AStage4TorusAttachments_prepared`), the retained Whitney core outside the
punctures MUST:
1. avoid `(Q.S.outerCollar k).collarMap '' outerCollarClosedHalf` on `OpenD2`, and
2. avoid `Set.range (Q.S.outerCollar l).collarMap` for every `l ≠ k`.

Neither property is recorded in `P1APreparedStage3Output`, `CrossGeneric`, `BadCentral`,
or `BandReady`, so any fixed-base Stage 4 producer requires collar-clearance preparation
on `Q.S.whitney` as well. -/
theorem stage4_fixedBase_requires_collar_clearance_A3
    (Q : P1APreparedStage3Output η_fill P)
    (T : ∀ k : Q.toOG.κ, Stage1PuncturedTubing (Q.toOG.b_W k)
      ((Q.toOG.outerCollar k).collarMap '' outerCollarInnerOpen))
    (A : ∀ k : Q.toOG.κ, Stage2BasisAttachments (T k).stage)
    (hPieces : Prop16_2GropePieceControl Q.toOG T A)
    (ρ a : Q.S.κ → ℝ)
    (hF : ∀ k, (T k).F = (Q.S.whitney k).extMap ∘ preparedThinMap (ρ k) (a k)) :
    (∀ (k : Q.S.κ) (x : ClosedD2),
      (∀ j : Fin (T k).g, (T k).δ j ≤ ‖(x : Euc 2) - (T k).u j‖) →
      ‖(x : Euc 2)‖ < 1 →
      (Q.S.whitney k).core x ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
    (∀ (k l : Q.S.κ), k ≠ l → ∀ (x : ClosedD2),
      (∀ j : Fin (T k).g, (T k).δ j ≤ ‖(x : Euc 2) - (T k).u j‖) →
      (Q.S.whitney k).core x ∉ Set.range (Q.S.outerCollar l).collarMap) := by
  have hmem_body : ∀ (k : Q.S.κ) (x : ClosedD2),
      (∀ j : Fin (T k).g, (T k).δ j ≤ ‖(x : Euc 2) - (T k).u j‖) →
      (Q.S.whitney k).core x ∈ (A k).grope.bodyCarrier := by
    intro k x hx
    let p0 : StandardHandle := (x, ⟨0, mem_closedBall_zero_iff.mpr (by norm_num)⟩)
    have hval : (T k).F (handleToEuc4 p0) = (Q.S.whitney k).core x := by
      rw [hF k, Function.comp_apply, preparedThinMap_core_eq_A3]
      exact (Q.S.whitney k).extMap_eq p0
    have hthick : (Q.S.whitney k).core x ∈ (T k).stage.toThickened.thickening := by
      rw [(T k).stage_thickening_eq]
      exact Or.inl ⟨handleToEuc4 p0, ⟨p0, hx, rfl⟩, hval⟩
    exact Or.inl (Or.inl hthick)
  constructor
  · intro k x hx hx_lt hcol
    have hnot_bdy : (Q.S.whitney k).core x ∉ Set.range (Q.toOG.b_W k).map := by
      rintro ⟨q, hq⟩
      let p0 : StandardHandle := (x, ⟨0, mem_closedBall_zero_iff.mpr (by norm_num)⟩)
      have hval0 : (T k).F (handleToEuc4 p0) = (Q.S.whitney k).core x := by
        rw [hF k, Function.comp_apply, preparedThinMap_core_eq_A3]
        exact (Q.S.whitney k).extMap_eq p0
      have hq_ret : ∀ j : Fin (T k).g, (T k).δ j ≤ ‖(q.1.1 : Euc 2) - (T k).u j‖ := by
        intro j
        have htri : ‖(q.1.1 : Euc 2)‖ ≤ ‖(q.1.1 : Euc 2) - (T k).u j‖ + ‖(T k).u j‖ := by
          simpa using norm_add_le ((q.1.1 : Euc 2) - (T k).u j) ((T k).u j)
        rw [mem_sphere_zero_iff_norm.mp q.2] at htri
        linarith [(T k).hu_in j]
      have heqF : (T k).F (handleToEuc4 p0) = (T k).F (handleToEuc4 q.1) :=
        hval0.trans (hq.symm.trans ((T k).hF_b q).symm)
      have heqH : handleToEuc4 p0 = handleToEuc4 q.1 :=
        (T k).hF_inj ⟨p0, hx, rfl⟩ ⟨q.1, hq_ret, rfl⟩ heqF
      have heqp : p0 = q.1 := isEmbedding_handleToEuc4.injective heqH
      have hx1 : ‖(x : Euc 2)‖ = 1 := by
        have h1 : (x : Euc 2) = (q.1.1 : Euc 2) := congrArg (fun a : StandardHandle => (a.1 : Euc 2)) heqp
        rw [h1]
        exact mem_sphere_zero_iff_norm.mp q.2
      linarith
    exact Set.disjoint_left.mp (hPieces.bodyAvoidOwnExterior k)
      ⟨hmem_body k x hx, hnot_bdy⟩ hcol
  · intro k l hkl x hx hcol
    exact Set.disjoint_left.mp (hPieces.bodyAndOpenCapsAvoidForeignCollar k l hkl)
      (Or.inl (hmem_body k x hx)) hcol

end FixedBaseClearanceNecessity

#print axioms p1aFineStage3Radius_eq_div_twelve_A3
#print axioms p1aFineStage3Radius_not_le_stage4PipingBudget_A3
#print axioms stage4TargetRadius_not_le_chain_A3
#print axioms stage4TargetRadius_lt_etaFill_A3
#print axioms etaFill_not_le_stage4TargetRadius_A3
#print axioms stage4PieceRadius_le_fineStage3_A3
#print axioms stage4_fixedBase_requires_collar_clearance_A3

end Poincare4DModern.Core
