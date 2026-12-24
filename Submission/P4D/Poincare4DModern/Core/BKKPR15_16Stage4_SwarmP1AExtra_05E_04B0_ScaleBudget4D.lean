import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_01_Sub2V2Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` Module 04B0: Native Control-Radius Scale Budget
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D`)

Standalone arithmetic and control-diameter budget certification (Claude Msg 18) proving that every
piece of our BKKPR Prop. 16.2 / Fig. 16.12 boundary-torus 1-handle + L-taper + dual-sphere meridian
cap construction for `P1AExtraSub2_5_Stage2GropeResolution_V2` fits natively inside
`stage4TwoRoundEta_v4 η_fill` (`V0Round1WitnessV2` and
`SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)`):

1. **Weighted 1-Lipschitz Union Lemma (`extra05E_hasControlDiameter_union_weighted`)**:
   If `R` is 1-Lipschitz, `A ∩ B ≠ ∅`, `HasControlDiameter r R₁ A` (`R₁ ≤ c₁ R`),
   `HasControlDiameter r R₂ B` (`R₂ ≤ c₂ R`), and `c₁ + c₂ + c₁ * c₂ ≤ 1`, then
   `HasControlDiameter r R (A ∪ B)` (avoiding the wasted `4N` slack of generic chaining).
2. **Exact Arithmetic Scale Bounds (`extra05E_r1Whit_eq_twoThirds_chain3_body`,
   `extra05E_twoRoundEta_le_thousandth_chain3_body`, `extra05E_body_le_topCapRadius`,
   `extra05E_r1Cap_le_topCapRadius`)**:
   - `extra05_r1WhitRadius η_fill = (2/3) * chainControlRadius η_body 3`
     (`η_body := chainControlRadius (extra05_r2WhitRadius η_fill) 2`),
   - `stage4TwoRoundEta_v4 η_fill ≤ (1/1000) * chainControlRadius η_body 3`,
   - `stage4TwoRoundEta_v4 η_fill ≤ (1/1000) * extra05_r1WhitRadius η_fill`,
   - `η_body ≤ extra05_topCapRadius η_fill` and `extra05_r1CapRadius η_fill ≤ extra05_topCapRadius η_fill`.
3. **End-to-End `Sub2.5_V2` Geometric Diameter Certificates**:
   - `extra05E_sub25_bodyCarrier_small`: Stage-2 body (`punctured G.C x ∪ ⋃ p, fingerTube p ∪ shellTorus p`)
     fits in `η_body = chainControlRadius (extra05_r2WhitRadius η_fill) 2` (`V0Round1WitnessV2.hBody_small`),
   - `extra05E_sub25_childA_small`: L-tapered longitude top cap `childA ⊆ M_A1 / M_B1` fits in
     `extra05_r1CapRadius η_fill` (`V0Round1WitnessV2.hTop_small`),
   - `extra05E_sub25_childB_small`: meridian-tubed top cap `childB = merTube ∪ S_dual` fits in
     `extra05_r1CapRadius η_fill` (`V0Round1WitnessV2.hTop_small`),
   - `extra05E_sub25_fullBranch_small`: full Stage-2 branch `bodyCarrier ∪ openCapsCarrier` fits in
     BOTH `SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill)` AND
     `SwarmV5.swarmGuidePieceRadius η_fill` (`S2_r1.branchSmall`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter

/-! ## Section 1: Weighted 1-Lipschitz Union Control-Diameter Lemma -/

section WeightedUnionControl

/-- **Weighted 1-Lipschitz Two-Set Union Control-Diameter Lemma**:
If `R` is 1-Lipschitz on `HalfLine`, `A` and `B` intersect, `HasControlDiameter r R₁ A` with
`R₁ ≤ c₁ * R`, `HasControlDiameter r R₂ B` with `R₂ ≤ c₂ * R`, and `0 ≤ c₁`, `0 ≤ c₂`,
`c₁ + c₂ + c₁ * c₂ ≤ 1`, then `HasControlDiameter r R (A ∪ B)`. -/
theorem extra05E_hasControlDiameter_union_weighted
    {M : Type*} {r : M → HalfLine}
    {R R₁ R₂ : ControlRadius} {c₁ c₂ : ℝ}
    (hR_lip : ∀ x y : HalfLine, |R x - R y| ≤ dist x y)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hR₁ : ∀ t, R₁ t ≤ c₁ * R t) (hR₂ : ∀ t, R₂ t ≤ c₂ * R t)
    (hsum : c₁ + c₂ + c₁ * c₂ ≤ 1)
    {A B : Set M} (hA : HasControlDiameter r R₁ A) (hB : HasControlDiameter r R₂ B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r R (A ∪ B) := by
  have hc₁_le1 : c₁ ≤ 1 := by nlinarith
  have hc₂_le1 : c₂ ≤ 1 := by nlinarith
  rcases hAB with ⟨z, hzA, hzB⟩
  intro x hx y hy
  rcases hx with hxA | hxB <;> rcases hy with hyA | hyB
  · calc dist (r x) (r y) < R₁ (r x) := hA x hxA y hyA
      _ ≤ c₁ * R (r x) := hR₁ (r x)
      _ ≤ 1 * R (r x) := mul_le_mul_of_nonneg_right hc₁_le1 (R.pos (r x)).le
      _ = R (r x) := one_mul _
  · have hxz : dist (r x) (r z) < R₁ (r x) := hA x hxA z hzA
    have hzy : dist (r z) (r y) < R₂ (r z) := hB z hzB y hyB
    have hRz : R (r z) ≤ R (r x) + dist (r x) (r z) := by
      have h1 := hR_lip (r z) (r x)
      rw [dist_comm] at h1
      linarith [(abs_le.mp h1).2]
    have hR₁x : R₁ (r x) ≤ c₁ * R (r x) := hR₁ (r x)
    have hR₂z : R₂ (r z) ≤ c₂ * R (r z) := hR₂ (r z)
    have htri : dist (r x) (r y) ≤ dist (r x) (r z) + dist (r z) (r y) := dist_triangle _ _ _
    have hRx_pos : 0 < R (r x) := R.pos (r x)
    have h1 : R₂ (r z) ≤ c₂ * (R (r x) + R₁ (r x)) := by nlinarith
    have h2 : dist (r x) (r y) < R₁ (r x) + c₂ * (R (r x) + R₁ (r x)) := by linarith
    have h3 : R₁ (r x) + c₂ * (R (r x) + R₁ (r x)) ≤ (c₁ + c₂ + c₁ * c₂) * R (r x) := by nlinarith
    nlinarith
  · have hxz : dist (r x) (r z) < R₂ (r x) := hB x hxB z hzB
    have hzy : dist (r z) (r y) < R₁ (r z) := hA z hzA y hyA
    have hRz : R (r z) ≤ R (r x) + dist (r x) (r z) := by
      have h1 := hR_lip (r z) (r x)
      rw [dist_comm] at h1
      linarith [(abs_le.mp h1).2]
    have hR₂x : R₂ (r x) ≤ c₂ * R (r x) := hR₂ (r x)
    have hR₁z : R₁ (r z) ≤ c₁ * R (r z) := hR₁ (r z)
    have htri : dist (r x) (r y) ≤ dist (r x) (r z) + dist (r z) (r y) := dist_triangle _ _ _
    have hRx_pos : 0 < R (r x) := R.pos (r x)
    have h1 : R₁ (r z) ≤ c₁ * (R (r x) + R₂ (r x)) := by nlinarith
    have h2 : dist (r x) (r y) < R₂ (r x) + c₁ * (R (r x) + R₂ (r x)) := by linarith
    have h3 : R₂ (r x) + c₁ * (R (r x) + R₂ (r x)) ≤ (c₁ + c₂ + c₁ * c₂) * R (r x) := by nlinarith
    nlinarith
  · calc dist (r x) (r y) < R₂ (r x) := hB x hxB y hyB
      _ ≤ c₂ * R (r x) := hR₂ (r x)
      _ ≤ 1 * R (r x) := mul_le_mul_of_nonneg_right hc₂_le1 (R.pos (r x)).le
      _ = R (r x) := one_mul _

end WeightedUnionControl

/-! ## Section 2: Exact `Sub2.5` Scale-Ladder Arithmetic Identities & Bounds -/

section Sub25ScaleArithmetic

/-- Canonical Stage-2 body radius (`V0Round1WitnessV2.hBody_small` = `r2Whit / 8`). -/
abbrev extra05E_r1BodyRadius (η_fill : ControlRadius) : ControlRadius :=
  chainControlRadius (extra05_r2WhitRadius η_fill) 2 (by omega)

lemma extra05E_r2WhitRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine, |extra05_r2WhitRadius η_fill x - extra05_r2WhitRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma extra05E_r1BodyRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine, |extra05E_r1BodyRadius η_fill x - extra05E_r1BodyRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma extra05E_r1CapRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine, |extra05_r1CapRadius η_fill x - extra05_r1CapRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma extra05E_r1WhitRadius_one_lipschitz (η_fill : ControlRadius) :
    ∀ x y : HalfLine, |extra05_r1WhitRadius η_fill x - extra05_r1WhitRadius η_fill y| ≤ dist x y :=
  chainControlRadius_one_lipschitz _ (by omega)

lemma extra05E_r2WhitRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r2WhitRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 248832 := by
  have htop_1lip : ∀ x y : HalfLine,
      |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  unfold extra05_r2WhitRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
  norm_num; ring

lemma extra05E_r1BodyRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05E_r1BodyRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 1990656 := by
  unfold extra05E_r1BodyRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r2WhitRadius_one_lipschitz η_fill),
    extra05E_r2WhitRadius_eq_div]
  norm_num; ring

lemma extra05E_chain3_r1BodyRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / 23887872 := by
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1BodyRadius_one_lipschitz η_fill),
    extra05E_r1BodyRadius_eq_div]
  norm_num; ring

lemma extra05E_r1CapRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 2985984 := by
  unfold extra05_r1CapRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r2WhitRadius_one_lipschitz η_fill),
    extra05E_r2WhitRadius_eq_div]
  norm_num; ring

lemma extra05E_r1WhitRadius_eq_div (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t = stage4GropeTargetRadius_A3 η_fill t / 35831808 := by
  unfold extra05_r1WhitRadius
  rw [chainControlRadius_eq_div_of_one_lipschitz _ (extra05E_r1CapRadius_one_lipschitz η_fill),
    extra05E_r1CapRadius_eq_div]
  norm_num; ring

/-- Exact identity: `extra05_r1WhitRadius η_fill = (2 / 3) * chainControlRadius η_body 3`. -/
theorem extra05E_r1Whit_eq_twoThirds_chain3_body (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t =
      (2 / 3 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t := by
  rw [extra05E_r1WhitRadius_eq_div, extra05E_chain3_r1BodyRadius_eq_div]
  ring

/-- `stage4TwoRoundEta_v4 η_fill` is at most `(1 / 1000)` of `chainControlRadius η_body 3`. -/
theorem extra05E_twoRoundEta_le_thousandth_chain3_body (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      (1 / 1000 : ℝ) * chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega) t := by
  have h1 : stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t :=
    extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t
  have h2 : chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 ^ 6) := by
    have htop_1lip : ∀ x y : HalfLine,
        |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y :=
      chainControlRadius_one_lipschitz _ (by omega)
    unfold extra05_r1PreSlabRadius extra05_r1SlabClearRadius extra05_r1WhitRadius
      extra05_r1CapRadius extra05_r2WhitRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
    norm_num; ring
  rw [h2] at h1
  rw [extra05E_chain3_r1BodyRadius_eq_div]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

/-- `stage4TwoRoundEta_v4 η_fill` is at most `(1 / 1000)` of `extra05_r1WhitRadius η_fill`. -/
theorem extra05E_twoRoundEta_le_thousandth_r1Whit (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤ (1 / 1000 : ℝ) * extra05_r1WhitRadius η_fill t := by
  have h1 := extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t
  have h2 : stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t :=
    extra05_twoRoundEta_le_chain3_r1PreSlab η_fill t
  have hL6 : chainControlRadius (extra05_r1PreSlabRadius η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 ^ 6) := by
    have htop_1lip : ∀ x y : HalfLine,
        |extra05_topCapRadius η_fill x - extra05_topCapRadius η_fill y| ≤ dist x y :=
      chainControlRadius_one_lipschitz _ (by omega)
    unfold extra05_r1PreSlabRadius extra05_r1SlabClearRadius extra05_r1WhitRadius
      extra05_r1CapRadius extra05_r2WhitRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, extra05_topCapRadius_eq_div]
    norm_num; ring
  rw [hL6] at h2
  rw [extra05E_r1WhitRadius_eq_div]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

/-- `stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ stage4TwoRoundEta_v4 η_fill`. -/
lemma extra05E_capSep_twoRoundEta_le (η_fill : ControlRadius) (t : HalfLine) :
    stage4CapSepRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans
    (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le

/-- `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ stage4TwoRoundEta_v4 η_fill`. -/
lemma extra05E_piece_twoRoundEta_le (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
  stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill) t

/-- `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) ≤ stage4TwoRoundEta_v4 η_fill`. -/
lemma extra05E_loopFill_twoRoundEta_le (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ stage4TwoRoundEta_v4 η_fill t :=
  (chainControlRadius_le_self _ (by omega) t).trans (extra05E_capSep_twoRoundEta_le η_fill t)

/-- `extra05E_r1BodyRadius η_fill` (`η_body`) sits well inside `extra05_topCapRadius η_fill` (`96×` smaller!). -/
theorem extra05E_body_le_topCapRadius (η_fill : ControlRadius) (t : HalfLine) :
    extra05E_r1BodyRadius η_fill t ≤ extra05_topCapRadius η_fill t := by
  rw [extra05E_r1BodyRadius_eq_div, extra05_topCapRadius_eq_div]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

/-- `extra05_r1CapRadius η_fill` sits well inside `extra05_topCapRadius η_fill` (`144×` smaller!). -/
theorem extra05E_r1Cap_le_topCapRadius (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1CapRadius η_fill t ≤ extra05_topCapRadius η_fill t := by
  rw [extra05E_r1CapRadius_eq_div, extra05_topCapRadius_eq_div]
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  linarith

/-- `extra05_r1WhitRadius η_fill` sits `12×` below `extra05_r1CapRadius η_fill`. -/
theorem extra05E_r1Whit_eq_twelfth_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t = (1 / 12 : ℝ) * extra05_r1CapRadius η_fill t := by
  rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]
  ring

end Sub25ScaleArithmetic

/-! ## Section 3: End-to-End `Sub2.5_V2` Geometric Diameter Certificates -/

section Sub25GeometricDiameterBudgets

/-- **Stage-2 Body Control-Diameter Budget (`extra05E_sub25_bodyCarrier_small`)**:
Every punctured Stage-2 body `B ⊆ C_center ∪ ⋃ p, (T_arm p ∪ S_shell p)` where:
- `C_center` (`G.C x`) has diameter `≤ extra05_r1WhitRadius η_fill`,
- each finger-partner arm `T_arm p` (`G.C y_p`) has diameter `≤ extra05_r1WhitRadius η_fill` and
  meets `C_center`, and
- each boundary-torus 1-handle shell `S_shell p` has diameter `≤ stage4TwoRoundEta_v4 η_fill` and
  meets `T_arm p`,
unconditionally satisfies `HasControlDiameter r (chainControlRadius (extra05_r2WhitRadius η_fill) 2) B`
(`V0Round1WitnessV2.hBody_small`)! -/
theorem extra05E_sub25_bodyCarrier_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {ι_p : Type*} {C_center : Set M} {T_arm S_shell : ι_p → Set M}
    (hC : HasControlDiameter r (extra05_r1WhitRadius η_fill) C_center)
    (hT : ∀ p, HasControlDiameter r (extra05_r1WhitRadius η_fill) (T_arm p))
    (hS : ∀ p, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (S_shell p))
    (hCT : ∀ p, (C_center ∩ T_arm p).Nonempty)
    (hTS : ∀ p, (T_arm p ∩ S_shell p).Nonempty)
    {B : Set M} (hB_sub : B ⊆ C_center ∪ ⋃ p, (T_arm p ∪ S_shell p)) :
    HasControlDiameter r (extra05E_r1BodyRadius η_fill) B := by
  let R_sub : ControlRadius := chainControlRadius (extra05E_r1BodyRadius η_fill) 3 (by omega)
  have hRsub_lip : ∀ x y : HalfLine, |R_sub x - R_sub y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hC_sub : HasControlDiameter r R_sub C_center :=
    hasControlDiameter_mono_radius (fun t => by
      rw [extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t]
      linarith [R_sub.pos t]) hC
  have hArm_sub : ∀ p, HasControlDiameter r R_sub (T_arm p ∪ S_shell p) := fun p =>
    extra05E_hasControlDiameter_union_weighted hRsub_lip (c₁ := 2 / 3) (c₂ := 1 / 1000)
      (by norm_num) (by norm_num)
      (fun t => le_of_eq (extra05E_r1Whit_eq_twoThirds_chain3_body η_fill t))
      (fun t => extra05E_twoRoundEta_le_thousandth_chain3_body η_fill t)
      (by norm_num) (hT p) (hS p) (hTS p)
  have hStar : HasControlDiameter r (extra05E_r1BodyRadius η_fill)
      (C_center ∪ ⋃ p, (T_arm p ∪ S_shell p)) :=
    hasControlDiameter_star_union hC_sub hArm_sub fun p => by
      rcases hCT p with ⟨z, hzC, hzT⟩
      exact ⟨z, hzC, Or.inl hzT⟩
  exact hStar.mono hB_sub

/-- **Stage-2 Longitude Top Cap (`childA`) Control-Diameter Budget (`extra05E_sub25_childA_small`)**:
Any L-tapered longitude cap `childA ⊆ M_cap` where `M_cap` (`M_A1 l` or `M_B1 l`) has diameter
`≤ extra05_r1WhitRadius η_fill` satisfies `HasControlDiameter r (extra05_r1CapRadius η_fill) childA`
(`V0Round1WitnessV2.hTop_small`) with `12×` headroom! -/
theorem extra05E_sub25_childA_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {M_cap childA : Set M}
    (hM : HasControlDiameter r (extra05_r1WhitRadius η_fill) M_cap)
    (hSub : childA ⊆ M_cap) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) childA :=
  (hasControlDiameter_mono_radius (fun t => by
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
    linarith [(extra05_r1CapRadius η_fill).pos t]) hM).mono hSub

/-- **Stage-2 Meridian Top Cap (`childB`) Control-Diameter Budget (`extra05E_sub25_childB_small`)**:
Any meridian top cap `childB ⊆ merTube ∪ S_dual` where:
- `merTube` (around `S1.T k_y`) has diameter `≤ stage4TwoRoundEta_v4 η_fill`,
- `S_dual ⊆ C_ball ∪ M_B` with `C_ball` at `stage4TwoRoundEta_v4 η_fill`, `M_B` at
  `extra05_r1WhitRadius η_fill`, `(C_ball ∩ M_B).Nonempty`, and `(merTube ∩ S_dual).Nonempty`,
unconditionally satisfies `HasControlDiameter r (extra05_r1CapRadius η_fill) childB`
(`V0Round1WitnessV2.hTop_small`)! -/
theorem extra05E_sub25_childB_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {merTube S_dual C_ball M_B childB : Set M}
    (hMer : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) merTube)
    (hCball : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) C_ball)
    (hMB : HasControlDiameter r (extra05_r1WhitRadius η_fill) M_B)
    (hCM : (C_ball ∩ M_B).Nonempty)
    (hSdual_sub : S_dual ⊆ C_ball ∪ M_B)
    (hMerS : (merTube ∩ S_dual).Nonempty)
    (hChild_sub : childB ⊆ merTube ∪ S_dual) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) childB := by
  have hCap_lip := extra05E_r1CapRadius_one_lipschitz η_fill
  have hEta_cap : ∀ t, stage4TwoRoundEta_v4 η_fill t ≤ (1 / 12000 : ℝ) * extra05_r1CapRadius η_fill t := by
    intro t
    have h1 := extra05E_twoRoundEta_le_thousandth_r1Whit η_fill t
    rw [extra05E_r1Whit_eq_twelfth_r1Cap η_fill t] at h1
    linarith
  have hSdual_diam : HasControlDiameter r (extra05_r1CapRadius η_fill) S_dual := by
    -- Actually prove `S_dual` fits in `(1 / 6) * r1Cap`, even stronger!
    have hUnion := extra05E_hasControlDiameter_union_weighted hCap_lip
      (c₁ := 1 / 12000) (c₂ := 1 / 12) (by norm_num) (by norm_num)
      hEta_cap (fun t => le_of_eq (extra05E_r1Whit_eq_twelfth_r1Cap η_fill t)) (by norm_num)
      hCball hMB hCM
    exact hUnion.mono hSdual_sub
  -- Stronger bound for `S_dual` at `R_mid := chainControlRadius (extra05_r1CapRadius η_fill) 2` (`= r1Cap / 8`)
  -- so we can union with `merTube` cleanly:
  let R_mid : ControlRadius := chainControlRadius (extra05_r1CapRadius η_fill) 2 (by omega)
  have hRmid_eq : ∀ t, R_mid t = (1 / 8 : ℝ) * extra05_r1CapRadius η_fill t := fun t => by
    unfold R_mid
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hCap_lip]
    norm_num; ring
  have hRmid_lip : ∀ x y : HalfLine, |R_mid x - R_mid y| ≤ dist x y :=
    chainControlRadius_one_lipschitz _ (by omega)
  have hSdual_mid : HasControlDiameter r R_mid S_dual := by
    have hUnion := extra05E_hasControlDiameter_union_weighted hRmid_lip
      (c₁ := 1 / 1000) (c₂ := 2 / 3) (by norm_num) (by norm_num)
      (fun t => by
        rw [hRmid_eq t]
        have h1 := hEta_cap t
        linarith [(extra05_r1CapRadius η_fill).pos t])
      (fun t => by
        rw [hRmid_eq t, extra05E_r1Whit_eq_twelfth_r1Cap η_fill t]
        linarith [(extra05_r1CapRadius η_fill).pos t])
      (by norm_num) hCball hMB hCM
    exact hUnion.mono hSdual_sub
  clear hSdual_diam
  have hTot := extra05E_hasControlDiameter_union_weighted hCap_lip
    (c₁ := 1 / 12000) (c₂ := 1 / 8) (by norm_num) (by norm_num)
    hEta_cap (fun t => le_of_eq (hRmid_eq t)) (by norm_num)
    hMer hSdual_mid hMerS
  exact hTot.mono hChild_sub

/-- **Full Stage-2 Branch Control-Diameter Budget (`extra05E_sub25_fullBranch_small`)**:
Given a Stage-2 body `B` at `extra05E_r1BodyRadius η_fill` (`η_body`) and any indexed family of top
caps `C_top j` at `extra05_r1CapRadius η_fill` each intersecting `B`, proves that `B ∪ ⋃ j, C_top j`
simultaneously satisfies:
1. `HasControlDiameter r (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))`, and
2. `HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill)` (`S2_r1.branchSmall`)! -/
theorem extra05E_sub25_fullBranch_small
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {ι_c : Type*} {B : Set M} {C_top : ι_c → Set M}
    (hB : HasControlDiameter r (extra05E_r1BodyRadius η_fill) B)
    (hC : ∀ j, HasControlDiameter r (extra05_r1CapRadius η_fill) (C_top j))
    (hBC : ∀ j, (B ∩ C_top j).Nonempty) :
    HasControlDiameter r
      (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      (B ∪ ⋃ j, C_top j) ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) (B ∪ ⋃ j, C_top j) := by
  have hB_top : HasControlDiameter r (extra05_topCapRadius η_fill) B :=
    hasControlDiameter_mono_radius (extra05E_body_le_topCapRadius η_fill) hB
  have hC_top : ∀ j, HasControlDiameter r (extra05_topCapRadius η_fill) (C_top j) := fun j =>
    hasControlDiameter_mono_radius (extra05E_r1Cap_le_topCapRadius η_fill) (hC j)
  have hSub : HasControlDiameter r
      (SwarmV5.swarmTwoRoundBranchSubRadius (SwarmV5.swarmGuidePieceRadius η_fill))
      (B ∪ ⋃ j, C_top j) :=
    hasControlDiameter_star_union hB_top hC_top hBC
  exact ⟨hSub, hasControlDiameter_mono_radius
    (SwarmV5.swarmTwoRoundBranchSubRadius_le (SwarmV5.swarmGuidePieceRadius η_fill)) hSub⟩

end Sub25GeometricDiameterBudgets

end Poincare4DModern.Core
