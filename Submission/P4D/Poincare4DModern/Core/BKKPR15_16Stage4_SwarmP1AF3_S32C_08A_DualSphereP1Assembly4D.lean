import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04B0_ScaleBudget4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S32C_08A: Top-Down Assembly for `P₁` (`S31CSub25DualSpherePiece`)
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_08A_DualSphereP1Assembly4D`)

MSG 19+20 Assembly-Theorem-First module for our complementary `Sub2.5` `P3` (`ChildB`) slice:
decomposes `S31C_04B0.S31CSub25DualSpherePiece` (`P₁`) into three crisp, independent pieces
(`k_P1 = 3`) with ZERO `sorry` and strictly `[propext, Classical.choice, Quot.sound]`:

1. **Scale-Budget Primitive (`s32cScaledControlRadius`, `s32cSixthCapRadius`,
   `s32c_union_sixth_twelfth_r1Cap`)**:
   Combines a `(1/6) * extra05_r1CapRadius`-controlled perturbed Whitney filling disc with a
   `(1/12) * extra05_r1CapRadius` (`extra05_r1WhitRadius`) convex-ball segment homotopy collar
   inside `Set.range (sep.M_B1 k).disc.framing` via `extra05E_hasControlDiameter_union_weighted`
   (`1/6 + 1/12 + 1/72 = 19/72 ≤ 1`) to yield `extra05_r1CapRadius η_fill` with zero isotopy!
2. **Named Piece `P1b` (`S32CSub25P1b_ConvexBallPairingEngine`)**:
   - Produces the pre-threshold `(r_hit, ε_sheet)` purely from `sep.M_B1` so every parallel slice
     `swarmDiscSlice (sep.M_B1 k).disc o` (`0 < ‖o‖ < ε_sheet`) has inner transverse hits and a
     `s32cSixthCapRadius η_fill`-controlled `SwarmFilledPairing` avoiding `v0Stage4Obs Qv`;
   - Transports those pairings across any two disjoint closed Euclidean balls `B_+, B_- ⊆ B(0, 1/2)`
     on `D_sph : SmoothCap4D b_punc` into `hHit_inner`, `hHit_transv`, and `hPair` at
     `extra05_r1CapRadius η_fill`!
3. **Named Piece `P1a` (`S32CSub25P1a_LocalizedDualSphere`)**:
   Localized `V0_02B`-style dual sphere `S_fin` built with `ρ_sheet < ε_sheet` and localized
   `v0Scale1_loc χ_NS δ` fixing `A_in` identically pointwise, clearing `Z_body`, foreign `S1.T`,
   own Stage-1 tori, `.localFill`, collars, `v0AllCapBdy`, `exactNeckAndSlab`, with finite double
   points and transverse graph crossing of `S1.B.base k` across `‖v‖ ≤ 1 + 2 * ε_punc`.
4. **Named Piece `P1c` (`S32CSub25P1c_StraightenAndPuncture`)**:
   Straightens `S_fin` at `x_hit` via normal-preserving `Φ_str : SmoothEucDiffeo 4` and punctures
   `S_fin` stereographically from `swarmContractionHitPole = (1, 0, 0)` (which maps both geodesic
   contraction caps to exact convex Euclidean closed balls `B_+, B_- ⊆ B(0, 1/2)`!) to produce
   `D_sph : SmoothCap4D b_punc` plus `S32CSub25TwoBallSheetData`.
5. **Top-Down Assembly Theorems**:
   - `s32c_sub25_P1_dualSphere_of_pieces : P1a → P1b → P1c → S31CSub25DualSpherePiece` (`k_P1 = 3`)
   - `s32c_sub25_childB_of_four_pieces : P1a → P1b → P1c → S31CSub25MeridianTubePiece → Nonempty (Extra05ESub25ChildBData Body)`

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Scaled Control Radius & `(1/6 + 1/12)` Weighted Union Certificate -/

section S32CScaledRadius

/-- Constant positive multiple `c * R` of a `ControlRadius`. -/
def s32cScaledControlRadius (c : ℝ) (hc : 0 < c) (R : ControlRadius) : ControlRadius where
  toFun t := c * R t
  continuous_toFun := continuous_const.mul R.continuous_toFun
  pos t := mul_pos hc (R.pos t)

/-- Intermediate filling-perturbation radius `(1 / 6) * extra05_r1CapRadius η_fill`
(= `2 * extra05_r1WhitRadius η_fill`). -/
def s32cSixthCapRadius (η_fill : ControlRadius) : ControlRadius :=
  s32cScaledControlRadius (1 / 6 : ℝ) (by norm_num) (extra05_r1CapRadius η_fill)

lemma s32cSixthCapRadius_eq (η_fill : ControlRadius) (t : HalfLine) :
    s32cSixthCapRadius η_fill t = (1 / 6 : ℝ) * extra05_r1CapRadius η_fill t := rfl

lemma s32c_r1Whit_eq_twelfth_r1Cap (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t = (1 / 12 : ℝ) * extra05_r1CapRadius η_fill t := by
  rw [extra05E_r1WhitRadius_eq_div, extra05E_r1CapRadius_eq_div]; ring

lemma s32c_r1Whit_eq_half_sixth (η_fill : ControlRadius) (t : HalfLine) :
    extra05_r1WhitRadius η_fill t = (1 / 2 : ℝ) * s32cSixthCapRadius η_fill t := by
  rw [s32cSixthCapRadius_eq, s32c_r1Whit_eq_twelfth_r1Cap]; ring

/-- **Weighted `(1/6) + (1/12)` Union Lemma (`s32c_union_sixth_twelfth_r1Cap`)**:
The union of an intersecting `(1/6) * r1Cap`-controlled perturbed filling disc `A` and a
`(1/12) * r1Cap` (`extra05_r1WhitRadius`) segment-homotopy collar `B` fits cleanly inside
`extra05_r1CapRadius η_fill` (`1/6 + 1/12 + 1/72 = 19/72 ≤ 1`)! -/
theorem s32c_union_sixth_twelfth_r1Cap
    {M : Type*} {r : M → HalfLine} (η_fill : ControlRadius)
    {A B : Set M}
    (hA : HasControlDiameter r (s32cSixthCapRadius η_fill) A)
    (hB : HasControlDiameter r (extra05_r1WhitRadius η_fill) B)
    (hAB : (A ∩ B).Nonempty) :
    HasControlDiameter r (extra05_r1CapRadius η_fill) (A ∪ B) :=
  extra05E_hasControlDiameter_union_weighted
    (extra05E_r1CapRadius_one_lipschitz η_fill)
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
    (fun t => by rw [s32cSixthCapRadius_eq])
    (fun t => by rw [s32c_r1Whit_eq_twelfth_r1Cap])
    (by norm_num : (1 / 6 : ℝ) + 1 / 12 + 1 / 6 * (1 / 12) ≤ 1)
    hA hB hAB

end S32CScaledRadius

/-! ## Section 2: Named Sub-Pieces `P1a`, `P1b`, `P1c` (Free Radii — Zero `isDefEq` Blowup) -/

section DualSphereP1Interfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Output of `P1b` Stage 1 (`S32CSub25SheetPairingThresh`)**:
Purely `sep.M_B1`-determined thresholds `(r_hit, ε_sheet)` certifying that for EVERY nonzero
normal offset `0 < ‖o‖ < ε_sheet`, `swarmDiscSlice (sep.M_B1 k).disc o` clears `v0Stage4Obs Qv`
on `{‖u‖ ≤ 1/2 - r_hit}` and has inner transverse `η_sixth`-controlled `SwarmFilledPairing`s
against every `(sep.M_B1 m).disc.core`. -/
structure S32CSub25SheetPairingThresh
    {η η_cap η_pre2 η_sep : ControlRadius} (η_sixth : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) where
  r_hit : ℝ
  ε_sheet : ℝ
  hr_pos : 0 < r_hit
  hr_lt : r_hit < 1 / 4
  hε_pos : 0 < ε_sheet
  hε_le : ε_sheet ≤ 1 / 4
  /-- Inner slice `{‖u‖ ≤ 1/2 - r_hit}` avoids `v0Stage4Obs Qv` for all `‖o‖ < ε_sheet`. -/
  hSlice_clear_obs : ∀ (o : ClosedD2), ‖(o : Euc 2)‖ < ε_sheet →
    Disjoint (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o ''
      {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 1 / 2 - r_hit}) (v0Stage4Obs Qv)
  /-- All hits of `swarmDiscSlice (sep.M_B1 k).disc o` with `(sep.M_B1 m).disc.core` lie strictly
  inside `{‖u‖ < 1/2 - r_hit}` and `{‖v‖ < 1/2}`. -/
  hSlice_hit_inner : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    ∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 - r_hit ∧ ‖(v : Euc 2)‖ < 1 / 2
  /-- All hits of `swarmDiscSlice (sep.M_B1 k).disc o` with `(sep.M_B1 m).disc.core` are transverse. -/
  hSlice_hit_transv : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    ∀ u v : ClosedD2, SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o u = (sep.M_B1 m).disc.core v →
      IsManifoldTransverseAt 4
        (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
        (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1
  /-- `η_sixth`-controlled `SwarmFilledPairing` avoiding `v0Stage4Obs Qv` for every `m` and every
  nonzero offset `0 < ‖o‖ < ε_sheet`. -/
  hSlice_pair : ∀ (m : Qv.Q.S.κ) (o : ClosedD2), 0 < ‖(o : Euc 2)‖ → ‖(o : Euc 2)‖ < ε_sheet →
    Nonempty (SwarmV5.SwarmFilledPairing r η_sixth (v0Stage4Obs Qv)
      (SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o) (sep.M_B1 m).disc.core
      {p : ClosedD2 × ClosedD2 |
        SwarmV5.swarmDiscSlice (sep.M_B1 k).disc o p.1 = (sep.M_B1 m).disc.core p.2}
      (fun p => manifoldTransverseSign4D P.orient
        (fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (x, o.1)))
        (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))

/-- **Two-Ball Exact-Sheet Parameterization Certificate (`S32CSub25TwoBallSheetData`)**:
Records that a punctured dual sphere cap `D_sph : SmoothCap4D b_punc` agrees smoothly on two
disjoint closed Euclidean balls `B_s = closedBall (c_s s) (R_s s) ⊆ ball 0 (1/2)` with
`(swarmDiscSlice (sep.M_B1 k).disc (o_s s)) ∘ φ_s`, where `φ_s` maps `B_s` diffeomorphically onto
`closedBall 0 (1/2 - r₀)`, and has ZERO hits with any `(sep.M_B1 m).disc.core` outside
`ball (c_s true) (R_s true) ∪ ball (c_s false) (R_s false)`. -/
structure S32CSub25TwoBallSheetData
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh η_sixth Qv hLift S1 sep k)
    {b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
    (D_sph : SmoothCap4D b_punc) where
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  c_s : Bool → Euc 2
  R_s : Bool → ℝ
  hR_pos : ∀ s, 0 < R_s s
  hBall_half : ∀ s, Metric.closedBall (c_s s) (R_s s) ⊆ Metric.ball (0 : Euc 2) (1 / 2)
  hBalls_disj : Disjoint (Metric.closedBall (c_s true) (R_s true))
    (Metric.closedBall (c_s false) (R_s false))
  φ_s : Bool → Euc 2 → Euc 2
  δ_s : Bool → ℝ
  hδ_pos : ∀ s, 0 < δ_s s
  hφ_cd : ∀ s, ContDiffOn ℝ ∞ (φ_s s) (Metric.ball (c_s s) (R_s s + δ_s s))
  hφ_bij : ∀ s z, z ∈ Metric.closedBall (c_s s) (R_s s) → Function.Bijective (fderiv ℝ (φ_s s) z)
  hφ_inj : ∀ s, Set.InjOn (φ_s s) (Metric.closedBall (c_s s) (R_s s))
  hφ_image : ∀ s, φ_s s '' Metric.closedBall (c_s s) (R_s s) = Metric.closedBall (0 : Euc 2) (1 / 2 - r₀)
  hφ_image_open : ∀ s, φ_s s '' Metric.ball (c_s s) (R_s s) = Metric.ball (0 : Euc 2) (1 / 2 - r₀)
  /-- On `closedBall (c_s s) (R_s s)`, `D_sph`'s core agrees pointwise with
  `swarmDiscSlice (sep.M_B1 k).disc (o_s s) ∘ φ_s s`. -/
  hAgree_ball : ∀ s (z : Euc 2) (hz : z ∈ Metric.closedBall (c_s s) (R_s s)),
    D_sph.disc.core ⟨z, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) (hBall_half s hz))⟩ =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (φ_s s z, (o_s s).1))
  /-- Local germ agreement on each open ball `ball (c_s s) (R_s s)` for `fderiv` / transversality. -/
  hAgree_germ : ∀ s (z : Euc 2), z ∈ Metric.ball (c_s s) (R_s s) →
    discCoreMap4D D_sph.disc =ᶠ[𝓝 z]
      fun x : Euc 2 => (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (φ_s s x, (o_s s).1))
  /-- Every hit of `D_sph.disc.core` with any `(sep.M_B1 m).disc.core` lies inside one of the two
  open convex sheet balls. -/
  hHits_in_balls : ∀ (m : Qv.Q.S.κ) (z v : ClosedD2),
    D_sph.disc.core z = (sep.M_B1 m).disc.core v →
      z.1 ∈ Metric.ball (c_s true) (R_s true) ∨ z.1 ∈ Metric.ball (c_s false) (R_s false)

/-- **Output of `P1a` (`S32CSub25LocalizedSphereData`)**:
Localized `V0_02B`-style dual sphere `S_fin` with exact undistorted contraction sheets on
`{‖u‖ ≤ 1/2 - r₀}`, full obstacle clearance, finite double points, and smooth transverse graph
crossing `u = g_hit v` of `(S1.B.base k).F (S1.ρ k)` across `‖v‖ ≤ 1 + 2 * ε_punc`. -/
structure S32CSub25LocalizedSphereData
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh η_sixth Qv hLift S1 sep k) where
  S_fin : CInfFramedSphere M (stage3WhitneyObstacle P Qv.Q.S.F')
  hSfin_bij : ∀ (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 (S_fin.framing (y, v)) ∘ sphereLocalFramedMap4D S_fin y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))
  hSfin_finDP : {p : SphereS2 × SphereS2 | p.1 ≠ p.2 ∧ S_fin.core p.1 = S_fin.core p.2}.Finite
  hSfin_framing_sub : Set.range S_fin.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hSfin_disj_body : Disjoint (Set.range S_fin.framing) Z_body
  hSfin_disj_foreignStage1 : ∀ l : Qv.Q.S.κ, l ≠ k →
    Disjoint (Set.range S_fin.framing) (S1.T l).stage.toThickened.thickening
  hSfin_disj_ownTori : ∀ j : Fin (S1.C k).g,
    Disjoint (Set.range S_fin.framing) ((S1.t k).torusMap j '' modelPuncturedTorus4D)
  hSfin_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range S_fin.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hSfin_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hSfin_core_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hSfin_core_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range S_fin.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  /-- Exact undistorted contraction sheets on `{‖u‖ ≤ 1/2 - r₀}` for BOTH `s = true, false`. -/
  r₀ : ℝ
  hr₀_pos : 0 < r₀
  hr₀_le : r₀ ≤ Th.r_hit
  o_s : Bool → ClosedD2
  ho_pos : ∀ s, 0 < ‖(o_s s : Euc 2)‖
  ho_lt : ∀ s, ‖(o_s s : Euc 2)‖ < Th.ε_sheet
  hSheet_core_eq : ∀ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 - r₀ →
    S_fin.core (swarmContractionCapParam s u) =
      (sep.M_B1 k).disc.extMap (euc2ProdToEuc4 (u.1, (o_s s).1))
  hSheet_hits_only : ∀ (m : Qv.Q.S.κ) (q : SphereS2) (v : ClosedD2),
    S_fin.core q = (sep.M_B1 m).disc.core v →
      ∃ (s : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 - r₀ ∧ q = swarmContractionCapParam s u
  /-- Smooth transverse crossing of `(S1.B.base k).F (S1.ρ k)` across `‖v‖ ≤ 1 + 2 * ε_punc` around
  `x_hit` (strictly inside `A_ret°`, corresponding to a tiny stereographic disc around
  `swarmContractionHitPole = (1, 0, 0)`). -/
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ε_punc : ℝ
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  g_hit : Euc 2 → Euc 2
  hg_cd : ContDiff ℝ ∞ g_hit
  hg_0 : g_hit 0 = x_hit.1
  hg_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → ‖g_hit v - x_hit.1‖ ≤ r_str_box / 8
  /-- Smooth puncture-disc coordinates `q_v : Euc 2 → SphereS2` near `swarmContractionHitPole`:
  maps `closedBall 0 (1 + 2 * ε_punc)` onto the exact cap of `S_fin` crossing `S1.B.base k`
  as the graph `u = g_hit v`. -/
  q_v : Euc 2 → Euc 3
  hqv_cd : ContDiff ℝ ∞ q_v
  hqv_sphere : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc → ‖q_v v‖ = 1
  hqv_0 : q_v 0 = swarmContractionHitPole.1
  hqv_neck : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc → |(q_v v) 2| < 1 / 2
  hqv_x_pos : ∀ v : Euc 2, ‖v‖ ≤ 1 + 2 * ε_punc → (1 / 2 : ℝ) < (q_v v) 0
  hqv_inj : Set.InjOn q_v (Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc))
  hqv_core_eq : ∀ (v : Euc 2) (hv : ‖v‖ ≤ 1 + 2 * ε_punc),
    S_fin.core ⟨q_v v, mem_sphere_zero_iff_norm.mpr (hqv_sphere v hv)⟩ =
      (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (g_hit v, v))
  /-- Outside the punctured interior `q_v '' ball 0 (1 + ε_punc)`, `S_fin.core` completely misses
  `F '' (A_ret × closedBall 0 (1 + ε_punc))` except on the boundary circle `q_v '' sphere 0 (1 + ε_punc)`. -/
  hRet_graph_iff : ∀ (q : SphereS2) (u v : Euc 2),
    ‖u‖ ≤ 1 → (∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖) →
    ‖v‖ ≤ 1 + 2 * ε_punc →
    S_fin.core q = (S1.B.base k).F (S1.ρ k) (euc2ProdToEuc4 (u, v)) →
      u = g_hit v ∧ q.1 = q_v v
  /-- Open chart domain of `(S1.B.base k).F (S1.ρ k)` covers `A_ret × closedBall 0 (1 + 2 * ε_punc)`
  regularly and injectively. -/
  hFbase_open_dom : ∃ U_base : Set Euc4, IsOpen U_base ∧
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_base ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k)) U_base ∧
    (∀ z ∈ U_base, Function.Bijective (fderiv ℝ (chartAt Euc4 ((S1.B.base k).F (S1.ρ k) z) ∘
      (S1.B.base k).F (S1.ρ k)) z)) ∧
    Set.InjOn ((S1.B.base k).F (S1.ρ k)) U_base

/-- **Geometric Output of `P1c` (`S32CSub25PuncturedDualSphereGeom`)**:
All geometric fields of `S31CSub25PuncturedDualSphere` (everything except `hHit_inner`,
`hHit_transv`, `hPair`), paired with `S32CSub25TwoBallSheetData` so `P1b` closes the remaining
three pairing/transversality fields in one shot! -/
structure S32CSub25PuncturedDualSphereGeom
    {η η_cap η_pre2 η_sep η_sixth : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    (Th : S32CSub25SheetPairingThresh η_sixth Qv hLift S1 sep k) where
  x_hit : ClosedD2
  hx_inner : ‖(x_hit : Euc 2)‖ < 1 / 2
  hx_ret : ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖(x_hit : Euc 2) - (S1.C k).u j‖
  Φ_str : SmoothEucDiffeo 4
  hΦ_snd : ∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z
  r_str_box : ℝ
  hr_str_pos : 0 < r_str_box
  hΦ_fix_out : ∀ u v : Euc 2, u ∉ Metric.ball x_hit.1 r_str_box →
    Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)
  hBox_ret : ∀ u : Euc 2, u ∈ Metric.closedBall x_hit.1 r_str_box →
    ‖u‖ < 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j < ‖u - (S1.C k).u j‖
  ρ_punc : ℝ
  ε_punc : ℝ
  hρ_pos : 0 < ρ_punc
  hρ_lt_box : 2 * ρ_punc < r_str_box
  hε_pos : 0 < ε_punc
  hε_lt : ε_punc < 1 / 4
  hFstr_open_dom : ∃ U_ret : Set Euc4, IsOpen U_ret ∧
    euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
      Metric.closedBall (0 : Euc 2) (1 + 2 * ε_punc)) ⊆ U_ret ∧
    ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret ∧
    (∀ z ∈ U_ret, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) z) ∘
      ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)) z)) ∧
    Set.InjOn ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) U_ret
  b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hb_punc_eq : ∀ q : attachingRegion,
    b_punc.map q = ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv)
      (euc2ProdToEuc4 (x_hit.1 + ρ_punc • q.1.2.1, (1 + ε_punc) • q.1.1.1))
  D_sph : SmoothCap4D b_punc
  hOpen_disj_innerShell : Disjoint
    (D_sph.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
    (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' ({u : Euc 2 | ‖u‖ ≤ 1 ∧ ∀ j : Fin (S1.C k).g, (S1.δ k).1 j ≤ ‖u - (S1.C k).u j‖} ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})))
  hFin : D_sph.disc.doublePoints.Finite
  hFraming_sub : Set.range D_sph.disc.framing ⊆
    (Qv.Q.cornerChart k).chart.imgBall ∪ Set.range (sep.M_B1 k).disc.framing
  hFraming_disj_stage1 : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (S1.T l).stage.toThickened.thickening
  hFraming_disj_body : Disjoint (Set.range D_sph.disc.framing) Z_body
  hFraming_disj_localFill : ∀ l (j : Fin (S1.C l).g), ¬ S1.isParTorus l j →
    Disjoint (Set.range D_sph.disc.framing)
      ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
        ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}))
  hFraming_disj_collar : ∀ l : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.framing) (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hCore_clear_capBdy : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capAIdx Qv m)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map)
  hCore_clear_neckSlab : ∀ m : Qv.Q.S.κ,
    Disjoint (Set.range D_sph.disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)
  twoBall : S32CSub25TwoBallSheetData Qv hLift S1 sep k Th D_sph

/-- **Named Sub-Piece `P1a` (`S32CSub25P1a_LocalizedDualSphere`)**:
Constructs `S32CSub25LocalizedSphereData` for any `(k, Z_body, Th)`. -/
def S32CSub25P1a_LocalizedDualSphere : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv),
    SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
    ∀ (outCaps : Sub24OutwardCaps Qv hLift)
      (ownProbe : S2BOwnBaseProbe Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift),
      (∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (Z_body : Set M),
        IsClosed Z_body →
        (∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) →
        (∀ l : Qv.Q.S.κ, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ l)) →
        ∀ (k : Qv.Q.S.κ) (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k),
          Nonempty (S32CSub25LocalizedSphereData Qv hLift S1 sep Z_body k Th)

/-- **Named Sub-Piece `P1b` (`S32CSub25P1b_ConvexBallPairingEngine`)**:
1. Produces `S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k` for every `k`;
2. Given any `D_sph : SmoothCap4D b_punc` carrying `S32CSub25TwoBallSheetData`, delivers
   `hHit_inner`, `hHit_transv`, and `hPair` at `extra05_r1CapRadius η_fill`! -/
def S32CSub25P1b_ConvexBallPairingEngine : Prop :=
  (∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (k : Qv.Q.S.κ),
      Nonempty (S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k)) ∧
  (∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv)
      (outCaps : Sub24OutwardCaps Qv hLift)
      (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
      (k : Qv.Q.S.κ)
      (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k)
      {b_punc : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')}
      (D_sph : SmoothCap4D b_punc),
      S32CSub25TwoBallSheetData Qv hLift S1 sep k Th D_sph →
      (∀ m (u v : ClosedD2), D_sph.disc.core u = (sep.M_B1 m).disc.core v →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
      (∀ m (u v : ClosedD2), D_sph.disc.core u = (sep.M_B1 m).disc.core v →
        IsManifoldTransverseAt 4 (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) u.1 v.1) ∧
      (∀ m : Qv.Q.S.κ,
        Nonempty (SwarmV5.SwarmFilledPairing r (extra05_r1CapRadius η_fill) (v0Stage4Obs Qv)
          D_sph.disc.core (sep.M_B1 m).disc.core
          {p : ClosedD2 × ClosedD2 | D_sph.disc.core p.1 = (sep.M_B1 m).disc.core p.2}
          (fun p => manifoldTransverseSign4D P.orient
            (discCoreMap4D D_sph.disc) (discCoreMap4D (sep.M_B1 m).disc) p.1.1 p.2.1))))

/-- **Named Sub-Piece `P1c` (`S32CSub25P1c_StraightenAndPuncture`)**:
Straightens `S_fin` at `x_hit` via `Φ_str` and punctures `S_fin` stereographically from
`swarmContractionHitPole = (1, 0, 0)` to yield `S32CSub25PuncturedDualSphereGeom`. -/
def S32CSub25P1c_StraightenAndPuncture : Prop :=
  ∀ (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (Z_body : Set M),
    IsClosed Z_body →
    ∀ (k : Qv.Q.S.κ) (Th : S32CSub25SheetPairingThresh (s32cSixthCapRadius η_fill) Qv hLift S1 sep k),
      S32CSub25LocalizedSphereData Qv hLift S1 sep Z_body k Th →
      Nonempty (S32CSub25PuncturedDualSphereGeom Qv hLift S1 sep Z_body k Th)

end DualSphereP1Interfaces

/-! ## Section 3: Top-Down Assembly Theorems (`k_P1 = 3` and `k_ChildB = 4`) -/

section DualSphereTopDownAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Top-Down Assembly of `P₁ = S31CSub25DualSpherePiece` (`k_P1 = 3`)**:
Combines `P1a`, `P1b`, and `P1c` unconditionally into literal `S31C_04B0.S31CSub25DualSpherePiece`! -/
theorem s32c_sub25_P1_dualSphere_of_pieces
    (hP1a : S32CSub25P1a_LocalizedDualSphere)
    (hP1b : S32CSub25P1b_ConvexBallPairingEngine)
    (hP1c : S32CSub25P1c_StraightenAndPuncture) :
    S31CSub25DualSpherePiece := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hFull outCaps ownProbe S1 hS1_own sep
    Z_body hZbody_cl hZbody_exact hZbody_retBase k
  obtain ⟨Th⟩ := hP1b.1 η_fill Qv hLift outCaps S1 sep k
  obtain ⟨Loc⟩ := hP1a η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own sep
    Z_body hZbody_cl hZbody_exact hZbody_retBase k Th
  obtain ⟨Gm⟩ := hP1c η_fill Qv hLift outCaps S1 sep Z_body hZbody_cl k Th Loc
  obtain ⟨hInner, hTransv, hPair⟩ :=
    hP1b.2 η_fill Qv hLift outCaps S1 sep k Th Gm.D_sph Gm.twoBall
  exact ⟨{
    x_hit := Gm.x_hit
    hx_inner := Gm.hx_inner
    hx_ret := Gm.hx_ret
    Φ_str := Gm.Φ_str
    hΦ_snd := Gm.hΦ_snd
    r_str_box := Gm.r_str_box
    hr_str_pos := Gm.hr_str_pos
    hΦ_fix_out := Gm.hΦ_fix_out
    hBox_ret := Gm.hBox_ret
    ρ_punc := Gm.ρ_punc
    ε_punc := Gm.ε_punc
    hρ_pos := Gm.hρ_pos
    hρ_lt_box := Gm.hρ_lt_box
    hε_pos := Gm.hε_pos
    hε_lt := Gm.hε_lt
    hFstr_open_dom := Gm.hFstr_open_dom
    b_punc := Gm.b_punc
    hb_punc_eq := Gm.hb_punc_eq
    D_sph := Gm.D_sph
    hOpen_disj_innerShell := Gm.hOpen_disj_innerShell
    hFin := Gm.hFin
    hFraming_sub := Gm.hFraming_sub
    hFraming_disj_stage1 := Gm.hFraming_disj_stage1
    hFraming_disj_body := Gm.hFraming_disj_body
    hFraming_disj_localFill := Gm.hFraming_disj_localFill
    hFraming_disj_collar := Gm.hFraming_disj_collar
    hCore_clear_capBdy := Gm.hCore_clear_capBdy
    hCore_clear_neckSlab := Gm.hCore_clear_neckSlab
    hHit_inner := hInner
    hHit_transv := hTransv
    hPair := hPair
  }⟩

/-- **Top-Down `Sub2.5` `ChildB` Assembly (`s32c_sub25_childB_of_four_pieces`)**:
Plugs `s32c_sub25_P1_dualSphere_of_pieces` directly into compiled
`S31C_04B0.s31c_sub25_childB_of_pieces` to deliver literal `Extra05ESub25ChildBData Body`! -/
theorem s32c_sub25_childB_of_four_pieces
    (hP1a : S32CSub25P1a_LocalizedDualSphere)
    (hP1b : S32CSub25P1b_ConvexBallPairingEngine)
    (hP1c : S32CSub25P1c_StraightenAndPuncture)
    (hP2 : S31CSub25MeridianTubePiece)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpec Body) :
    Nonempty (Extra05ESub25ChildBData Body) :=
  s31c_sub25_childB_of_pieces
    (s32c_sub25_P1_dualSphere_of_pieces hP1a hP1b hP1c)
    hP2 Qv hLift hFull outCaps ownProbe S1 hS1_own sep G Body Spec

end DualSphereTopDownAssembly

#print axioms s32c_union_sixth_twelfth_r1Cap
#print axioms s32c_sub25_P1_dualSphere_of_pieces
#print axioms s32c_sub25_childB_of_four_pieces

end Poincare4DModern.Core
