import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S31C_04B0_Sub25ChildBAssembly4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SmoothSurgeryOps4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S31C_04B1: V2 Meridian-Tube Interface & Annulus-Gluing Engine
(`BKKPR15_16Stage4_SwarmP1AF3_S31C_04B1_MerTubeV2InterfaceAndSeam4D`)

Self-contained V2 interface refinement and universal 4D annulus-gluing / pairing-transport engine
for `Sub2.5` Piece 3 (`ChildB`), keeping `S31C_04B0` untouched (zero conflict with paired `S32C_08*`):

1. **V2 Interfaces & Top-Down Assembly (`k = 2`)**:
   - `S31CSub25ConcreteShellBodySpecV2`: extends `S31CSub25ConcreteShellBodySpec` with the radial
     seam drop `(α = s31cMerTubeSeamAlpha, ψ = 0, r ∈ Set.Ioc 1 (r_seam x j))`;
   - `S31CSub25PuncturedDualSphereV2`: extends `S31CSub25PuncturedDualSphere` with collar
     injectivity (`hCollar_inj`, `hCore_half_disj`) and arrival-cylinder clearance (`hArr_sub_cball`,
     `hArr_disj_obs`, `hNeck_avoid_x_hit`);
   - `S31CSub25DualSpherePieceV2` (`P₁`), `S31CSub25MeridianTubePieceV2` (`P₂`), and
     `s31c_sub25_childB_v2_of_pieces : P₁ → P₂ → ... → Nonempty (Extra05ESub25ChildBData Body)`.
2. **Normal-Fiber Orientation Flip (`s31c_smoothCap_flipNormal`)**:
   Composes `D_sph.disc.extMap` with `(u, w) ↦ (u, tgReflY2D flipW w)`, flipping the 4D orientation
   of `b_punc` to match arbitrary `(isB, sgn)` and Stage-1 seam orientation while leaving `core`,
   `discCoreMap4D`, `Set.range framing`, `OpenD2` interior, and `doublePoints` **identically equal**!
3. **Universal Annulus Attachment with `hFin` & Exact `SwarmFilledPairing` Transport
   (`s31c_attachSmoothAnnulus4D_finDP_pairing`)**:
   Glues any embedded smooth 4D meridian annulus `F_out` (`1 ≤ ‖u‖ ≤ 3/2`) onto `D_in` via
   `glueSmooth4DAlongSeamWithInner_injOn (r_in := 1/2) (ε₀ := 1/2) (ρ := 1)` and rescales by
   `u ↦ (3/2) • u`, certifying:
   - `D_out.disc.doublePoints.Finite` (zero double points on `{1/2 ≤ ‖z‖ ≤ 3/2}`!),
   - exact inner containment `{‖u‖ < 1/2}` inside `D_in.disc.core`,
   - exact transport of `hHit_inner` (`‖u‖ < 1/3 < 1/2`), `hHit_transv`, `manifoldTransverseSign4D`
     (`det ((3/2) • I₂) = 9/4 > 0`), and `SwarmFilledPairing` with **zero diameter loss**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: V2 Concrete-Shell, Dual-Sphere & Meridian-Tube Interfaces (`k = 2`) -/

section ChildBV2Interfaces

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Radial seam-drop segment `(α = s31cMerTubeSeamAlpha, ψ = 0, r ∈ (1, r_seam])` in `Euc4`. -/
def s31cMerTubeSeamDropSet (isB : Bool) (r_seam : ℝ) : Set Euc4 :=
  {z : Euc4 | ∃ (r_v : ℝ) (u : Euc 2), ‖u‖ = 1 ∧ 1 < r_v ∧ r_v ≤ r_seam ∧
    z = torusThickMap
      (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).1
      (s31cMerTubeTorusPt isB s31cMerTubeSeamAlpha 0).2 (r_v • u)}

/-- V2 concrete shell-body specification extending `S31CSub25ConcreteShellBodySpec` with clearance of
the radial seam-drop segment `s31cMerTubeSeamDropSet` down to `1⁺` at `(α_seam, 0)`. -/
structure S31CSub25ConcreteShellBodySpecV2
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    (Body : Extra05ESub25BodyData G)
    extends S31CSub25ConcreteShellBodySpec Body where
  hSeamDrop_sub_Vinj : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    s31cMerTubeSeamDropSet y.2.1.isRight (r_seam x j) ⊆ V_inj t
  hSeamDrop_disj_body : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    Disjoint
      ((S1.t t.1).torusMap t.2.1 '' s31cMerTubeSeamDropSet y.2.1.isRight (r_seam x j))
      (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv)
  hSeamDrop_disj_obs : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    let Z_obs_t : Set M :=
      stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      SwarmV5Close.v5cStage1ExtObstacle S1 x.1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
    Disjoint
      ((S1.t t.1).torusMap t.2.1 '' s31cMerTubeSeamDropSet y.2.1.isRight (r_seam x j))
      Z_obs_t
  hSeamDrop_sub_Umer : ∀ x j,
    let y := (Body.branch x).target j
    let t := s2bParBranchTorusIdx y
    (S1.t t.1).torusMap t.2.1 '' s31cMerTubeSeamDropSet y.2.1.isRight (r_seam x j) ⊆ U_mer x j

/-- V2 punctured dual sphere output extending `S31CSub25PuncturedDualSphere` with outer-collar
injectivity (feeding `glueSmooth4DAlongSeamWithInner_injOn`) and vertical arrival-cylinder
clearance at `x_hit`. -/
structure S31CSub25PuncturedDualSphereV2
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (Z_body : Set M)
    (k : Qv.Q.S.κ)
    extends S31CSub25PuncturedDualSphere Qv hLift S1 sep Z_body k where
  /-- Outer half-collar `{1/2 ≤ ‖u‖ ≤ 1, ‖w‖ ≤ 1}` of `D_sph` is embedded. -/
  hCollar_inj : Set.InjOn D_sph.disc.extMap
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  /-- Every double point of `D_sph` lies strictly inside `{‖u‖ < 1/2}` (core half-collar clean). -/
  hCore_half_disj : Disjoint
    (D_sph.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
    (D_sph.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖})
  /-- Vertical arrival cylinder around `x_hit` (`1 < ‖v‖ ≤ 1 + ε_punc`) lies in `(Qv.Q.cornerChart k).chart.imgBall`. -/
  hArr_sub_cball :
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' (Metric.closedBall x_hit.1 ρ_punc ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})) ⊆
      (Qv.Q.cornerChart k).chart.imgBall
  /-- Vertical arrival cylinder avoids all closed Stage-1, Stage-2 body, collar, localFill, and dual-core obstacles. -/
  hArr_disj_obs : Disjoint
    (((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) ''
      (euc2ProdToEuc4 '' (Metric.closedBall x_hit.1 ρ_punc ×ˢ
        {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1 + ε_punc})))
    (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
      (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
      s2bLocalFillGropeUnion S1 ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))
  /-- The straightened fiber `{u = x_hit, ‖v‖ ≤ 1 + ε_punc}` avoids own `exactNeckAndSlab Qv k`
  (automatic since `F_str (x_hit, v) = S_fin.core (q_v v)`!). -/
  hNeck_avoid_x_hit : ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_punc →
    ((S1.B.base k).F (S1.ρ k) ∘ Φ_str.toEquiv) (euc2ProdToEuc4 (x_hit.1, v)) ∉
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k

/-- **V2 Piece 1 (`S31CSub25DualSpherePieceV2`)**:
Constructs `S31CSub25PuncturedDualSphereV2` for every `k`, using `ownProbe` and `hRetNS`
(both supplied by `V0Stage1ClearV3` / `Sub24ForeignBaseProbe`). -/
def S31CSub25DualSpherePieceV2 : Prop :=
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
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (Z_body : Set M),
        IsClosed Z_body →
        (∀ m : Qv.Q.S.κ, Disjoint Z_body (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) →
        (∀ k : Qv.Q.S.κ, Disjoint Z_body (S1.B.swarmRetainedBase S1.ρ k)) →
        ∀ k : Qv.Q.S.κ, Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k)

/-- **V2 Piece 2 (`S31CSub25MeridianTubePieceV2`)**:
Builds the embedded 4D framed meridian tube from `bB` along the 4-leg torus path + seam drop +
seam crossing + straightened retained-base arc + vertical expansion into `Sph.b_punc` (with
normal-fiber orientation flip matching `(isB, sgn)`), and glues smoothly onto `Sph.D_sph` to yield
`S31CSub25SingleChildBCap Body x j`. -/
def S31CSub25MeridianTubePieceV2 : Prop :=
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
      (∀ m l : Qv.Q.S.κ, m ≠ l →
        Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m)) →
      ∀ (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
        (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
          (extra05E_sub25_initCap sep) P.orient
          (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
        (Body : Extra05ESub25BodyData G),
        S31CSub25ConcreteShellBodySpecV2 Body →
        ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
          (j : Fin (Body.branch x).genus),
          let k_y := (s2bParBranchTorusIdx ((Body.branch x).target j)).1
          S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep
            (⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv) k_y →
          Nonempty (S31CSub25SingleChildBCap Body x j)

/-- **Top-Down V2 `Sub2.5` `ChildB` Assembly Theorem (`s31c_sub25_childB_v2_of_pieces`, `k = 2`)**:
Assembles literal `Extra05ESub25ChildBData Body` from `P₁ : S31CSub25DualSpherePieceV2` and
`P₂ : S31CSub25MeridianTubePieceV2`. -/
theorem s31c_sub25_childB_v2_of_pieces
    (hP1 : S31CSub25DualSpherePieceV2)
    (hP2 : S31CSub25MeridianTubePieceV2)
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_own : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe)
    (hRetNS : ∀ m l : Qv.Q.S.κ, m ≠ l →
      Disjoint (S1.B.swarmRetainedBase S1.ρ l) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m))
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : S31CSub25ConcreteShellBodySpecV2 Body) :
    Nonempty (Extra05ESub25ChildBData Body) := by
  classical
  let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hSph_ex : ∀ k : Qv.Q.S.κ, Nonempty (S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) :=
    hP1 η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS sep Z_body
      Spec.hBody_union_cl Spec.hBody_clear_exact Spec.hBody_disj_retBase
  let Sph : ∀ k : Qv.Q.S.κ, S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k :=
    fun k => Classical.choice (hSph_ex k)
  have hCap_ex : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
      (j : Fin (Body.branch x).genus),
      Nonempty (S31CSub25SingleChildBCap Body x j) := fun x j =>
    hP2 η_fill Qv hLift hFull outCaps ownProbe S1 hS1_own hRetNS sep G Body Spec x j
      (Sph (s2bParBranchTorusIdx ((Body.branch x).target j)).1)
  let Cap : ∀ x (j : Fin (Body.branch x).genus), S31CSub25SingleChildBCap Body x j :=
    fun x j => Classical.choice (hCap_ex x j)
  exact ⟨{
    CB := fun x j => (Cap x j).CB
    hFin := fun x j => (Cap x j).hFin
    hOpen_disj_stage1 := fun x j => (Cap x j).hOpen_disj_stage1
    hOpen_disj_body := fun x j => (Cap x j).hOpen_disj_body
    hOpen_disj_ext := fun x j => (Cap x j).hOpen_disj_ext
    hInner_clear_capBdy := fun x j => (Cap x j).hInner_clear_capBdy
    hClear_neckSlab := fun x j => (Cap x j).hClear_neckSlab
    m_dual := fun x j => (s2bParBranchTorusIdx ((Body.branch x).target j)).1
    merTube := fun x j => (Cap x j).merTube
    S_dual := fun x j => (Cap x j).S_dual
    C_ball := fun x j => (Qv.Q.cornerChart (s2bParBranchTorusIdx ((Body.branch x).target j)).1).chart.imgBall
    hMer_small := fun x j => (Cap x j).hMer_small
    hCball_small := fun x j => (s31c_sub25_cball_props Qv sep _).1
    hCM := fun x j => (s31c_sub25_cball_props Qv sep _).2
    hSdual_sub := fun x j => (Cap x j).hSdual_sub
    hMerS := fun x j => (Cap x j).hMerS
    hSub_merS := fun x j => (Cap x j).hSub_merS
    hHit_inner := fun x j => (Cap x j).hHit_inner
    hHit_transv := fun x j => (Cap x j).hHit_transv
    hPair := fun x j => (Cap x j).hPair
  }⟩

end ChildBV2Interfaces

/-! ## Section 2: Normal-Fiber Orientation Flip on `SmoothCap4D` -/

section NormalFiberFlip

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Linear 4D normal-fiber flip `(u, w) ↦ (u, tgReflY2D b_refl w)` (`true` = id, `false` = reflect `w 1`). -/
def s31cFlipNormal4D (b_refl : Bool) : Euc4 →L[ℝ] Euc4 :=
  euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((tgReflY2D b_refl).comp euc4SndCLM))

lemma s31cFlipNormal4D_apply (b_refl : Bool) (u w : Euc 2) :
    s31cFlipNormal4D b_refl (euc2ProdToEuc4 (u, w)) = euc2ProdToEuc4 (u, tgReflY2D b_refl w) := by
  simp only [s31cFlipNormal4D, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).1,
    tgReflY2D b_refl (euc4ToEuc2Prod (euc2ProdToEuc4 (u, w))).2) = _
  rw [euc4ToEuc2Prod_euc2ProdToEuc4]

lemma s31cFlipNormal4D_invol (b_refl : Bool) (z : Euc4) :
    s31cFlipNormal4D b_refl (s31cFlipNormal4D b_refl z) = z := by
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z, s31cFlipNormal4D_apply, s31cFlipNormal4D_apply, tgReflY2D_invol]

lemma s31cFlipNormal4D_bijective (b_refl : Bool) :
    Function.Bijective (s31cFlipNormal4D b_refl) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨s31cFlipNormal4D b_refl, s31cFlipNormal4D_invol b_refl, s31cFlipNormal4D_invol b_refl⟩

/-- Handle-level normal-fiber flip `(u, w) ↦ (u, tgReflY2D b_refl w)` on `StandardHandle`. -/
def s31cFlipHandle (b_refl : Bool) (p : StandardHandle) : StandardHandle :=
  (p.1, ⟨tgReflY2D b_refl p.2.1, by rw [mem_closedBall_zero_iff, tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp p.2.2⟩)

lemma s31cFlipHandle_invol (b_refl : Bool) (p : StandardHandle) :
    s31cFlipHandle b_refl (s31cFlipHandle b_refl p) = p := by
  ext
  · rfl
  · exact congrArg (fun v : Euc 2 => v _) (tgReflY2D_invol b_refl p.2.1)

lemma s31cFlipHandle_continuous (b_refl : Bool) : Continuous (s31cFlipHandle b_refl) :=
  continuous_fst.prodMk (Continuous.subtype_mk
    ((tgReflY2D b_refl).continuous.comp (continuous_subtype_val.comp continuous_snd)) _)

/-- Attaching-region normal-fiber flip. -/
def s31cFlipAtt (b_refl : Bool) (q : attachingRegion) : attachingRegion :=
  ⟨s31cFlipHandle b_refl q.1, q.2⟩

lemma s31cFlipAtt_invol (b_refl : Bool) (q : attachingRegion) :
    s31cFlipAtt b_refl (s31cFlipAtt b_refl q) = q :=
  Subtype.ext (s31cFlipHandle_invol b_refl q.1)

lemma s31cFlipAtt_continuous (b_refl : Bool) : Continuous (s31cFlipAtt b_refl) :=
  Continuous.subtype_mk ((s31cFlipHandle_continuous b_refl).comp continuous_subtype_val) _

/-- Normal-flipped `FramedDiskBoundary`: `b'.map (u, w) = b.map (u, tgReflY2D b_refl w)`. -/
def s31cFramedDiskBoundaryFlip (b : FramedDiskBoundary M K) (b_refl : Bool) : FramedDiskBoundary M K where
  map := fun q => b.map (s31cFlipAtt b_refl q)
  isEmbedding := by
    have hEmb : Topology.IsEmbedding (s31cFlipAtt b_refl) :=
      (Homeomorph.mk
        ⟨s31cFlipAtt b_refl, s31cFlipAtt b_refl, s31cFlipAtt_invol b_refl, s31cFlipAtt_invol b_refl⟩
        (s31cFlipAtt_continuous b_refl) (s31cFlipAtt_continuous b_refl)).isEmbedding
    exact b.isEmbedding.comp hEmb
  disjoint_obstacle := b.disjoint_obstacle.mono_left (by rintro _ ⟨q, rfl⟩; exact ⟨s31cFlipAtt b_refl q, rfl⟩)

/-- **Normal-Fiber Flip on `SmoothCap4D` (`s31c_smoothCap_flipNormal`)**:
Flips the 4D normal fiber `(u, w) ↦ (u, tgReflY2D b_refl w)` while preserving `core`,
`discCoreMap4D`, `Set.range framing`, open interior, `doublePoints`, and outer-collar injectivity
**identically**! -/
def s31c_smoothCap_flipNormal {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    SmoothCap4D (s31cFramedDiskBoundaryFlip b b_refl) where
  disc :=
    { framing := ⟨fun p => D.disc.framing (s31cFlipHandle b_refl p),
        D.disc.framing.continuous.comp (s31cFlipHandle_continuous b_refl)⟩
      agrees_boundary := fun q => D.disc.agrees_boundary (s31cFlipAtt b_refl q)
      disjoint_K := D.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨s31cFlipHandle b_refl p, rfl⟩)
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ := D.disc.locally_injective (s31cFlipHandle b_refl p)
        refine ⟨(s31cFlipHandle b_refl) ⁻¹' U, (s31cFlipHandle_continuous b_refl).continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
        intro a ha b' hb hEq
        have hfl : s31cFlipHandle b_refl a = s31cFlipHandle b_refl b' := hU_inj ha hb hEq
        simpa [s31cFlipHandle_invol] using congrArg (s31cFlipHandle b_refl) hfl
      extMap := D.disc.extMap ∘ s31cFlipNormal4D b_refl
      contMDiff_extMap := D.disc.contMDiff_extMap.comp (s31cFlipNormal4D b_refl).contDiff.contMDiff
      extMap_eq := fun p => by
        change D.disc.extMap (s31cFlipNormal4D b_refl (handleToEuc4 p)) = D.disc.framing (s31cFlipHandle b_refl p)
        rw [← D.disc.extMap_eq]
        exact congrArg D.disc.extMap (s31cFlipNormal4D_apply b_refl p.1.1 p.2.1) }
  bij_fderiv := fun p => by
    let z := handleToEuc4 p
    let p' := s31cFlipHandle b_refl p
    have hz : s31cFlipNormal4D b_refl z = handleToEuc4 p' := s31cFlipNormal4D_apply b_refl p.1.1 p.2.1
    have hdiff1 : DifferentiableAt ℝ (chartAt Euc4 (D.disc.extMap (handleToEuc4 p')) ∘ D.disc.extMap) (handleToEuc4 p') := by
      have hcd := D.disc.contMDiff_extMap.contMDiffAt (x := handleToEuc4 p')
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
          (chartAt Euc4 (D.disc.extMap (handleToEuc4 p'))) (D.disc.extMap (handleToEuc4 p')) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (D.disc.extMap (s31cFlipNormal4D b_refl z)) ∘
      D.disc.extMap) ∘ s31cFlipNormal4D b_refl) z)
    rw [fderiv_comp z (hz ▸ hdiff1) (s31cFlipNormal4D b_refl).differentiableAt,
      (s31cFlipNormal4D b_refl).fderiv, hz]
    exact (D.bij_fderiv p').comp (s31cFlipNormal4D_bijective b_refl)
  open_disj_bdy := by
    refine D.open_disj_bdy.mono ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨s31cFlipHandle b_refl p, hp, rfl⟩
    · rintro _ ⟨q, rfl⟩; exact ⟨s31cFlipAtt b_refl q, rfl⟩

lemma s31c_smoothCap_flipNormal_core_eq {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    (s31c_smoothCap_flipNormal D b_refl).disc.core = D.disc.core := by
  ext u
  change D.disc.framing (s31cFlipHandle b_refl (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
    D.disc.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  congr 1; ext
  · rfl
  · exact congrArg (fun v : Euc 2 => v _) (map_zero (tgReflY2D b_refl))

lemma s31c_smoothCap_flipNormal_discCoreMap4D_eq {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    discCoreMap4D (s31c_smoothCap_flipNormal D b_refl).disc = discCoreMap4D D.disc := by
  funext u
  change D.disc.extMap (s31cFlipNormal4D b_refl (euc2ProdToEuc4 (u, 0))) = D.disc.extMap (euc2ProdToEuc4 (u, 0))
  rw [s31cFlipNormal4D_apply, map_zero]

lemma s31c_smoothCap_flipNormal_range_eq {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    Set.range (s31c_smoothCap_flipNormal D b_refl).disc.framing = Set.range D.disc.framing := by
  ext x; constructor
  · rintro ⟨p, rfl⟩; exact ⟨s31cFlipHandle b_refl p, rfl⟩
  · rintro ⟨p, rfl⟩; exact ⟨s31cFlipHandle b_refl p, by simp [s31c_smoothCap_flipNormal, s31cFlipHandle_invol]⟩

lemma s31c_smoothCap_flipNormal_open_eq {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    (s31c_smoothCap_flipNormal D b_refl).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} =
      D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
  ext x; constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨s31cFlipHandle b_refl p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨s31cFlipHandle b_refl p, hp, by simp [s31c_smoothCap_flipNormal, s31cFlipHandle_invol]⟩

lemma s31c_smoothCap_flipNormal_doublePoints_eq {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool) :
    (s31c_smoothCap_flipNormal D b_refl).disc.doublePoints = D.disc.doublePoints := by
  ext ⟨u, v⟩
  change (u ≠ v ∧ (s31c_smoothCap_flipNormal D b_refl).disc.core u =
      (s31c_smoothCap_flipNormal D b_refl).disc.core v) ↔
    (u ≠ v ∧ D.disc.core u = D.disc.core v)
  rw [s31c_smoothCap_flipNormal_core_eq]

lemma s31c_smoothCap_flipNormal_collar_inj {b : FramedDiskBoundary M K} (D : SmoothCap4D b) (b_refl : Bool)
    (hInj : Set.InjOn D.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) :
    Set.InjOn (s31c_smoothCap_flipNormal D b_refl).disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hmem : ∀ z, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 1 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      s31cFlipNormal4D b_refl z ∈ {w : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ 1} := fun z h1 h2 h3 => by
    have hfl : s31cFlipNormal4D b_refl z =
        euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, tgReflY2D b_refl (euc4ToEuc2Prod z).2) := by
      conv_lhs => rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
      exact s31cFlipNormal4D_apply b_refl _ _
    rw [hfl]
    refine ⟨?_, ?_, ?_⟩ <;> simp only [euc4ToEuc2Prod_euc2ProdToEuc4]
    · exact h1
    · exact h2
    · rwa [tgReflY2D_norm]
  have hflEq : s31cFlipNormal4D b_refl z₁ = s31cFlipNormal4D b_refl z₂ :=
    hInj (hmem z₁ hz₁.1 hz₁.2.1 hz₁.2.2) (hmem z₂ hz₂.1 hz₂.2.1 hz₂.2.2) hEq
  exact (s31cFlipNormal4D_bijective b_refl).1 hflEq

end NormalFiberFlip

/-! ## Section 3: Universal Annulus Gluing with `hFin` & Exact `SwarmFilledPairing` Transport -/

section AnnulusGluingWithPairing

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M}

/-- Exact linear-scaling transport of `SwarmFilledPairing` across `u ↦ (3/2) • u` (when ALL hits of
`f_out` with `g` lie strictly inside `{‖u‖ < 1/2}` where `f_out u = f_in ((3/2) • u)`!). -/
theorem s31c_transport_filledPairing_scale32
    {η : ControlRadius} {Z : Set M}
    (orient : SmoothOrientation4D M)
    {b_in b_out b_g : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in) (D_out : SmoothCap4D b_out) (D_g : SmoothCap4D b_g)
    (hAgree_half : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2),
      D_out.disc.core u = D_in.disc.core ⟨(3 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        linarith⟩)
    (hAgree_germ : ∀ u : Euc 2, ‖u‖ < 1 / 2 →
      discCoreMap4D D_out.disc =ᶠ[𝓝 u] fun x : Euc 2 => discCoreMap4D D_in.disc ((3 / 2 : ℝ) • x))
    (hHit_in_inner : ∀ u v : ClosedD2, D_in.disc.core u = D_g.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2)
    (hHit_out_half : ∀ u v : ClosedD2, D_out.disc.core u = D_g.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2)
    (hTransv_in : ∀ u v : ClosedD2, D_in.disc.core u = D_g.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_in.disc) (discCoreMap4D D_g.disc) u.1 v.1)
    (pair_in : SwarmV5.SwarmFilledPairing r η Z D_in.disc.core D_g.disc.core
      {p : ClosedD2 × ClosedD2 | D_in.disc.core p.1 = D_g.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D_in.disc) (discCoreMap4D D_g.disc) p.1.1 p.2.1)) :
    (∀ u v : ClosedD2, D_out.disc.core u = D_g.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2) ∧
    (∀ u v : ClosedD2, D_out.disc.core u = D_g.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_out.disc) (discCoreMap4D D_g.disc) u.1 v.1) ∧
    Nonempty (SwarmV5.SwarmFilledPairing r η Z D_out.disc.core D_g.disc.core
      {p : ClosedD2 × ClosedD2 | D_out.disc.core p.1 = D_g.disc.core p.2}
      (fun p => manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_g.disc) p.1.1 p.2.1)) := by
  classical
  let mk32 : ∀ (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 → ClosedD2 := fun u hu =>
    ⟨(3 / 2 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      linarith⟩
  let mk23 : ∀ (u : ClosedD2), ClosedD2 := fun u =>
    ⟨(2 / 3 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]
      linarith [mem_closedBall_zero_iff.mp u.2]⟩
  have hmk23_norm : ∀ u : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 → ‖(mk23 u : Euc 2)‖ < 1 / 2 := fun u hu => by
    change ‖(2 / 3 : ℝ) • u.1‖ < 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]; linarith
  have hHit_inner : ∀ u v : ClosedD2, D_out.disc.core u = D_g.disc.core v →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ ‖(v : Euc 2)‖ < 1 / 2 := fun u v hEq => by
    have hu := hHit_out_half u v hEq
    rw [hAgree_half u hu.le] at hEq
    exact ⟨hu, (hHit_in_inner (mk32 u hu.le) v hEq).2⟩
  -- Linear map `L32 = (3/2) • id : Euc 2 →L[ℝ] Euc 2` has bijective `fderiv` and positive determinant `9/4`.
  let L32 : Euc 2 →L[ℝ] Euc 2 := (3 / 2 : ℝ) • ContinuousLinearMap.id ℝ (Euc 2)
  have hL32_apply : ∀ x : Euc 2, L32 x = (3 / 2 : ℝ) • x := fun _ => rfl
  have hL32_bij : Function.Bijective L32 := by
    refine ⟨fun x y hxy => ?_, fun y => ⟨(2 / 3 : ℝ) • y, by
      simp [L32, smul_smul]⟩⟩
    have := congrArg ((2 / 3 : ℝ) • ·) hxy
    simpa [L32, smul_smul] using this
  have hL32_det : LinearMap.det L32.toLinearMap = 9 / 4 := by
    have hEq : L32.toLinearMap = (3 / 2 : ℝ) • LinearMap.id := rfl
    rw [hEq, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
    norm_num
  have hCoreIn_diff : ∀ x : Euc 2, DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_in.disc x) ∘ discCoreMap4D D_in.disc) x := fun x => by
    have hcd : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D D_in.disc) x :=
      D_in.disc.contMDiff_extMap.contMDiffAt.comp x
        (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (discCoreMap4D D_in.disc x)) (discCoreMap4D D_in.disc x) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
    exact (contMDiffAt_iff_contDiffAt.mp (hch.comp x hcd)).differentiableAt (by simp)
  have hTransv_out : ∀ u v : ClosedD2, D_out.disc.core u = D_g.disc.core v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_out.disc) (discCoreMap4D D_g.disc) u.1 v.1 := fun u v hEq => by
    have hu := hHit_out_half u v hEq
    have hEq_in : D_in.disc.core (mk32 u hu.le) = D_g.disc.core v := by rwa [← hAgree_half u hu.le]
    have hTr := hTransv_in (mk32 u hu.le) v hEq_in
    have hpt : discCoreMap4D D_out.disc u.1 = discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1) := by
      have := hAgree_germ u.1 hu; exact this.self_of_nhds
    -- Compare `fderiv` via germ equality `discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D D_in.disc ∘ L32`:
    unfold IsManifoldTransverseAt at hTr ⊢
    rw [hpt]
    have hfd_eq : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_out.disc) u.1 =
        (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_in.disc) ((3 / 2 : ℝ) • u.1)).comp L32 := by
      have hev : (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_out.disc) =ᶠ[𝓝 u.1]
          (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_in.disc) ∘ L32 :=
        (hAgree_germ u.1 hu).fun_comp _
      rw [hev.fderiv_eq,
        fderiv_comp u.1 (show DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘
          discCoreMap4D D_in.disc) (L32 u.1) from hCoreIn_diff ((3 / 2 : ℝ) • u.1)) L32.differentiableAt,
        L32.fderiv]
      rfl
    have hrange : LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_out.disc) u.1).toLinearMap =
        LinearMap.range (fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc ((3 / 2 : ℝ) • u.1)) ∘ discCoreMap4D D_in.disc) ((3 / 2 : ℝ) • u.1)).toLinearMap := by
      rw [hfd_eq]
      change LinearMap.range ((fderiv ℝ _ _).toLinearMap.comp L32.toLinearMap) = _
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hL32_bij.2)]
    intro hEq'
    have hTr' := hTr hEq'
    change LinearMap.range (fderiv ℝ _ _).toLinearMap ⊔ LinearMap.range (fderiv ℝ _ _).toLinearMap = ⊤ at hTr' ⊢
    rwa [hrange]
  have hSign_eq : ∀ u v : ClosedD2, ‖(u : Euc 2)‖ < 1 / 2 →
      manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_g.disc) u.1 v.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_in.disc) (discCoreMap4D D_g.disc) ((3 / 2 : ℝ) • u.1) v.1 := fun u v hu => by
    have hgerm := hAgree_germ u.1 hu
    have hpt : discCoreMap4D D_out.disc u.1 = discCoreMap4D D_in.disc (L32 u.1) := hgerm.self_of_nhds
    have h1 : manifoldTransverseSign4D orient (discCoreMap4D D_out.disc) (discCoreMap4D D_g.disc) u.1 v.1 =
        manifoldTransverseSign4D orient (discCoreMap4D D_in.disc ∘ L32) (discCoreMap4D D_g.disc) u.1 v.1 := by
      unfold manifoldTransverseSign4D transverseSign transverseDiffMap
      have hfd : fderiv ℝ (chartAt Euc4 (discCoreMap4D D_out.disc u.1) ∘ discCoreMap4D D_out.disc) u.1 =
          fderiv ℝ (chartAt Euc4 (discCoreMap4D D_in.disc (L32 u.1)) ∘ (discCoreMap4D D_in.disc ∘ L32)) u.1 := by
        rw [hpt]; exact (hgerm.fun_comp _).fderiv_eq
      rw [hpt] at hfd ⊢
      simp only [Function.comp_apply] at hfd ⊢
      rw [hfd]
    rw [h1, manifoldTransverseSign4D_comp_diffeo_left orient (hCoreIn_diff (L32 u.1)) L32.differentiableAt
      (by rw [L32.fderiv, hL32_det]; norm_num), L32.fderiv, hL32_det]
    norm_num; rfl
  -- Bijection between hit sets `S_out ≃ S_in` via `(u, v) ↦ ((3/2) • u, v)` and `(u', v) ↦ ((2/3) • u', v)`:
  let S_in : Set (ClosedD2 × ClosedD2) := {p | D_in.disc.core p.1 = D_g.disc.core p.2}
  let S_out : Set (ClosedD2 × ClosedD2) := {p | D_out.disc.core p.1 = D_g.disc.core p.2}
  let toIn : S_out → S_in := fun p =>
    ⟨(mk32 p.1.1 (hHit_out_half p.1.1 p.1.2 p.2).le, p.1.2), by
      change D_in.disc.core _ = D_g.disc.core p.1.2
      rw [← hAgree_half p.1.1 (hHit_out_half p.1.1 p.1.2 p.2).le]; exact p.2⟩
  let toOut : S_in → S_out := fun q =>
    ⟨(mk23 q.1.1, q.1.2), by
      have hq_lt : ‖(mk23 q.1.1 : Euc 2)‖ < 1 / 2 := hmk23_norm q.1.1 (hHit_in_inner q.1.1 q.1.2 q.2).1
      change D_out.disc.core (mk23 q.1.1) = D_g.disc.core q.1.2
      rw [hAgree_half (mk23 q.1.1) hq_lt.le]
      have h32 : mk32 (mk23 q.1.1) hq_lt.le = q.1.1 := by
        apply Subtype.ext; change (3 / 2 : ℝ) • ((2 / 3 : ℝ) • q.1.1.1) = q.1.1.1
        rw [smul_smul]; norm_num
      change D_in.disc.core (mk32 (mk23 q.1.1) hq_lt.le) = D_g.disc.core q.1.2
      rw [h32]; exact q.2⟩
  have hleft : ∀ p : S_out, toOut (toIn p) = p := fun p => by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; change (2 / 3 : ℝ) • ((3 / 2 : ℝ) • p.1.1.1) = p.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  have hright : ∀ q : S_in, toIn (toOut q) = q := fun q => by
    apply Subtype.ext; apply Prod.ext
    · apply Subtype.ext; change (3 / 2 : ℝ) • ((2 / 3 : ℝ) • q.1.1.1) = q.1.1.1
      rw [smul_smul]; norm_num
    · rfl
  let e : S_out ≃ S_in := ⟨toIn, toOut, hleft, hright⟩
  have hS_out_fin : S_out.Finite := by
    have : Finite S_in := pair_in.finite.to_subtype
    have : Finite S_out := Finite.of_equiv S_in e.symm
    exact Set.toFinite S_out
  let inv_out : S_out → S_out := fun p => e.symm (pair_in.inv (e p))
  refine ⟨hHit_inner, hTransv_out, ⟨{
    finite := hS_out_fin
    inv := inv_out
    involutive := fun p => by dsimp only [inv_out]; rw [e.apply_symm_apply, pair_in.involutive, e.symm_apply_apply]
    no_fixed := fun p hEq => pair_in.no_fixed (e p) (by
      have := congrArg e hEq; dsimp only [inv_out] at this; rwa [e.apply_symm_apply] at this)
    sign_abs := fun p => by
      have hu := hHit_out_half p.1.1 p.1.2 p.2
      rw [hSign_eq p.1.1 p.1.2 hu]
      exact pair_in.sign_abs (e p)
    opposite := fun p => by
      have hu := hHit_out_half p.1.1 p.1.2 p.2
      have hu' := hHit_out_half (inv_out p).1.1 (inv_out p).1.2 (inv_out p).2
      rw [hSign_eq p.1.1 p.1.2 hu, hSign_eq (inv_out p).1.1 (inv_out p).1.2 hu']
      have h1 : (mk32 (inv_out p).1.1 hu'.le, (inv_out p).1.2) = (pair_in.inv (e p)).1 := by
        have := e.apply_symm_apply (pair_in.inv (e p))
        exact congrArg Subtype.val this
      have h1a : ((3 / 2 : ℝ) • (inv_out p).1.1.1) = (pair_in.inv (e p)).1.1.1 :=
        congrArg (fun x => x.1.1) h1
      have h1b : (inv_out p).1.2.1 = (pair_in.inv (e p)).1.2.1 :=
        congrArg (fun x => x.2.1) h1
      rw [h1a, h1b]
      exact pair_in.opposite (e p)
    hit := fun p => p.2
    fill := fun p => by
      obtain ⟨D, hDbdy, hDdisj, hDsmall⟩ := pair_in.fill (e p)
      refine ⟨D, fun z => ?_, hDdisj, hDsmall⟩
      rw [hDbdy z]
      -- `whitneySegLoop` agrees POINTWISE because `(1 - t) • ((2/3) • a) + t • ((2/3) • b) = (2/3) • ((1 - t) • a + t • b)`!
      unfold whitneySegLoop
      dsimp only [ContinuousMap.coe_mk]
      split_ifs with hz
      · have hq1 := hHit_out_half p.1.1 p.1.2 p.2
        have hq2 := hHit_out_half (inv_out p).1.1 (inv_out p).1.2 (inv_out p).2
        set t : ℝ := (1 - (z : Euc 2) 0) / 2
        have hz0 := abs_le.mp (show |(z : Euc 2) 0| ≤ 1 by
          simpa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.mp z.2] using PiLp.norm_apply_le (z : Euc 2) (0 : Fin 2))
        have ht0 : 0 ≤ t := by dsimp only [t]; linarith [hz0.2]
        have ht1 : t ≤ 1 := by dsimp only [t]; linarith [hz0.1]
        let seg_out : ClosedD2 := closedD2Seg p.1.1 (inv_out p).1.1 t ht0 ht1
        have hseg_le : ‖(seg_out : Euc 2)‖ ≤ 1 / 2 := by
          change ‖(1 - t) • p.1.1.1 + t • (inv_out p).1.1.1‖ ≤ 1 / 2
          calc ‖(1 - t) • p.1.1.1 + t • (inv_out p).1.1.1‖
              ≤ ‖(1 - t) • p.1.1.1‖ + ‖t • (inv_out p).1.1.1‖ := norm_add_le _ _
            _ = (1 - t) * ‖p.1.1.1‖ + t * ‖(inv_out p).1.1.1‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0]
            _ ≤ (1 - t) * (1 / 2) + t * (1 / 2) := by nlinarith [hq1, hq2]
            _ = 1 / 2 := by ring
        rw [hAgree_half seg_out hseg_le]
        congr 1; apply Subtype.ext
        have hinv1 : (pair_in.inv (e p)).1.1.1 = (3 / 2 : ℝ) • (inv_out p).1.1.1 := by
          have := congrArg (fun x => x.1.1.1) (e.apply_symm_apply (pair_in.inv (e p)))
          exact this.symm
        change (1 - t) • ((3 / 2 : ℝ) • p.1.1.1) + t • (pair_in.inv (e p)).1.1.1 =
          (3 / 2 : ℝ) • ((1 - t) • p.1.1.1 + t • (inv_out p).1.1.1)
        rw [hinv1, smul_add, smul_comm (3 / 2 : ℝ) (1 - t), smul_comm (3 / 2 : ℝ) t]
      · have hinv2 : (pair_in.inv (e p)).1.2 = (inv_out p).1.2 := by
          have := congrArg (fun x => x.1.2) (e.apply_symm_apply (pair_in.inv (e p)))
          exact this.symm
        exact congrArg D_g.disc.core (Subtype.ext (by
          change (1 - _) • (e p).1.2.1 + _ • (pair_in.inv (e p)).1.2.1 =
            (1 - _) • p.1.2.1 + _ • (inv_out p).1.2.1
          rw [hinv2]; rfl))
  }⟩⟩

set_option maxHeartbeats 1200000 in
/-- **Universal Smooth Annulus Attachment with `hFin` & Exact Inner-Half Agreement
(`s31c_attachSmoothAnnulus4D_finDP`)**:
Glues an embedded smooth 4D annulus `F_out` (`1 ≤ ‖u‖ ≤ 3/2, ‖w‖ ≤ 1`) smoothly onto ANY
`D_in : SmoothCap4D b_in` with finite double points and embedded outer half-collar (`1/2 ≤ ‖u‖ ≤ 1`)
via `glueSmooth4DAlongSeamWithInner_injOn (r_in := 1/2) (ε₀ := 1/2) (ρ := 1)`, producing
`D_out : SmoothCap4D b_out` with:
- `D_out.disc.doublePoints.Finite`,
- exact range / open-interior bounds inside `D_in ∪ F_out ∪ V_seam`,
- exact inner-half core agreement `D_out.disc.core u = D_in.disc.core ((3/2) • u)` for `‖u‖ ≤ 1/2`
  (and germ equality on `‖u‖ < 1/2`)! -/
theorem s31c_attachSmoothAnnulus4D_finDP
    {b_in b_out : FramedDiskBoundary M K}
    (D_in : SmoothCap4D b_in)
    (hFin_in : D_in.disc.doublePoints.Finite)
    (hCollar_inj : Set.InjOn D_in.disc.extMap
      {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hCore_half_disj : Disjoint
      (D_in.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ < 1 / 2})
      (D_in.disc.core '' {u : ClosedD2 | 1 / 2 ≤ ‖(u : Euc 2)‖}))
    {U_out : Set Euc4} {F_out : Euc4 → M}
    (hUout_open : IsOpen U_out)
    (hOut_sub : {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_out)
    (hFout_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_out U_out)
    (hFout_bij : ∀ z ∈ U_out, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_out z) ∘ F_out) z))
    (hFout_inj : Set.InjOn F_out {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1})
    (hAgree_in : ∀ p : attachingRegion, F_out (handleToEuc4 p.1) = b_in.map p)
    (hAgree_out : ∀ p : attachingRegion,
      F_out (euc2ProdToEuc4 ((3 / 2 : ℝ) • (p.1.1 : Euc 2), (p.1.2 : Euc 2))) = b_out.map p)
    (hDisj_in_out : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}))
    (hOut_disj_K : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) K)
    (hIn_disj_bout : Disjoint
      (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Set.range b_out.map))
    (hOut_open_disj_bout : Disjoint
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) (Set.range b_out.map))
    (V_seam : Set M) (hVseam_open : IsOpen V_seam)
    (hVseam_bin : Set.range b_in.map ⊆ V_seam)
    (hVseam_K : Disjoint V_seam K)
    (hVseam_bout : Disjoint V_seam (Set.range b_out.map)) :
    ∃ D_out : SmoothCap4D b_out,
      D_out.disc.doublePoints.Finite ∧
      Set.range D_out.disc.framing ⊆
        Set.range D_in.disc.framing ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam ∧
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam ∧
      (∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2),
        D_out.disc.core u = D_in.disc.core ⟨(3 / 2 : ℝ) • u.1, by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          linarith⟩) ∧
      (∀ u : Euc 2, ‖u‖ < 1 / 2 →
        discCoreMap4D D_out.disc =ᶠ[𝓝 u] fun x : Euc 2 => discCoreMap4D D_in.disc ((3 / 2 : ℝ) • x)) ∧
      (∀ u : ClosedD2, 1 / 2 ≤ ‖(u : Euc 2)‖ →
        D_out.disc.core u ∈
          (D_in.disc.core '' {w : ClosedD2 | 1 / 2 ≤ ‖(w : Euc 2)‖}) ∪
          (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
            ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) ∪ V_seam) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  -- Shrink `V_seam` to `V_seam'` additionally disjoint from compact `D_in.disc.core '' {‖u‖ ≤ 3/4}`!
  let K_34 : Set M := D_in.disc.core '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ 3 / 4}
  have hK34_cl : IsClosed K_34 :=
    ((isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact.image
      D_in.disc.core.continuous).isClosed
  have hK34_disj_bin : Disjoint K_34 (Set.range b_in.map) := by
    refine D_in.open_disj_bdy.mono_left ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : ‖(u : Euc 2)‖ ≤ 3 / 4 := hu
    exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by linarith), rfl⟩
  let V_seam' : Set M := V_seam \ K_34
  have hVseam'_open : IsOpen V_seam' := hVseam_open.sdiff hK34_cl
  have hVseam'_sub : V_seam' ⊆ V_seam := Set.sdiff_subset
  have hVseam'_bin : Set.range b_in.map ⊆ V_seam' := fun y hy =>
    ⟨hVseam_bin hy, fun hmem => Set.disjoint_left.mp hK34_disj_bin hmem hy⟩
  obtain ⟨U_in, hUin_open, hUin_sub, hUin_bij⟩ := D_in.exists_open_bij_fderiv
  let K_in : Set Euc4 :=
    {z : Euc4 | 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
  have hKin_cpt : IsCompact K_in := by
    have hcl : IsClosed K_in :=
      (isClosed_le continuous_const (continuous_norm.comp euc4FstCLM.continuous)).inter
        ((isClosed_le (continuous_norm.comp euc4FstCLM.continuous) continuous_const).inter
          (isClosed_le (continuous_norm.comp euc4SndCLM.continuous) continuous_const))
    have hbd : Bornology.IsBounded K_in :=
      (Metric.isBounded_closedBall (x := (0 : Euc4)) (r := 3)).subset fun z hz => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [euc4ToEuc2Prod]; ring
        nlinarith [norm_nonneg z, norm_nonneg (euc4ToEuc2Prod z).1, norm_nonneg (euc4ToEuc2Prod z).2, hz.2.1, hz.2.2]
    exact Metric.isCompact_of_isClosed_isBounded hcl hbd
  have hKin_sub : K_in ⊆ U_in := fun z hz => hUin_sub ⟨hz.2.1, hz.2.2⟩
  have hAgree : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ = 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      D_in.disc.extMap z = F_out z := fun z hz1 hz2 => by
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, D_in.disc.extMap_eq, D_in.disc.agrees_boundary p, hAgree_in p]
  have hDisj_kin : Disjoint
      (D_in.disc.extMap '' (K_in ∩ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < 1}))
      (F_out '' {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1}) := by
    refine hDisj_in_out.mono ?_ (Set.image_mono (show {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆
        {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1} from fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩))
    rintro _ ⟨z, ⟨hzK, hzlt⟩, rfl⟩
    let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hzK.2.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hzK.2.2⟩)
    refine ⟨p, mem_ball_zero_iff.mpr hzlt, ?_⟩
    rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod z)
  have hSeam_in_V' : F_out '' {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ = 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ V_seam' := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz1.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz2⟩), mem_sphere_zero_iff_norm.mpr hz1⟩
    have hpz : handleToEuc4 p.1 = z := euc2ProdToEuc4_euc4ToEuc2Prod z
    rw [← hpz, hAgree_in p]; exact hVseam'_bin ⟨p, rfl⟩
  obtain ⟨δ, W, F_glue, hδ0, hδ8, hW_open, hUin_W, hKO_W, hF_cd, hF_bij, hF_in, hF_out, hF_V,
      hF_outer_img, hF_inj⟩ :=
    glueSmooth4DAlongSeamWithInner_injOn (r_in := 1 / 2) (ε₀ := 1 / 2) (ρ := 1)
      le_rfl (by norm_num) le_rfl zero_lt_one le_rfl
      hUout_open hUin_open hVseam'_open hKin_cpt hKin_sub
      (fun _ hz => hz.2.1) (fun _ hz => hz.2.2) (fun _ hz => hz)
      (by convert hOut_sub using 1; ext z; norm_num)
      hFout_cd hFout_bij (by convert hFout_inj using 1; ext z; norm_num)
      D_in.disc.contMDiff_extMap.contMDiffOn hUin_bij hCollar_inj hAgree hDisj_kin hSeam_in_V'
  have hW_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ W := by
    intro z hz
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1 - δ
    · exact hUin_W z (hUin_sub ⟨by linarith, hz.2⟩) h1
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ ≤ 1
      · exact hKO_W (Or.inl ⟨by linarith, h2, hz.2⟩)
      · push Not at h2
        exact hKO_W (Or.inr ⟨h2.le, by linarith [hz.1], hz.2⟩)
  -- Rescale `u ↦ (3/2) • u`:
  let scale32 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((3 / 2 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  let scale23 : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2)
  have hsc32_cd : ContDiff ℝ ∞ scale32 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (3 / 2 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc23_cd : ContDiff ℝ ∞ scale23 :=
    euc2ProdToEuc4CLM.contDiff.comp ((euc4FstCLM.contDiff.const_smul (2 / 3 : ℝ)).prodMk euc4SndCLM.contDiff)
  have hsc_inv : ∀ z : Euc4, scale23 (scale32 z) = z := fun z => by
    unfold scale23 scale32
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, one_smul]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hsc32_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ scale32 z) := fun z => by
    have hfd : (fderiv ℝ scale23 (scale32 z)).comp (fderiv ℝ scale32 z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z (hsc23_cd.differentiable (by simp) _) (hsc32_cd.differentiable (by simp) _),
        show scale23 ∘ scale32 = id from funext hsc_inv, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ scale32 z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hfd
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [← ha, hab, hb]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let F_cap : Euc4 → M := F_glue ∘ scale32
  let U_cap : Set Euc4 := scale32 ⁻¹' W
  have hUcap_open : IsOpen U_cap := hW_open.preimage hsc32_cd.continuous
  have hUcap_sub : {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U_cap := fun z hz =>
    hW_sub ⟨by
      dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith [hz.1],
      by dsimp only [scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hz.2⟩
  have hFcap_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_cap U_cap :=
    hF_cd.comp hsc32_cd.contMDiff.contMDiffOn (fun _ hz => hz)
  have hFcap_bij : ∀ z ∈ U_cap, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_cap z) ∘ F_cap) z) := fun z hz => by
    have h1 : DifferentiableAt ℝ (chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) (scale32 z) := by
      have hcd := hF_cd.contMDiffAt (hW_open.mem_nhds hz)
      have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (F_glue (scale32 z))) (F_glue (scale32 z)) :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
      exact (contMDiffAt_iff_contDiffAt.mp (hch.comp _ hcd)).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_glue (scale32 z)) ∘ F_glue) ∘ scale32) z)
    rw [fderiv_comp z h1 (hsc32_cd.differentiable (by simp) z)]
    exact (hF_bij (scale32 z) hz).comp (hsc32_bij z)
  have hFcap_img : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ Set.range D_in.disc.framing ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hEq⟩
  have hFcap_open : ∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ < 1 → ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      F_cap z ∈ (D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) ∪
        (F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧ ‖(euc4ToEuc2Prod q).1‖ < 3 / 2 ∧
          ‖(euc4ToEuc2Prod q).2‖ ≤ 1}) ∪ V_seam' := fun z hu hv => by
    let w := scale32 z
    have hwn : ‖(euc4ToEuc2Prod w).1‖ = (3 / 2 : ℝ) * ‖(euc4ToEuc2Prod z).1‖ := by
      dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hwv : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := by dsimp only [w, scale32]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hv
    have hw_W : w ∈ W := hUcap_sub ⟨hu.le, hv⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · rw [show F_cap z = F_glue w from rfl, hF_in w hw_W h1]
      left; left
      let p : StandardHandle := (⟨(euc4ToEuc2Prod w).1, mem_closedBall_zero_iff.mpr (by linarith)⟩,
        ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hwv⟩)
      exact ⟨p, mem_ball_zero_iff.mpr (by linarith),
        by rw [← D_in.disc.extMap_eq]; exact congrArg D_in.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod w)⟩
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hF_V w h1.le h2 hwv)
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith) hwv with ⟨w', hw', hEq⟩
        have hw'_lt : ‖(euc4ToEuc2Prod w').1‖ < 3 / 2 := by
          by_contra hge; push Not at hge
          have hw'32 : ‖(euc4ToEuc2Prod w').1‖ = 3 / 2 := le_antisymm (by linarith [hw'.2.1]) hge
          have hw'_W : w' ∈ W := hW_sub ⟨by linarith [hw'.2.1], hw'.2.2⟩
          have hFw' : F_glue w' = F_out w' := hF_out w' hw'_W (by linarith)
          have hwEq : w' = w := hF_inj (Or.inr ⟨hw'.1, hw'.2.1, hw'.2.2⟩)
            (Or.inr ⟨h2.le, by linarith, hwv⟩) (hFw'.trans hEq)
          rw [hwEq] at hw'32; linarith
        exact ⟨w', ⟨hw'.1, hw'_lt, hw'.2.2⟩, hEq⟩
  have hFcap_bdy : ∀ p : attachingRegion, F_cap (handleToEuc4 p.1) = b_out.map p := fun p => by
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hp2 : ‖(p.1.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2.2
    have hw_W : scale32 (handleToEuc4 p.1) ∈ W := hUcap_sub
      ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp1.le,
       by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hp2⟩
    have hw_norm : ‖(euc4ToEuc2Prod (scale32 (handleToEuc4 p.1))).1‖ = 3 / 2 := by
      simp only [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), hp1, mul_one]
    change F_glue (scale32 (handleToEuc4 p.1)) = b_out.map p
    rw [hF_out _ hw_W (by linarith [hw_norm])]
    simpa [scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hAgree_out p
  have hUcap_handle : handleToEuc4 '' (Set.univ : Set StandardHandle) ⊆ U_cap := by
    rintro _ ⟨p, -, rfl⟩
    exact hUcap_sub ⟨by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2,
      by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2⟩
  obtain ⟨E_glob, hE_cd, hE_ev, hE_eq⟩ := extend_contMDiffOn_standardHandle_to_euc4 hUcap_open hUcap_handle hFcap_cd
  have hE_bij : ∀ p : StandardHandle,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) (handleToEuc4 p)) := fun p => by
    have hev : (chartAt Euc4 (E_glob (handleToEuc4 p)) ∘ E_glob) =ᶠ[𝓝 (handleToEuc4 p)]
        (chartAt Euc4 (F_cap (handleToEuc4 p)) ∘ F_cap) := by
      rw [hE_eq p]; exact (hE_ev (handleToEuc4 p) ⟨p, mem_univ p, rfl⟩).mono fun y hy => congrArg _ hy
    rw [hev.fderiv_eq]; exact hFcap_bij (handleToEuc4 p) (hUcap_handle ⟨p, mem_univ p, rfl⟩)
  have hE_loc_inj : ∀ p : StandardHandle, ∃ U ∈ 𝓝 p, Set.InjOn (fun q : StandardHandle => E_glob (handleToEuc4 q)) U := by
    intro p
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (E_glob z₀)
    have hcd_e : ContDiffAt ℝ ∞ (e ∘ E_glob) z₀ := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀ hE_cd.contMDiffAt
    let L : Euc4 ≃L[ℝ] Euc4 := ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ E_glob) z₀)
      (LinearMap.ker_eq_bot.mpr (hE_bij p).1) (LinearMap.range_eq_top.mpr (hE_bij p).2)
    have hf : HasStrictFDerivAt (e ∘ E_glob) (L : Euc4 →L[ℝ] Euc4) z₀ :=
      hcd_e.hasStrictFDerivAt_fderiv (by simp)
    let loc := hf.toOpenPartialHomeomorph (e ∘ E_glob)
    have hz₀_loc : z₀ ∈ loc.source := hf.mem_toOpenPartialHomeomorph_source
    have hcontH : Continuous handleToEuc4 :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    refine ⟨handleToEuc4 ⁻¹' loc.source, hcontH.continuousAt.preimage_mem_nhds (loc.open_source.mem_nhds hz₀_loc), ?_⟩
    intro q₁ hq₁ q₂ hq₂ hEq
    have hEq' : loc (handleToEuc4 q₁) = loc (handleToEuc4 q₂) := congrArg e hEq
    have hzeq : handleToEuc4 q₁ = handleToEuc4 q₂ := loc.injOn hq₁ hq₂ hEq'
    have h1 := congrArg (fun w => (euc4ToEuc2Prod w).1) hzeq
    have h2 := congrArg (fun w => (euc4ToEuc2Prod w).2) hzeq
    simp only [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)
  have hE_contH : Continuous (fun p : StandardHandle => E_glob (handleToEuc4 p)) := by
    have hcontH : Continuous handleToEuc4 :=
      euc2ProdToEuc4CLM.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
    exact hE_cd.continuous.comp hcontH
  let D_out : SmoothCap4D b_out :=
    { disc :=
        { framing := ⟨fun p => E_glob (handleToEuc4 p), hE_contH⟩
          agrees_boundary := fun p => by change E_glob (handleToEuc4 p.1) = b_out.map p; rw [hE_eq p.1, hFcap_bdy p]
          disjoint_K := by
            rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
            rw [show (⟨fun p => E_glob (handleToEuc4 p), hE_contH⟩ : C(StandardHandle, M)) p = F_cap (handleToEuc4 p) from hE_eq p] at hK
            rcases hFcap_img (handleToEuc4 p)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
              (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
            · exact Set.disjoint_left.mp D_in.disc.disjoint_K h1 hK
            · exact Set.disjoint_left.mp hOut_disj_K h2 hK
            · exact Set.disjoint_left.mp hVseam_K (hVseam'_sub h3) hK
          locally_injective := hE_loc_inj
          extMap := E_glob
          contMDiff_extMap := hE_cd
          extMap_eq := fun _ => rfl }
      bij_fderiv := hE_bij
      open_disj_bdy := by
        rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ hB
        change E_glob (handleToEuc4 p) ∈ Set.range b_out.map at hB
        rw [hE_eq p] at hB
        rcases hFcap_open (handleToEuc4 p)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
          (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
        · exact Set.disjoint_left.mp hIn_disj_bout h1 hB
        · exact Set.disjoint_left.mp hOut_open_disj_bout h2 hB
        · exact Set.disjoint_left.mp hVseam_bout (hVseam'_sub h3) hB }
  -- Prove `D_out.disc.doublePoints.Finite` using `hF_inj` on `K_in ∪ K_out`, `hCore_half_disj`, and `V_seam'`:
  have hCore_eq_Fglue : ∀ u : ClosedD2, D_out.disc.core u = F_glue (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)) := fun u => by
    change E_glob (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
    rw [hE_eq]; simp [F_cap, scale32, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hAgree_half : ∀ (u : ClosedD2) (hu : ‖(u : Euc 2)‖ ≤ 1 / 2),
      D_out.disc.core u = D_in.disc.core ⟨(3 / 2 : ℝ) • u.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith⟩ := fun u hu => by
    rw [hCore_eq_Fglue u]
    have hnorm : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0))).1‖ ≤ 1 - δ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith
    have hwW : euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0) ∈ W :=
      hW_sub ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp⟩
    rw [hF_in _ hwW hnorm]
    exact D_in.disc.extMap_eq (⟨(3 / 2 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith⟩,
      ⟨0, mem_closedBall_self zero_le_one⟩)
  have hDP_fin : D_out.disc.doublePoints.Finite := by
    -- Every `(u₁, u₂) ∈ D_out.disc.doublePoints` has `‖(3/2) • u₁‖ < 1/2` AND `‖(3/2) • u₂‖ < 1/2`,
    -- hence injects into `D_in.disc.doublePoints`!
    have hNoCross : ∀ u₁ u₂ : ClosedD2, ‖(3 / 2 : ℝ) • u₁.1‖ < 1 / 2 → 1 / 2 ≤ ‖(3 / 2 : ℝ) • u₂.1‖ →
        D_out.disc.core u₁ ≠ D_out.disc.core u₂ := fun u₁ u₂ h1lt h2ge hEq => by
      rw [hCore_eq_Fglue u₁, hCore_eq_Fglue u₂] at hEq
      set z₁ : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • u₁.1, 0)
      set z₂ : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • u₂.1, 0)
      have hz1_n : ‖(euc4ToEuc2Prod z₁).1‖ < 1 / 2 := by simpa [z₁, euc4ToEuc2Prod_euc2ProdToEuc4] using h1lt
      have hz2_n : 1 / 2 ≤ ‖(euc4ToEuc2Prod z₂).1‖ := by simpa [z₂, euc4ToEuc2Prod_euc2ProdToEuc4] using h2ge
      have hz2_le : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 3 / 2 := by
        simp only [z₂, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        linarith [mem_closedBall_zero_iff.mp u₂.2]
      have hz1W : z₁ ∈ W := hW_sub ⟨by linarith, by simp [z₁, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      have hz2W : z₂ ∈ W := hW_sub ⟨hz2_le, by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
      let u₁' : ClosedD2 := ⟨(3 / 2 : ℝ) • u₁.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
      have hFz1 : F_glue z₁ = D_in.disc.core u₁' := by
        rw [hF_in z₁ hz1W (by linarith)]
        exact D_in.disc.extMap_eq (u₁', ⟨0, mem_closedBall_self zero_le_one⟩)
      by_cases h2a : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1 - δ
      · have h2le1 : ‖(3 / 2 : ℝ) • u₂.1‖ ≤ 1 := by
          have : ‖(3 / 2 : ℝ) • u₂.1‖ ≤ 1 - δ := by simpa [z₂, euc4ToEuc2Prod_euc2ProdToEuc4] using h2a
          linarith
        let u₂' : ClosedD2 := ⟨(3 / 2 : ℝ) • u₂.1, mem_closedBall_zero_iff.mpr h2le1⟩
        have hFz2 : F_glue z₂ = D_in.disc.core u₂' := by
          rw [hF_in z₂ hz2W h2a]
          exact D_in.disc.extMap_eq (u₂', ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hFz1, hFz2] at hEq
        exact Set.disjoint_left.mp hCore_half_disj ⟨u₁', h1lt, rfl⟩ ⟨u₂', h2ge, hEq.symm⟩
      · push Not at h2a
        by_cases h2b : ‖(euc4ToEuc2Prod z₂).1‖ ≤ 1
        · have hV : F_glue z₂ ∈ V_seam' := hF_V z₂ h2a.le h2b (by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4])
          rw [← hEq, hFz1] at hV
          exact hV.2 ⟨u₁', by change ‖(3 / 2 : ℝ) • u₁.1‖ ≤ 3 / 4; linarith, rfl⟩
        · push Not at h2b
          rcases hF_outer_img z₂ h2b.le (by linarith) (by simp [z₂, euc4ToEuc2Prod_euc2ProdToEuc4]) with ⟨w', hw', hweq⟩
          have hmemOut : F_glue z₂ ∈ F_out '' {q : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod q).1‖ ∧
              ‖(euc4ToEuc2Prod q).1‖ ≤ 3 / 2 ∧ ‖(euc4ToEuc2Prod q).2‖ ≤ 1} :=
            ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hweq⟩
          have hmemIn : F_glue z₁ ∈ D_in.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
            rw [hFz1]
            exact ⟨(u₁', ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by change ‖(3 / 2 : ℝ) • u₁.1‖ < 1; linarith), rfl⟩
          exact Set.disjoint_left.mp hDisj_in_out hmemIn (hEq ▸ hmemOut)
    let fMap : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨(2 / 3 : ℝ) • p.1.1, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]; linarith [mem_closedBall_zero_iff.mp p.1.2]⟩,
       ⟨(2 / 3 : ℝ) • p.2.1, by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 / 3)]; linarith [mem_closedBall_zero_iff.mp p.2.2]⟩)
    refine (hFin_in.image fMap).subset ?_
    rintro ⟨u₁, u₂⟩ ⟨hne, hEq⟩
    have hlt1 : ‖(3 / 2 : ℝ) • u₁.1‖ < 1 / 2 := by
      by_contra h1ge; push Not at h1ge
      by_cases h2lt : ‖(3 / 2 : ℝ) • u₂.1‖ < 1 / 2
      · exact hNoCross u₂ u₁ h2lt h1ge hEq.symm
      · push Not at h2lt
        rw [hCore_eq_Fglue u₁, hCore_eq_Fglue u₂] at hEq
        have hmem : ∀ u : ClosedD2, 1 / 2 ≤ ‖(3 / 2 : ℝ) • u.1‖ →
            euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0) ∈ K_in ∪ {z : Euc4 | 1 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
              ‖(euc4ToEuc2Prod z).1‖ ≤ 1 + (1 / 2 : ℝ) ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := fun u hu => by
          by_cases hle1 : ‖(3 / 2 : ℝ) • u.1‖ ≤ 1
          · exact Or.inl ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu,
              by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle1, by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
          · push Not at hle1
            have hle32 : ‖(3 / 2 : ℝ) • u.1‖ ≤ 3 / 2 := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith [mem_closedBall_zero_iff.mp u.2]
            exact Or.inr ⟨by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hle1.le,
              by simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using (show ‖(3 / 2 : ℝ) • u.1‖ ≤ 1 + 1 / 2 by linarith),
              by simp [euc4ToEuc2Prod_euc2ProdToEuc4]⟩
        have hzeq := hF_inj (hmem u₁ h1ge) (hmem u₂ h2lt) hEq
        have h1eq := congrArg (fun w => (euc4ToEuc2Prod w).1) hzeq
        simp only [euc4ToEuc2Prod_euc2ProdToEuc4] at h1eq
        have huEq : u₁ = u₂ := Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (3 / 2 : ℝ) ≠ 0) h1eq)
        exact hne huEq
    have hlt2 : ‖(3 / 2 : ℝ) • u₂.1‖ < 1 / 2 := by
      by_contra h2ge; push Not at h2ge; exact hNoCross u₁ u₂ hlt1 h2ge hEq
    have hu1_le : ‖(u₁ : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hlt1; linarith
    have hu2_le : ‖(u₂ : Euc 2)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hlt2; linarith
    let v₁ : ClosedD2 := ⟨(3 / 2 : ℝ) • u₁.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    let v₂ : ClosedD2 := ⟨(3 / 2 : ℝ) • u₂.1, mem_closedBall_zero_iff.mpr (by linarith)⟩
    refine ⟨(v₁, v₂), ⟨fun hvEq => hne (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (3 / 2 : ℝ) ≠ 0)
      (congrArg Subtype.val hvEq))), ?_⟩, ?_⟩
    · rw [← hAgree_half u₁ hu1_le, ← hAgree_half u₂ hu2_le]; exact hEq
    · apply Prod.ext <;> (apply Subtype.ext; change (2 / 3 : ℝ) • ((3 / 2 : ℝ) • _) = _; rw [smul_smul]; norm_num)
  refine ⟨D_out, hDP_fin, ?_, ?_, hAgree_half, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    rcases hFcap_img (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.1.2)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · rintro _ ⟨p, hp, rfl⟩
    change E_glob (handleToEuc4 p) ∈ _
    rw [hE_eq p]
    rcases hFcap_open (handleToEuc4 p)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_ball_zero_iff.mp hp)
      (by simpa [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using mem_closedBall_zero_iff.mp p.2.2) with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (hVseam'_sub h3)
  · -- Local germ agreement on `{‖u‖ < 1/2}`:
    intro u hu
    let z₀ : Euc4 := euc2ProdToEuc4 (u, 0)
    have hp0 : z₀ = handleToEuc4 (⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    have hevE : E_glob =ᶠ[𝓝 z₀] F_cap := hE_ev z₀ ⟨_, mem_univ _, hp0.symm⟩
    have hcont : Continuous (fun x : Euc 2 => euc2ProdToEuc4 (x, 0)) :=
      euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)
    have hball : Metric.ball (0 : Euc 2) (1 / 2) ∈ 𝓝 u :=
      Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds hevE, hball] with x hxE hxB
    change E_glob (euc2ProdToEuc4 (x, 0)) = D_in.disc.extMap (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0))
    rw [hxE]
    change F_glue (scale32 (euc2ProdToEuc4 (x, 0))) = _
    have hsc : scale32 (euc2ProdToEuc4 (x, 0)) = euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0) := by
      simp [scale32, euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hsc]
    have hxlt : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hxB
    have hnorm : ‖(euc4ToEuc2Prod (euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0))).1‖ ≤ 1 - δ := by
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith
    have hwW : euc2ProdToEuc4 ((3 / 2 : ℝ) • x, 0) ∈ W :=
      hW_sub ⟨by rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith,
        by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp⟩
    exact hF_in _ hwW hnorm
  · -- Outer half `{1/2 ≤ ‖u‖}` core containment:
    intro u hu
    rw [hCore_eq_Fglue u]
    set w : Euc4 := euc2ProdToEuc4 ((3 / 2 : ℝ) • u.1, 0)
    have hwn_ge : 3 / 4 ≤ ‖(euc4ToEuc2Prod w).1‖ := by
      simp only [w, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith
    have hwn_le : ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 2 := by
      simp only [w, euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      linarith [mem_closedBall_zero_iff.mp u.2]
    have hwW : w ∈ W := hW_sub ⟨hwn_le, by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4]⟩
    by_cases h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 - δ
    · have h1le : ‖(3 / 2 : ℝ) • u.1‖ ≤ 1 := by
        have : ‖(3 / 2 : ℝ) • u.1‖ ≤ 1 - δ := by simpa [w, euc4ToEuc2Prod_euc2ProdToEuc4] using h1
        linarith
      rw [hF_in w hwW h1]
      left; left
      let u' : ClosedD2 := ⟨(3 / 2 : ℝ) • u.1, mem_closedBall_zero_iff.mpr h1le⟩
      refine ⟨u', by
        change 1 / 2 ≤ ‖(3 / 2 : ℝ) • u.1‖; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]; linarith, ?_⟩
      exact (D_in.disc.extMap_eq (u', ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    · push Not at h1
      by_cases h2 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1
      · exact Or.inr (hVseam'_sub (hF_V w h1.le h2 (by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4])))
      · push Not at h2
        left; right
        rcases hF_outer_img w h2.le (by linarith) (by simp [w, euc4ToEuc2Prod_euc2ProdToEuc4]) with ⟨w', hw', hEq⟩
        exact ⟨w', ⟨hw'.1, by linarith [hw'.2.1], hw'.2.2⟩, hEq⟩

end AnnulusGluingWithPairing

#print axioms s31c_sub25_childB_v2_of_pieces
#print axioms s31c_smoothCap_flipNormal
#print axioms s31c_transport_filledPairing_scale32
#print axioms s31c_attachSmoothAnnulus4D_finDP

end Poincare4DModern.Core
