import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_02B_ReservedWidePlanAndGN4D

/-!
# Sub2.5 Concrete Case-A Joint Closure — Module 05A1: Joint ChildA + ChildB Reserved Plan & GN
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_05A1_JointReservedPlan4D`)
Reserves BOTH `ChildA` corridor/vertical-slab sets (`Sub25ChildAGlue_02B`) AND `ChildB`
vertical-descent, horizontal, and far-torus corridor sets in ONE `Sub25ChildAGlueReservedPlanGNData`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every `S2BParTorusVoronoiData` open neighborhood family `V.U_tor` is locally finite. -/
theorem sub25ChildAGlue_voronoi_Utor_lf
    {η η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1) :
    LocallyFinite V.U_tor := by
  refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
    (fun t : SwarmV5.SwarmStage1ParPunctureIdx S1 => t.1)
    (fun k => by
      let f : {j : Fin (S1.C k).g // S1.isParTorus k j} → SwarmV5.SwarmStage1ParPunctureIdx S1 :=
        fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩)
    (s2b_stage1_thickening_lf S1)
    (fun t => ⟨(S1.t t.1).torusMap t.2.1 (torusBasisAMap extra05E_baseAttPt),
      V.hUtor_sub t ⟨torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩,
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr
        ⟨t.2.1, torusBasisAMap extra05E_baseAttPt, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)⟩)
    V.hUtor_small

/-- ChildB torus-corridor reservation bundle indexed directly by `(V, ρ_B, W, Z_obs)`. -/
structure Sub25ChildAGlueChildBReserves
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (ρ_B : Qv.Q.S.κ → ℝ)
    (W : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (Z_obs : Set M) where
  Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M
  hRoom_open : ∀ t, IsOpen (Room t)
  hRoom_sub : ∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t
  hRoom_small : ∀ t, HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (Room t)
  hεt1_64 : ∀ p : S2BPuncIdx Sel,
    W.old.ε_t1 p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64
  hVert_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := W.old.ε_min_tor t
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (W.old.τ_star p) (W.old.φ_star p)
        (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
        (1 + μ / 4) (1 + W.old.ε_s p - W.old.ε_t0 p) ⊆ V.V_inj t
  hHoriz_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2) (1 / 2) (1 / 8)
      (1 + W.old.ε_min_tor t / 8) (1 + W.old.ε_min_tor t / 4) ⊆ V.V_inj t
  hFar_Vinj : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + W.old.ε_min_tor t / 4) ⊆ V.V_inj t
  hVert_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ Z_obs
  hHoriz_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t) ⊆ Z_obs
  hFar_sub_Zobs : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W.old.ε_min_tor t) ⊆ Z_obs
  hVert_cpt : ∀ p : S2BPuncIdx Sel,
    IsCompact (cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
  hHoriz_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t))
  hFar_cpt : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_farReserve S1 t (W.old.ε_min_tor t))
  hVert_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ V.U_tor t
  hHoriz_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t) ⊆ V.U_tor t
  hFar_sub_Utor : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W.old.ε_min_tor t) ⊆ V.U_tor t
  hVert_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ Room t
  hHoriz_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t) ⊆ Room t
  hFar_sub_Room : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W.old.ε_min_tor t) ⊆ Room t
  hVert_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hHoriz_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hFar_fix : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W.old.ε_min_tor t)) (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hVert_stage : ∀ p : S2BPuncIdx Sel,
    Disjoint (cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hHoriz_stage : ∀ p : S2BPuncIdx Sel,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hFar_ret : ∀ p : S2BPuncIdx Sel, ∀ l : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W.old.ε_min_tor t)) (S1.B.swarmRetainedBase S1.ρ l)
  hVert_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    Disjoint (cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hHoriz_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W.old.ε_min_tor t))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hFar_exact : ∀ p : S2BPuncIdx Sel, ∀ m : Qv.Q.S.κ,
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W.old.ε_min_tor t)) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

/-! ## Private Opaque Margin & Corridor Helpers (Firewall against Kernel Unfolding) -/

section Helpers

variable {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
  {Sel : Extra05EPunctureSelection G}

/-- Per-torus positive margins + corridor packs, isolating `cdx25B2_exists_torus_corridor_margins`
from `Classical.choose` unfolding. -/
private structure Sub25TorMargin
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) (τm : ℝ) where
  a_vert : ℝ
  a_cor : ℝ
  ha_vert : 0 < a_vert
  ha_cor : 0 < a_cor
  hVert : ∀ {τ φ δ a b lo hi e : ℝ},
    τm / 2 ≤ τ - δ → |τ| + δ ≤ 1 / 16 → |φ| + δ ≤ 1 / 8 →
    1 < a → a ≤ lo → lo < hi → hi ≤ b → b ≤ 1 + 2 * e → 0 ≤ e → e < a_vert →
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
        cdxUltra25_radialDescentBand τ φ δ a b ⊆ V.V_inj t ∧
      (S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b) ⊆ V.U_tor t ∧
      IsCompact ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b)) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b)) (cdxUltra25_genericCoreSeamUnion G) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b)) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
      Disjoint ((S1.t t.1).torusMap t.2.1 ''
        (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
          cdxUltra25_radialDescentBand τ φ δ a b)) (⋃ l, (S1.T l).stage.toThickened.thickening)
  hVertRoom : ∀ {τ φ δ a b lo hi e : ℝ},
    |τ| + δ ≤ 1 / 16 → 1 < a → b ≤ 1 + 2 * e → 0 ≤ e → e < a_cor →
    (S1.t t.1).torusMap t.2.1 ''
      (cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) lo hi ''
        cdxUltra25_radialDescentBand τ φ δ a b) ⊆ Room t
  hCor : ∀ {μ : ℝ}, 0 < μ → μ < 2 * a_cor →
    cdx25B2_torusBox4D (τm / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ⊆ V.V_inj t ∧
    cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + μ / 4) ⊆ V.V_inj t ∧
    IsCompact (cdx25B2_horizReserve S1 t τm μ) ∧
    IsCompact (cdx25B2_farReserve S1 t μ) ∧
    cdx25B2_horizReserve S1 t τm μ ⊆ V.U_tor t ∧
    cdx25B2_farReserve S1 t μ ⊆ V.U_tor t ∧
    cdx25B2_horizReserve S1 t τm μ ⊆ Room t ∧
    cdx25B2_farReserve S1 t μ ⊆ Room t ∧
    Disjoint (cdx25B2_horizReserve S1 t τm μ) (cdxUltra25_genericCoreSeamUnion G) ∧
    Disjoint (cdx25B2_farReserve S1 t μ) (cdxUltra25_genericCoreSeamUnion G) ∧
    Disjoint (cdx25B2_horizReserve S1 t τm μ) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint (cdx25B2_farReserve S1 t μ) (cdxUltra25_fixedShellObs sep t.1 t.2.1) ∧
    Disjoint (cdx25B2_horizReserve S1 t τm μ) (⋃ l, (S1.T l).stage.toThickened.thickening) ∧
    (∀ l, Disjoint (cdx25B2_farReserve S1 t μ) (S1.B.swarmRetainedBase S1.ρ l)) ∧
    (∀ m, Disjoint (cdx25B2_horizReserve S1 t τm μ) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
    (∀ m, Disjoint (cdx25B2_farReserve S1 t μ) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)))

private lemma sub25_exists_torMargin
    {Z_ext : Set M} {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hCr : extra05E_crescentUnion Qv ⊆ Z_ext)
    (hS1_clear : P1AStage4Stage1Clear ε Z_ext S1)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (hRoom_open : ∀ t, IsOpen (Room t))
    (hRoom_sub : ∀ t, (S1.T t.1).stage.toThickened.thickening ⊆ Room t)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) {τm : ℝ} (hτm0 : 0 < τm) (hτm_le : τm ≤ 1 / 64) :
    Nonempty (Sub25TorMargin (G := G) V Room t τm) := by
  obtain ⟨a_vert, ha_vert, hVert⟩ :=
    cdxUltra25_exists_descent_reserve_margin G hFull hCr hS1_clear V t
      (thetaMin := τm / 2) (half_pos hτm0) (by linarith)
  obtain ⟨a_cor, ha_cor, hCor, hVertRoom⟩ :=
    cdx25B2_exists_torus_corridor_margins G hFull hCr hS1_clear V t
      (hRoom_open t) (hRoom_sub t) hτm0 hτm_le
  exact ⟨⟨a_vert, a_cor, ha_vert, ha_cor,
    fun h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 => by
      rcases hVert h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 with ⟨v1, v2, v3, v4, v5, v6, _⟩
      exact ⟨v1, v2, v3, v4, v5, v6⟩,
    hVertRoom, hCor⟩⟩

/-- Unpacked per-puncture ChildB corridor properties (O(1) field access). -/
private structure Sub25ChildBCorPack
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (W0 : CdxUltra25WideGlobalPlan Sel V ρ_B)
    (Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M)
    (p : S2BPuncIdx Sel) : Prop where
  hVert_Vinj :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    let μ := W0.old.ε_min_tor t
    cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) ''
      cdxUltra25_radialDescentBand (W0.old.τ_star p) (W0.old.φ_star p)
        (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64)
        (1 + μ / 4) (1 + W0.old.ε_s p - W0.old.ε_t0 p) ⊆ V.V_inj t
  hHoriz_Vinj :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2) (1 / 2) (1 / 8)
      (1 + W0.old.ε_min_tor t / 8) (1 + W0.old.ε_min_tor t / 4) ⊆ V.V_inj t
  hFar_Vinj :
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) 1 (1 + W0.old.ε_min_tor t / 4) ⊆ V.V_inj t
  hVert_cpt : IsCompact (cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
  hHoriz_cpt : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t))
  hFar_cpt : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    IsCompact (cdx25B2_farReserve S1 t (W0.old.ε_min_tor t))
  hVert_Utor : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ V.U_tor t
  hHoriz_Utor : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t) ⊆ V.U_tor t
  hFar_Utor : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W0.old.ε_min_tor t) ⊆ V.U_tor t
  hVert_Room : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ⊆ Room t
  hHoriz_Room : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t) ⊆ Room t
  hFar_Room : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdx25B2_farReserve S1 t (W0.old.ε_min_tor t) ⊆ Room t
  hVert_core : Disjoint (cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
    (cdxUltra25_genericCoreSeamUnion G)
  hHoriz_core : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t))
      (cdxUltra25_genericCoreSeamUnion G)
  hFar_core : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)) (cdxUltra25_genericCoreSeamUnion G)
  hVert_fix : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hHoriz_fix : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t))
      (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hFar_fix : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)) (cdxUltra25_fixedShellObs sep t.1 t.2.1)
  hVert_stage : Disjoint (cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
    (⋃ l, (S1.T l).stage.toThickened.thickening)
  hHoriz_stage : let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t))
      (⋃ l, (S1.T l).stage.toThickened.thickening)
  hFar_ret : ∀ l : Qv.Q.S.κ, let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)) (S1.B.swarmRetainedBase S1.ρ l)
  hVert_exact : ∀ m : Qv.Q.S.κ,
    Disjoint (cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hHoriz_exact : ∀ m : Qv.Q.S.κ, let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t))
      (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hFar_exact : ∀ m : Qv.Q.S.κ, let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    Disjoint (cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)) (SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))

private lemma sub25_corPack_of_margin
    {V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {W0 : CdxUltra25WideGlobalPlan Sel V ρ_B}
    {Room : SwarmV5.SwarmStage1ParPunctureIdx S1 → Set M}
    {hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false}
    (hSlab : Sub25ChildAGlueSlabSepData W0 hCaseA)
    (p : S2BPuncIdx Sel)
    {τm : ℝ} (hτm0 : 0 < τm) (hτm_le : τm ≤ 1 / 64)
    (hτm_eq : sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 = τm)
    (Mt : Sub25TorMargin (G := G) V Room (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) τm)
    (hEps_vert : W0.old.ε_s p < Mt.a_vert)
    (hEps_cor : W0.old.ε_s p < Mt.a_cor) :
    Sub25ChildBCorPack W0 Room p := by
  set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  set μ := W0.old.ε_min_tor t
  have hlow : τm / 2 ≤ W0.old.τ_star p - τm / 64 := by
    have hlo := hSlab.hτ_lower p; rw [hτm_eq] at hlo; linarith
  have hhigh : |W0.old.τ_star p| + τm / 64 ≤ 1 / 16 := by linarith [hSlab.hτ_tight p]
  have hpHi : |W0.old.φ_star p| + τm / 64 ≤ 1 / 8 := by linarith [hSlab.hφ_tight p]
  have hb : 1 + W0.old.ε_s p - W0.old.ε_t0 p ≤ 1 + 2 * W0.old.ε_s p := by
    linarith [(W0.old.hp_params p).hεs0, (W0.old.hp_params p).hεt0_pos]
  rcases Mt.hVert (τ := W0.old.τ_star p) (φ := W0.old.φ_star p) (δ := τm / 64)
      (a := 1 + μ / 4) (b := 1 + W0.old.ε_s p - W0.old.ε_t0 p) (lo := 1 + μ / 4) (hi := 1 + μ / 2)
      (e := W0.old.ε_s p) hlow hhigh hpHi (by linarith [W0.old.hεmin_pos t]) le_rfl
      (by linarith [W0.old.hεmin_pos t]) (by linarith [W0.old.hεmin_pos t])
      hb (W0.old.hp_params p).hεs0.le hEps_vert with ⟨v1, v2, v3, v4, v5, v6⟩
  have vRm := Mt.hVertRoom (τ := W0.old.τ_star p) (φ := W0.old.φ_star p) (δ := τm / 64)
    (a := 1 + μ / 4) (b := 1 + W0.old.ε_s p - W0.old.ε_t0 p) (lo := 1 + μ / 4) (hi := 1 + μ / 2)
    (e := W0.old.ε_s p) hhigh (by linarith [W0.old.hεmin_pos t]) hb (W0.old.hp_params p).hεs0.le hEps_cor
  have hμ_lt : μ < 2 * Mt.a_cor := by linarith [W0.old.hεmin_le p, (W0.old.hp_params p).hεt0_pos, hEps_cor]
  rcases Mt.hCor (W0.old.hεmin_pos t) hμ_lt with
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩
  refine {
    hVert_Vinj := by dsimp only; rw [hτm_eq]; exact v1
    hHoriz_Vinj := by dsimp only; rw [hτm_eq]; exact c1
    hFar_Vinj := c2
    hVert_cpt := by unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact v3
    hHoriz_cpt := by dsimp only; rw [hτm_eq]; exact c3
    hFar_cpt := c4
    hVert_Utor := by dsimp only; unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact v2
    hHoriz_Utor := by dsimp only; rw [hτm_eq]; exact c5
    hFar_Utor := c6
    hVert_Room := by dsimp only; unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact vRm
    hHoriz_Room := by dsimp only; rw [hτm_eq]; exact c7
    hFar_Room := c8
    hVert_core := by unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact v4
    hHoriz_core := by dsimp only; rw [hτm_eq]; exact c9
    hFar_core := c10
    hVert_fix := by dsimp only; unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact v5
    hHoriz_fix := by dsimp only; rw [hτm_eq]; exact c11
    hFar_fix := c12
    hVert_stage := by unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]; exact v6
    hHoriz_stage := by dsimp only; rw [hτm_eq]; exact c13
    hFar_ret := c14
    hVert_exact := fun m => by
      unfold cdxUltra25_selectedDescentReserve; rw [hτm_eq]
      exact v5.mono_right (fun _ hx => Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hx⟩)))
    hHoriz_exact := fun m => by dsimp only; rw [hτm_eq]; exact c15 m
    hFar_exact := c16 }

private lemma sub25_entry_snd0_ge
    {τ_m τ_s φ_s s_s ε_s ε_t0 ε_t1 c_Lam : ℝ} {tr_opp : Euc4 → Euc4} {sgn : Bool} {z : Euc4}
    (hτm0 : 0 < τ_m) (hεt1_pos : 0 < ε_t1) (hεt1_le : ε_t1 ≤ ε_s / 16)
    (hEps_tau : ε_s < τ_m / 2) (hτ_lo : 3 * τ_m / 4 < τ_s)
    (hDiff : ‖r2b_09b_straightEntryMap (isB := false) tr_opp τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn c_Lam z -
      r2b_09b_prodEntryMap τ_s φ_s s_s ε_t1 sgn c_Lam z‖ < τ_m / 4) :
    4 * τ_m ≤ (euc4SndCLM (r2b_09b_straightEntryMap (isB := false) tr_opp τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn c_Lam z)) 0 := by
  set Q := r2b_09b_straightEntryMap (isB := false) tr_opp τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn c_Lam
  have hdiff1 : |(euc4SndCLM (Q z)) 0 - (childA_wIn τ_s s_s ε_t1 sgn (euc4SndCLM z)) 0| < τ_m / 4 := by
    set dQ := Q z - r2b_09b_prodEntryMap τ_s φ_s s_s ε_t1 sgn c_Lam z
    have h3 : ‖euc4SndCLM dQ‖ ≤ ‖dQ‖ := by
      have hsq : ‖dQ‖ ^ 2 = ‖euc4FstCLM dQ‖ ^ 2 + ‖euc4SndCLM dQ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
          euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring
      nlinarith [hsq, norm_nonneg dQ, norm_nonneg (euc4SndCLM dQ), sq_nonneg ‖euc4FstCLM dQ‖]
    rw [map_sub] at h3
    have hPs : euc4SndCLM (r2b_09b_prodEntryMap τ_s φ_s s_s ε_t1 sgn c_Lam z) =
        childA_wIn τ_s s_s ε_t1 sgn (euc4SndCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hPs] at h3
    exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 0).trans_lt (h3.trans_lt hDiff)
  have hdiff2 : |(childA_wIn τ_s s_s ε_t1 sgn (euc4SndCLM z)) 0 - 8 * τ_s| ≤ 8 * ε_t1 := by
    rw [childA_wIn_apply0]
    have heq : 8 * (τ_s + ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1))) - 8 * τ_s =
        8 * ε_t1 * (if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
          else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)) := by ring
    rw [heq, abs_mul, abs_of_pos (by positivity)]
    have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)
        else -Real.sin ((1 / 8 : ℝ) * (euc4SndCLM z) 1)| ≤ 1 := by
      split_ifs <;> simpa [abs_neg] using Real.abs_sin_le_one _
    nlinarith [h1, hεt1_pos]
  linarith [(abs_lt.mp hdiff1).1, (abs_le.mp hdiff2).1, hεt1_le, hEps_tau, hτ_lo, hτm0]

end Helpers

/-- Constructs a single `Sub25ChildAGlueReservedPlanGNData` whose `Z_obs` and `W.Z` reserve
BOTH all ChildA corridor/slab sets AND all ChildB vertical/horizontal/far-torus corridor sets. -/
theorem sub25ChildAGlue_exists_joint_reserved_plan_and_GN
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b_ext : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb_ext : ∀ t, 0 < b_ext t) :
    ∃ R : Sub25ChildAGlueReservedPlanGNData Qv hLift S1 sep G Sel hCaseA b_ext,
      Nonempty (Sub25ChildAGlueChildBReserves R.V R.ρ_B R.W R.Z_obs) := by
  classical
  have hCr : extra05E_crescentUnion Qv ⊆
      outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv :=
    subset_union_right
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  obtain ⟨ρ_B, _, hρB_cl, hρB_disj⟩ := s2b_exists_bB_thin_rho Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hS1_clear
  let TIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  have hRoom_ex (t : TIdx) : ∃ U : Set M, IsOpen U ∧
      (S1.T t.1).stage.toThickened.thickening ⊆ U ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) U := by
    have hSmall : HasControlDiameter r (stage4TwoRoundEta_v4 η_fill)
        (S1.T t.1).stage.toThickened.thickening :=
      fun a ha b hb => (S1.stage1_small_capSep t.1 a ha b hb).trans_le
        ((stage4CapSepRadius_le_target_A3 _ _).trans (stage4TargetRadius_lt_etaFill_A3 _ _).le)
    exact s2b_exists_open_nhd_controlDiam P.continuous_r
      (S1.T t.1).stage.toThickened.isCompact_thickening hSmall
  choose Room hRoom_open hRoom_sub hRoom_small using hRoom_ex
  -- Opaque `TG` firewall (no `Classical.choice` unfolding inside `b_all` / `Z_res` / `R`):
  obtain ⟨TG⟩ : Nonempty (∀ y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      (hyA : y.2.1.isRight = false) →
        Sub25ChildAGlueCaseATargetGeom Qv hLift S1 sep G Sel V y hyA) :=
    ⟨fun y hyA => Classical.choice
      (sub25ChildAGlue_exists_caseATargetGeom Qv hLift hFull outCaps probe S1 hS1_clear sep G Sel V y hyA)⟩
  let S_res (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KC_res ∪ (TG y.1 y.2).KSlab (1 - (TG y.1 y.2).c_Lam / 64)
  have hSres_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      IsCompact (S_res y) ∧
      S_res y ⊆ Set.range (sep.M_B1 (r2bChildATargetLabel sep y.1)).disc.framing ∧
      (∀ z, Disjoint (S_res y) (Set.range (G.C z).disc.core)) ∧
      (∀ k, Disjoint (S_res y) (S1.T k).stage.toThickened.thickening) := by
    have h1 := sub25ChildAGlue_KC_res_props hS1_clear (TG y.1 y.2)
    have h2 := sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2)
      (by linarith [(TG y.1 y.2).hcLam0] : 1 - (TG y.1 y.2).c_Lam / 64 < 1)
    exact ⟨h1.1.union h2.1, union_subset h1.2.1 h2.2.1,
      fun z => Disjoint.union_left (h1.2.2.1 z) (h2.2.2.1 z),
      fun k => Disjoint.union_left (h1.2.2.2 k) (h2.2.2.2 k)⟩
  obtain ⟨Z_res, hZres_eq⟩ : ∃ Z_res : Set M, Z_res = ⋃ y, S_res y := ⟨_, rfl⟩
  have hZres_all := hZres_eq ▸ sub25ChildAGlue_caseA_union_closed_and_clear S_res
    (fun y => (hSres_props y).1) (fun y => (hSres_props y).2.1)
    (fun y z => (hSres_props y).2.2.1 z) (fun y k => (hSres_props y).2.2.2 k)
  choose a_res ha_res hAvoid_res using
    fun t : TIdx => cdx25p1_wide_shell_reserve_closed_off_stage1 Z_res hZres_all.1 hZres_all.2.1 t
  choose a_V ha_V hWide_V using
    fun t : TIdx => cdx25p1_wide_shell_ceiling_in_open (V.V_inj t) (V.hVinj_open t) (V.hMod_Vinj t)
  let yOfTor (t : TIdx) := s2bBranchOfTor sep.hG_eq t false
  have hyOfTor_A (t : TIdx) : (yOfTor t).2.1.isRight = false := s2bBranchOfTor_isRight sep.hG_eq t false
  let τmTor (t : TIdx) : ℝ := sub25ChildAGlue_tauMin Sel (yOfTor t)
  have hτmTor (t : TIdx) : 0 < τmTor t ∧ τmTor t ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel (yOfTor t)
  -- Opaque `M_tor` firewall (zero `choose` on 16-conjunct theorem!):
  obtain ⟨M_tor⟩ : Nonempty (∀ t : TIdx, Sub25TorMargin (G := G) V Room t (τmTor t)) :=
    ⟨fun t => Classical.choice
      (sub25_exists_torMargin (G := G) hFull hCr hS1_clear V Room hRoom_open hRoom_sub t
        (hτmTor t).1 (hτmTor t).2)⟩
  let b_all (t : TIdx) : ℝ :=
    min (min (a_res t) (a_V t))
      (min (min ((16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry) (τmTor t / 2))
        (min (b_ext t) (min (min (M_tor t).a_vert (M_tor t).a_cor) (τmTor t / 4))))
  have hb_all_pos (t : TIdx) : 0 < b_all t :=
    lt_min (lt_min (ha_res t) (ha_V t))
      (lt_min (lt_min (mul_pos (by norm_num) (TG (yOfTor t) (hyOfTor_A t)).hδent0) (half_pos (hτmTor t).1))
        (lt_min (hb_ext t) (lt_min (lt_min (M_tor t).ha_vert (M_tor t).ha_cor) (by linarith [(hτmTor t).1]))))
  obtain ⟨W0, hW0_small, hSlab⟩ := sub25ChildAGlue_exists_wideGlobalPlan_slabSep Qv hLift hFull hCr
    outCaps S1 hS1_clear hExt sep G Sel V hρB_cl hρB_disj hCaseA b_all hb_all_pos
  have hy_eq_tor (p : S2BPuncIdx Sel) :
      (Sel.partner p.1 p.2).1 = yOfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
    have h1 := s2b_eq_branchOfTor_of_torusIdx (y := (Sel.partner p.1 p.2).1) rfl
    rw [hCaseA p] at h1; exact h1
  have hτm_eq (p : S2BPuncIdx Sel) :
      sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 =
        τmTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    congrArg (sub25ChildAGlue_tauMin Sel) (hy_eq_tor p)
  have hEps_entry (p : S2BPuncIdx Sel) :
      W0.old.ε_s p + 3 * W0.old.ε_t0 p < (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have h1 : W0.old.ε_s p < (16 / 19 : ℝ) * (TG (yOfTor t) (hyOfTor_A t)).δ_entry :=
      (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 : W0.old.ε_t0 p ≤ W0.old.ε_s p / 16 := (W0.old.hp_params p).hεt0_le.trans (W0.old.hp_params p).hεt1_le
    have hEq_δ : (TG (yOfTor t) (hyOfTor_A t)).δ_entry = (TG (Sel.partner p.1 p.2).1 (hCaseA p)).δ_entry := by
      have hcongr : ∀ {a b : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
          (ha : a.2.1.isRight = false) (hb : b.2.1.isRight = false), a = b →
          (TG a ha).δ_entry = (TG b hb).δ_entry := by rintro a _ ha hb rfl; rfl
      exact hcongr _ _ (hy_eq_tor p).symm
    rw [hEq_δ] at h1; linarith
  have hEps_tau (p : S2BPuncIdx Sel) : W0.old.ε_s p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 2 := by
    rw [hτm_eq p]
    exact (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hEps_t1_64 (p : S2BPuncIdx Sel) :
      W0.old.ε_t1 p < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 64 := by
    have h1 : W0.old.ε_s p < τmTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) / 4 :=
      (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))
    rw [hτm_eq p]; linarith [(W0.old.hp_params p).hεt1_le]
  have hCorPack (p : S2BPuncIdx Sel) : Sub25ChildBCorPack W0 Room p :=
    sub25_corPack_of_margin hSlab p (hτmTor _).1 (hτmTor _).2 (hτm_eq p) (M_tor _)
      ((hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))))
      ((hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))))
  -- Entry-slab max radius `r_hi_W`:
  choose B_both hBboth_cLam using fun p (sgn : Bool) =>
    (TG (Sel.partner p.1 p.2).1 (hCaseA p)).hEntry_inst
      (W0.old.hp_params p) (hSlab.hτ_tight p) (hSlab.hφ_tight p) (hSlab.hs_tight p) (hEps_entry p) sgn
  let K_ent_dom : Set Euc4 := {z : Euc4 | 29 / 32 ≤ ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1}
  have hKent_cpt : IsCompact K_ent_dom := by
    refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
      ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
        ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
          (isClosed_le euc4SndCLM.continuous.norm continuous_const))) (fun z hz => ?_)
    rw [mem_closedBall_zero_iff]
    have hsq : ‖z‖ ^ 2 = ‖euc4FstCLM z‖ ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [euc4FstCLM, euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        euc4ToEuc2Prod, mkEuc2, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      ring
    nlinarith [hsq, hz.2.1, hz.2.2, norm_nonneg z, norm_nonneg (euc4FstCLM z), norm_nonneg (euc4SndCLM z)]
  have hKent_ne : K_ent_dom.Nonempty := ⟨euc2ProdToEuc4 (torusBaseE0, 0), by
    refine ⟨?_, ?_, ?_⟩
    · change (29 / 32 : ℝ) ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]; norm_num
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_torusBaseE0]
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero]; norm_num⟩
  have hrMax_ex (p : S2BPuncIdx Sel) (sgn : Bool) :
      ∃ r_m : ℝ, r_m < 1 ∧ ∀ z ∈ K_ent_dom,
        ‖euc4FstCLM (r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
          (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
          (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam z)‖ ≤ r_m := by
    let Q := r2b_09b_straightEntryMap (isB := false) (TG (Sel.partner p.1 p.2).1 (hCaseA p)).tr_opp
      (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
      (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn (B_both p sgn).c_Lam
    have hcont : ContinuousOn (fun z => ‖euc4FstCLM (Q z)‖) K_ent_dom :=
      euc4FstCLM.continuous.norm.comp_continuousOn ((B_both p sgn).hQ_cd.continuousOn.mono (B_both p sgn).hKent_UQ)
    obtain ⟨z₀, hz₀, hmax⟩ := hKent_cpt.exists_isMaxOn hKent_ne hcont
    exact ⟨‖euc4FstCLM (Q z₀)‖, ((B_both p sgn).hQ_bounds z₀ hz₀.1 hz₀.2.1 hz₀.2.2).2.1, fun z hz => hmax hz⟩
  choose r_max hrMax_lt1 hrMax_le using hrMax_ex
  let r_hi_W (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : ℝ :=
    let F := (s2b_inPunc_finite Sel y.1).toFinset
    if hne : F.Nonempty then max ((TG y.1 y.2).r_cor_hi) (F.sup' hne fun p => max (r_max p false) (r_max p true))
    else (TG y.1 y.2).r_cor_hi
  have hrhiW_lt1 (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :
      r_hi_W y < 1 := by
    dsimp only [r_hi_W]; split_ifs with hne
    · exact max_lt (TG y.1 y.2).hrcor_lt1 ((Finset.sup'_lt_iff hne).mpr fun p _ => max_lt (hrMax_lt1 p false) (hrMax_lt1 p true))
    · exact (TG y.1 y.2).hrcor_lt1
  let S_slabW (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) : Set M :=
    (TG y.1 y.2).KSlab (r_hi_W y)
  have hSslabW_props (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // y.2.1.isRight = false}) :=
    sub25ChildAGlue_KSlab_props hS1_clear (TG y.1 y.2) (hrhiW_lt1 y)
  obtain ⟨Z_slabW, hZslabW_eq⟩ : ∃ Z_slabW : Set M, Z_slabW = ⋃ y, S_slabW y := ⟨_, rfl⟩
  have hZslabW_all := hZslabW_eq ▸ sub25ChildAGlue_caseA_union_closed_and_clear S_slabW
    (fun y => (hSslabW_props y).1) (fun y => (hSslabW_props y).2.1)
    (fun y z => (hSslabW_props y).2.2.1 z) (fun y k => (hSslabW_props y).2.2.2 k)
  let S_B (p : S2BPuncIdx Sel) : Set M :=
    let t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) ∪
      cdx25B2_horizReserve S1 t (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) (W0.old.ε_min_tor t) ∪
      cdx25B2_farReserve S1 t (W0.old.ε_min_tor t)
  have hSB_lf : LocallyFinite S_B := fun pt => by
    obtain ⟨U, hUpt, hUfin⟩ := sub25ChildAGlue_voronoi_Utor_lf V pt
    refine ⟨U, hUpt, (hUfin.biUnion fun t _ => s2b_inTor_finite Sel t).subset ?_⟩
    rintro p ⟨w, hwS, hwU⟩
    have hsub : S_B p ⊆ V.U_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
      union_subset (union_subset (hCorPack p).hVert_Utor (hCorPack p).hHoriz_Utor) (hCorPack p).hFar_Utor
    exact mem_biUnion ⟨w, hsub hwS, hwU⟩ rfl
  obtain ⟨Z_childB, hZchildB_eq⟩ : ∃ Z_childB : Set M, Z_childB = ⋃ p, S_B p := ⟨_, rfl⟩
  have hZchildB_cl : IsClosed Z_childB := hZchildB_eq ▸
    hSB_lf.isClosed_iUnion fun p =>
      (((hCorPack p).hVert_cpt.union (hCorPack p).hHoriz_cpt).union (hCorPack p).hFar_cpt).isClosed
  have hZchildB_core : Disjoint Z_childB (cdxUltra25_genericCoreSeamUnion G) := hZchildB_eq ▸
    disjoint_iUnion_left.mpr fun p =>
      Disjoint.union_left (Disjoint.union_left (hCorPack p).hVert_core (hCorPack p).hHoriz_core) (hCorPack p).hFar_core
  -- Opaque `Z_obs` and `W` firewall:
  obtain ⟨Z_obs, hZobs_eq⟩ : ∃ Z_obs : Set M, Z_obs = (Z_res ∪ Z_slabW) ∪ Z_childB := ⟨_, rfl⟩
  have hZobs_cl : IsClosed Z_obs := hZobs_eq ▸ (hZres_all.1.union hZslabW_all.1).union hZchildB_cl
  have hZobs_core : Disjoint Z_obs (cdxUltra25_genericCoreSeamUnion G) := hZobs_eq ▸
    Disjoint.union_left (Disjoint.union_left hZres_all.2.2 hZslabW_all.2.2) hZchildB_core
  obtain ⟨W, hW_eq⟩ : ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      W = cdx25p1_widePlan_reserve W0 Z_obs hZobs_cl hZobs_core := ⟨_, rfl⟩
  have hW_old : W.old = W0.old := by rw [hW_eq]; rfl
  have hW_tilt : W.tilt = W0.tilt := by rw [hW_eq]; rfl
  have hW_Z : Z_obs ⊆ W.Z := by rw [hW_eq]; exact subset_union_right
  have hSelDes_eq (p : S2BPuncIdx Sel) :
      cdxUltra25_selectedDescentReserve W p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) =
        cdxUltra25_selectedDescentReserve W0 p (sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1) := by
    rw [hW_eq]; rfl
  obtain ⟨GN⟩ := cdxUltra25_exists_wideGluedNeckAndOuterData Qv hLift hFull outCaps S1 sep G Sel V W hCaseA
  obtain ⟨RB⟩ : Nonempty (Sub25ChildAGlueChildBReserves V ρ_B W Z_obs) := ⟨{
    Room := Room, hRoom_open := hRoom_open, hRoom_sub := hRoom_sub, hRoom_small := hRoom_small
    hεt1_64 := fun p => by rw [hW_old]; exact hEps_t1_64 p
    hVert_Vinj := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hVert_Vinj
    hHoriz_Vinj := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_Vinj
    hFar_Vinj := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_Vinj
    hVert_sub_Zobs := fun p => by
      rw [hSelDes_eq p, hZobs_eq, hZchildB_eq]
      exact ((subset_union_left.trans subset_union_left).trans (Set.subset_iUnion S_B p)).trans subset_union_right
    hHoriz_sub_Zobs := fun p => by
      dsimp only; rw [hW_old, hZobs_eq, hZchildB_eq]
      exact ((subset_union_right.trans subset_union_left).trans (Set.subset_iUnion S_B p)).trans subset_union_right
    hFar_sub_Zobs := fun p => by
      dsimp only; rw [hW_old, hZobs_eq, hZchildB_eq]
      exact (subset_union_right.trans (Set.subset_iUnion S_B p)).trans subset_union_right
    hVert_cpt := fun p => by rw [hSelDes_eq p]; exact (hCorPack p).hVert_cpt
    hHoriz_cpt := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_cpt
    hFar_cpt := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_cpt
    hVert_sub_Utor := fun p => by dsimp only; rw [hSelDes_eq p]; exact (hCorPack p).hVert_Utor
    hHoriz_sub_Utor := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_Utor
    hFar_sub_Utor := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_Utor
    hVert_sub_Room := fun p => by dsimp only; rw [hSelDes_eq p]; exact (hCorPack p).hVert_Room
    hHoriz_sub_Room := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_Room
    hFar_sub_Room := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_Room
    hVert_fix := fun p => by dsimp only; rw [hSelDes_eq p]; exact (hCorPack p).hVert_fix
    hHoriz_fix := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_fix
    hFar_fix := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_fix
    hVert_stage := fun p => by rw [hSelDes_eq p]; exact (hCorPack p).hVert_stage
    hHoriz_stage := fun p => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_stage
    hFar_ret := fun p l => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_ret l
    hVert_exact := fun p m => by rw [hSelDes_eq p]; exact (hCorPack p).hVert_exact m
    hHoriz_exact := fun p m => by dsimp only; rw [hW_old]; exact (hCorPack p).hHoriz_exact m
    hFar_exact := fun p m => by dsimp only; rw [hW_old]; exact (hCorPack p).hFar_exact m }⟩
  refine ⟨{
    V := V, ρ_B := ρ_B, hρB_cl := hρB_cl, hρB_disj := hρB_disj, TG := TG, W := W
    hSlab := by rw [hW_eq]; exact hSlab
    hSmall_ext := fun p => by
      rw [hW_old]; exact (hW0_small p).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    hEps_tau := fun p => by rw [hW_old]; exact hEps_tau p
    hWideV := fun p sgn => by
      rw [hW_old, hW_tilt]
      exact hWide_V (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_right _ _))) sgn
    GN := GN, Z_res := Z_res, Z_obs := Z_obs
    hZobs_cl := hZobs_cl, hZobs_core := hZobs_core
    hZres_sub_Zobs := hZobs_eq ▸ subset_union_left.trans subset_union_left
    hZobs_sub_WZ := hW_Z
    hKC_sub_Zres := fun y hyA => hZres_eq ▸ subset_union_left.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hKSlabIn_sub_Zres := fun y hyA => hZres_eq ▸ subset_union_right.trans (Set.subset_iUnion S_res ⟨y, hyA⟩)
    hRaw_disj_Zres := fun p s => by
      rw [hW_old, hW_tilt]
      exact hAvoid_res (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (W0.old.hp_params p) s (W0.tilt p)
        ((hW0_small p).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    entryB := fun p => by rw [hW_old]; exact B_both p (GN.glued p).sgnV1
    hEntry_cLam := fun p => by
      dsimp only; rw [hW_eq]; exact hBboth_cLam p (GN.glued p).sgnV1
    hEntry_sub_Zobs := fun p z hz1 hz2 hz3 => by
      dsimp only; rw [hW_eq]
      set y := (Sel.partner p.1 p.2).1
      set sgn := (GN.glued p).sgnV1
      set B := B_both p sgn
      set Q := r2b_09b_straightEntryMap (isB := false) (TG y (hCaseA p)).tr_opp
        (W0.old.τ_star p) (W0.old.φ_star p) (W0.old.s_star p)
        (W0.old.ε_s p) (W0.old.ε_t0 p) (W0.old.ε_t1 p) sgn B.c_Lam
      have hQb := B.hQ_bounds z hz1 hz2 hz3
      have hr_le : ‖euc4FstCLM (Q z)‖ ≤ r_hi_W ⟨y, hCaseA p⟩ := by
        have h1 : ‖euc4FstCLM (Q z)‖ ≤ r_max p sgn := hrMax_le p sgn z ⟨hz1, hz2, hz3⟩
        have hp_in : p ∈ (s2b_inPunc_finite Sel y).toFinset := (s2b_inPunc_finite Sel y).mem_toFinset.mpr rfl
        have h2 : r_max p sgn ≤ r_hi_W ⟨y, hCaseA p⟩ := by
          dsimp only [r_hi_W]; rw [dite_eq_left ⟨p, hp_in⟩]
          refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (Finset.le_sup' (fun q => max (r_max q false) (r_max q true)) hp_in)
          cases sgn <;> [exact le_max_left _ _; exact le_max_right _ _]
        exact h1.trans h2
      have hsnd0_ge : 4 * sub25ChildAGlue_tauMin Sel y ≤ (euc4SndCLM (Q z)) 0 :=
        sub25_entry_snd0_ge (sub25ChildAGlue_tauMin_bounds Sel y).1 (W0.old.hp_params p).hεt1_pos
          (W0.old.hp_params p).hεt1_le (hEps_tau p) (hSlab.hτ_lower p) hQb.2.2.2.1
      rw [hZobs_eq, hZslabW_eq]
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨y, hCaseA p⟩, Q z, ⟨hQb.1.le, hr_le, hQb.2.2.1.le, hsnd0_ge⟩, rfl⟩)) }, ⟨RB⟩⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_voronoi_Utor_lf
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_joint_reserved_plan_and_GN

end Poincare4DModern.Core
