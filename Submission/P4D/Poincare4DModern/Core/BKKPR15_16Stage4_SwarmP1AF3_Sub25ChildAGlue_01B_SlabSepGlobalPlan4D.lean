import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01A_SlabSepPlanStagesAB4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlan4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub2.5 Concrete Case-A `ChildA` Gluing — Module 01B: Slab-Separated Global & Wide Shell Plans
(`BKKPR15_16Stage4_SwarmP1AF3_Sub25ChildAGlue_01B_SlabSepGlobalPlan4D`)

Completes Stage C (per-torus sequential halving) on top of `Sub25ChildAGlue_01A` and exports:
1. `Sub25ChildAGlueSlabSepProps`: explicit pre-plan `τ_min` lower bound (`(3/4) * τ_min y < τ_star p`),
   strict pairwise vertical `τ`-slab separation (`τ_min y / 2 < |τ_star p₁ - τ_star p₂|` for `p₁ ≠ p₂`
   targeting `y`), factor-two same-torus radial separation, and tight angular bounds.
2. `sub25ChildAGlue_exists_globalShellPlan_slabSep`: global `S2BGlobalShellPlan` below any positive
   per-torus ceiling `a t`.
3. `sub25ChildAGlue_exists_wideGlobalPlan_slabSep`: wide Case-A plan `CdxUltra25WideGlobalPlan`
   carrying `Sub25ChildAGlueSlabSepProps W.old` below any positive per-torus ceiling `b t`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Exported tight angular, vertical `τ`-slab separation, and factor-two radial separation
properties of a global shell plan `Plan`. -/
structure Sub25ChildAGlueSlabSepProps
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B) : Prop where
  hτmin_eq : ∀ y, Plan.τ_min y = sub25ChildAGlue_tauMin Sel y
  hτ_pos : ∀ p, 0 < Plan.τ_star p
  hτ_tight : ∀ p, |Plan.τ_star p| ≤ 1 / 32
  hφ_tight : ∀ p, |Plan.φ_star p| ≤ 1 / 64
  hs_tight : ∀ p, |Plan.s_star p| ≤ 1 / 64
  hτ_close : ∀ p, |Plan.τ_star p - Plan.τ_p p| < sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 4
  hτ_lower : ∀ p, (3 / 4 : ℝ) * sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 < Plan.τ_star p
  hτ_sep : ∀ p₁ p₂ : S2BPuncIdx Sel,
    (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1 → p₁ ≠ p₂ →
    sub25ChildAGlue_tauMin Sel (Sel.partner p₁.1 p₁.2).1 / 2 < |Plan.τ_star p₁ - Plan.τ_star p₂|
  hεt1_le_tau : ∀ p, Plan.ε_t1 p ≤ sub25ChildAGlue_tauMin Sel (Sel.partner p.1 p.2).1 / 8
  hHalf_sep : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
    s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 =
      s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
    Plan.ε_s p₂ < Plan.ε_s p₁ / 2 ∨ Plan.ε_s p₁ < Plan.ε_s p₂ / 2
  hTilt : ∀ p, |Plan.τ_star p| + (5 / 4 : ℝ) * Plan.ε_t1 p ≤ 1 / 16
  hRadial : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
    s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 =
      s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
    Plan.ε_t0 p₁ + Plan.ε_t0 p₂ < |Plan.ε_s p₁ - Plan.ε_s p₂|

theorem sub25ChildAGlue_exists_globalShellPlan_slabSep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (a : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (ha : ∀ t, 0 < a t) :
    ∃ Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B,
      (∀ p, Plan.ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      Sub25ChildAGlueSlabSepProps Plan := by
  classical
  obtain ⟨H⟩ := sub25ChildAGlue_exists_preHalvingData Qv hLift hCorner_pw hFull hCr_sub
    outCaps S1 hClear sep G Sel V hρB_cl hρB_disj
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  let TorIdx := SwarmV5.SwarmStage1ParPunctureIdx S1
  let τ_min (y : Idx) : ℝ := sub25ChildAGlue_tauMin Sel y
  have hτmin (y : Idx) : 0 < τ_min y ∧ τ_min y ≤ 1 / 64 := sub25ChildAGlue_tauMin_bounds Sel y
  let inTorFin (t : TorIdx) : Finset (S2BPuncIdx Sel) := (s2b_inTor_finite Sel t).toFinset
  let nT (t : TorIdx) : ℕ := (inTorFin t).card
  let eT (t : TorIdx) : Fin (nT t) ≃ {p : S2BPuncIdx Sel // s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t} :=
    ((inTorFin t).equivFin.symm).trans
      (Equiv.subtypeEquivRight fun _ => Set.Finite.mem_toFinset (s2b_inTor_finite Sel t))
  let ε_base (t : TorIdx) : ℝ :=
    min (min (H.ε_th t false) (H.ε_th t true))
      (min (min ((H.δ_col_opp t false) / 2) ((H.δ_col_opp t true) / 2))
        (if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne H.δ_far_p else 1))
  have hεbase0 (t : TorIdx) : 0 < ε_base t := by
    refine lt_min (lt_min (H.hεth0 t false) (H.hεth0 t true))
      (lt_min (lt_min (half_pos (H.hδcol_opp t false).1) (half_pos (H.hδcol_opp t true).1)) ?_)
    split_ifs with hne
    · exact (Finset.lt_inf'_iff hne).mpr fun p _ => H.hδfar0 p
    · norm_num
  let ShellTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
  let PSpec (p : S2BPuncIdx Sel) (ε_max : ℝ) (u : ShellTuple) : Prop :=
    let y := (Sel.partner p.1 p.2).1
    let r_hit := u.1; let τ_s := u.2.1; let φ_s := u.2.2.1; let s_s := u.2.2.2.1
    let ε_s := u.2.2.2.2.1; let δ_t := u.2.2.2.2.2
    H.r_col_hit p < r_hit ∧ r_hit < 1 ∧ 0 < ε_s ∧ ε_s < ε_max ∧ ε_s ≤ 1 / 64 ∧
    |τ_s - H.τ_p p| < τ_min y / 4 ∧ |τ_s| ≤ 1 / 32 ∧
    |φ_s| < min (τ_min y / 4) ε_max ∧ |φ_s| ≤ 1 / 64 ∧
    |s_s| < min (τ_min y / 4) ε_max ∧ |s_s| ≤ 1 / 64 ∧
    0 < δ_t ∧ δ_t ≤ ε_s / 16 ∧
    ∀ {ε_t0 ε_t1 : ℝ}, 0 < ε_t0 → ε_t0 ≤ ε_t1 → ε_t1 < δ_t → ∀ sgn : Bool,
      let S := s2bShellPinched y.2.1.isRight τ_s φ_s s_s ε_s ε_t0 ε_t1 sgn
      S2BShellParams τ_s φ_s s_s ε_s ε_t0 ε_t1 ∧
      S (torusChordMap 0) = (H.tr y).H (euc2ProdToEuc4 (r_hit • rotAngle2D (H.τ_p p) torusAntiE0, 0)) ∧
      (∀ w ∈ Metric.ball (0 : Euc4) (H.r_H_hit p),
        S (torusChordMap w) ∈ (H.tr y).V_col ∧
        ‖(H.tr y).H_inv (S (torusChordMap w)) - euc2ProdToEuc4 (r_hit • rotAngle2D (H.τ_p p) torusAntiE0, 0)‖ <
          min (min (H.R_Ψ p) (H.ε_Ψ p)) ((1 - H.r_1 y) / 2)) ∧
      Function.Bijective (euc4SndCLM.comp ((fderiv ℝ ((H.tr y).H_inv ∘ S ∘ torusChordMap) 0).comp
        (euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))))) ∧
      (∀ u : Euc 2, 0 < ‖u‖ → ‖u‖ < H.r_H_hit p →
        euc4SndCLM ((H.tr y).H_inv (S (torusChordMap (euc2ProdToEuc4 (u, 0))))) ≠ 0) ∧
      (∀ r ∈ Set.Icc (H.r_col_hit p) r_hit,
        (H.tr y).H (euc2ProdToEuc4 (r • rotAngle2D (H.τ_p p) torusAntiE0, 0)) ∉
          S '' (swarmFullThickTorus4D ∩
            {z : Euc4 | (H.r_H_hit p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
              ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}))
  have hTorChoice (t : TorIdx) :=
    s2b_fin_seq_halving (nT t) (α := fun _ => ShellTuple)
      (val := fun _ u => u.2.2.2.2.1)
      (P := fun i ε_max u => PSpec (eT t i).1 ε_max u)
      (min (a t) (ε_base t)) (lt_min (ha t) (hεbase0 t)) (fun i ε_max hεm => by
        obtain ⟨rh, τs, φs, ss, εs, δt, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
          H.hHitBuilder (eT t i).1 ε_max hεm
        exact ⟨(rh, τs, φs, ss, εs, δt), ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h3, h4⟩)
  choose fTor bTor hbTor hfTor hSepTor using hTorChoice
  let idxT (p : S2BPuncIdx Sel) : Fin (nT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) :=
    (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)).symm ⟨p, rfl⟩
  have hidxT_eq (p : S2BPuncIdx Sel) :
      (eT (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1 = p :=
    congrArg Subtype.val ((eT _).apply_symm_apply ⟨p, rfl⟩)
  let tup (p : S2BPuncIdx Sel) : ShellTuple :=
    fTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let bnd (p : S2BPuncIdx Sel) : ℝ :=
    bTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)
  let r_hit (p : S2BPuncIdx Sel) : ℝ := (tup p).1
  let τ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.1
  let φ_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.1
  let s_star (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.1
  let ε_s (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.1
  let δ_t (p : S2BPuncIdx Sel) : ℝ := (tup p).2.2.2.2.2
  let ε_t0 (p : S2BPuncIdx Sel) : ℝ :=
    min (δ_t p / 2) (min (ε_s p / 8) (τ_min (Sel.partner p.1 p.2).1 / 8))
  let ε_t1 (p : S2BPuncIdx Sel) : ℝ := ε_t0 p
  have hPspec (p : S2BPuncIdx Sel) : PSpec p (bnd p) (tup p) := by
    have h := (hfTor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (idxT p)).1
    rwa [hidxT_eq p] at h
  have hεb_le (p : S2BPuncIdx Sel) : bnd p ≤ ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    ((hbTor _ _).2).trans (min_le_right _ _)
  have hεceiling (p : S2BPuncIdx Sel) : ε_s p < a (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hPspec p).2.2.2.1.trans_le (((hbTor _ _).2).trans (min_le_left _ _))
  have hεt0_pos (p : S2BPuncIdx Sel) : 0 < ε_t0 p :=
    lt_min (half_pos (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
      (lt_min (by linarith only [(hPspec p).2.2.1]) (by linarith only [(hτmin (Sel.partner p.1 p.2).1).1]))
  have hεt0_lt_δt (p : S2BPuncIdx Sel) : ε_t0 p < δ_t p :=
    (min_le_left _ _).trans_lt (half_lt_self (hPspec p).2.2.2.2.2.2.2.2.2.2.2.1)
  have hPbuild (p : S2BPuncIdx Sel) (sgn : Bool) :=
    (hPspec p).2.2.2.2.2.2.2.2.2.2.2.2.2 (hεt0_pos p) le_rfl (hεt0_lt_δt p) sgn
  have hεs_lt_th (p : S2BPuncIdx Sel) :
      ε_s p < H.ε_th (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight := by
    have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
      (hPspec p).2.2.2.1.trans_le (hεb_le p)
    cases (Sel.partner p.1 p.2).1.2.1.isRight
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    · exact hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hTh_p (p : S2BPuncIdx Sel) (sgn : Bool) :=
    H.hTh_spec (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) (Sel.partner p.1 p.2).1.2.1.isRight
      (hPbuild p sgn).1 sgn (hεs_lt_th p)
  have hbnd_le_far (p : S2BPuncIdx Sel) : bnd p ≤ H.δ_far_p p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp_in : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    refine (hεb_le p).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    rw [dite_eq_left ⟨p, hp_in⟩]; exact Finset.inf'_le H.δ_far_p hp_in
  have hS_sub_Vinj (p : S2BPuncIdx Sel) (sgn : Bool) :
      s2bShellPinched (Sel.partner p.1 p.2).1.2.1.isRight (τ_star p) (φ_star p) (s_star p)
        (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D ⊆
        V.V_inj (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
    (hTh_p p sgn).2.2.1.trans (H.hVth_sub _ _)
  let ε_min_tor (t : TorIdx) : ℝ :=
    if hne : (inTorFin t).Nonempty then (inTorFin t).inf' hne (fun p => ε_s p - ε_t0 p) else 1 / 64
  have hεmin_pos (t : TorIdx) : 0 < ε_min_tor t := by
    dsimp only [ε_min_tor]; split_ifs with hne
    · rw [Finset.lt_inf'_iff hne]; intro p _
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      linarith only [(hPspec p).2.2.1, h1]
    · norm_num
  have hεmin_le (p : S2BPuncIdx Sel) :
      ε_min_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) ≤ ε_s p - ε_t0 p := by
    set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    have hp : p ∈ inTorFin t := (s2b_inTor_finite Sel t).mem_toFinset.mpr rfl
    dsimp only [ε_min_tor]; rw [dite_eq_left ⟨p, hp⟩]
    exact Finset.inf'_le (fun q => ε_s q - ε_t0 q) hp
  have hHalf_sep : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 =
        s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      ε_s p₂ < ε_s p₁ / 2 ∨ ε_s p₁ < ε_s p₂ / 2 := by
    intro p₁ p₂ hne ht
    set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
    let i₁ : Fin (nT t₁) := (eT t₁).symm ⟨p₁, rfl⟩
    let i₂ : Fin (nT t₁) := (eT t₁).symm ⟨p₂, ht.symm⟩
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by
      have h' := congrArg (fun k => (eT t₁ k).1) h
      simpa [i₁, i₂] using h')
    have hεs_of : ∀ {p : S2BPuncIdx Sel} {t : TorIdx}
        (h : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t),
        ε_s p = (fTor t ((eT t).symm ⟨p, h⟩)).2.2.2.2.1 := by
      rintro p t rfl; rfl
    have hεs1 : ε_s p₁ = (fTor t₁ i₁).2.2.2.2.1 := hεs_of rfl
    have hεs2 : ε_s p₂ = (fTor t₁ i₂).2.2.2.2.1 := hεs_of ht.symm
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · left; have hs := hSepTor t₁ i₁ i₂ hlt; rwa [← hεs1, ← hεs2] at hs
    · right; have hs := hSepTor t₁ i₂ i₁ hgt; rwa [← hεs1, ← hεs2] at hs
  have hRadial : ∀ p₁ p₂ : S2BPuncIdx Sel, p₁ ≠ p₂ →
      s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1 =
        s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1 →
      ε_t0 p₁ + ε_t0 p₂ < |ε_s p₁ - ε_s p₂| := by
    intro p₁ p₂ hne ht
    have h1_le : ε_t0 p₁ ≤ ε_s p₁ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    have h2_le : ε_t0 p₂ ≤ ε_s p₂ / 8 := (min_le_right _ _).trans (min_le_left _ _)
    rcases hHalf_sep p₁ p₂ hne ht with hs | hs
    · have habs : ε_s p₁ - ε_s p₂ ≤ |ε_s p₁ - ε_s p₂| := le_abs_self _
      linarith only [h1_le, h2_le, hs, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
    · have habs : ε_s p₂ - ε_s p₁ ≤ |ε_s p₁ - ε_s p₂| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith only [h1_le, h2_le, hs, habs, (hPspec p₁).2.2.1, (hPspec p₂).2.2.1]
  let Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B := {
    tr := H.tr, r_lo := H.r_lo, r_1 := H.r_1, hr_lo_ge := H.hr_lo_ge, hr_lo_r1 := H.hr_lo_r1,
    hr_1_lt1 := H.hr_1_lt1, hP_lt_rlo := H.hP_lt_rlo, hPart_lt_rlo := H.hPart_lt_rlo,
    H_y := H.H_y, ε_strip := H.ε_strip, τ_min := τ_min,
    hH_cd := H.hH_cd, hHinv_cd := H.hHinv_cd, hH_out := H.hH_out, hH_lt := H.hH_lt,
    hεstrip := H.hεstrip, hτmin := hτmin,
    τ_p := H.τ_p, hτp_mem := H.hτp_mem, hτp_ge := H.hτp_ge,
    hH_ray := H.hH_ray, hRay_pw := H.hRay_pw, hRay_off_P := H.hRay_off_P,
    R_Ψ := H.R_Ψ, ε_Ψ := H.ε_Ψ, hRΨ := H.hRΨ, hεΨ := H.hεΨ,
    r_H := H.r_H, H_start := H.H_start, hrH := H.hrH, hrH_in := H.hrH_in,
    hHs_cd := H.hHs_cd, hHs0 := H.hHs0, hHs_bij := H.hHs_bij, hAs_bij := H.hAs_bij,
    hHs_axis := H.hHs_axis,
    r_col_hit := H.r_col_hit, r_hit := r_hit, τ_star := τ_star, φ_star := φ_star, s_star := s_star,
    ε_s := ε_s, ε_t0 := ε_t0, ε_t1 := ε_t1, hp_params := fun p => (hPbuild p false).1,
    hr1_rcol := fun p => lt_trans (by linarith only [H.hr_1_lt1 (Sel.partner p.1 p.2).1]) (H.hrlo_rcol p),
    hrcol_rhit := fun p => (hPspec p).1, hrhit_lt1 := fun p => (hPspec p).2.1,
    hUΨ_open := fun p => (H.hUnif_hit p (lt_trans (by linarith only [H.hr_1_lt1 (Sel.partner p.1 p.2).1])
      ((H.hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).1,
    hΨ_bij := fun p => (H.hUnif_hit p (lt_trans (by linarith only [H.hr_1_lt1 (Sel.partner p.1 p.2).1])
      ((H.hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.1,
    hΨ_inj := fun p => (H.hUnif_hit p (lt_trans (by linarith only [H.hr_1_lt1 (Sel.partner p.1 p.2).1])
      ((H.hrlo_rcol p).trans (hPspec p).1)) (hPspec p).2.1).2.2,
    hHs_lift := fun p w hw => by
      obtain ⟨hU0, hEq⟩ := H.hHs_lift p w hw
      have hmid_lt_hit : (H.r_1 (Sel.partner p.1 p.2).1 + 1) / 2 < r_hit p :=
        (H.hrlo_rcol p).trans (hPspec p).1
      exact ⟨⟨hU0.1, ⟨hU0.2.1.1, by linarith only [hU0.2.1.2, hmid_lt_hit]⟩, hU0.2.2⟩, hEq⟩,
    hRay_hit_W := fun p => H.hRay_W_col p (r_hit p) ⟨(hPspec p).1.le, (hPspec p).2.1.le⟩,
    hS_dom_V := fun p sgn =>
      ⟨_, (hTh_p p sgn).1, (hTh_p p sgn).2.1, inter_subset_left,
        fun _ ⟨z, hz, hzeq⟩ => hzeq ▸ H.hVth_sub _ _ hz.2⟩,
    hS_hit := fun p sgn => (hPbuild p sgn).2.1,
    hS_ball_V := fun p sgn w hw => by
      obtain ⟨hV, hd⟩ := (hPbuild p sgn).2.2.1 w (Metric.ball_subset_ball (H.hrH_le_hit p) hw)
      have hgap : (1 - H.r_1 (Sel.partner p.1 p.2).1) / 2 ≤ H.r_col_hit p - H.r_1 (Sel.partner p.1 p.2).1 := by
        linarith only [H.hrlo_rcol p]
      exact ⟨hV, hd.trans_le (min_le_min le_rfl hgap)⟩,
    hAe_bij := fun p sgn => (hPbuild p sgn).2.2.2.1,
    hHe_axis := fun p sgn u hu0 hu =>
      (hPbuild p sgn).2.2.2.2.1 u hu0 (hu.trans_le (H.hrH_le_hit p)),
    hCore_disj_far := fun p sgn => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ hmem
      by_cases hu : H.r_far_p p ≤ ‖(u : Euc 2)‖
      · exact H.hFar_spec p u hu (hPbuild p sgn).1 sgn
          ((hPspec p).2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.2.2.2.2.2.2.1.trans_le ((min_le_right _ _).trans (hbnd_le_far p)))
          ((hPspec p).2.2.2.1.trans_le (hbnd_le_far p))
          (hS_sub_Vinj p sgn) hmem
      · push Not at hu
        rcases hmem with ⟨_, ⟨z, ⟨hz_full, _⟩, rfl⟩, hEq⟩
        have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
        have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
        refine Set.disjoint_left.mp hObs ⟨z, hz_full, hEq⟩ ?_
        refine Or.inr (mem_iUnion.mpr ⟨y, ?_⟩)
        rw [ite_eq_left hy_self]
        exact ⟨u, hu.le.trans (H.hr_far_le p), rfl⟩,
    r_far_cap := H.r_far_cap, r_opp_cap := H.r_opp_cap, hr_far_lt := H.hr_far_lt, hr_far_W := H.hr_far_W,
    hr_opp_lt := H.hr_opp_lt,
    hShell_disj_ownMod := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.1,
    hShell_disj_obs := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.1,
    hShell_disj_otherCap := fun p sgn x hxy => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      have hObs := (hTh_p p sgn).2.2.2.2.2.2.2.1
      have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
      have hy_opp : s2bOppBranch y = s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight) := by
        conv_lhs => rw [hy_self]; exact s2bOppBranch_branchOfTor sep.hG_eq t y.2.1.isRight
      rw [Set.disjoint_left]
      rintro _ hSh ⟨u, rfl⟩
      by_cases hxopp : x = s2bOppBranch y
      · subst hxopp
        by_cases hu : H.r_opp_p p ≤ ‖(u : Euc 2)‖
        · have hτ_ge : τ_min y / 2 ≤ τ_star p := by
            have h1 := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1
            linarith only [h1, H.hτp_ge p, (hτmin y).1]
          have hεt1_le : ε_t1 p ≤ (τ_min y / 2) / 4 := by
            have h1 : ε_t1 p ≤ τ_min y / 8 := (min_le_right _ _).trans (min_le_right _ _)
            linarith only [h1]
          have hmem : (G.C (s2bOppBranch y)).disc.core u ∈
              (S1.t t.1).torusMap t.2.1 '' (s2bShellPinched y.2.1.isRight (τ_star p) (φ_star p)
                (s_star p) (ε_s p) (ε_t0 p) (ε_t1 p) sgn '' swarmFullThickTorus4D) := by
            simpa only [Set.image_comp] using hSh
          exact H.hOpp_spec p u hu (hPbuild p sgn).1 sgn hτ_ge hεt1_le (hS_sub_Vinj p sgn) hmem
        · push Not at hu
          refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨s2bOppBranch y, ?_⟩))
          rw [ite_eq_right (by rw [← hy_self]; exact hxy), ite_eq_left hy_opp]
          exact ⟨u, hu.le.trans (H.hr_opp_le p), rfl⟩
      · refine Set.disjoint_left.mp hObs hSh (Or.inr (mem_iUnion.mpr ⟨x, ?_⟩))
        rw [ite_eq_right (by rwa [← hy_self]), ite_eq_right (by rwa [← hy_opp])]
        exact ⟨u, rfl⟩,
    hShell_pw := fun p₁ p₂ hne sgn₁ sgn₂ => by
      set t₁ := s2bParBranchTorusIdx (Sel.partner p₁.1 p₁.2).1
      set t₂ := s2bParBranchTorusIdx (Sel.partner p₂.1 p₂.2).1
      by_cases ht : t₁ = t₂
      · have hε_sep := hRadial p₁ p₂ hne ht
        have hMid_disj := s2bShellMid_disj_of_eps_sep
          (Sel.partner p₁.1 p₁.2).1.2.1.isRight (Sel.partner p₂.1 p₂.2).1.2.1.isRight
          (hPbuild p₁ sgn₁).1 (hPbuild p₂ sgn₂).1 sgn₁ sgn₂ hε_sep
        rw [← s2bShellPinched_image_fullThick, ← s2bShellPinched_image_fullThick] at hMid_disj
        have hInj_eq : ∀ {t u : TorIdx} (h : u = t) {z₁ z₂ : Euc4},
            z₁ ∈ V.V_inj t → z₂ ∈ V.V_inj u →
            (S1.t u.1).torusMap u.2.1 z₂ = (S1.t t.1).torusMap t.2.1 z₁ → z₂ = z₁ := by
          intro t u h z₁ z₂ hz₁ hz₂ heq; subst h; exact V.hVinj_inj u hz₂ hz₁ heq
        rw [Set.disjoint_left]
        rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
        have hSz := hInj_eq ht.symm (hS_sub_Vinj p₁ sgn₁ ⟨z₁, hz₁, rfl⟩)
          (hS_sub_Vinj p₂ sgn₂ ⟨z₂, hz₂, rfl⟩) hEq
        exact Set.disjoint_left.mp hMid_disj ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hSz⟩
      · have hSub1 : ((S1.t t₁.1).torusMap t₁.2.1 ∘
            s2bShellPinched (Sel.partner p₁.1 p₁.2).1.2.1.isRight
              (τ_star p₁) (φ_star p₁) (s_star p₁) (ε_s p₁) (ε_t0 p₁) (ε_t1 p₁) sgn₁) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₁ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₁ sgn₁)).trans (V.hVinj_Utor t₁)
        have hSub2 : ((S1.t t₂.1).torusMap t₂.2.1 ∘
            s2bShellPinched (Sel.partner p₂.1 p₂.2).1.2.1.isRight
              (τ_star p₂) (φ_star p₂) (s_star p₂) (ε_s p₂) (ε_t0 p₂) (ε_t1 p₂) sgn₂) ''
            swarmFullThickTorus4D ⊆ V.U_tor t₂ := by
          rw [Set.image_comp]; exact (Set.image_mono (hS_sub_Vinj p₂ sgn₂)).trans (V.hVinj_Utor t₂)
        exact (V.hUtor_pw ht).mono hSub1 hSub2,
    hShell_small := fun p sgn => (hTh_p p sgn).2.2.2.2.2.2.2.2,
    ε_min_tor := ε_min_tor, hεmin_pos := hεmin_pos, hεmin_le := hεmin_le,
    δ_col_opp := H.δ_col_opp, hδcol_opp := H.hδcol_opp,
    hShell_col_opp := fun p => by
      have hlt : ε_s p < ε_base (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) :=
        (hPspec p).2.2.2.1.trans_le (hεb_le p)
      have h1 : ε_t0 p ≤ ε_s p / 8 := (min_le_right _ _).trans (min_le_left _ _)
      have hcol : ε_s p < H.δ_col_opp (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)
          (Sel.partner p.1 p.2).1.2.1.isRight / 2 := by
        cases (Sel.partner p.1 p.2).1.2.1.isRight
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
        · exact hlt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
      linarith only [h1, hcol, (hPspec p).2.2.1] }
  refine ⟨Plan, hεceiling, ?_⟩
  have hτ_lower : ∀ p, (3 / 4 : ℝ) * τ_min (Sel.partner p.1 p.2).1 < τ_star p := fun p => by
    have hl := (abs_lt.mp (hPspec p).2.2.2.2.2.1).1
    have hge := H.hτp_ge p
    linarith only [hl, hge]
  refine {
    hτmin_eq := fun _ => rfl
    hτ_pos := fun p => lt_trans (by have := (hτmin (Sel.partner p.1 p.2).1).1; positivity) (hτ_lower p)
    hτ_tight := fun p => (hPspec p).2.2.2.2.2.2.1
    hφ_tight := fun p => (hPspec p).2.2.2.2.2.2.2.2.1
    hs_tight := fun p => (hPspec p).2.2.2.2.2.2.2.2.2.2.1
    hτ_close := fun p => (hPspec p).2.2.2.2.2.1
    hτ_lower := hτ_lower
    hτ_sep := fun p₁ p₂ hy hne => by
      have hsep := H.hτp_sep p₁ p₂ hy hne
      have hc1 : |τ_star p₁ - H.τ_p p₁| < τ_min (Sel.partner p₁.1 p₁.2).1 / 4 := (hPspec p₁).2.2.2.2.2.1
      have hc2 : |τ_star p₂ - H.τ_p p₂| < τ_min (Sel.partner p₁.1 p₁.2).1 / 4 := by
        have h := (hPspec p₂).2.2.2.2.2.1; rwa [← hy] at h
      have htri : |H.τ_p p₁ - H.τ_p p₂| ≤
          |H.τ_p p₁ - τ_star p₁| + |τ_star p₁ - τ_star p₂| + |τ_star p₂ - H.τ_p p₂| := by
        calc |H.τ_p p₁ - H.τ_p p₂|
            = |(H.τ_p p₁ - τ_star p₁) + ((τ_star p₁ - τ_star p₂) + (τ_star p₂ - H.τ_p p₂))| := by ring_nf
          _ ≤ |H.τ_p p₁ - τ_star p₁| + |(τ_star p₁ - τ_star p₂) + (τ_star p₂ - H.τ_p p₂)| := abs_add_le _ _
          _ ≤ |H.τ_p p₁ - τ_star p₁| + (|τ_star p₁ - τ_star p₂| + |τ_star p₂ - H.τ_p p₂|) := by
              linarith [abs_add_le (τ_star p₁ - τ_star p₂) (τ_star p₂ - H.τ_p p₂)]
          _ = _ := by ring
      rw [abs_sub_comm (H.τ_p p₁) (τ_star p₁)] at htri
      linarith only [hsep, hc1, hc2, htri]
    hεt1_le_tau := fun p => (min_le_right _ _).trans (min_le_right _ _)
    hHalf_sep := hHalf_sep
    hTilt := fun p => by
      have hτ := (hPspec p).2.2.2.2.2.2.1
      have hp := (hPbuild p false).1
      linarith [hp.hεt1_le, hp.hεs_le]
    hRadial := hRadial }

/-- Wide Case-A global shell plan below any positive per-torus ceiling `b t`, exporting all
`Sub25ChildAGlueSlabSepProps` on `W.old`. -/
theorem sub25ChildAGlue_exists_wideGlobalPlan_slabSep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (hCaseA : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (b : SwarmV5.SwarmStage1ParPunctureIdx S1 → ℝ) (hb : ∀ j, 0 < b j) :
    ∃ W : CdxUltra25WideGlobalPlan Sel V ρ_B,
      (∀ p, W.old.ε_s p < b (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) ∧
      Sub25ChildAGlueSlabSepProps W.old := by
  classical
  let T := SwarmV5.SwarmStage1ParPunctureIdx S1
  let t (p : S2BPuncIdx Sel) : T := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
  have hFixed (j : T) := cdxUltra25_exists_wideCaseA_fixed_clear hFull hCr hClear hExt sep j.1 j.2.1 j.2.2
  choose a₁ ha₁ hFix using hFixed
  obtain ⟨a₂, ha₂, hPw⟩ := cdxUltra25_exists_wideCaseA_family_pw S1
  obtain ⟨a₃, ha₃, _, _, _, hZcl, hZclear⟩ := cdxUltra25_highBand_closed_neighborhood_family G
  let Z : Set M := ⋃ j : T, (S1.t j.1).torusMap j.2.1 '' Metric.cthickening (a₃ j) cdxUltra25_highBandTorus
  let a (j : T) := min (min (a₁ j) (a₂ j)) (min (a₃ j) (b j))
  have ha (j : T) : 0 < a j := lt_min (lt_min (ha₁ j) (ha₂ j)) (lt_min (ha₃ j) (hb j))
  obtain ⟨Plan, hsmall, hSlab⟩ := sub25ChildAGlue_exists_globalShellPlan_slabSep Qv hLift
    hFull.cornerChart_imgBall_pairwise_disjoint hFull hCr outCaps S1 hClear sep G Sel V hρB_cl hρB_disj a ha
  have hsa₁ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₁ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hsa₂ (p : S2BPuncIdx Sel) : Plan.ε_s p < a₂ (t p) :=
    (hsmall p).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hsa₃ (p : S2BPuncIdx Sel) : Plan.ε_s p ≤ a₃ (t p) :=
    (hsmall p).le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsb (p : S2BPuncIdx Sel) : Plan.ε_s p < b (t p) :=
    (hsmall p).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hChanged (p : S2BPuncIdx Sel) (s : Bool) (z : Euc4) (hz : z ∈ swarmParTorusOpenDom)
      (hne : cdxUltra25_widePlanTEnd Plan p s z ≠ s2bPlanTEnd Plan p s z) :
      cdxUltra25_widePlanTEnd Plan p s z ∈ Z := by
    have hD : cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z ≠
        s2bShellPinched false (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
          (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) s z := by
      intro h; apply hne; unfold cdxUltra25_widePlanTEnd s2bPlanTEnd
      simp only [Function.comp_apply, hCaseA p, h]
    exact mem_iUnion.mpr ⟨t p, _, cdxUltra25_widePinchedA_changed_mem_highBand
      (Plan.hp_params p) s (hSlab.hTilt p) (hsa₃ p) hz hD, rfl⟩
  have hZ_core (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint Z (Set.range (G.C x).disc.core) :=
    hZclear.mono_right (fun _ hx => mem_iUnion.mpr ⟨x, Or.inl hx⟩)
  refine ⟨{
    old := Plan, tilt := hSlab.hTilt, Z := Z, hZclosed := hZcl, hZclear := hZclear
    band_sub := fun p => Set.image_subset_iff.mpr fun z hz => mem_iUnion.mpr ⟨t p, z, Metric.cthickening_mono (hsa₃ p) _ hz, rfl⟩
    changed := hChanged
    regular := fun p s => hFix (t p) (Plan.hp_params p) s (hSlab.hTilt p) (hsa₁ p)
    shell_pw := fun p q hpq s u => by
      let signs (x : S2BPuncIdx Sel) : Bool := if x = p then s else u
      have h := hPw t Plan.τ_star Plan.φ_star Plan.s_star Plan.ε_s Plan.ε_t0 Plan.ε_t1 signs
        Plan.hp_params hSlab.hTilt hsa₂ hSlab.hRadial hpq
      simpa [Function.onFun, cdxUltra25_widePlanTEnd, signs, hpq.symm, t] using h
    core_far := fun p s => by
      rw [Set.disjoint_left]; rintro _ hCore ⟨z, hz, rfl⟩
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · apply Set.disjoint_left.mp (Plan.hCore_disj_far p s) hCore
        rw [← Set.image_comp]; exact ⟨z, hz, heq.symm⟩
      · exact Set.disjoint_left.mp (hZ_core _) (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz.1) heq) hCore
    core_other := fun p s x hx => by
      rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hCore
      by_cases heq : cdxUltra25_widePlanTEnd Plan p s z = s2bPlanTEnd Plan p s z
      · exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p s x hx) ⟨z, hz, heq.symm⟩ hCore
      · exact Set.disjoint_left.mp (hZ_core x) (hChanged p s z (swarmFullThickTorus4D_subset_openDom hz) heq) hCore },
    hsb, hSlab⟩

#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_globalShellPlan_slabSep
#print axioms Poincare4DModern.Core.sub25ChildAGlue_exists_wideGlobalPlan_slabSep

end Poincare4DModern.Core
