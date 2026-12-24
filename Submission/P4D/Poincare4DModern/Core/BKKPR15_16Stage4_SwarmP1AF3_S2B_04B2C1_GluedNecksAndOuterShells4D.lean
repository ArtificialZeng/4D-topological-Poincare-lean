import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2B_PartnerPreAndGlobalShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — S2B Module 04B2C1: Glued Necks & Fixed Outer Shells
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D`)

Zero-circularity construction of the global glued shell-finger neck families `glued p`
(`SwarmV5.SwarmGluedNeckFamily`) and fixed compact outer shells `outerShell p` from
`S2BGlobalShellPlan`:

1. **Finger Arcs & Pre-Gluing Shell Caps (`s2bFingerArc`, `s2bShellCap`)**:
   - Pairwise-disjoint, locally-finite compact finger arcs `Arc p ⊆ (G.C y_p).disc.core '' (OpenD2 \ Sel.P y_p)`.
   - Fixed pre-gluing compact shell caps `s2bShellCap Plan p`, locally finite, disjoint from every
     other finger arc `Arc p'` (`p' ≠ p`, including same partner cap `y_{p'} = y_p` via `Plan.hr_far_W`
     + `Plan.hS_ball_V` + `Plan.hRay_pw`!).
2. **Simultaneous Glued Necks & Fixed Outer Shells (`s2b_exists_gluedNeckAndOuterData`)**:
   - Voronoi open neighborhoods `U_neck p ⊇ Arc p` inside control-diameter open neighborhoods `W_arm y_p`
     avoiding `s2bZopen Qv S1`, `s2bZcore sep y_p`, `s2bLocalFillGropeUnion S1`, all foreign cores
     (outside `r_H p / 2` around `p.2.1` on `p.1`), `Dom_y_out p`, and all `s2bShellCap Plan p'` (`p' ≠ p`).
   - Invokes `s2b_exists_glued_shell_finger_4d` (`S2B_04B1C`) + `s2b_shell_annulus_off_cap_core`
     (`S2B_04B1B`) to fix `ρ_cap p` and compact `outerShell p`, proving ALL pairwise disjointness
     and core/obstacle clearances (including `Disjoint (outerShell p) (Set.range (G.C x).disc.core)`
     for ALL `x`, even `x = y_p`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Plan Shorthands, Finger Arcs & Pre-Gluing Shell Caps -/

section ArcsAndShellCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Strip chart `Ψ p` for puncture `p` along its partner cap `G.C y_p`. -/
abbrev s2bPlanΨ
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) : Euc4 → M :=
  fun z =>
    let y := (Sel.partner p.1 p.2).1
    (G.C y).disc.extMap (euc2ProdToEuc4
      (Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) (euc4SndCLM z)),
       euc4FstCLM z))

/-- Start chart `F_start p` centered at puncture `p.2.1` of cap `G.C p.1`. -/
abbrev s2bPlanFStart
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    {Sel : Extra05EPunctureSelection G}
    (p : S2BPuncIdx Sel) : Euc4 → M :=
  fun w => (G.C p.1).disc.extMap (euc2ProdToEuc4 (p.2.1.1 + euc4FstCLM w, euc4SndCLM w))

/-- Target shell-torus map `T_end p sgn` around the partner branch's Stage-1 torus. -/
abbrev s2bPlanTEnd
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) : Bool → Euc4 → M :=
  fun sgn z =>
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    (S1.t t.1).torusMap t.2.1
      (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn z)

/-- Compact finger arc on partner cap `G.C y_p` from `Sel.partner p.1 p.2` to `r_hit p • θ_p`. -/
def s2bFingerArc
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) : Set M :=
  let y := (Sel.partner p.1 p.2).1
  (fun t : ℝ => (G.C y).disc.extMap (euc2ProdToEuc4
    (Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
      (WithLp.toLp 2 ![t, 0])), 0))) ''
    Set.Icc 0 (Plan.r_hit p - Plan.r_lo y / 2)

/-- Fixed pre-gluing compact shell cap for puncture `p` (far torus + `r_H/2 × r_H/4` chord core). -/
def s2bShellCap
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) : Set M :=
  ⋃ sgn : Bool,
    (s2bPlanTEnd Plan p sgn '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (Plan.r_H p / 2) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
     s2bPlanTEnd Plan p sgn '' (torusChordMap '' {w : Euc4 |
      ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4}))

private lemma s2b_chord_mem_fullThick {w : Euc4}
    (h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 2) (h2 : ‖(euc4ToEuc2Prod w).2‖ ≤ 1) :
    torusChordMap w ∈ swarmFullThickTorus4D := by
  have ha0 : |(euc4ToEuc2Prod w).1 0| ≤ 1 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 0).trans h1
  have ha1 : |(euc4ToEuc2Prod w).1 1| ≤ 1 / 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4ToEuc2Prod w).1 1).trans h1
  exact ⟨chordS1 ((euc4ToEuc2Prod w).1 0), chordS1 ((euc4ToEuc2Prod w).1 1), (euc4ToEuc2Prod w).2,
    norm_chordS1 (ha0.trans (by norm_num)), norm_chordS1 (ha1.trans (by norm_num)), h2, rfl⟩

private lemma s2b_chord_dist_sq {w : Euc4}
    (h1 : ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 2) (h2 : ‖(euc4ToEuc2Prod w).2‖ ≤ 1) :
    ‖torusThickInvTheta (torusChordMap w) - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi (torusChordMap w) - torusBaseE0‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 := by
  obtain ⟨hdom, hinv⟩ := torusChordInv_torusChordMap (w := w)
    (h1.trans_lt (by norm_num)) (h2.trans_lt (by norm_num))
  have hsq := torusChordInv_fst_norm_sq hdom
  rw [hinv] at hsq
  exact hsq.symm

private lemma s2b_arc_pt_props
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) {t : ℝ}
    (ht : t ∈ Set.Icc 0 (Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2)) :
    Plan.H_y (Sel.partner p.1 p.2).1
      (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
        (WithLp.toLp 2 ![t, 0])) ∈ OpenD2 ∧
    ∃ u : ClosedD2,
      u.1 = Plan.H_y (Sel.partner p.1 p.2).1
        (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
          (WithLp.toLp 2 ![t, 0])) ∧
      u ∉ Sel.P (Sel.partner p.1 p.2).1 ∧
      (G.C (Sel.partner p.1 p.2).1).disc.extMap (euc2ProdToEuc4
        (Plan.H_y (Sel.partner p.1 p.2).1
          (s2bRayAffFun (Plan.r_lo (Sel.partner p.1 p.2).1 / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
            (WithLp.toLp 2 ![t, 0])), 0)) =
      (G.C (Sel.partner p.1 p.2).1).disc.core u := by
  set y := (Sel.partner p.1 p.2).1
  set u_euc := Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
    (WithLp.toLp 2 ![t, 0]))
  have hθn : ‖rotAngle2D (Plan.τ_p p) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hraw : s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) (WithLp.toLp 2 ![t, 0]) =
      (Plan.r_lo y / 2 + t) • rotAngle2D (Plan.τ_p p) torusAntiE0 := s2bRayAffFun_axis _ _ t
  have hrpos : 0 < Plan.r_lo y / 2 + t := by linarith only [Plan.hr_lo_ge y, ht.1]
  have hrle : Plan.r_lo y / 2 + t ≤ Plan.r_hit p := by linarith only [ht.2]
  have hn_raw : ‖s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) (WithLp.toLp 2 ![t, 0])‖ =
      Plan.r_lo y / 2 + t := by
    rw [hraw, norm_smul, Real.norm_of_nonneg hrpos.le, hθn, mul_one]
  have hu_open : u_euc ∈ OpenD2 := by
    rw [mem_ball_zero_iff]
    by_cases hlt : Plan.r_lo y / 2 + t < Plan.r_1 y
    · exact (Plan.hH_lt y _ (hn_raw.symm ▸ hlt)).trans (Plan.hr_1_lt1 y)
    · push Not at hlt
      have hout := (Plan.hH_out y _ (hn_raw.symm ▸ hlt)).1
      dsimp only [u_euc]; rw [hout, hn_raw]; exact hrle.trans_lt (Plan.hrhit_lt1 p)
  let u : ClosedD2 := ⟨u_euc, Metric.ball_subset_closedBall hu_open⟩
  have hu_notP : u ∉ Sel.P y := fun hmem =>
    Plan.hRay_off_P p (WithLp.toLp 2 ![t, 0])
      (by simp only [Matrix.cons_val_zero]; linarith only [ht.1, (Plan.hεstrip y).1])
      (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
      ⟨u, hmem, rfl⟩
  exact ⟨hu_open, u, rfl, hu_notP, (G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)⟩

private lemma s2b_isCompact_fullThick : IsCompact swarmFullThickTorus4D := by
  let S := Metric.sphere (0 : Euc 2) 1 ×ˢ (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) 1)
  have hS_cpt : IsCompact S := (isCompact_sphere _ _).prod ((isCompact_sphere _ _).prod (isCompact_closedBall _ _))
  have hEq : swarmFullThickTorus4D = (fun p : Euc 2 × Euc 2 × Euc 2 => torusThickMap p.1 p.2.1 p.2.2) '' S := by
    ext z; constructor
    · rintro ⟨θ, φ, v, hθ, hφ, hv, rfl⟩
      exact ⟨(θ, φ, v), ⟨mem_sphere_zero_iff_norm.mpr hθ, mem_sphere_zero_iff_norm.mpr hφ,
        mem_closedBall_zero_iff.mpr hv⟩, rfl⟩
    · rintro ⟨⟨θ, φ, v⟩, ⟨hθ, hφ, hv⟩, rfl⟩
      exact ⟨θ, φ, v, mem_sphere_zero_iff_norm.mp hθ, mem_sphere_zero_iff_norm.mp hφ,
        mem_closedBall_zero_iff.mp hv, rfl⟩
  rw [hEq]; refine hS_cpt.image ?_
  have hc1 : Continuous (fun p : Euc 2 × Euc 2 × Euc 2 => (1 + (1 / 4 : ℝ) * p.2.2 0) • p.1) :=
    (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_snd.comp continuous_snd)))).smul continuous_fst
  have hc2 : Continuous (fun p : Euc 2 × Euc 2 × Euc 2 => (1 + (1 / 4 : ℝ) * p.2.2 1) • p.2.1) :=
    (continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_snd.comp continuous_snd)))).smul (continuous_fst.comp continuous_snd)
  exact euc2ProdToEuc4CLM.continuous.comp (hc1.prodMk hc2)

private lemma s2b_isCompact_farDom (r_far : ℝ) :
    IsCompact (swarmFullThickTorus4D ∩
      {z : Euc4 | r_far ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) := by
  have hfull_dom : swarmFullThickTorus4D ⊆ torusThickOpenDom := fun _ hz => (s2b_fullThick_sub_openDom hz).1
  have hopen : IsOpen (torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < r_far ^ 2}) :=
    ((((contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub continuousOn_const).norm.pow 2).add
      ((((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn.sub
        continuousOn_const).norm.pow 2)).isOpen_inter_preimage isOpen_torusThickOpenDom isOpen_Iio
  have hEq : swarmFullThickTorus4D ∩ {z : Euc4 | r_far ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
      ‖torusThickInvPhi z - torusBaseE0‖ ^ 2} =
      swarmFullThickTorus4D \ (torusThickOpenDom ∩ {z : Euc4 | ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2 < r_far ^ 2}) := by
    ext z; simp only [mem_inter_iff, Set.mem_sdiff, mem_ofPred_eq]; constructor
    · rintro ⟨hz1, hz2⟩; exact ⟨hz1, fun h => not_lt_of_ge hz2 h.2⟩
    · rintro ⟨hz1, hnot⟩; exact ⟨hz1, le_of_not_gt fun hlt => hnot ⟨hfull_dom hz1, hlt⟩⟩
  rw [hEq]
  exact s2b_isCompact_fullThick.of_isClosed_subset (s2b_isCompact_fullThick.isClosed.sdiff hopen) sdiff_subset

private lemma s2b_cont_t_vec : Continuous (fun t : ℝ => (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc 2)) := by
  have hEq : (fun t : ℝ => (WithLp.toLp 2 ![t, (0 : ℝ)] : Euc 2)) = fun t =>
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i => match i with | ⟨0, _⟩ => t | ⟨1, _⟩ => 0) := by
    funext t; ext i; fin_cases i <;> rfl
  rw [hEq]; refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
  fin_cases i; exact continuous_id; exact continuous_const

private lemma s2b_punc_tor_lf
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData η_tor Qv hLift S1) :
    LocallyFinite (fun p : S2BPuncIdx Sel => V.U_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1)) := by
  refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
    (fun p : S2BPuncIdx Sel => (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1)
    (fun k => ?_) (s2b_stage1_thickening_lf S1)
    (fun p => ?_) (fun p => V.hUtor_small _)
  · let F := (Set.finite_univ (α := {j : Fin (S1.C k).g // S1.isParTorus k j})).biUnion
      fun j _ => s2b_inTor_finite Sel ⟨k, j⟩
    refine F.subset fun p hp => ?_
    change (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1 = k at hp
    generalize ht : s2bParBranchTorusIdx (Sel.partner p.1 p.2).1 = t at hp
    rcases t with ⟨k', j'⟩
    dsimp only at hp; subst hp
    exact mem_biUnion (mem_univ j') ht
  · set t := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
    refine ⟨(S1.t t.1).torusMap t.2.1 (torusBasisAMap extra05E_baseAttPt),
      V.hUtor_sub t ⟨_, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩,
      S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, _, extra05E_torusBasisAMap_baseAtt_mem, rfl⟩)⟩

lemma s2b_shellCap_isCompact_and_sub_Utor
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel) :
    IsCompact (s2bShellCap Plan p) ∧
    s2bShellCap Plan p ⊆ V.U_tor (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1) := by
  set y := (Sel.partner p.1 p.2).1
  set t := s2bParBranchTorusIdx y
  have hT_cont (sgn : Bool) : ContinuousOn (s2bPlanTEnd Plan p sgn) swarmFullThickTorus4D := by
    obtain ⟨U_T, _, hUT_full, hUT_dom, hUT_V⟩ := Plan.hS_dom_V p sgn
    exact (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).comp
      ((contDiffOn_s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn).continuousOn.mono (hUT_full.trans hUT_dom))
      fun _ hz => hUT_V ⟨_, hUT_full hz, rfl⟩
  have hbox_cpt : IsCompact {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4} := by
    refine (isCompact_closedBall (0 : Euc4) (Plan.r_H p)).of_isClosed_subset
      ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)) fun w ⟨h1, h2⟩ => ?_
    rw [mem_closedBall_zero_iff]
    have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs]; ring
    nlinarith only [hsq, h1, h2, norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1,
      norm_nonneg (euc4ToEuc2Prod w).2, (Plan.hrH p).1]
  have hch_sub : torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4} ⊆ swarmFullThickTorus4D := by
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    exact s2b_chord_mem_fullThick (h1.trans (by linarith only [(Plan.hrH p).2]))
      (h2.trans (by linarith only [(Plan.hrH p).2]))
  have hch_cpt : IsCompact (torusChordMap '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ Plan.r_H p / 4}) :=
    hbox_cpt.image_of_continuousOn (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨h1, _⟩ => by
      change ‖(euc4ToEuc2Prod w).1‖ < 2; linarith only [h1, (Plan.hrH p).2])
  refine ⟨isCompact_iUnion fun sgn =>
    ((s2b_isCompact_farDom (Plan.r_H p / 2)).image_of_continuousOn
      ((hT_cont sgn).mono inter_subset_left)).union
    (hch_cpt.image_of_continuousOn ((hT_cont sgn).mono hch_sub)), ?_⟩
  rintro _ hy
  rcases mem_iUnion.mp hy with ⟨sgn, ⟨z, ⟨hz, _⟩, rfl⟩ | ⟨z, hz, rfl⟩⟩
  · obtain ⟨U_T, _, hUT_full, _, hUT_V⟩ := Plan.hS_dom_V p sgn
    exact V.hVinj_Utor t ⟨_, hUT_V ⟨z, hUT_full hz, rfl⟩, rfl⟩
  · obtain ⟨U_T, _, hUT_full, _, hUT_V⟩ := Plan.hS_dom_V p sgn
    exact V.hVinj_Utor t ⟨_, hUT_V ⟨z, hUT_full (hch_sub hz), rfl⟩, rfl⟩

/-- Every finger arc `Arc p` avoids every OTHER pre-gluing shell cap `s2bShellCap Plan p'` (`p ≠ p'`),
even when `p` and `p'` share the same partner cap `y_p = y_{p'}`! -/
lemma s2b_arc_disj_shellCap_ne
    {η η_cap η_pre2 η_sep η_tor : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    {p p' : S2BPuncIdx Sel} (hne : p ≠ p') :
    Disjoint (s2bFingerArc Plan p) (s2bShellCap Plan p') := by
  set y := (Sel.partner p.1 p.2).1
  set y' := (Sel.partner p'.1 p'.2).1
  set t' := s2bParBranchTorusIdx y'
  rw [Set.disjoint_left]
  rintro pt ⟨t, ht, rfl⟩ hCap
  obtain ⟨_, u, hu_eq, _, hcore_eq⟩ := s2b_arc_pt_props Plan p ht
  dsimp only at hCap; rw [hcore_eq] at hCap
  rcases mem_iUnion.mp hCap with ⟨sgn, hFar | hNear⟩
  · by_cases hy : y = y'
    · rcases hFar with ⟨z, hz, hEq⟩
      have hCore_u : (G.C y').disc.core u = s2bPlanTEnd Plan p' sgn z := by
        rw [← hy]; exact hEq.symm
      exact Set.disjoint_left.mp (Plan.hCore_disj_far p' sgn) ⟨u, rfl⟩ ⟨_, ⟨z, hz, rfl⟩, hCore_u.symm⟩
    · rcases hFar with ⟨z, ⟨hz, _⟩, hEq⟩
      exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p' sgn y hy) ⟨z, hz, hEq⟩ ⟨u, rfl⟩
  · rcases hNear with ⟨_, ⟨w, ⟨hw1, hw2⟩, rfl⟩, hEq⟩
    have hw_full : torusChordMap w ∈ swarmFullThickTorus4D :=
      s2b_chord_mem_fullThick (hw1.trans (by linarith only [(Plan.hrH p').2]))
        (hw2.trans (by linarith only [(Plan.hrH p').2]))
    by_cases hy : y = y'
    · -- Same partner cap `y = y'`: split on `‖u‖ ≤ r_far_cap y'` vs `r_far_cap y' < ‖u‖`!
      have hCore_u : (G.C y').disc.core u = s2bPlanTEnd Plan p' sgn (torusChordMap w) := by
        rw [← hy]; exact hEq.symm
      by_cases hfar : ‖(u : Euc 2)‖ ≤ Plan.r_far_cap y'
      · have hy'_self : y' = s2bBranchOfTor sep.hG_eq t' y'.2.1.isRight :=
          s2b_eq_branchOfTor_of_torusIdx rfl
        refine Set.disjoint_left.mp (Plan.hShell_disj_obs p' sgn) ⟨torusChordMap w, hw_full, hCore_u.symm⟩ ?_
        refine Or.inr (mem_iUnion.mpr ⟨y', ?_⟩)
        rw [ite_eq_left hy'_self]
        exact ⟨u, hfar, rfl⟩
      · push Not at hfar
        have hw_ball : w ∈ Metric.ball (0 : Euc4) (Plan.r_H p') := by
          rw [mem_ball_zero_iff]
          have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
            simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs]; ring
          nlinarith only [hsq, hw1, hw2, norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1,
            norm_nonneg (euc4ToEuc2Prod w).2, (Plan.hrH p').1]
        have hu_W : euc2ProdToEuc4 (u.1, 0) ∈ (Plan.tr y').W_col := Plan.hr_far_W y' u hfar.le
        have hGH := (Plan.tr y').hGH _ hu_W
        have hCu : (G.C y').disc.core u = (S1.t t'.1).torusMap t'.2.1 ((Plan.tr y').H (euc2ProdToEuc4 (u.1, 0))) :=
          ((G.C y').disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans hGH.symm
        obtain ⟨hSV, hdist⟩ := Plan.hS_ball_V p' sgn w hw_ball
        have hEq_H : (Plan.tr y').H (euc2ProdToEuc4 (u.1, 0)) =
            s2bShellPinched y'.2.1.isRight (Plan.τ_star p') (Plan.φ_star p') (Plan.s_star p')
              (Plan.ε_s p') (Plan.ε_t0 p') (Plan.ε_t1 p') sgn (torusChordMap w) :=
          V.hVinj_inj t' ((Plan.tr y').hV_sub_inj ((Plan.tr y').hH_mapsTo hu_W))
            ((Plan.tr y').hV_sub_inj hSV) (hCu.symm.trans hCore_u)
        have hInv : euc2ProdToEuc4 (u.1, 0) =
            (Plan.tr y').H_inv (s2bShellPinched y'.2.1.isRight (Plan.τ_star p') (Plan.φ_star p') (Plan.s_star p')
              (Plan.ε_s p') (Plan.ε_t0 p') (Plan.ε_t1 p') sgn (torusChordMap w)) := by
          rw [← hEq_H, (Plan.tr y').hH_left _ hu_W]
        rw [← hInv] at hdist
        have hdu : ‖u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0‖ <
            min (min (Plan.R_Ψ p') (Plan.ε_Ψ p')) (Plan.r_col_hit p' - Plan.r_1 y') := by
          have hle : ‖u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0‖ ≤
              ‖euc2ProdToEuc4 (u.1, (0 : Euc 2)) -
                euc2ProdToEuc4 (Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0, 0)‖ := by
            have hsub : euc2ProdToEuc4 (u.1, (0 : Euc 2)) -
                euc2ProdToEuc4 (Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0, 0) =
                euc2ProdToEuc4 (u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0, 0) := by
              ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
            rw [hsub]
            have hsq : ‖euc2ProdToEuc4 (u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0, (0 : Euc 2))‖ ^ 2 =
                ‖u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
              simp [euc2ProdToEuc4, mkEuc4, Real.norm_eq_abs]
            nlinarith only [hsq, norm_nonneg (u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0),
              norm_nonneg (euc2ProdToEuc4 (u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0, (0 : Euc 2)))]
          exact hle.trans_lt hdist
        have hθ'n : ‖rotAngle2D (Plan.τ_p p') torusAntiE0‖ = 1 := by
          rw [norm_rotAngle2D, norm_torusAntiE0]
        have hr1_lt_u : Plan.r_1 y' < ‖u.1‖ := by
          have htri := norm_sub_norm_le (Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0) u.1
          rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg (by linarith only [Plan.hr_lo_ge y', Plan.hr_lo_r1 y', Plan.hr1_rcol p', Plan.hrcol_rhit p']),
            hθ'n, mul_one] at htri
          linarith only [htri, hdu.trans_le (min_le_right _ _), Plan.hrcol_rhit p']
        -- Since `‖u.1‖ > r_1 y'`, `H_y y'` is the identity at `u.1`!
        have hu_fix : s2bRayAffFun (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
            (WithLp.toLp 2 ![t, 0]) = u.1 := by
          have h1 : Plan.H_y y' (s2bRayAffFun (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)
              (WithLp.toLp 2 ![t, 0])) = u.1 := by rw [← hy]; exact hu_eq.symm
          have h2 := congrArg (Plan.H_y y').symm h1
          rw [(Plan.H_y y').symm_apply_apply, (Plan.hH_out y' u.1 hr1_lt_u.le).2] at h2
          exact h2
        -- And `u.1` lies in the `ε_strip y'`-strip around ray `τ_p p'`!
        let s' : Euc 2 := s2bRayAffInv (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p') torusAntiE0) u.1
        have hs'_eq : s2bRayAffFun (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p') torusAntiE0) s' = u.1 :=
          s2bRayAff_rightInv hθ'n u.1
        let L' : ℝ := Plan.r_hit p' - Plan.r_lo y' / 2
        have hs'_dist : ‖s' - WithLp.toLp 2 ![L', 0]‖ < Plan.ε_Ψ p' := by
          have hL'_eq : s2bRayAffInv (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p') torusAntiE0)
              (Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0) = WithLp.toLp 2 ![L', 0] := by
            have hax : Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0 =
                s2bRayAffFun (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p') torusAntiE0) (WithLp.toLp 2 ![L', 0]) := by
              rw [s2bRayAffFun_axis]; dsimp only [L']; rw [add_sub_cancel]
            rw [hax, s2bRayAff_leftInv hθ'n]
          rw [← hL'_eq]
          have hnorm_iso : ‖s' - s2bRayAffInv (Plan.r_lo y' / 2) (rotAngle2D (Plan.τ_p p') torusAntiE0)
              (Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0)‖ =
              ‖u.1 - Plan.r_hit p' • rotAngle2D (Plan.τ_p p') torusAntiE0‖ :=
            s2bRayAffInv_isometry_norm hθ'n u.1 _
          rw [hnorm_iso]
          exact hdu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        have hs'0 : -(Plan.ε_strip y') ≤ s' 0 := by
          have h0 : |s' 0 - L'| < Plan.ε_Ψ p' :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (s' - WithLp.toLp 2 ![L', 0]) (0 : Fin 2)) hs'_dist
          have hL'0 : 0 < L' := by
            dsimp only [L']; linarith only [Plan.hr_lo_ge y', Plan.hr_lo_r1 y', Plan.hr1_rcol p', Plan.hrcol_rhit p']
          linarith only [(abs_lt.mp h0).1, hL'0, (Plan.hεΨ p').2]
        have hs'1 : |s' 1| ≤ Plan.ε_strip y' := by
          have h1 : |s' 1| < Plan.ε_Ψ p' :=
            lt_of_le_of_lt (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using
              PiLp.norm_apply_le (s' - WithLp.toLp 2 ![L', 0]) (1 : Fin 2)) hs'_dist
          exact (h1.trans_le (Plan.hεΨ p').2).le
        rw [← hy] at hs'0 hs'1 hu_fix hs'_eq
        have hpw := Plan.hRay_pw p p' hy hne (WithLp.toLp 2 ![t, 0]) s'
          (by simp only [Matrix.cons_val_zero]; linarith only [ht.1, (Plan.hεstrip y).1])
          (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
          hs'0 hs'1
        exact hpw (hu_fix.trans hs'_eq.symm)
    · exact Set.disjoint_left.mp (Plan.hShell_disj_otherCap p' sgn y hy) ⟨torusChordMap w, hw_full, hEq⟩ ⟨u, rfl⟩

end ArcsAndShellCaps

/-! ## Section 2: Global Glued Necks & Fixed Outer Shells Package -/

section GluedNecksAndOuterShells

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Global glued shell-finger neck families and fixed compact outer shells on `Plan`. -/
structure S2BGluedNeckAndOuterData
    {η η_cap η_pre2 η_sep η_tor : ControlRadius} (η_arm : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B) where
  R_cap : S2BPuncIdx Sel → ℝ
  ε_cap : S2BPuncIdx Sel → ℝ
  hRcap : ∀ p, 0 < R_cap p ∧ R_cap p < Plan.R_Ψ p
  hεcap : ∀ p, 0 < ε_cap p ∧ ε_cap p < Plan.ε_Ψ p
  glued : ∀ p : S2BPuncIdx Sel,
    SwarmV5.SwarmGluedNeckFamily (s2bPlanΨ Plan p) (s2bPlanFStart G p) (s2bPlanTEnd Plan p)
      (Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2) (R_cap p) (ε_cap p) (Plan.r_H p)
  hr_gap : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u₁ u₂ : Sel.P x),
    u₁ ≠ u₂ → (glued ⟨x, u₁⟩).r + (glued ⟨x, u₂⟩).r < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖
  ρ_cap : S2BPuncIdx Sel → ℝ
  hρcap0 : ∀ p, 0 < ρ_cap p
  hρcap_le_max : ∀ p, ρ_cap p ≤ (glued p).ρ_max
  hρcap_le_rH4 : ∀ p, ρ_cap p ≤ Plan.r_H p / 4
  outerShell : S2BPuncIdx Sel → Set M
  hOuter_eq : ∀ p, outerShell p =
    s2bPlanTEnd Plan p (glued p).sgnV1 '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
    s2bPlanTEnd Plan p (glued p).sgnV1 '' (torusChordMap '' {w : Euc4 |
      (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p})
  hOuter_cpt : ∀ p, IsCompact (outerShell p)
  hOuter_lf : LocallyFinite outerShell
  hKneck_lf : LocallyFinite (fun p => (glued p).K_neck)
  -- Arm diameter envelope for `05E_04B0.extra05E_sub25_bodyCarrier_small`
  W_arm : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq → Set M
  hWarm_small : ∀ y, HasControlDiameter r η_arm (W_arm y)
  hWarm_sub : ∀ y, Set.range (G.C y).disc.framing ⊆ W_arm y
  hKneck_Warm : ∀ p, (glued p).K_neck ⊆ W_arm (Sel.partner p.1 p.2).1
  -- Pairwise disjointness & inclusions
  hKneck_pw : Pairwise (Disjoint on fun p => (glued p).K_neck)
  hOuter_pw : Pairwise (Disjoint on outerShell)
  hKneck_disj_outer_ne : ∀ p₁ p₂, p₁ ≠ p₂ → Disjoint (glued p₁).K_neck (outerShell p₂)
  hOuter_sub_shell : ∀ p, outerShell p ⊆ s2bPlanTEnd Plan p (glued p).sgnV1 '' swarmFullThickTorus4D
  hTorus_sub_neck_outer : ∀ p {ρ'}, 0 < ρ' → ρ' ≤ ρ_cap p →
    (glued p).torusMap ρ' '' modelPuncturedTorus4D ⊆ (glued p).K_neck ∪ outerShell p
  -- Core & boundary clearances
  hOuter_disj_core : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Disjoint (outerShell p) (Set.range (G.C x).disc.core)
  hOuter_disj_bdy : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    Disjoint (outerShell p) (Set.range (s2bParBdry x).map)
  hKneck_disj_core_other : ∀ p (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq),
    x ≠ p.1 → Disjoint (glued p).K_neck (Set.range (G.C x).disc.core)
  hKneck_disj_core_own_far : ∀ p,
    Disjoint (glued p).K_neck
      ((G.C p.1).disc.core '' {u : ClosedD2 | Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖})
  hKneck_disj_zopen : ∀ p, Disjoint (glued p).K_neck (s2bZopen Qv S1)
  hKneck_disj_MA1_exact : ∀ p m,
    Disjoint (glued p).K_neck
      (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hKneck_disj_localFill : ∀ p, Disjoint (glued p).K_neck (s2bLocalFillGropeUnion S1)

set_option maxHeartbeats 1200000 in
/-- **Unconditional Existence of `S2BGluedNeckAndOuterData` (`s2b_exists_gluedNeckAndOuterData`)**:
Simultaneously builds Voronoi-separated glued shell-finger neck families `glued p` and fixed compact
outer shells `outerShell p` with ZERO circularity. -/
theorem s2b_exists_gluedNeckAndOuterData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B) :
    Nonempty (S2BGluedNeckAndOuterData (extra05_r1WhitRadius η_fill) Plan) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Step 1: Compactness, nonemptiness, local finiteness, and pairwise disjointness of `s2bFingerArc Plan`.
  have hArc_cpt (p : S2BPuncIdx Sel) : IsCompact (s2bFingerArc Plan p) := by
    set y := (Sel.partner p.1 p.2).1
    refine isCompact_Icc.image ?_
    exact (G.C y).disc.contMDiff_extMap.continuous.comp
      (euc2ProdToEuc4CLM.continuous.comp
        (((Plan.hH_cd y).continuous.comp
          ((contDiff_s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0)).continuous.comp
            s2b_cont_t_vec)).prodMk continuous_const))
  have hArc_ne (p : S2BPuncIdx Sel) : (s2bFingerArc Plan p).Nonempty := by
    set y := (Sel.partner p.1 p.2).1
    have hL0 : 0 ≤ Plan.r_hit p - Plan.r_lo y / 2 := by
      linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, Plan.hr1_rcol p, Plan.hrcol_rhit p]
    exact ⟨_, 0, ⟨le_rfl, hL0⟩, rfl⟩
  have hArc_sub_G (p : S2BPuncIdx Sel) :
      s2bFingerArc Plan p ⊆ Set.range (G.C (Sel.partner p.1 p.2).1).disc.framing := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
    exact (G.C (Sel.partner p.1 p.2).1).disc.range_core_subset ⟨u, hcore.symm⟩
  have hArc_lf : LocallyFinite (s2bFingerArc Plan) := fun z => by
    obtain ⟨U, hUz, hUfin⟩ := G.lf z
    refine ⟨U, hUz, (hUfin.biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_⟩
    rintro p ⟨w, hwA, hwU⟩
    exact mem_biUnion ⟨w, hArc_sub_G p hwA, hwU⟩ rfl
  have hArc_pw : Pairwise (Disjoint on s2bFingerArc Plan) := fun p₁ p₂ hne => by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
    obtain ⟨_, u₁, hu₁_eq, hu₁_notP, hc₁⟩ := s2b_arc_pt_props Plan p₁ ht₁
    obtain ⟨_, u₂, hu₂_eq, hu₂_notP, hc₂⟩ := s2b_arc_pt_props Plan p₂ ht₂
    dsimp only at hEq; rw [hc₁, hc₂] at hEq
    by_cases hy : (Sel.partner p₁.1 p₁.2).1 = (Sel.partner p₂.1 p₂.2).1
    · set y := (Sel.partner p₁.1 p₁.2).1
      have hEq' : (G.C y).disc.core u₁ = (G.C y).disc.core u₂ := by
        have := hEq.symm; rwa [← hy] at this
      have hu₂_notP' : u₂ ∉ Sel.P y := by rwa [hy]
      have hu_eq : u₁ = u₂ := by
        by_contra hune; exact Sel.self_inj_off_P y u₁ u₂ hu₁_notP hu₂_notP' hune hEq'
      have hval : u₁.1 = u₂.1 := congrArg Subtype.val hu_eq
      rw [hu₁_eq, hu₂_eq, ← hy] at hval
      have hraw := (Plan.H_y y).injective hval
      exact Plan.hRay_pw p₁ p₂ hy hne (WithLp.toLp 2 ![t₁, 0]) (WithLp.toLp 2 ![t₂, 0])
        (by simp only [Matrix.cons_val_zero]; linarith only [ht₁.1, (Plan.hεstrip y).1])
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
        (by simp only [Matrix.cons_val_zero]; linarith only [ht₂.1, (Plan.hεstrip y).1])
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le) hraw
    · exact Sel.pair_disj_off_P _ _ hy u₁ u₂ hu₁_notP hu₂_notP hEq.symm
  -- Step 2: Voronoi open neighborhoods `U_vor_arc p` + control-diameter open neighborhoods `W_arm y`.
  obtain ⟨U_vor, hUvor_open, hUvor_sub, hUvor_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost (s2bFingerArc Plan) hArc_lf
      (fun p => (hArc_cpt p).isClosed) hArc_ne hArc_pw
  have hWarm_ex (y : Idx) : ∃ W : Set M, IsOpen W ∧ Set.range (G.C y).disc.framing ⊆ W ∧
      HasControlDiameter r (extra05_r1WhitRadius η_fill) W := by
    have hsm : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C y).disc.framing) := by
      rcases y with ⟨k, ⟨j | j, h⟩⟩
      · exact (sep.hCpar_small k j h).1.mono (G.sub ⟨k, ⟨.inl j, h⟩⟩)
      · exact (sep.hCpar_small k j h).2.mono (G.sub ⟨k, ⟨.inr j, h⟩⟩)
    exact s2b_exists_open_nhd_controlDiam P.continuous_r (isCompact_range (G.C y).disc.framing.continuous) hsm
  choose W_arm hWarm_open hWarm_sub hWarm_small using hWarm_ex
  -- Step 3: Closed obstacles avoided by `Arc p` → open `U_neck p`.
  have hZopen_cl : IsClosed (s2bZopen Qv S1) :=
    (((s2b_stage1_thickening_lf S1).isClosed_iUnion fun l =>
      (S1.T l).stage.toThickened.isCompact_thickening.isClosed).union
      (v0Stage4Obs_isClosed Qv hLift)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)
  have hShellCap_lf : LocallyFinite (s2bShellCap Plan) :=
    (s2b_punc_tor_lf Sel V).subset fun p => (s2b_shellCap_isCompact_and_sub_Utor Plan p).2
  -- Closed box complement `K_y_out p` on `G.C y_p` and foreign-core obstacle `K_other p`.
  let S_box (p : S2BPuncIdx Sel) : Set (Euc 2) :=
    let y := (Sel.partner p.1 p.2).1
    {s : Euc 2 | s 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
      |s 1| < Plan.ε_Ψ p}
  have hSbox_open (p : S2BPuncIdx Sel) : IsOpen (S_box p) :=
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
      (isOpen_Iio.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs))
  let Φ_p (p : S2BPuncIdx Sel) : Euc 2 → Euc 2 :=
    let y := (Sel.partner p.1 p.2).1
    fun s => Plan.H_y y (s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) s)
  have hΦ_open (p : S2BPuncIdx Sel) : IsOpen (Φ_p p '' S_box p) := by
    set y := (Sel.partner p.1 p.2).1
    have hθn : ‖rotAngle2D (Plan.τ_p p) torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
    let e : Euc 2 ≃ₜ Euc 2 :=
      { toFun := Φ_p p
        invFun := fun u => s2bRayAffInv (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p p) torusAntiE0) ((Plan.H_y y).symm u)
        left_inv := fun s => by dsimp only [Φ_p]; rw [(Plan.H_y y).symm_apply_apply, s2bRayAff_leftInv hθn]
        right_inv := fun u => by dsimp only [Φ_p]; rw [s2bRayAff_rightInv hθn, (Plan.H_y y).apply_symm_apply]
        continuous_toFun := (Plan.hH_cd y).continuous.comp (contDiff_s2bRayAffFun _ _).continuous
        continuous_invFun := (contDiff_s2bRayAffInv _ _).continuous.comp (Plan.hHinv_cd y).continuous }
    exact e.isOpenMap _ (hSbox_open p)
  let Z_cores (p : S2BPuncIdx Sel) : Set M :=
    let y := (Sel.partner p.1 p.2).1
    ⋃ x : Idx,
      (G.C x).disc.core '' {u : ClosedD2 |
        (x = y → u.1 ∉ Φ_p p '' S_box p) ∧
        (x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖)}
  have hZcores_cl (p : S2BPuncIdx Sel) : IsClosed (Z_cores p) := by
    refine (G.lf.subset fun x => (Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset).isClosed_iUnion
      fun x => ?_
    have hdom_cl : IsClosed {u : ClosedD2 |
        (x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p) ∧
        (x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖)} := by
      have hcl1 : IsClosed {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} := by
        by_cases hxy : x = (Sel.partner p.1 p.2).1
        · have hEq : {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} =
              Subtype.val ⁻¹' (Φ_p p '' S_box p)ᶜ := by ext u; simp [hxy]
          rw [hEq]; exact (hΦ_open p).isClosed_compl.preimage continuous_subtype_val
        · have hEq : {u : ClosedD2 | x = (Sel.partner p.1 p.2).1 → u.1 ∉ Φ_p p '' S_box p} = Set.univ := by
            ext u; simp [hxy]
          rw [hEq]; exact isClosed_univ
      have hcl2 : IsClosed {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} := by
        by_cases hxp : x = p.1
        · have hEq : {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} =
              {u : ClosedD2 | Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} := by ext u; simp [hxp]
          rw [hEq]; exact isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
        · have hEq : {u : ClosedD2 | x = p.1 → Plan.r_H p / 2 ≤ ‖(u : Euc 2) - (p.2.1 : Euc 2)‖} = Set.univ := by
            ext u; simp [hxp]
          rw [hEq]; exact isClosed_univ
      exact hcl1.inter hcl2
    exact (hdom_cl.isCompact.image (G.C x).disc.core.continuous).isClosed
  have hArc_disj_Zcores (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p) (Z_cores p) := by
    set y := (Sel.partner p.1 p.2).1
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ hz
    obtain ⟨_, w, hw_eq, hw_notP, hcore_w⟩ := s2b_arc_pt_props Plan p ht
    dsimp only at hz; rw [hcore_w] at hz
    rcases mem_iUnion.mp hz with ⟨x, u, ⟨hu_box, hu_far⟩, hEq⟩
    by_cases huP : u ∈ Sel.P x
    · let q : S2BPuncIdx Sel := ⟨x, ⟨u, huP⟩⟩
      have hpart : (G.C (Sel.partner q.1 q.2).1).disc.core (Sel.partner q.1 q.2).2 = (G.C y).disc.core w :=
        (Sel.partner_hit q.1 q.2).symm.trans hEq
      rcases Sel.partner_unique q.1 q.2 y w hpart with h1 | h2
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        exact hw_notP huP
      · rcases Prod.mk.inj h2 with ⟨hyq', hwq'⟩
        have hyq : (Sel.partner q.1 q.2).1 = y := hyq'.symm
        have hwq : (Sel.partner q.1 q.2).2 = w := hwq'.symm
        by_cases hqp : q = p
        · have hxp : x = p.1 := congrArg Sigma.fst hqp
          have hup : u = p.2.1 := congrArg (fun a : S2BPuncIdx Sel => a.2.1) hqp
          have hle := hu_far hxp; rw [hup, sub_self, norm_zero] at hle; linarith only [hle, (Plan.hrH p).1]
        · have hrayq : Plan.H_y y ((Plan.r_lo y / 2) • rotAngle2D (Plan.τ_p q) torusAntiE0) = w.1 := by
            have h1 := Plan.hH_ray q; rw [hyq, hwq] at h1; exact h1
          have hraw0 : s2bRayAffFun (Plan.r_lo y / 2) (rotAngle2D (Plan.τ_p q) torusAntiE0) 0 =
              (Plan.r_lo y / 2) • rotAngle2D (Plan.τ_p q) torusAntiE0 := by
            have h0 : (0 : Euc 2) = WithLp.toLp 2 ![(0 : ℝ), 0] := by ext i; fin_cases i <;> rfl
            rw [h0, s2bRayAffFun_axis, add_zero]
          have hinj := (Plan.H_y y).injective (hrayq.trans hw_eq)
          rw [← hraw0] at hinj
          exact Plan.hRay_pw q p hyq hqp 0 (WithLp.toLp 2 ![t, 0])
            (by rw [hyq, PiLp.zero_apply]; linarith only [(Plan.hεstrip y).1])
            (by rw [hyq, PiLp.zero_apply, abs_zero]; exact (Plan.hεstrip y).1.le)
            (by rw [hyq]; simp only [Matrix.cons_val_zero]; linarith only [ht.1, (Plan.hεstrip y).1])
            (by rw [hyq]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεstrip y).1.le)
            (by rw [hyq]; exact hinj)
    · by_cases hxy : x = y
      · subst hxy
        have huw : u = w := by by_contra hne; exact Sel.self_inj_off_P y u w huP hw_notP hne hEq
        refine hu_box rfl ⟨WithLp.toLp 2 ![t, 0], ⟨?_, ?_⟩, ?_⟩
        · simp only [Matrix.cons_val_zero]
          exact ⟨by linarith only [ht.1, (Plan.hεΨ p).1], by linarith only [ht.2, (Plan.hεΨ p).1]⟩
        · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, abs_zero]; exact (Plan.hεΨ p).1
        · rw [huw]; exact hw_eq.symm
      · exact Sel.pair_disj_off_P x y hxy u w huP hw_notP hEq
  -- Assemble closed `Z_neck p` and open `U_neck p`.
  let Z_neck (p : S2BPuncIdx Sel) : Set M :=
    s2bZopen Qv S1 ∪
    s2bZcore sep (Sel.partner p.1 p.2).1 ∪
    s2bLocalFillGropeUnion S1 ∪
    Z_cores p ∪
    (⋃ p' : {p' : S2BPuncIdx Sel // p' ≠ p}, s2bShellCap Plan p'.1)
  have hZneck_cl (p : S2BPuncIdx Sel) : IsClosed (Z_neck p) :=
    (((hZopen_cl.union ((SwarmV5Close.isClosed_v5cStage1ExtObstacle S1 _).union
        (s2b_isClosed_iUnion_MA1_exactDualCore sep))).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (hZcores_cl p)).union
      ((hShellCap_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p' =>
        (s2b_shellCap_isCompact_and_sub_Utor Plan p'.1).1.isClosed)
  have hArc_disj_Zneck (p : S2BPuncIdx Sel) : Disjoint (s2bFingerArc Plan p) (Z_neck p) := by
    set y := (Sel.partner p.1 p.2).1
    rw [Set.disjoint_left]
    rintro pt hpt ((((hZo | hZc) | hLoc) | hCor) | hSh)
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨hu_open, u, hu_eq, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      dsimp only at hZo; rw [hcore] at hZo
      exact G.open_disj y u (by rw [hu_eq]; exact hu_open) hZo
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      exact Set.disjoint_left.mp (G.core_disj y) ⟨u, hcore.symm⟩ hZc
    · rcases hpt with ⟨t, ht, rfl⟩
      obtain ⟨_, u, _, _, hcore⟩ := s2b_arc_pt_props Plan p ht
      refine Set.disjoint_left.mp (G.core_disj y) ⟨u, hcore.symm⟩ (Or.inl ?_)
      rcases mem_iUnion.mp hLoc with ⟨⟨k₂, j₂⟩, hy₂⟩
      refine Or.inl (Or.inr (mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩))
      cases hk2 : S1.kind k₂ j₂ with
      | parallelTorus => simp [hk2] at hy₂
      | localFill _ fill _ _ _ _ _ _ =>
        simp only [hk2] at hy₂ ⊢
        obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
        exact ⟨handleToEuc4 q, ⟨q, hq1.le, rfl⟩, hqEq⟩
    · exact Set.disjoint_left.mp (hArc_disj_Zcores p) hpt hCor
    · rcases mem_iUnion.mp hSh with ⟨⟨p', hne⟩, hp'⟩
      exact Set.disjoint_left.mp (s2b_arc_disj_shellCap_ne Plan hne.symm) hpt hp'
  let U_neck (p : S2BPuncIdx Sel) : Set M := U_vor p ∩ W_arm (Sel.partner p.1 p.2).1 ∩ (Z_neck p)ᶜ
  have hUneck_open (p : S2BPuncIdx Sel) : IsOpen (U_neck p) :=
    ((hUvor_open p).inter (hWarm_open _)).inter (hZneck_cl p).isOpen_compl
  have hArc_Uneck (p : S2BPuncIdx Sel) : s2bFingerArc Plan p ⊆ U_neck p := fun pt hpt =>
    ⟨⟨hUvor_sub p hpt, hWarm_sub _ (hArc_sub_G p hpt)⟩, Set.disjoint_left.mp (hArc_disj_Zneck p) hpt⟩
  -- Step 4: Per-puncture start radius bound `r_start_max p` ensuring pairwise puncture gap on `G.C p.1`.
  let r_start_max (p : S2BPuncIdx Sel) : ℝ :=
    let others := (Sel.P p.1).erase p.2.1
    if hne : others.Nonempty then
      min (1 / 16) (others.inf' hne (fun u => ‖(p.2.1 : Euc 2) - (u : Euc 2)‖) / 4)
    else 1 / 16
  have hrs_max_pos (p : S2BPuncIdx Sel) : 0 < r_start_max p := by
    dsimp only [r_start_max]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ((Finset.lt_inf'_iff hne).mpr fun u hu => ?_) (by norm_num))
      exact norm_sub_pos_iff.mpr (fun h => (Finset.ne_of_mem_erase hu) (Subtype.ext h.symm))
    · norm_num
  have hrs_gap : ∀ (x : Idx) (u₁ u₂ : Sel.P x), u₁ ≠ u₂ →
      r_start_max ⟨x, u₁⟩ + r_start_max ⟨x, u₂⟩ < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ := by
    intro x u₁ u₂ hne
    have hu_ne : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
    have h1 : r_start_max ⟨x, u₁⟩ ≤ ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ / 4 := by
      have hm : u₂.1 ∈ (Sel.P x).erase u₁.1 := Finset.mem_erase.mpr ⟨hu_ne.symm, u₂.2⟩
      dsimp only [r_start_max]; rw [dite_eq_left ⟨u₂.1, hm⟩]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hm) (by norm_num))
    have h2 : r_start_max ⟨x, u₂⟩ ≤ ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ / 4 := by
      have hm : u₁.1 ∈ (Sel.P x).erase u₂.1 := Finset.mem_erase.mpr ⟨hu_ne, u₁.2⟩
      dsimp only [r_start_max]; rw [dite_eq_left ⟨u₁.1, hm⟩]
      rw [norm_sub_rev]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hm) (by norm_num))
    have hpos : 0 < ‖(u₁.1 : Euc 2) - (u₂.1 : Euc 2)‖ := norm_sub_pos_iff.mpr (fun h => hu_ne (Subtype.ext h))
    linarith only [h1, h2, hpos]
  -- Step 5: Invoke `s2b_exists_glued_shell_finger_4d` for every puncture `p`!
  have hGlue_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    s2b_exists_glued_shell_finger_4d
      (V.hVinj_open t) (((S1.t t.1).htor_cd t.2.1).mono (V.hVinj_dom t))
      (fun z hz => (S1.t t.1).htor_bij t.2.1 z (V.hVinj_dom t hz))
      subset_rfl (V.hVinj_inj t) (G.C y) (Plan.tr y)
      (by linarith only [Plan.hr_lo_ge y] : 0 < Plan.r_lo y / 2)
      (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y] : Plan.r_lo y / 2 < Plan.r_1 y)
      (Plan.hr1_rcol p) (Plan.hrcol_rhit p) (Plan.hrhit_lt1 p)
      (Plan.H_y y) (Plan.hH_cd y) (Plan.hHinv_cd y) (Plan.hH_out y)
      (Plan.hRΨ p).1 (Plan.hεΨ p).1 (Plan.hUΨ_open p) (Plan.hΨ_bij p) (Plan.hΨ_inj p)
      (Plan.hrH p).1 (Plan.hrH p).2 (Plan.hHs_cd p) (Plan.hHs0 p) (Plan.hHs_bij p)
      (Plan.hAs_bij p) (Plan.hHs_axis p) (Plan.hHs_lift p)
      (Plan.hp_params p) (Plan.hS_dom_V p) (Plan.hS_hit p false) (Plan.hS_ball_V p false)
      (Plan.hAe_bij p false) (Plan.hHe_axis p false) (Plan.hRay_hit_W p)
      (Plan.hCore_disj_far p false)
      (hUneck_open p)
      (fun s hs => hArc_Uneck p ⟨s, hs, rfl⟩)
      (fun s hs => (s2b_arc_pt_props Plan p hs).1)
      (hrs_max_pos p) (by linarith only [(Plan.hrH p).1] : 0 < Plan.r_H p / 4)
  choose R_cap ε_cap glued hR0 hRlt hε0 hεlt hGr_le hGρ_le hKneck_Uneck _hBox_Uneck using hGlue_ex
  -- Step 6: Run `s2b_shell_annulus_off_cap_core` at `r_min := (glued p).r` → `ρ_ann p`, fix `ρ_cap p` & `outerShell p`!
  have hAnn_ex (p : S2BPuncIdx Sel) :=
    let y := (Sel.partner p.1 p.2).1
    s2b_shell_annulus_off_cap_core (Plan.tr y)
      (Plan.hrH p).1 (Plan.hrH p).2 (glued p).hr_pos (by linarith only [(glued p).hr_lt_rH, (Plan.hrH p).1])
      (contDiffOn_s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
        (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1)
      (fun w hw => (Plan.hS_ball_V p (glued p).sgnV1 w hw).1)
      (Plan.hHe_axis p (glued p).sgnV1)
  choose ρ_ann y_ann hρann0 hρann_le hyann0 hAnn_spec using hAnn_ex
  let ρ_cap (p : S2BPuncIdx Sel) : ℝ := min (glued p).ρ_max (ρ_ann p)
  have hρcap0 (p : S2BPuncIdx Sel) : 0 < ρ_cap p := lt_min (glued p).hρ_pos (hρann0 p)
  have hρcap_le_max (p : S2BPuncIdx Sel) : ρ_cap p ≤ (glued p).ρ_max := min_le_left _ _
  have hρcap_le_ann (p : S2BPuncIdx Sel) : ρ_cap p ≤ ρ_ann p := min_le_right _ _
  have hρcap_le_rH4 (p : S2BPuncIdx Sel) : ρ_cap p ≤ Plan.r_H p / 4 := (hρcap_le_ann p).trans (hρann_le p)
  let outerShell (p : S2BPuncIdx Sel) : Set M :=
    s2bPlanTEnd Plan p (glued p).sgnV1 '' (swarmFullThickTorus4D ∩
      {z : Euc4 | (3 / 8 : ℝ) ^ 2 ≤ ‖torusThickInvTheta z - torusBaseE0‖ ^ 2 +
        ‖torusThickInvPhi z - torusBaseE0‖ ^ 2}) ∪
    s2bPlanTEnd Plan p (glued p).sgnV1 '' (torusChordMap '' {w : Euc4 |
      (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧ ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧
      ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p})
  have hOuter_sub_shellCap (p : S2BPuncIdx Sel) : outerShell p ⊆ s2bShellCap Plan p := by
    rintro pt (⟨z, ⟨hz_full, hz38⟩, rfl⟩ | ⟨_, ⟨w, ⟨_, hw1, hw2⟩, rfl⟩, rfl⟩)
    · refine mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inl ⟨z, ⟨hz_full, ?_⟩, rfl⟩⟩
      have h1 : Plan.r_H p / 2 ≤ 3 / 8 := by linarith only [(Plan.hrH p).2]
      have h2 : (Plan.r_H p / 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := by nlinarith only [h1, (Plan.hrH p).1]
      exact h2.trans hz38
    · by_cases hle : ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2
      · exact mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inr ⟨torusChordMap w,
          ⟨w, ⟨hle, hw2.trans (hρcap_le_rH4 p)⟩, rfl⟩, rfl⟩⟩
      · push Not at hle
        have hw_full : torusChordMap w ∈ swarmFullThickTorus4D :=
          s2b_chord_mem_fullThick (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
        have hsq := s2b_chord_dist_sq (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
        refine mem_iUnion.mpr ⟨(glued p).sgnV1, Or.inl ⟨torusChordMap w, ⟨hw_full, ?_⟩, rfl⟩⟩
        change (Plan.r_H p / 2) ^ 2 ≤ _; rw [hsq]
        nlinarith only [hle, (Plan.hrH p).1]
  have hOuter_sub_shell (p : S2BPuncIdx Sel) :
      outerShell p ⊆ s2bPlanTEnd Plan p (glued p).sgnV1 '' swarmFullThickTorus4D := by
    rintro pt (⟨z, ⟨hz, _⟩, rfl⟩ | ⟨_, ⟨w, ⟨_, hw1, hw2⟩, rfl⟩, rfl⟩)
    · exact ⟨z, hz, rfl⟩
    · exact ⟨torusChordMap w,
        s2b_chord_mem_fullThick (hw1.trans (by norm_num)) (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one)), rfl⟩
  have hOuter_cpt (p : S2BPuncIdx Sel) : IsCompact (outerShell p) := by
    set y := (Sel.partner p.1 p.2).1
    set t := s2bParBranchTorusIdx y
    obtain ⟨U_T, _, hUT_full, hUT_dom, hUT_V⟩ := Plan.hS_dom_V p (glued p).sgnV1
    have hT_cont : ContinuousOn (s2bPlanTEnd Plan p (glued p).sgnV1) swarmFullThickTorus4D :=
      (((S1.t t.1).htor_cd t.2.1).continuousOn.mono (V.hVinj_dom t)).comp
        ((contDiffOn_s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
          (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1).continuousOn.mono (hUT_full.trans hUT_dom))
        fun _ hz => hUT_V ⟨_, hUT_full hz, rfl⟩
    have hann_cpt : IsCompact {w : Euc4 | (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p} := by
      refine (isCompact_closedBall (0 : Euc4) 2).of_isClosed_subset
        ((isClosed_le continuous_const euc4FstCLM.continuous.norm).inter
          ((isClosed_le euc4FstCLM.continuous.norm continuous_const).inter
            (isClosed_le euc4SndCLM.continuous.norm continuous_const))) fun w ⟨_, h1, h2⟩ => ?_
      rw [mem_closedBall_zero_iff]
      have hsq : ‖w‖ ^ 2 = ‖(euc4ToEuc2Prod w).1‖ ^ 2 + ‖(euc4ToEuc2Prod w).2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4ToEuc2Prod, mkEuc2, Real.norm_eq_abs]; ring
      have h21 : ‖(euc4ToEuc2Prod w).2‖ ≤ 1 := h2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one)
      nlinarith only [hsq, h1, h21, norm_nonneg w, norm_nonneg (euc4ToEuc2Prod w).1, norm_nonneg (euc4ToEuc2Prod w).2]
    have hch_cpt : IsCompact (torusChordMap '' {w : Euc4 | (glued p).r ≤ ‖(euc4ToEuc2Prod w).1‖ ∧
        ‖(euc4ToEuc2Prod w).1‖ ≤ 3 / 8 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ ρ_cap p}) :=
      hann_cpt.image_of_continuousOn (contDiffOn_torusChordMap.continuousOn.mono fun w ⟨_, h1, _⟩ => by
        change ‖(euc4ToEuc2Prod w).1‖ < 2; linarith only [h1])
    refine ((s2b_isCompact_farDom (3 / 8)).image_of_continuousOn (hT_cont.mono inter_subset_left)).union
      (hch_cpt.image_of_continuousOn (hT_cont.mono fun _ ⟨w, ⟨_, h1, h2⟩, hEq⟩ =>
        hEq ▸ s2b_chord_mem_fullThick (h1.trans (by norm_num)) (h2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))))
  have hKneck_lf : LocallyFinite (fun p => (glued p).K_neck) := fun z => by
    obtain ⟨U, hUz, hUfin⟩ := hArc_lf z
    -- Actually use `G.lf`? No, `K_neck p ⊆ W_arm y_p` where `W_arm` has control diameter `r1Whit`!
    -- Even better: `s2b_lf_of_finite_fiber_and_control` using `W_arm y_p`!
    have hWarm_lf : LocallyFinite (fun y : Idx => W_arm y) :=
      s2b_lf_of_control_and_meet P.continuous_r P.proper_r G.lf
        (fun y => ⟨(G.C y).disc.core ⟨0, mem_closedBall_self zero_le_one⟩,
          hWarm_sub y ((G.C y).disc.range_core_subset ⟨_, rfl⟩),
          (G.C y).disc.range_core_subset ⟨_, rfl⟩⟩) hWarm_small
    obtain ⟨V₀, hV₀z, hV₀fin⟩ := hWarm_lf z
    exact ⟨V₀, hV₀z, (hV₀fin.biUnion fun y _ => s2b_inPunc_finite Sel y).subset fun p ⟨w, hwK, hwV⟩ =>
      mem_biUnion ⟨w, (hKneck_Uneck p hwK).1.2, hwV⟩ rfl⟩
  -- Step 7: Package `S2BGluedNeckAndOuterData`!
  refine ⟨{
    R_cap := R_cap, ε_cap := ε_cap
    hRcap := fun p => ⟨hR0 p, hRlt p⟩
    hεcap := fun p => ⟨hε0 p, hεlt p⟩
    glued := glued
    hr_gap := fun x u₁ u₂ hne => by
      have h1 := hGr_le ⟨x, u₁⟩; have h2 := hGr_le ⟨x, u₂⟩; have hg := hrs_gap x u₁ u₂ hne
      linarith only [h1, h2, hg]
    ρ_cap := ρ_cap, hρcap0 := hρcap0, hρcap_le_max := hρcap_le_max, hρcap_le_rH4 := hρcap_le_rH4
    outerShell := outerShell, hOuter_eq := fun _ => rfl
    hOuter_cpt := hOuter_cpt
    hOuter_lf := hShellCap_lf.subset hOuter_sub_shellCap
    hKneck_lf := hKneck_lf
    W_arm := W_arm, hWarm_small := hWarm_small, hWarm_sub := hWarm_sub
    hKneck_Warm := fun p _ h => (hKneck_Uneck p h).1.2
    hKneck_pw := fun p₁ p₂ hne =>
      (hUvor_pw hne).mono (fun _ h => (hKneck_Uneck p₁ h).1.1) (fun _ h => (hKneck_Uneck p₂ h).1.1)
    hOuter_pw := fun p₁ p₂ hne =>
      (Plan.hShell_pw p₁ p₂ hne (glued p₁).sgnV1 (glued p₂).sgnV1).mono
        (hOuter_sub_shell p₁) (hOuter_sub_shell p₂)
    hKneck_disj_outer_ne := fun p₁ p₂ hne => by
      rw [Set.disjoint_left]
      intro pt hK hO
      exact (hKneck_Uneck p₁ hK).2 (Or.inr (mem_iUnion.mpr ⟨⟨p₂, hne.symm⟩, hOuter_sub_shellCap p₂ hO⟩))
    hOuter_sub_shell := hOuter_sub_shell
    hTorus_sub_neck_outer := fun p {ρ'} hρ'0 hρ'le => by
      intro pt hpt
      rcases (glued p).himg_sub_sharp hρ'0 (hρ'le.trans (hρcap_le_max p)) hpt with (hK | hFar) | hAnn
      · exact Or.inl hK
      · exact Or.inr (Or.inl hFar)
      · rcases hAnn with ⟨_, ⟨w, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
        exact Or.inr (Or.inr ⟨torusChordMap w, ⟨w, ⟨h1, h2, h3.trans hρ'le⟩, rfl⟩, rfl⟩)
    hOuter_disj_core := fun p x => by
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      by_cases hxy : x = y
      · subst hxy
        rw [Set.disjoint_left]
        rintro pt hO ⟨u, huEq⟩
        rcases hO with ⟨z, ⟨hz_full, hz38⟩, rfl⟩ | ⟨_, ⟨w, ⟨hwr, hw1, hw2⟩, rfl⟩, rfl⟩
        · have h1 : Plan.r_H p / 2 ≤ 3 / 8 := by linarith only [(Plan.hrH p).2]
          exact Set.disjoint_left.mp (Plan.hCore_disj_far p (glued p).sgnV1) ⟨u, huEq⟩
            ⟨_, ⟨z, ⟨hz_full, (show (Plan.r_H p / 2) ^ 2 ≤ (3 / 8 : ℝ) ^ 2 by nlinarith only [h1, (Plan.hrH p).1]).trans hz38⟩, rfl⟩, rfl⟩
        · by_cases hle : ‖(euc4ToEuc2Prod w).1‖ ≤ Plan.r_H p / 2
          · -- Annulus `(glued p).r ≤ ‖w.1‖ ≤ r_H p / 2`, `‖w.2‖ ≤ ρ_cap p ≤ ρ_ann p`!
            obtain ⟨hSV, hy_lb⟩ := hAnn_spec p (euc4ToEuc2Prod w).1 (euc4ToEuc2Prod w).2 hwr hle (hw2.trans (hρcap_le_ann p))
            rw [euc2ProdToEuc4_euc4ToEuc2Prod] at hSV hy_lb
            by_cases hfar : ‖(u : Euc 2)‖ ≤ Plan.r_far_cap y
            · have hy_self : y = s2bBranchOfTor sep.hG_eq t y.2.1.isRight := s2b_eq_branchOfTor_of_torusIdx rfl
              have hw_full := s2b_chord_mem_fullThick (hw1.trans (by norm_num))
                (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
              refine Set.disjoint_left.mp (Plan.hShell_disj_obs p (glued p).sgnV1) ⟨torusChordMap w, hw_full, rfl⟩ ?_
              refine Or.inr (mem_iUnion.mpr ⟨y, ?_⟩)
              rw [ite_eq_left hy_self]; exact ⟨u, hfar, huEq⟩
            · push Not at hfar
              have hu_W := Plan.hr_far_W y u hfar.le
              have hCu : (G.C y).disc.core u = (S1.t t.1).torusMap t.2.1 ((Plan.tr y).H (euc2ProdToEuc4 (u.1, 0))) :=
                ((G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)).symm.trans ((Plan.tr y).hGH _ hu_W).symm
              have hEq_H := V.hVinj_inj t ((Plan.tr y).hV_sub_inj ((Plan.tr y).hH_mapsTo hu_W))
                ((Plan.tr y).hV_sub_inj hSV) (hCu.symm.trans huEq)
              have hInv : euc2ProdToEuc4 (u.1, 0) = (Plan.tr y).H_inv
                  (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
                    (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1 (torusChordMap w)) := by
                rw [← hEq_H, (Plan.tr y).hH_left _ hu_W]
              rw [← hInv] at hy_lb
              have hz0 : euc4SndCLM (euc2ProdToEuc4 (u.1, (0 : Euc 2))) = 0 := by
                change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hz0, norm_zero] at hy_lb; linarith only [hy_lb, hyann0 p]
          · push Not at hle
            have hw_full := s2b_chord_mem_fullThick (hw1.trans (by norm_num))
              (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
            have hsq := s2b_chord_dist_sq (hw1.trans (by norm_num))
              (hw2.trans ((hρcap_le_max p).trans (glued p).hρ_le_one))
            exact Set.disjoint_left.mp (Plan.hCore_disj_far p (glued p).sgnV1) ⟨u, huEq⟩
              ⟨_, ⟨torusChordMap w, ⟨hw_full, by change (Plan.r_H p / 2) ^ 2 ≤ _; rw [hsq]; nlinarith only [hle, (Plan.hrH p).1]⟩, rfl⟩, rfl⟩
      · exact (Plan.hShell_disj_otherCap p (glued p).sgnV1 x hxy).mono_left (hOuter_sub_shell p)
    hOuter_disj_bdy := fun p x => by
      rw [Set.disjoint_left]
      rintro _ hO ⟨q, rfl⟩
      set y := (Sel.partner p.1 p.2).1
      set t := s2bParBranchTorusIdx y
      have hSh : (s2bParBdry x).map q ∈ ((S1.t t.1).torusMap t.2.1 ∘
          s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
            (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (glued p).sgnV1) '' swarmFullThickTorus4D :=
        hOuter_sub_shell p hO
      have hb_tor : (s2bParBdry x).map q ∈ (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
        rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
        · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
      by_cases hkx : x.1 = t.1
      · rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · dsimp only at hkx; subst hkx
          by_cases hj : jx.cast (sep.hG_eq t.1) = t.2.1
          · exact Set.disjoint_left.mp (Plan.hShell_disj_ownMod p (glued p).sgnV1) hSh (hj ▸ hb_tor)
          · exact Set.disjoint_left.mp (Plan.hShell_disj_obs p (glued p).sgnV1) hSh
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨jx.cast (sep.hG_eq t.1), hj⟩, hb_tor⟩))))))))
        · dsimp only at hkx; subst hkx
          by_cases hj : jx.cast (sep.hG_eq t.1) = t.2.1
          · exact Set.disjoint_left.mp (Plan.hShell_disj_ownMod p (glued p).sgnV1) hSh (hj ▸ hb_tor)
          · exact Set.disjoint_left.mp (Plan.hShell_disj_obs p (glued p).sgnV1) hSh
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨jx.cast (sep.hG_eq t.1), hj⟩, hb_tor⟩))))))))
      · exact Set.disjoint_left.mp (Plan.hShell_disj_obs p (glued p).sgnV1) hSh
          (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨x.1, hkx⟩,
            S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hb_tor⟩)⟩)))))))))
    hKneck_disj_core_other := fun p x hxp => by
      rw [Set.disjoint_left]
      rintro pt hK ⟨u, rfl⟩
      by_cases hxy : x = (Sel.partner p.1 p.2).1
      · subst hxy
        set y := (Sel.partner p.1 p.2).1
        by_cases hbox : u.1 ∈ Φ_p p '' S_box p
        · rcases hbox with ⟨s, hs, hus⟩
          obtain ⟨z, ⟨hy_lb, hzR, hz0, hz1⟩, hzEq⟩ := (glued p).hK_sub_box hK
          change (euc4SndCLM z) 0 ∈ _ at hz0
          let z0 : Euc4 := euc2ProdToEuc4 (0, s)
          have hz_U : z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} :=
            ⟨hzR.trans_lt (hRlt p),
             ⟨by linarith only [hz0.1, hεlt p], by linarith only [hz0.2, hεlt p]⟩,
             hz1.trans_lt (hεlt p)⟩
          have hz0_U : z0 ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo y / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} := by
            change ‖euc4FstCLM z0‖ < Plan.R_Ψ p ∧ _ ∧ _
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, norm_zero]; exact ⟨(Plan.hRΨ p).1, hs.1, hs.2⟩
          have hΨz0 : s2bPlanΨ Plan p z0 = (G.C y).disc.core u := by
            dsimp only [s2bPlanΨ]; dsimp only [Φ_p] at hus
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, hus]
            exact (G.C y).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hzz0 := Plan.hΨ_inj p hz_U hz0_U (hzEq.trans hΨz0.symm)
          have hf0 : (euc4ToEuc2Prod z0).1 = 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzz0, hf0, norm_zero] at hy_lb; linarith only [hy_lb, (glued p).hy_pos]
        · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨y, u, ⟨fun _ => hbox, fun h => absurd h hxp⟩, rfl⟩)))
      · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨x, u, ⟨fun h => absurd h hxy, fun h => absurd h hxp⟩, rfl⟩)))
    hKneck_disj_core_own_far := fun p => by
      rw [Set.disjoint_left]
      rintro pt hK ⟨u, hfar, rfl⟩
      by_cases hxy : p.1 = (Sel.partner p.1 p.2).1
      · by_cases hbox : u.1 ∈ Φ_p p '' S_box p
        · rcases hbox with ⟨s, hs, hus⟩
          obtain ⟨z, ⟨hy_lb, hzR, hz0, hz1⟩, hzEq⟩ := (glued p).hK_sub_box hK
          change (euc4SndCLM z) 0 ∈ _ at hz0
          let z0 : Euc4 := euc2ProdToEuc4 (0, s)
          have hz_U : z ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} :=
            ⟨hzR.trans_lt (hRlt p),
             ⟨by linarith only [hz0.1, hεlt p], by linarith only [hz0.2, hεlt p]⟩,
             hz1.trans_lt (hεlt p)⟩
          have hz0_U : z0 ∈ {z : Euc4 | ‖euc4FstCLM z‖ < Plan.R_Ψ p ∧
              (euc4SndCLM z) 0 ∈ Set.Ioo (-(Plan.ε_Ψ p)) ((Plan.r_hit p - Plan.r_lo (Sel.partner p.1 p.2).1 / 2) + Plan.ε_Ψ p) ∧
              |(euc4SndCLM z) 1| < Plan.ε_Ψ p} := by
            change ‖euc4FstCLM z0‖ < Plan.R_Ψ p ∧ _ ∧ _
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, norm_zero]; exact ⟨(Plan.hRΨ p).1, hs.1, hs.2⟩
          have hΨz0 : s2bPlanΨ Plan p z0 = (G.C p.1).disc.core u := by
            dsimp only [s2bPlanΨ]; dsimp only [Φ_p] at hus
            have hf : euc4FstCLM z0 = 0 := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = 0; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            have hsn : euc4SndCLM z0 = s := by change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = s; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
            rw [hf, hsn, hus, ← hxy]
            exact (G.C p.1).disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hzz0 := Plan.hΨ_inj p hz_U hz0_U (hzEq.trans hΨz0.symm)
          have hf0 : (euc4ToEuc2Prod z0).1 = 0 := by rw [euc4ToEuc2Prod_euc2ProdToEuc4]
          rw [hzz0, hf0, norm_zero] at hy_lb; linarith only [hy_lb, (glued p).hy_pos]
        · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨p.1, u, ⟨fun _ => hbox, fun _ => hfar⟩, rfl⟩)))
      · exact (hKneck_Uneck p hK).2 (Or.inl (Or.inr (mem_iUnion.mpr ⟨p.1, u, ⟨fun h => absurd h hxy, fun _ => hfar⟩, rfl⟩)))
    hKneck_disj_zopen := fun p => Set.disjoint_left.mpr fun _ hK hZ =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inl (Or.inl hZ))))
    hKneck_disj_MA1_exact := fun p m => Set.disjoint_left.mpr fun _ hK hM =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨m, hM⟩))))))
    hKneck_disj_localFill := fun p => Set.disjoint_left.mpr fun _ hK hL =>
      (hKneck_Uneck p hK).2 (Or.inl (Or.inl (Or.inr hL))) }⟩

end GluedNecksAndOuterShells

#print axioms s2b_shellCap_isCompact_and_sub_Utor
#print axioms s2b_arc_disj_shellCap_ne
#print axioms s2b_exists_gluedNeckAndOuterData

end Poincare4DModern.Core
