/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C1_AvoidDiscAndPoleCeilUpper4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2A_NoBacktrackAngleBridge4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B3_SingleOpenTorW1234D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Torus-Shell Geometry & `Z_adapt` Exterior-Room Helpers (`SwP1Wire_03C2B0`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C2B0_SingleTubeTorusShell4D`)

Compact (`≤ 18 KB`) helper layer for `SwP1Wire_03C2B` / `SwP1Wire_03C2`:
- `swP1Wire03C2B0_torusThick_mem_thickening`
- `swP1Wire03C2B0_continuous_torAngleChart`
- `swP1Wire03C2B0_isCompact_torusShell`
- `swP1Wire03C2B0_Lturn_bijective`
- `swP1Wire03C2B0_openTor_and_Vtor_adaptRoom`
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SingleTubeTorusShell03C2B0

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {oc : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}

/-- Radial thickening membership for `torusThickMap` on `‖v‖ ≤ 1 + ε`. -/
lemma swP1Wire03C2B0_torusThick_mem_thickening
    {r₀ ε : ℝ} (hr₀ : 0 < r₀) (hε : ε ≤ r₀ / 2)
    {θ φ : BoundaryS1} {v : Euc 2}
    (hQ : (1 / 16 : ℝ) ≤ ‖θ.1 - torusBaseE0‖ ^ 2 + ‖φ.1 - torusBaseE0‖ ^ 2)
    (hv : ‖v‖ ≤ 1 + ε) :
    torusThickMap θ.1 φ.1 v ∈ Metric.thickening r₀ modelPuncturedTorus4D := by
  by_cases hv1 : ‖v‖ ≤ 1
  · exact Metric.self_subset_thickening hr₀ modelPuncturedTorus4D
      ⟨((θ, φ), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hQ, trivial⟩, rfl⟩
  · push Not at hv1
    have hvpos : 0 < ‖v‖ := by linarith
    let v₀ : Euc 2 := ‖v‖⁻¹ • v
    have hv₀1 : ‖v₀‖ = 1 := by
      dsimp only [v₀]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    refine Metric.mem_thickening_iff.mpr ⟨torusThickMap θ.1 φ.1 v₀,
      ⟨((θ, φ), ⟨v₀, mem_closedBall_zero_iff.mpr hv₀1.le⟩), ⟨hQ, trivial⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀ =
        euc2ProdToEuc4 (((1 / 4 : ℝ) * (v 0 - v₀ 0)) • θ.1, ((1 / 4 : ℝ) * (v 1 - v₀ 1)) • φ.1) := by
      unfold torusThickMap; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4] <;> ring
    have hsq : ‖torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀‖ ^ 2 = (1 / 16 : ℝ) * ‖v - v₀‖ ^ 2 := by
      rw [hdiff, swP1Wire03_norm_sq_euc2Prod, norm_smul, norm_smul,
        mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
    have hvd : ‖v - v₀‖ ≤ ε := by
      dsimp only [v₀]; rw [show v - ‖v‖⁻¹ • v = (1 - ‖v‖⁻¹) • v by module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ hv1.le)),
        sub_mul, one_mul, inv_mul_cancel₀ hvpos.ne']; linarith
    nlinarith only [hsq, hvd, hε, hr₀, norm_nonneg (v - v₀),
      norm_nonneg (torusThickMap θ.1 φ.1 v - torusThickMap θ.1 φ.1 v₀)]

/-- Continuity of `sub24Prot_torAngleChart`. -/
lemma swP1Wire03C2B0_continuous_torAngleChart : Continuous sub24Prot_torAngleChart := by
  have hrot : ∀ i : Fin 2, Continuous (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) := fun i => by
    have hEq : (fun w : Euc4 => rotAngle2D ((euc4ToEuc2Prod w).1 i) torusBaseE0) =
        fun w => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos ((euc4ToEuc2Prod w).1 i), Real.sin ((euc4ToEuc2Prod w).1 i)] := by
      funext w; ext idx; fin_cases idx <;> simp [rotAngle2D_torusBaseE0]
    rw [hEq]
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun idx => by
      fin_cases idx
      · exact Real.continuous_cos.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous)
      · exact Real.continuous_sin.comp ((EuclideanSpace.proj i).continuous.comp euc4FstCLM.continuous))
  unfold sub24Prot_torAngleChart torusThickMap
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 0)).prodMk
      ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4SndCLM.continuous))).smul (hrot 1)))

/-- Compactness of the torus-shell set `P_shell R`. -/
lemma swP1Wire03C2B0_isCompact_torusShell (R : ℝ) :
    IsCompact ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      {p : (BoundaryS1 × BoundaryS1) × Euc 2 |
        (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R}) := by
  let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hf_cont : Continuous (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) := by
    unfold torusThickMap
    exact euc2ProdToEuc4CLM.continuous.comp
      (((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
        ((continuous_const.add (continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd))).smul
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))))
  refine (((isCompact_univ : IsCompact (Set.univ : Set (BoundaryS1 × BoundaryS1))).prod
      (isCompact_closedBall (0 : Euc 2) R)).of_isClosed_subset ?_
        (by exact fun p hp => ⟨trivial, mem_closedBall_zero_iff.mpr hp.2⟩)).image hf_cont
  exact (isClosed_le continuous_const
    ((((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).sub continuous_const).norm.pow 2).add
      (((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub continuous_const).norm.pow 2))).inter
    (isClosed_le continuous_snd.norm continuous_const)

/-- Bijective linear frame `L_turn` for the `s = 3/2` exit of `swP1Wire03C2A_noBacktrack_angleBridge_euc4`. -/
lemma swP1Wire03C2B0_Lturn_bijective (isB sgn : Bool) {q_val d_val : ℝ} (hq0 : 0 < q_val) (hd0 : 0 < d_val) :
    let s_dir : ℝ := if sgn then 1 else -1
    ∃ L_turn : Euc 2 →L[ℝ] Euc 2,
      Function.Bijective L_turn ∧
      ∀ v : Euc 2, L_turn v =
        if isB then WithLp.toLp 2 ![-s_dir * d_val * v 1, q_val * v 0]
        else WithLp.toLp 2 ![q_val * v 0, -s_dir * d_val * v 1] := by
  intro s_dir
  let L_turn : Euc 2 →L[ℝ] Euc 2 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i : Fin 2 =>
        if isB then if i = 0 then (-s_dir * d_val) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else q_val • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
        else if i = 0 then q_val • (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ)
          else (-s_dir * d_val) • (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ))
  have hApp : ∀ v : Euc 2, L_turn v =
      if isB then WithLp.toLp 2 ![-s_dir * d_val * v 1, q_val * v 0]
      else WithLp.toLp 2 ![q_val * v 0, -s_dir * d_val * v 1] := fun v => by
    cases isB <;> (ext i; fin_cases i <;> simp [L_turn, mul_assoc])
  have hs : -s_dir ≠ 0 := by dsimp only [s_dir]; cases sgn <;> norm_num
  have hinj : Function.Injective L_turn := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have h0 := congrArg (fun x : Euc 2 => x 0) hv; have h1 := congrArg (fun x : Euc 2 => x 1) hv
    rw [hApp] at h0 h1; simp only [PiLp.zero_apply] at h0 h1
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left hq0.ne'
      · exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hs hd0.ne')
    · simp only [↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      ext i; fin_cases i
      · exact (mul_eq_zero.mp h1).resolve_left hq0.ne'
      · exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hs hd0.ne')
  exact ⟨L_turn, ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩, hApp⟩

/-- Builds an open `O_extra ⊆ Euc 2` containing `Corridor ∩ O_good` on which `torMap ∘ torAngleChart` avoids `Z_ext`. -/
theorem swP1Wire03C2B0_corridor_openAvoid
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (isB sgn : Bool) {θ_exit φ_exit : ℝ} {Z_ext : Set M} (hZext_cl : IsClosed Z_ext)
    (hZext_cor : ∀ a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit,
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_ext) :
    ∃ O_extra : Set (Euc 2), IsOpen O_extra ∧
      (∀ a ∈ swP1Wire03C2A0Corridor isB sgn θ_exit φ_exit,
        |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → a ∈ O_extra) ∧
      (∀ a ∈ O_extra, ∀ v : Euc 2, ‖v‖ ≤ 1 →
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_ext) := by
  let U4 : Set Euc4 := sub24Prot_torAngleChart ⁻¹' (((S1.t k).torusOpenDom j) ∩ ((S1.t k).torusMap j ⁻¹' Z_extᶜ))
  have hU4_open : IsOpen U4 :=
    ((((S1.t k).htor_cd j).continuousOn.isOpen_inter_preimage ((S1.t k).htor_open j) hZext_cl.isOpen_compl).preimage
      swP1Wire03C2B0_continuous_torAngleChart)
  let O_extra : Set (Euc 2) := {a : Euc 2 | ∀ v ∈ Metric.closedBall (0 : Euc 2) 1, euc2ProdToEuc4 (a, v) ∈ U4}
  refine ⟨O_extra, Metric.isOpen_iff.mpr fun a ha => ?_, fun a hcor ha0 ha1 hq v hv => ?_, fun a ha v hv => (ha v (mem_closedBall_zero_iff.mpr hv)).2⟩
  · have hsub : ({a} : Set (Euc 2)) ×ˢ Metric.closedBall (0 : Euc 2) 1 ⊆ euc2ProdToEuc4 ⁻¹' U4 := by
      rintro ⟨a', v⟩ ⟨ha', hv⟩; rw [mem_singleton_iff] at ha'; subst ha'; exact ha v hv
    obtain ⟨U, V, hUo, _, haU, hDV, hUV⟩ := generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : Euc 2) 1)
      (hU4_open.preimage euc2ProdToEuc4CLM.continuous) hsub
    obtain ⟨r₀, hr₀, hr_sub⟩ := Metric.isOpen_iff.mp hUo a (haU rfl)
    exact ⟨r₀, hr₀, fun b hb v hv => hUV ⟨hr_sub hb, hDV hv⟩⟩
  · let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    refine ⟨(S1.t k).htor_dom j ⟨((θ, φ), ⟨v, hv⟩), ⟨hq.le, trivial⟩,
      by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩, hZext_cor a hcor ha0 ha1 hq v (mem_closedBall_zero_iff.mp hv)⟩

/-- Open torus exterior room `V_tor` clearing `Z_allObs ∪ A_base ∪ K_cyl_above` plus `Z_adapt` clearance on `K_far × (1, 1 + r_ad/2]`. -/
theorem swP1Wire03C2B0_openTor_and_Vtor_adaptRoom
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε Z_extra S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (hpar : S1.isParTorus k j)
    (isB sgn : Bool) {θ_exit φ_exit : ℝ}
    {K_ang K_far : Set (Euc 2)} (hKang_cpt : IsCompact K_ang) (hKfar_cpt : IsCompact K_far)
    (hKfar_sub : K_far ⊆ K_ang)
    (hKang_good : ∀ a ∈ K_ang, |a 0| < Real.pi - 1 / 8 ∧ |a 1| < Real.pi - 1 / 8 ∧
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 ∧
      (⟨rotAngle2D (a 0) torusBaseE0,
        mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩ : BoundaryS1) ∉
        s31cParTorusBadThetaCl)
    (hKfar_sep :
      let s_dir : ℝ := if sgn then 1 else -1
      let exitAng : ℝ := if isB then θ_exit else φ_exit
      let otherAng : ℝ := if isB then φ_exit else θ_exit
      ∀ a ∈ K_far, 0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
        (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|)
    {Z_ext Z_adapt S_pole : Set M} (hZext_cl : IsClosed Z_ext)
    (hKang_clear_Zext : ∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 →
      (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_ext)
    (hZadapt_cl : IsClosed Z_adapt)
    (hZadapt_torFar :
      let s_dir : ℝ := if sgn then 1 else -1
      let exitAng : ℝ := if isB then θ_exit else φ_exit
      let otherAng : ℝ := if isB then φ_exit else θ_exit
      ∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        (0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
          (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) →
        ‖v‖ ≤ 1 →
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt)
    (hSpole_cl : IsClosed S_pole)
    (hSpole_disj_tor : Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) S_pole) :
    let Z_allObs : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ Z_ext
    ∃ (V_tor : Set Euc4) (ε_tor r_ad : ℝ),
      IsClosed Z_allObs ∧ IsOpen V_tor ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) V_tor ∧
      (∀ w ∈ V_tor, Function.Bijective (fderiv ℝ (chartAt Euc4 (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) w) ∘
        ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart)) w)) ∧
      Set.InjOn ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) V_tor ∧
      0 < ε_tor ∧ 0 < r_ad ∧
      (∀ a ∈ K_ang, ∀ v : Euc 2, ‖v‖ ≤ 1 + ε_tor → euc2ProdToEuc4 (a, v) ∈ V_tor) ∧
      (∀ a ∈ K_ang, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + ε_tor →
        ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) (euc2ProdToEuc4 (a, v)) ∉ Z_allObs ∪ S_pole) ∧
      (∀ a ∈ K_far, ∀ v : Euc 2, 1 < ‖v‖ → ‖v‖ ≤ 1 + r_ad / 2 →
        (S1.t k).torusMap j (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt) := by
  intro Z_allObs
  have hZallObs_cl : IsClosed Z_allObs := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    have hZM1_cl : IsClosed (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) := by
      rw [Set.iUnion_union_distrib]
      exact (((extra05E_sep_MA1_lf sep).subset fun m => (sep.M_A1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_A1 m).disc.core.continuous).isClosed).union
        (((extra05E_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
          fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed)
    exact ((((extra05E_stage1_thickening_lf S1).isClosed_iUnion fun m =>
        (S1.T m).stage.toThickened.isCompact_thickening.isClosed).union
      Qv.Q.S.isClosed_obstacleW).union hZM1_cl).union (bdyV2_v6StepDKbB_isClosed Qv) |>.union hZext_cl
  have hKang_clear : Disjoint (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
      (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1))) (Z_ext ∪ S_pole) := by
    have hsub_open : ((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ''
        (euc2ProdToEuc4 '' (K_ang ×ˢ Metric.closedBall (0 : Euc 2) 1)) ⊆
        (S1.t k).torusMap j '' (modelPuncturedTorus4D \ (Set.range torusBasisAMap ∪ Set.range torusBasisBMap)) := by
      rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩; have hg := hKang_good a ha
      let θ : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      let φ : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0, mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
      refine ⟨sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)), ⟨⟨((θ, φ), ⟨v, hv⟩), ⟨hg.2.2.1.le, trivial⟩,
        by simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ, φ]⟩,
        swP1Wire03B_torAngleChart_not_mem_basisAB hg.1 hg.2.1 (mem_closedBall_zero_iff.mp hv)⟩, rfl⟩
    exact (Set.disjoint_left.mpr <| by
        rintro _ ⟨_, ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩, rfl⟩ hZ
        exact hKang_clear_Zext a ha v (mem_closedBall_zero_iff.mp hv) hZ).union_right
      (hSpole_disj_tor.mono_left (hsub_open.trans (image_mono sdiff_subset)))
  obtain ⟨V_tor, ε_tor, hVtor_open, _, hVtor_cd, hVtor_bij, hVtor_inj, hεt0, _, hIn_Vtor, hDisj_tor⟩ :=
    swP1Wire02_stage1_parTorus_v6KbB_clear_exteriorRoom (sep := sep) hFull hClear k j hpar
      K_ang hKang_cpt (fun a ha => ⟨(hKang_good a ha).1.trans (by linarith), (hKang_good a ha).2.1.trans (by linarith)⟩)
      (fun a ha => (hKang_good a ha).2.2.1) (fun a ha => (hKang_good a ha).2.2.2)
      (Z_ext ∪ S_pole) (hZext_cl.union hSpole_cl) hKang_clear
  have hKfar_sub_adapt : euc2ProdToEuc4 '' (K_far ×ˢ Metric.closedBall (0 : Euc 2) 1) ⊆
      V_tor ∩ (((S1.t k).torusMap j ∘ sub24Prot_torAngleChart) ⁻¹' Z_adaptᶜ) := by
    rintro _ ⟨⟨a, v⟩, ⟨ha, hv⟩, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.mp hv
    have hg := hKang_good a (hKfar_sub ha)
    exact ⟨hIn_Vtor a (hKfar_sub ha) v (by linarith), hZadapt_torFar a v hg.1 hg.2.1 hg.2.2.1 (hKfar_sep a ha) hv1⟩
  obtain ⟨r_ad, hrad0, hrad_sub⟩ :=
    ((hKfar_cpt.prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous).exists_thickening_subset_open
      (hVtor_cd.continuousOn.isOpen_inter_preimage hVtor_open hZadapt_cl.isOpen_compl) hKfar_sub_adapt
  refine ⟨V_tor, ε_tor, r_ad, hZallObs_cl, hVtor_open, hVtor_cd, hVtor_bij, hVtor_inj, hεt0, hrad0, hIn_Vtor, ?_, ?_⟩
  · intro a ha v hv1 hv2 hbad
    refine Set.disjoint_left.mp hDisj_tor ⟨euc2ProdToEuc4 (a, v), ⟨(a, v), ⟨ha, hv1, hv2⟩, rfl⟩, rfl⟩ ?_
    rcases hbad with (((((hS1 | hW) | hM1) | hK) | hZ) | hSp)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hS1)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hW)))
    · rcases mem_iUnion.mp hM1 with ⟨m, hm'⟩
      exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hm'.imp_right Or.inr⟩)))
    · exact Or.inl (Or.inr hK)
    · exact Or.inr (Or.inl hZ)
    · exact Or.inr (Or.inr hSp)
  · intro a ha v hv1 hv2
    exact (hrad_sub (swP1Wire03C1A_mem_thickening_radial ha hv1 hv2 (half_lt_self hrad0))).2

/-- Closedness and `A_base` / `A_link` disjointness of the torus-shell barrier `K_tor_shell`. -/
lemma swP1Wire03C2B0_torShell_barrier_disj
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    {r_tor r_Abase ε_sh R_v δ_r R_1 : ℝ}
    (hrtor0 : 0 < r_tor) (hrAb0 : 0 < r_Abase) (hεsh_minr : ε_sh ≤ min r_tor r_Abase / 2)
    (hRv_R1 : R_v + δ_r / 4 < R_1) (hR1_sh : R_1 ≤ 1 + ε_sh) (hR1_lt2 : R_1 < 2)
    (hrtor_inj : Set.InjOn ((S1.t k).torusMap j) (Metric.thickening r_tor modelPuncturedTorus4D))
    {A_base A_link : Cdx25B2RegularAnnulus M}
    (hrAb_sub : Metric.thickening r_Abase modelPuncturedTorus4D ⊆
      (S1.t k).torusOpenDom j ∩ (S1.t k).torusMap j ⁻¹' (A_base.F '' cdx25B_annulus)ᶜ)
    (hAlink_rad : ∀ y ∈ A_link.F '' cdx25B_annulus,
      ∃ w ∈ Metric.thickening r_tor modelPuncturedTorus4D, (S1.t k).torusMap j w = y ∧
        ∃ θ φ v : Euc 2, ‖θ‖ = 1 ∧ ‖φ‖ = 1 ∧ R_1 ≤ ‖v‖ ∧ ‖v‖ < 2 ∧ w = torusThickMap θ φ v) :
    let K_tor_shell := (S1.t k).torusMap j '' ((fun p : (BoundaryS1 × BoundaryS1) × Euc 2 =>
      torusThickMap p.1.1.1 p.1.2.1 p.2) ''
        {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4})
    IsClosed K_tor_shell ∧ Disjoint K_tor_shell (A_base.F '' cdx25B_annulus) ∧
      Disjoint K_tor_shell (A_link.F '' cdx25B_annulus) := by
  intro K_tor_shell
  have hShell_th : (fun p : (BoundaryS1 × BoundaryS1) × Euc 2 => torusThickMap p.1.1.1 p.1.2.1 p.2) ''
      {p | (1 / 16 : ℝ) ≤ ‖p.1.1.1 - torusBaseE0‖ ^ 2 + ‖p.1.2.1 - torusBaseE0‖ ^ 2 ∧ ‖p.2‖ ≤ R_v + δ_r / 4} ⊆
      Metric.thickening (min r_tor r_Abase) modelPuncturedTorus4D := by
    rintro _ ⟨⟨⟨θ, φ⟩, v⟩, ⟨hQ, hv⟩, rfl⟩
    exact swP1Wire03C2B0_torusThick_mem_thickening (lt_min hrtor0 hrAb0) hεsh_minr hQ (hv.trans (by linarith))
  refine ⟨((swP1Wire03C2B0_isCompact_torusShell (R_v + δ_r / 4)).image_of_continuousOn
      (((S1.t k).htor_cd j).continuousOn.mono
        (hShell_th.trans ((Metric.thickening_mono (min_le_right _ _) _).trans (hrAb_sub.trans inter_subset_left))))).isClosed,
    ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro _ ⟨w, hw, rfl⟩
    exact (hrAb_sub (Metric.thickening_mono (min_le_right _ _) _ (hShell_th hw))).2
  · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨⟨⟨θ₁, φ₁⟩, v₁⟩, ⟨hQ₁, hv₁⟩, rfl⟩, rfl⟩ hyL
    obtain ⟨w₂, hw₂_th, hEq2, θ₂, φ₂, v₂, hθ₂, hφ₂, hv₂_ge, hv₂_lt2, rfl⟩ := hAlink_rad _ hyL
    have hw₁_th := Metric.thickening_mono (min_le_left _ _) _
      (swP1Wire03C2B0_torusThick_mem_thickening (lt_min hrtor0 hrAb0) hεsh_minr hQ₁ (hv₁.trans (by linarith)))
    have hv_eq := swP1Wire03_torusThick_snd_eq (mem_sphere_zero_iff_norm.mp θ₁.2) (mem_sphere_zero_iff_norm.mp φ₁.2)
      hθ₂ hφ₂ (hv₁.trans_lt (by linarith)) hv₂_lt2 (hrtor_inj hw₁_th hw₂_th hEq2.symm)
    rw [hv_eq] at hv₁; linarith

/-- Scaled radial buffer annulus `A_buf` matching `A_euc0` at `R_1a`, staying in `K_far`, and disjoint from `A_euc0` open annulus. -/
lemma swP1Wire03C2B0_buf_and_ae0_disj
    (isB sgn : Bool) (L_turn : Euc 2 →L[ℝ] Euc 2) (hLt_bij : Function.Bijective L_turn)
    {q_max δ_r lam₁ R_1a R_1 : ℝ} (hlam₁0 : 0 < lam₁)
    (hLt_apply : ∀ v : Euc 2, L_turn v =
      if isB then WithLp.toLp 2 ![-(if sgn then (1 : ℝ) else -1) * (δ_r / 8) * v 1, q_max * v 0]
      else WithLp.toLp 2 ![q_max * v 0, -(if sgn then (1 : ℝ) else -1) * (δ_r / 8) * v 1])
    (a_tgt : Euc 2) (hR1a_gt1 : 1 < R_1a) (hR1a_lt_R1 : R_1a < R_1)
    {K_far : Set (Euc 2)} (A_euc0 : Cdx25B2RegularAnnulus Euc4)
    (hAe0_out : ∀ q : attachingRegion,
      A_euc0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (a_tgt +
          (if isB then WithLp.toLp 2 ![-(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * q.1.2.1 1, (lam₁ * q_max) * q.1.2.1 0]
           else WithLp.toLp 2 ![(lam₁ * q_max) * q.1.2.1 0, -(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * q.1.2.1 1]),
          R_1a • q.1.1.1))
    (hAe0_far_out : ∀ q : attachingRegion,
      a_tgt + (if isB then WithLp.toLp 2 ![-(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * q.1.2.1 1, (lam₁ * q_max) * q.1.2.1 0]
               else WithLp.toLp 2 ![(lam₁ * q_max) * q.1.2.1 0, -(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * q.1.2.1 1]) ∈ K_far)
    (hAe0_le : ∀ z ∈ cdx25B_annulus, ‖(euc4ToEuc2Prod (A_euc0.F z)).2‖ ≤ R_1a) :
    ∃ A_buf : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion, A_buf.F (handleToEuc4 q.1) = euc2ProdToEuc4 (a_tgt + lam₁ • L_turn q.1.2.1, R_1a • q.1.1.1)) ∧
      (∀ q : attachingRegion, A_buf.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        euc2ProdToEuc4 (a_tgt + lam₁ • L_turn q.1.2.1, R_1 • q.1.1.1)) ∧
      (∀ q : attachingRegion, A_euc0.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_buf.F (handleToEuc4 q.1)) ∧
      (∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_buf.F z)).1 ∈ K_far ∧
        R_1a ≤ ‖(euc4ToEuc2Prod (A_buf.F z)).2‖ ∧ ‖(euc4ToEuc2Prod (A_buf.F z)).2‖ ≤ R_1) ∧
      (∀ z ∈ cdx25B_openAnnulus, ‖(euc4ToEuc2Prod (A_buf.F z)).2‖ < R_1) ∧
      Disjoint (A_euc0.F '' cdx25B_openAnnulus) (A_buf.F '' cdx25B_annulus) := by
  let L_lam : Euc 2 →L[ℝ] Euc 2 := lam₁ • L_turn
  have hLlam_bij : Function.Bijective L_lam := by
    have hinj : Function.Injective L_lam := fun u v h => hLt_bij.1 (smul_right_injective (Euc 2) hlam₁0.ne' h)
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hLlam_eq : ∀ v : Euc 2, L_lam v =
      if isB then WithLp.toLp 2 ![-(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * v 1, (lam₁ * q_max) * v 0]
      else WithLp.toLp 2 ![(lam₁ * q_max) * v 0, -(if sgn then (1 : ℝ) else -1) * (lam₁ * (δ_r / 8)) * v 1] := fun v => by
    change lam₁ • L_turn v = _; rw [hLt_apply]; cases isB <;> cases sgn <;> (ext i; fin_cases i <;> simp <;> ring)
  obtain ⟨A_buf, hBuf_in, hBuf_out, hBuf_bd⟩ := swP1Wire03_pureRadial_euc4 a_tgt L_lam hLlam_bij (zero_lt_one.trans hR1a_gt1) hR1a_lt_R1
  have hBuf_Kfar : ∀ z ∈ cdx25B_annulus, (euc4ToEuc2Prod (A_buf.F z)).1 ∈ K_far := fun z hz => by
    let q₀ : attachingRegion := ⟨(⟨torusBaseE0, mem_closedBall_zero_iff.mpr norm_torusBaseE0.le⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩
    rw [(hBuf_bd z hz).1, hLlam_eq]; exact hAe0_far_out q₀
  have hDisj : Disjoint (A_euc0.F '' cdx25B_openAnnulus) (A_buf.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    by_cases hgt : 1 < ‖(euc4ToEuc2Prod z₂).1‖
    · have h1 := hAe0_le z₁ ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩
      have h2 := (hBuf_bd z₂ hz₂).2.2.2.2.1 hgt; rw [← hEq] at h1; linarith
    · obtain ⟨q, rfl⟩ := cdx25B2_at_radius 1 zero_lt_one (le_antisymm (not_lt.mp hgt) hz₂.1) hz₂.2.2
      have hz_eq := A_euc0.hinj ⟨hz₁.1, hz₁.2.1.le, hz₁.2.2⟩ (cdx25B2_param_mem (by norm_num) le_rfl q)
        (by rw [← hEq, show euc2ProdToEuc4 ((1 : ℝ) • q.1.1.1, q.1.2.1) = handleToEuc4 q.1 by simp [handleToEuc4],
          hBuf_in q, hAe0_out q, hLlam_eq])
      have hn := congrArg (fun w => ‖(euc4ToEuc2Prod w).1‖) hz_eq
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
        mem_sphere_zero_iff_norm.mp q.2, mul_one] at hn; linarith [hz₁.2.1]
  exact ⟨A_buf, hBuf_in, hBuf_out, fun q => by rw [hAe0_out q, hBuf_in q, hLlam_eq],
    fun z hz => ⟨hBuf_Kfar z hz, (hBuf_bd z hz).2.2.1, (hBuf_bd z hz).2.2.2.1⟩,
    fun z hz => (hBuf_bd z ⟨hz.1, hz.2.1.le, hz.2.2⟩).2.2.2.2.2 hz, hDisj⟩

end SingleTubeTorusShell03C2B0

#print axioms swP1Wire03C2B0_torusThick_mem_thickening
#print axioms swP1Wire03C2B0_continuous_torAngleChart
#print axioms swP1Wire03C2B0_isCompact_torusShell
#print axioms swP1Wire03C2B0_Lturn_bijective
#print axioms swP1Wire03C2B0_corridor_openAvoid
#print axioms swP1Wire03C2B0_openTor_and_Vtor_adaptRoom
#print axioms swP1Wire03C2B0_torShell_barrier_disj
#print axioms swP1Wire03C2B0_buf_and_ae0_disj

end Poincare4DModern.Core
