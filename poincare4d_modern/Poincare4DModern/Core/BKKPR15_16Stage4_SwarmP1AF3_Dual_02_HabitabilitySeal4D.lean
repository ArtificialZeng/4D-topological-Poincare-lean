import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Dual_01_BackHalfAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal_V5

/-!
# AGY_F3_DUAL — Frontier #3 Stage-4 Sub4: Constructive Non-Vacuity & Habitability Seal
(`BKKPR15_16Stage4_SwarmP1AF3_Dual_02_HabitabilitySeal4D`)

Certifies that the exact input tuple `(S1, S2_r1, U)` of `P1AF3Stage4Sub4_BackHalfAssemblyHyp`
(and `P1AF3Stage4FrontHalfWithExtraHyp`) is **provably non-vacuous** on genuine 4D inputs at
native `stage4TwoRoundEta_v4 η_fill`, with zero `SwarmV5TorusResidual` 54x weakening:

1. `swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps`:
   For ANY `(Qv, hLift)` satisfying the embedded-cap regime of Claude-gated `57,982`
   (allowing arbitrary `Qv.Q.S.κ` and arbitrarily many Whitney self- and cross-intersections
   with genuine `.parallelTorus` punctures), constructively builds `(S1, S2_r1, U)` satisfying
   exact-neck/slab clearances on both `S1` and `S2_r1`.
2. `swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4`:
   End-to-end non-vacuity seal closing `P1AStage4TorusAttachmentsWithExtraHyp Extra` strictly
   through `swarmP1AF3_dual_torusWithExtra_of_frontHalf` + `swarmP1AF3_dual_close_sub4_uncond`.
3. `swarmP1AF3_dual_sub4_inputs_nonempty_of_isEmpty_kappa`:
   Unconditional empty-`κ` habitability witness (zero assumptions on `Qv.capSmooth`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Habitability

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma f3Dual_rot_anti_dist {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 16 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * x) torusAntiE0 - torusBaseE0‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, rotAngle2D, torusAntiE0, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_neg, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
  have hcs := Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * x)
  have hcos : 0 < Real.cos ((1 / 8 : ℝ) * x) := by
    apply Real.cos_pos_of_mem_Ioo
    have ha : |(1 / 8 : ℝ) * x| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    constructor <;> linarith [abs_le.mp ha]
  nlinarith

private lemma f3Dual_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

private lemma f3Dual_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, f3Dual_norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [f3Dual_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma f3Dual_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, f3Dual_norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, f3Dual_norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [f3Dual_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

omit [SecondCountableTopology M] in
private lemma f3Dual_height1_childCore_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) (isB : Bool) (r' : Fin G.stage.toThickened.genus) :
    Set.range (if isB then (G.childB r').disc.core else (G.childA r').disc.core) ⊆ G.carrier := by
  rintro _ ⟨u, rfl⟩
  let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  cases isB
  · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r', p, rfl⟩))
  · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r', p, rfl⟩))

omit [SecondCountableTopology M] in
private lemma f3Dual_parSubCap_disjoint_of_bdry_disjoint
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hInj : Function.Injective C.disc.framing)
    {sgn₁ sgn₂ : Bool} {o₁ o₂ ρ₁ ρ₂ : ℝ}
    (ho₁ : |o₁| ≤ 1 / 2) (hρ₁0 : 0 < ρ₁) (hρ₁ : ρ₁ ≤ 1 / 32)
    (ho₂ : |o₂| ≤ 1 / 2) (hρ₂0 : 0 < ρ₂) (hρ₂ : ρ₂ ≤ 1 / 32)
    (hBdry : ∀ p₁ p₂ : attachingRegion,
      (C.swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing p₁.1 ≠
        (C.swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.framing p₂.1) :
    Disjoint (Set.range (C.swarmParSubCap sgn₁ ho₁ hρ₁0 hρ₁).disc.framing)
      (Set.range (C.swarmParSubCap sgn₂ ho₂ hρ₂0 hρ₂).disc.framing) := by
  obtain ⟨e₁, _, he₁, _, _, hy₁⟩ := C.swarmParSubCap_handle_control_v5 sgn₁ ho₁ hρ₁0 hρ₁
  obtain ⟨e₂, _, he₂, _, _, hy₂⟩ := C.swarmParSubCap_handle_control_v5 sgn₂ ho₂ hρ₂0 hρ₂
  rw [Set.disjoint_left]
  rintro _ ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  rw [he₁ p₁, he₂ p₂] at hEq
  have heq_e : e₁ p₁ = e₂ p₂ := hInj hEq.symm
  let y : ℝ := ((e₁ p₁).2 : Euc 2) 1
  have h1 : |y - o₁| ≤ ρ₁ := hy₁ p₁
  have h2 : |y - o₂| ≤ ρ₂ := by simpa only [y, heq_e] using hy₂ p₂
  let t₁ : ℝ := (if sgn₁ then -1 else 1) * ((y - o₁) / ρ₁)
  let t₂ : ℝ := (if sgn₂ then -1 else 1) * ((y - o₂) / ρ₂)
  have ht (sgn : Bool) {o ρ : ℝ} (hρ0 : 0 < ρ) (h : |y - o| ≤ ρ) :
      |(if sgn then (-1 : ℝ) else 1) * ((y - o) / ρ)| ≤ 1 := by
    rw [abs_mul, abs_div, abs_of_pos hρ0]
    have hs : |(if sgn then (-1 : ℝ) else 1)| = 1 := by cases sgn <;> simp
    rw [hs, one_mul, div_le_one hρ0]; exact h
  have mkV (t : ℝ) (ht1 : |t| ≤ 1) : (WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2) ∈ ClosedD2 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), t] : Euc 2)]
  let u₀ : ClosedD2 := ⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩
  let a₁ : attachingRegion := ⟨(u₀, ⟨WithLp.toLp 2 ![0, t₁], mkV t₁ (ht sgn₁ hρ₁0 h1)⟩), basePointS1.2⟩
  let a₂ : attachingRegion := ⟨(u₀, ⟨WithLp.toLp 2 ![0, t₂], mkV t₂ (ht sgn₂ hρ₂0 h2)⟩), basePointS1.2⟩
  apply hBdry a₁ a₂
  change C.disc.framing _ = C.disc.framing _
  congr 1; apply Prod.ext
  · rfl
  · apply Subtype.ext; ext i; fin_cases i
    · change ρ₁ * (0 : ℝ) = ρ₂ * 0; ring
    · change o₁ + (if sgn₁ then -ρ₁ else ρ₁) * t₁ = o₂ + (if sgn₂ then -ρ₂ else ρ₂) * t₂
      have hm (sgn : Bool) {o ρ : ℝ} (hρ0 : 0 < ρ) :
          o + (if sgn then -ρ else ρ) * ((if sgn then -1 else 1) * ((y - o) / ρ)) = y := by
        cases sgn <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> field_simp [hρ0.ne'] <;> ring
      rw [hm sgn₁ hρ₁0, hm sgn₂ hρ₂0]

private lemma f3Dual_exactDualCore_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ExactDualCore Qv k
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))) ⊆
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ∪
        Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing := by
  rintro y ((hN | ⟨p, hp, rfl⟩) | ⟨x, rfl⟩)
  · exact Or.inl (Or.inl hN)
  · exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
      by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩)
  · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

private lemma f3Dual_modelExactNeckAndSlab_sub_exactDualCore
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆
      SwarmV5.swarmRound2ExactDualCore Qv k
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))) := by
  rintro y (hN | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
  · exact Or.inl (Or.inl hN)
  · exact Or.inl (Or.inr ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩)

private lemma f3Dual_torus_disj_ownCapB_core
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOwnB : Disjoint ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing ''
      {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Qv.Q.transverseSurface l).body.thickening) :
    Disjoint
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)
      (Set.range (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.core) := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface l) := Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  rw [Set.disjoint_left]; rintro y hyT ⟨x, hx⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
  · exact Set.disjoint_left.mp (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift l l
      (Qv.capSmooth l jB) (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar l p hp])
      sgn hα0 hα200 hρ0 hρ8) hyT ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hhalf, by simp⟩, hx⟩
  · rcases (SwarmV5.swarmLiftParTorus Qv hLift l sgn (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith)
      hρ0 (by linarith)).subset_body_union_puncture hyT with hB | hP
    · exact Set.disjoint_left.mp hOwnB
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by linarith), hx⟩ hB
    · have hmem : y ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface l) jB) := by
        rw [← Qv.capSmooth_eq l jB]; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
      exact Set.disjoint_left.mp (Qv.cap_puncture_clear l l jB) hmem hP

/-- **Constructive Non-Vacuity / Habitability Certificate (Embedded-Cap Regime, Arbitrary Whitney
Self- and Cross-Intersections, Zero 54x Weakening)**:
Certifies that the exact input tuple `(S1, S2_r1, U)` of `P1AF3Stage4Sub4_BackHalfAssemblyHyp`
(together with exact-neck/slab clearances on `S1` and `S2_r1`) is constructively inhabited on
every `(Qv, hLift)` satisfying the embedded-cap condition of Claude-gated `57,982` — allowing
arbitrary `Qv.Q.S.κ` and genuine `.parallelTorus` punctures without ever invoking
`stage4LoopFillRadius_A3 η_fill`. -/
theorem swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCapInj : ∀ i : SwarmV5.SwarmV4CapLabel Qv, Function.Injective (Qv.capSmooth i.1 i.2).disc.framing)
    (hCapDisj : Pairwise (fun i j : SwarmV5.SwarmV4CapLabel Qv =>
      Disjoint (Set.range (Qv.capSmooth i.1 i.2).disc.framing)
        (Set.range (Qv.capSmooth j.1 j.2).disc.framing)))
    (hOpenA : ∀ k : Qv.Q.S.κ,
      Disjoint ((Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
        {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening)
    (hInnerB : ∀ k : Qv.Q.S.κ,
      Disjoint ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
        {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 / 2})
        (Qv.Q.transverseSurface k).body.thickening) :
    ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      SwarmV5.SwarmOblig2BStage1KindClear S1 ∧
      (∀ k l j, Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      (∀ k l j,
        Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
        Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
      Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
        (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        S2_r1) := by
  obtain ⟨S1, -, hExactS1, hKindClear, hRetClear⟩ :=
    SwarmV5.swarm_oblig2B_stage1_exactClear_within_eps Qv hLift (fun _ => 1 / 4) (fun _ => by norm_num)
  let jA (l : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  let jB (l : Qv.Q.S.κ) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  have hCapOpenBody (k : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface k)) :
      Disjoint ((Qv.capSmooth k c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Qv.Q.transverseSurface k).body.thickening := by
    rcases c with a | b
    · have ha : a = (0 : Fin 1).cast (Qv.Q.genus_one k).symm :=
        Fin.ext (by have hlt : a.val < 1 := Qv.Q.genus_one k ▸ a.2; simp only [Fin.val_cast, Fin.val_zero]; omega)
      subst ha; exact hOpenA k
    · have hb : b = (0 : Fin 1).cast (Qv.Q.genus_one k).symm :=
        Fin.ext (by have hlt : b.val < 1 := Qv.Q.genus_one k ▸ b.2; simp only [Fin.val_cast, Fin.val_zero]; omega)
      subst hb; rw [Set.disjoint_left]; rintro y ⟨p, hp, rfl⟩ hyB
      by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖
      · exact Set.disjoint_left.mp (SwarmV5.swarm_oblig2B_capB_outerHalf_disj_ownBody Qv hLift k)
          ⟨p, ⟨hhalf, hp⟩, rfl⟩ hyB
      · push Not at hhalf; exact Set.disjoint_left.mp (hInnerB k) ⟨p, hhalf, rfl⟩ hyB
  have hTor_pw : ∀ {k₁ k₂ : Qv.Q.S.κ} {j₁ : Fin (S1.C k₁).g} {j₂ : Fin (S1.C k₂).g},
      (⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
      Disjoint ((S1.t k₁).torusMap j₁ '' modelPuncturedTorus4D)
        ((S1.t k₂).torusMap j₂ '' modelPuncturedTorus4D) := by
    intro k₁ k₂ j₁ j₂ hne
    by_cases hk : k₁ = k₂
    · subst hk; exact (S1.t k₁).htor_pw (fun h => hne (by rw [h]))
    · exact (S1.torus_pw_cross hk).mono
        (fun _ hx => Set.mem_iUnion.mpr ⟨j₁, hx⟩) (fun _ hx => Set.mem_iUnion.mpr ⟨j₂, hx⟩)
  have hCap_sub : ∀ {k : Qv.Q.S.κ} {c : PreparedCapIndex (Qv.Q.transverseSurface k)}
      {sgn : Bool} {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      Set.range ((Qv.capSmooth k c).swarmParSubCap sgn ho hρ0 hρ).disc.framing ⊆
        Set.range (Qv.capSmooth k c).disc.framing := by
    rintro k c sgn o ρ ho hρ0 hρ _ ⟨p, rfl⟩
    obtain ⟨e, _, he, _, _, _⟩ := (Qv.capSmooth k c).swarmParSubCap_handle_control_v5 sgn ho hρ0 hρ
    exact ⟨e p, (he p).symm⟩
  have hOpenCap_sub : ∀ {k : Qv.Q.S.κ} {c : PreparedCapIndex (Qv.Q.transverseSurface k)}
      {sgn : Bool} {o ρ : ℝ} (ho : |o| ≤ 1 / 2) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
      ((Qv.capSmooth k c).swarmParSubCap sgn ho hρ0 hρ).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} ⊆
        (Qv.capSmooth k c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
    rintro k c sgn o ρ ho hρ0 hρ _ ⟨p, hp, rfl⟩
    obtain ⟨e, _, he, hn, _, _⟩ := (Qv.capSmooth k c).swarmParSubCap_handle_control_v5 sgn ho hρ0 hρ
    exact ⟨e p, mem_ball_zero_iff.mpr (by rw [hn p]; exact mem_ball_zero_iff.mp hp), (he p).symm⟩
  have hOpenOwnCl (l : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface l)) :
      Disjoint ((Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing) :=
    Disjoint.union_right (hCapOpenBody l c) (by
      have hp := Qv.cap_puncture_clear l l c; rw [← Qv.capSmooth_eq l c] at hp
      exact hp.mono_left (Set.image_subset_range _ _))
  have hForCl (l m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface l)) (hlm : l ≠ m) :
      Disjoint (Set.range (Qv.capSmooth l c).disc.framing)
        ((Qv.Q.transverseSurface m).body.thickening ∪ Set.range (Qv.Q.torusPuncture m).framing) := by
    have hb := Qv.cap_foreign_body_clear l m hlm c; have hp := Qv.cap_puncture_clear l m c
    rw [← Qv.capSmooth_eq l c] at hb hp; exact Disjoint.union_right hb hp
  have hNeck_sub (k : Qv.Q.S.κ) :
      ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
        (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) ⊆
      (Qv.Q.transverseSurface k).body.thickening ∪ Set.range (Qv.Q.torusPuncture k).framing := by
    rintro _ ⟨u, hu, rfl⟩
    rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hu with hB | ⟨p, hp⟩
    · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
    · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
  obtain ⟨S2_r1, hG_eq, hSubA, hSubB⟩ := SwarmV5.swarm_guide_stage2_of_embedded_subcaps S1
    (SwarmV5.swarmGuide_twoRound_loopFill_le_pieceRadius η_fill)
    (fun k j => by
      cases hk : S1.kind k j with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        dsimp only
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        obtain ⟨eA, heAi, heA, _, _, _⟩ := (Qv.capSmooth l (jA l)).swarmParSubCap_handle_control_v5 sgn hA8 hρ0 hρ
        obtain ⟨eB, heBi, heB, _, _, _⟩ := (Qv.capSmooth l (jB l)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
        exact ⟨fun p q h => heAi (hCapInj ⟨l, jA l⟩ ((heA p).symm.trans (h.trans (heA q)))),
               fun p q h => heBi (hCapInj ⟨l, jB l⟩ ((heB p).symm.trans (h.trans (heB q))))⟩)
    (fun k j m => by
      cases hk : S1.kind k j with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ hbasisA hbasisB =>
        dsimp only
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hOpen_disj (c : PreparedCapIndex (Qv.Q.transverseSurface l)) :
            Disjoint ((Qv.capSmooth l c).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
              (S1.T m).stage.toThickened.thickening := by
          rw [S1.stage1_thickening_eq m]
          refine Disjoint.union_right ((hRetClear m l c).symm.mono_left (Set.image_subset_range _ _)) ?_
          rw [Set.disjoint_iUnion_right]; intro j'
          have hmj' := hKindClear m j'
          cases hkm' : S1.kind m j' with
          | localFill =>
            rw [hkm'] at hmj'
            exact hmj'.2.symm.mono_left
              (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, c, Set.image_subset_range _ _ hx⟩))
          | parallelTorus l' sgn' α' ρ' hα' hρ'0 hρ' _ _ =>
            rw [hkm'] at hmj'
            obtain ⟨_, _, _, ⟨K_n', _, hsub', hKn'_disj⟩, _⟩ := hmj'
            refine (Disjoint.union_right (hKn'_disj.symm.mono_left
              (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, c, Set.image_subset_range _ _ hx⟩))) ?_).mono_right hsub'
            have hT' := (SwarmV5.swarmLiftParTorus Qv hLift l' sgn' hα' hρ'0 hρ').subset_body_union_puncture
            by_cases hll : l = l'
            · subst hll; exact (hOpenOwnCl l c).mono_right hT'
            · exact (hForCl l l' c hll).mono (Set.image_subset_range _ _) hT'
        have hFull_for (isB : Bool) (hmk : m ≠ k) :
            let c := if isB then jB l else jA l
            let o := if isB then -(8 * α) else 8 * α
            let ho : |o| ≤ 1 / 2 := by cases isB <;> assumption
            Disjoint (Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 hρ).disc.framing)
              (S1.T m).stage.toThickened.thickening := by
          intro c o ho; rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hyM
          by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
          · rw [S1.stage1_thickening_eq m] at hyM
            rcases hyM with hyB | hyT
            · exact Set.disjoint_left.mp (hRetClear m l c) hyB (hCap_sub ho hρ0 hρ ⟨p, rfl⟩)
            · rcases Set.mem_iUnion.mp hyT with ⟨j', hj'⟩
              let ar : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
              have hmem : ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 hρ).disc.framing p ∈
                  (S1.t k).torusMap j '' modelPuncturedTorus4D := by
                cases isB
                · exact ⟨torusBasisAMap ar, f3Dual_torusBasisAMap_mem ar, hbasisA ar⟩
                · exact ⟨torusBasisBMap ar, f3Dual_torusBasisBMap_mem ar, hbasisB ar⟩
              exact Set.disjoint_left.mp (hTor_pw (fun h => hmk (congrArg Sigma.fst h).symm)) hmem hj'
          · exact Set.disjoint_left.mp (hOpen_disj c)
              (hOpenCap_sub ho hρ0 hρ ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1), rfl⟩) hyM
        exact ⟨(hOpen_disj (jA l)).mono_left (hOpenCap_sub hA8 hρ0 hρ),
               (hOpen_disj (jB l)).mono_left (hOpenCap_sub hB8 hρ0 hρ),
               fun hmk => hFull_for false hmk, fun hmk => hFull_for true hmk⟩)
    (fun k₁ j₁ k₂ j₂ => by
      cases hk₁ : S1.kind k₁ j₁ with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        have h2 := hKindClear k₂ j₂; cases hk₂ : S1.kind k₂ j₂ with
        | parallelTorus => trivial
        | localFill =>
          rw [hk₂] at h2; dsimp only
          have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hlb :
              (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
              (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
                ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ ≤ (S1.δ k₂).1 j₂}) :=
            Set.image_mono (Set.image_mono fun _ hp => hp.1.le)
          exact ⟨h2.1.symm.mono (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jA l, hCap_sub hA8 hρ0 hρ hx⟩)) hlb,
                 h2.1.symm.mono (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jB l, hCap_sub hB8 hρ0 hρ hx⟩)) hlb⟩)
    (fun k₁ j₁ k₂ j₂ => by
      cases hk₁ : S1.kind k₁ j₁ with
      | localFill => trivial
      | parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ hA₁_eq hB₁_eq =>
        cases hk₂ : S1.kind k₂ j₂ with
        | localFill => trivial
        | parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ hA₂_eq hB₂_eq =>
          dsimp only
          have hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          have hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
          refine ⟨?_, fun hne => ?_⟩
          · have hne_ab : (⟨l₁, jA l₁⟩ : SwarmV5.SwarmV4CapLabel Qv) ≠ ⟨l₂, jB l₂⟩ := by
              intro h; have hl := congrArg Sigma.fst h; subst hl; cases eq_of_heq (Sigma.mk.inj h).2
            exact (hCapDisj hne_ab).mono (hCap_sub hA₁ hρ₁0 hρ₁) (hCap_sub hB₂ hρ₂0 hρ₂)
          · by_cases hll : l₁ = l₂
            · subst hll; have hpw := hTor_pw hne
              exact ⟨f3Dual_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jA l₁))
                  (hCapInj ⟨l₁, jA l₁⟩) hA₁ hρ₁0 hρ₁ hA₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                  Set.disjoint_left.mp hpw ⟨torusBasisAMap p₁, f3Dual_torusBasisAMap_mem p₁, hA₁_eq p₁⟩
                    ⟨torusBasisAMap p₂, f3Dual_torusBasisAMap_mem p₂, (hA₂_eq p₂).trans hEq.symm⟩,
                f3Dual_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jB l₁))
                  (hCapInj ⟨l₁, jB l₁⟩) hB₁ hρ₁0 hρ₁ hB₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                  Set.disjoint_left.mp hpw ⟨torusBasisBMap p₁, f3Dual_torusBasisBMap_mem p₁, hB₁_eq p₁⟩
                    ⟨torusBasisBMap p₂, f3Dual_torusBasisBMap_mem p₂, (hB₂_eq p₂).trans hEq.symm⟩⟩
            · exact ⟨(@hCapDisj ⟨l₁, jA l₁⟩ ⟨l₂, jA l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                  (hCap_sub hA₁ hρ₁0 hρ₁) (hCap_sub hA₂ hρ₂0 hρ₂),
                (@hCapDisj ⟨l₁, jB l₁⟩ ⟨l₂, jB l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                  (hCap_sub hB₁ hρ₁0 hρ₁) (hCap_sub hB₂ hρ₂0 hρ₂)⟩)
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  have hMB_ok (k : Qv.Q.S.κ) := SwarmV5.swarm_round2Prod_canonical_capB_valid Qv k
  have hTor_clear_exact (k l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) := by
    have hlj := hKindClear l j; cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj
      exact hlj.2.mono_right ((f3Dual_exactDualCore_sub Qv k).trans <| Set.union_subset
        (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
        (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj
      obtain ⟨hα0, hα200, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _⟩ := hlj
      refine (Disjoint.union_left ?_ ?_).mono_left hsub
      · exact hKn_disj.mono_right ((f3Dual_exactDualCore_sub Qv k).trans <| Set.union_subset
          (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
          (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
      · refine SwarmV5.swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k m (M_B k)
          (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
          sgn hα0 hα200 hρ0 hρ8 ?_
        by_cases hkm : k = m
        · subst hkm; exact f3Dual_torus_disj_ownCapB_core Qv hLift k sgn hα0 hα200 hρ0 hρ8 (hCapOpenBody k (jB k))
        · exact (hForCl k m (jB k) hkm).symm.mono
            (SwarmV5.swarmLiftParTorus Qv hLift m sgn (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith)
              hρ0 (by linarith)).subset_body_union_puncture (M_B k).disc.range_core_subset
  have hParCap_neck : ∀ (k l : Qv.Q.S.κ) (isB : Bool) (sgn : Bool) {α ρ : ℝ}
      (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8),
      let c := if isB then jB l else jA l
      let o := if isB then -(8 * α) else 8 * α
      let ho : |o| ≤ 1 / 2 := by
        dsimp only [o]; cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
        · simp only [↓reduceIte]; rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_of_pos hα0]; linarith
      Disjoint (Set.range ((Qv.capSmooth l c).swarmParSubCap sgn ho hρ0 (by linarith)).disc.framing)
        ((fun u : SphereS2 => (Qv.Q.cornerChart k).chart.scaledEmbed
          (swarmBlendNeckShifted (1 / 16) (u.1, 0))) '' swarmContractionNeck) := by
    intro k l isB sgn α ρ hα0 hα200 hρ0 hρ8 c o ho
    by_cases hkl : k = l
    · subst hkl; rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hNeck
      by_cases h1 : ‖(p.1 : Euc 2)‖ = 1
      · let ar : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr h1⟩
        have hT := SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks
          Qv hLift k k sgn hα0 hα200 hρ0 hρ8 (1 / 16)
        have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
        cases isB
        · exact Set.disjoint_left.mp hT ⟨torusBasisAMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (f3Dual_torusBasisAMap_mem ar), (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisA_eq ar⟩ hNeck
        · exact Set.disjoint_left.mp hT ⟨torusBasisBMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (f3Dual_torusBasisBMap_mem ar), (SwarmV5.swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisB_eq ar⟩ hNeck
      · exact Set.disjoint_left.mp (hOpenOwnCl k c)
          (hOpenCap_sub ho hρ0 (by linarith) ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1), rfl⟩)
          (hNeck_sub k hNeck)
    · exact (hForCl l k c (Ne.symm hkl)).mono (hCap_sub ho hρ0 (by linarith)) (hNeck_sub k)
  have hEnv_clear_exact (k l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
      Disjoint (S1.branchEnvA l j) (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S1.branchEnvB l j) (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) := by
    have hlj := hKindClear l j
    unfold SwarmV5.SwarmTorusStage1NeckHandoff.branchEnvA SwarmV5.SwarmTorusStage1NeckHandoff.branchEnvB
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj; dsimp only
      have hlb :
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono fun _ hp => hp.1.le)
      have hd := hlj.1.mono hlb
        ((f3Dual_exactDualCore_sub Qv k).trans <| Set.union_subset
          (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
          (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
      exact ⟨hd, hd⟩
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj; dsimp only; obtain ⟨hα0, hα200, hρ8, _⟩ := hlj
      have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hAB_ne : (⟨m, jA m⟩ : SwarmV5.SwarmV4CapLabel Qv) ≠ ⟨k, jB k⟩ := by
        intro h; have hmk := congrArg Sigma.fst h; subst hmk; cases eq_of_heq (Sigma.mk.inj h).2
      refine ⟨Disjoint.union_right (Disjoint.union_right (hParCap_neck k m false sgn hα0 hα200 hρ0 hρ8)
          ((hCapDisj hAB_ne).mono (hCap_sub hA8 hρ0 hρ) (Set.image_subset_range _ _)))
          ((hCapDisj hAB_ne).mono (hCap_sub hA8 hρ0 hρ) (M_B k).disc.range_core_subset),
        Disjoint.union_right (Disjoint.union_right (hParCap_neck k m true sgn hα0 hα200 hρ0 hρ8) ?_) ?_⟩
      · by_cases hmk : m = k
        · subst hmk; obtain ⟨e, _, he, _, _, hy⟩ := (Qv.capSmooth m (jB m)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
          rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨q, ⟨_, hq1⟩, hEq⟩
          rw [he p] at hEq; have hpq := hCapInj ⟨m, jB m⟩ hEq.symm
          have hlt : ((e p).2 : Euc 2) 1 < 0 := by linarith [(abs_le.mp (hy p)).2]
          rw [hpq] at hlt; linarith
        · exact (@hCapDisj ⟨m, jB m⟩ ⟨k, jB k⟩ (fun h => hmk (congrArg Sigma.fst h))).mono
            (hCap_sub hB8 hρ0 hρ) (Set.image_subset_range _ _)
      · by_cases hmk : m = k
        · subst hmk; obtain ⟨e, _, he, _, _, hy⟩ := (Qv.capSmooth m (jB m)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
          rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ ⟨x, hx⟩
          rw [he p] at hx; have hpq := hCapInj ⟨m, jB m⟩ hx.symm
          have hlt : ((e p).2 : Euc 2) 1 < 0 := by linarith [(abs_le.mp (hy p)).2]
          rw [hpq] at hlt; simp at hlt
        · exact (@hCapDisj ⟨m, jB m⟩ ⟨k, jB k⟩ (fun h => hmk (congrArg Sigma.fst h))).mono
            (hCap_sub hB8 hρ0 hρ) (M_B k).disc.range_core_subset
  have hBodyClear (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B k)) :=
    ⟨(hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left (subset_union_left.trans (hSubA l j)),
     (hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left (subset_union_left.trans (hSubB l j))⟩
  refine ⟨S1, S2_r1, hKindClear, hExactS1, fun k l j =>
    ⟨(hBodyClear k l j).1.mono_right (f3Dual_modelExactNeckAndSlab_sub_exactDualCore Qv k),
     (hBodyClear k l j).2.mono_right (f3Dual_modelExactNeckAndSlab_sub_exactDualCore Qv k)⟩,
    ⟨SwarmV5.SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B
      (fun k => (hMB_ok k).1) (fun k => (hMB_ok k).2.1)
      (fun k => (hMB_ok k).2.2.1) (fun k => (hMB_ok k).2.2.2)
      hTor_clear_exact hBodyClear
      (fun k l j =>
        ⟨fun r' => (hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left
            ((f3Dual_height1_childCore_sub (S2_r1.GA l j) false r').trans (hSubA l j)),
         fun r' => (hEnv_clear_exact k l (j.cast (hG_eq l))).1.mono_left
            ((f3Dual_height1_childCore_sub (S2_r1.GA l j) true r').trans (hSubA l j)),
         fun r' => (hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left
            ((f3Dual_height1_childCore_sub (S2_r1.GB l j) false r').trans (hSubB l j)),
         fun r' => (hEnv_clear_exact k l (j.cast (hG_eq l))).2.mono_left
            ((f3Dual_height1_childCore_sub (S2_r1.GB l j) true r').trans (hSubB l j))⟩)⟩⟩

/-- **End-to-End Non-Vacuity Seal Strictly Through `swarmP1AF3_dual_close_sub4_uncond`**:
Closes `P1AStage4TorusAttachmentsWithExtraHyp Extra` on embedded-cap inputs directly via
`swarmP1AF3_dual_torusWithExtra_of_frontHalf` (zero `SwarmV5TorusResidual`, zero 54x weakening!). -/
theorem swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4
    {Extra : P1AStage3ExtraPred}
    (hEmb : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
      (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
      (∀ i : SwarmV5.SwarmV4CapLabel Qv, Function.Injective (Qv.capSmooth i.1 i.2).disc.framing) ∧
      Pairwise (fun i j : SwarmV5.SwarmV4CapLabel Qv =>
        Disjoint (Set.range (Qv.capSmooth i.1 i.2).disc.framing)
          (Set.range (Qv.capSmooth j.1 j.2).disc.framing)) ∧
      (∀ k : Qv.Q.S.κ,
        Disjoint ((Qv.capSmooth k (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
          (Qv.Q.transverseSurface k).body.thickening) ∧
      (∀ k : Qv.Q.S.κ,
        Disjoint ((Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing ''
          {p : StandardHandle | ‖(p.1 : Euc 2)‖ < 1 / 2})
          (Qv.Q.transverseSurface k).body.thickening)) :
    P1AStage4TorusAttachmentsWithExtraHyp Extra :=
  swarmP1AF3_dual_torusWithExtra_of_frontHalf fun η_fill _ _ _ _ _ _ _ _ _ Qv hLift hEx => by
    obtain ⟨hInj, hDisj, hOpenA, hInnerB⟩ := hEmb η_fill Qv hLift hEx
    obtain ⟨S1, S2_r1, -, -, -, hU⟩ :=
      swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps Qv hLift hInj hDisj hOpenA hInnerB
    exact ⟨S1, S2_r1, hU⟩

/-- **Unconditional Empty-`κ` Habitability Certificate** (zero assumptions on `Qv.capSmooth`). -/
theorem swarmP1AF3_dual_sub4_inputs_nonempty_of_isEmpty_kappa
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    [hEmpty : IsEmpty Qv.Q.S.κ] :
    ∃ (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
      (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill)),
      Nonempty (SwarmV5.SwarmRound2ExactCoreUpdateData
        (η_branch := SwarmV5.swarmGuidePieceRadius η_fill)
        (η_capB := chainControlRadius (SwarmV5.swarmGuideDualCoreRadius η_fill) 3 (by omega))
        S2_r1) := by
  obtain ⟨S1, S2_r1, -, -, -, hU⟩ :=
    swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps Qv hLift
      (fun i => False.elim (hEmpty.false i.1))
      (fun i _ _ => False.elim (hEmpty.false i.1))
      (fun k => False.elim (hEmpty.false k))
      (fun k => False.elim (hEmpty.false k))
  exact ⟨S1, S2_r1, hU⟩

end Habitability

#print axioms swarmP1AF3_dual_sub4_inputs_nonempty_of_embedded_caps
#print axioms swarmP1AF3_dual_torusWithExtra_of_embedded_caps_via_sub4
#print axioms swarmP1AF3_dual_sub4_inputs_nonempty_of_isEmpty_kappa

end Poincare4DModern.Core
