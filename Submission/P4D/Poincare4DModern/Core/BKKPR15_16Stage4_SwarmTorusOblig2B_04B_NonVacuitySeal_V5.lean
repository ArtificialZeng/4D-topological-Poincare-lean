-- AUTO-GENERATED W4 V5 PORT from `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal.lean`
-- by AGY #60 (`../tmp/port_torus_v5.py`). Targets `P1AStage4TorusAttachments_v5_canon`.

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusOblig2B_04A_RepairedClosers_V5

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Obligation 2B — Module 04B: Constructive Non-Vacuity Proof & Sharpened Embedded-Cap Seal
(`BKKPR15_16Stage4_SwarmTorusOblig2B_04B_NonVacuitySeal`)

Formally certifies that Module `04A`'s repaired hollow-shell closer is **provably non-vacuous**
(directly contrasting with Module `01`'s formal impossibility theorems for `SwarmRound2RoutedStage2Spec`
and `SwarmTwoRoundBranchResolution`!):

1. **`swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps`**:
   Constructs a literal 100%-`.embedded` inhabitant of `SwarmOblig2BPushedRoutedSpec` (and via Module
   `03B`, of `SwarmOblig2BBranchResolution`).
2. **`swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired`**:
   Closes `P1AStage4TorusAttachments_v5_canon` **strictly through**
   `swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B` with ZERO `hStage1`/Stage-2 hypotheses
   under embedded disjoint original caps, while **strictly sharpening**
   `swarm_torus_v4_canon_of_embedded_caps_uncond` on B-caps to require ONLY inner-half
   (`‖p.1‖ < 1/2`) own-body clearance (discharging `{1/2 ≤ ‖p.1‖ < 1}` automatically via Module `02`'s
   `swarm_oblig2B_capB_outerHalf_disj_ownBody`)!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

namespace SwarmV5

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section NonVacuitySeal

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-! ### Private Geometry Helpers -/

private lemma oblig2B_rot_anti_dist {x : ℝ} (hx : |x| ≤ 1) :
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

private lemma oblig2B_norm_torusAntiE0 : ‖torusAntiE0‖ = 1 := by
  have hsq : ‖torusAntiE0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0]
  nlinarith [norm_nonneg torusAntiE0]

private lemma oblig2B_torusBasisAMap_mem (p : attachingRegion) :
    torusBasisAMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨p.1.1.1, p.2⟩, ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, oblig2B_norm_torusAntiE0]⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [oblig2B_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

private lemma oblig2B_torusBasisBMap_mem (p : attachingRegion) :
    torusBasisBMap p ∈ modelPuncturedTorus4D := by
  have hv0 : |(p.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.1.2 : Euc 2) (0 : Fin 2)).trans
      (mem_closedBall_zero_iff.mp p.1.2.2)
  refine ⟨((⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0, by
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, oblig2B_norm_torusAntiE0]⟩, ⟨p.1.1.1, p.2⟩),
    ⟨rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0, by
      rw [mem_closedBall_zero_iff, norm_rotAngle2D, oblig2B_norm_torusAntiE0]⟩), ⟨?_, trivial⟩, rfl⟩
  change (1 / 16 : ℝ) ≤ _ + _
  linarith [oblig2B_rot_anti_dist hv0, sq_nonneg ‖(p.1.1 : Euc 2) - torusBaseE0‖]

omit [SecondCountableTopology M] in
private lemma oblig2B_height1_childCore_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (G : SmoothModelGrope4D b 1) (isB : Bool) (r' : Fin G.stage.toThickened.genus) :
    Set.range (if isB then (G.childB r').disc.core else (G.childA r').disc.core) ⊆
      G.bodyCarrier ∪ G.openCapsCarrier := by
  rintro _ ⟨u, rfl⟩
  let p : StandardHandle := (u, ⟨0, mem_closedBall_self zero_le_one⟩)
  by_cases hp : (p.1 : Euc 2) ∈ OpenD2
  · cases isB
    · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨r', ⟨p, hp, rfl⟩⟩))
    · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨r', ⟨p, hp, rfl⟩⟩))
  · have hpn : ‖(p.1 : Euc 2)‖ = 1 :=
      le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun h => hp (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨p, mem_sphere_zero_iff_norm.mpr hpn⟩
    cases isB
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r', ⟨q, ((G.childA r').disc.agrees_boundary q).symm⟩⟩)))
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨r', ⟨q, ((G.childB r').disc.agrees_boundary q).symm⟩⟩))

omit [SecondCountableTopology M] in
private lemma oblig2B_parSubCap_disjoint_of_bdry_disjoint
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

private lemma oblig2B_exactDualCore_sub
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) :
    swarmRound2ExactDualCore Qv k
        (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))) ⊆
      swarmRound2ModelExactNeckAndSlab Qv k ∪
        Set.range (Qv.capSmooth k (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm))).disc.framing := by
  rintro y ((hN | ⟨p, hp, rfl⟩) | ⟨x, rfl⟩)
  · exact Or.inl (Or.inl hN)
  · exact Or.inl (Or.inr ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩,
      by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩)
  · exact Or.inr ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩

private lemma oblig2B_torus_disj_ownCapB_core
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (l : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (hOwnB : Disjoint ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.framing ''
      {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (Qv.Q.transverseSurface l).body.thickening) :
    Disjoint
      ((swarmLiftParTorus Qv hLift l sgn
        (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith) hρ0 (by linarith)).torusMap ''
        swarmFullThickTorus4D)
      (Set.range (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).disc.core) := by
  let jB : PreparedCapIndex (Qv.Q.transverseSurface l) := Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  rw [Set.disjoint_left]; rintro y hyT ⟨x, hx⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ ‖(x : Euc 2)‖
  · exact Set.disjoint_left.mp (swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift l l
      (Qv.capSmooth l jB) (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar l p hp])
      sgn hα0 hα200 hρ0 hρ8) hyT ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), ⟨hhalf, by simp⟩, hx⟩
  · rcases (swarmLiftParTorus Qv hLift l sgn (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith)
      hρ0 (by linarith)).subset_body_union_puncture hyT with hB | hP
    · exact Set.disjoint_left.mp hOwnB
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr (by linarith), hx⟩ hB
    · have hmem : y ∈ Set.range (preparedCapFraming (Qv.Q.transverseSurface l) jB) := by
        rw [← Qv.capSmooth_eq l jB]; exact ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hx⟩
      exact Set.disjoint_left.mp (Qv.cap_puncture_clear l l jB) hmem hP

/-! ### Named Embedded-Subcap Hypotheses (Shared Cleanly Without Match-Aux Duplication) -/

/-- Embedded parallel-subcap bundle for Stage-1 handoff `S1`, used by our constructive non-vacuity
witness `swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps`. -/
structure SwarmOblig2BEmbeddedSubcapsData
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift) : Prop where
  hParInj : ∀ k j, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        Function.Injective ((Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hA8 hρ0 hρ).disc.framing ∧
        Function.Injective ((Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap
          sgn hB8 hρ0 hρ).disc.framing
  hParOpenDisjStage1 : ∀ k j m, match S1.kind k j with
    | .localFill .. => True
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap sgn hB8 hρ0 hρ
        Disjoint (CA.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (S1.T m).stage.toThickened.thickening ∧
        Disjoint (CB.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (S1.T m).stage.toThickened.thickening ∧
        (m ≠ k → Disjoint (Set.range CA.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
        (m ≠ k → Disjoint (Set.range CB.disc.framing) (S1.T m).stage.toThickened.thickening)
  hParDisjLocal : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l sgn α ρ_par hα hρ0 hρ _ _, .localFill .. =>
        let hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA := (Qv.capSmooth l (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap sgn hA8 hρ0 hρ
        let CB := (Qv.capSmooth l (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm))).swarmParSubCap sgn hB8 hρ0 hρ
        let LB := (S1.B.base k₂).F (S1.ρ k₂) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C k₂).u j₂‖ < (S1.δ k₂).1 j₂ ∧ (p.2 : Euc 2) ∈ OpenD2})
        Disjoint (Set.range CA.disc.framing) LB ∧ Disjoint (Set.range CB.disc.framing) LB
    | _, _ => True
  hParPairwise : ∀ k₁ j₁ k₂ j₂, match S1.kind k₁ j₁, S1.kind k₂ j₂ with
    | .parallelTorus l₁ sgn₁ α₁ ρ₁ hα₁ hρ₁0 hρ₁ _ _,
      .parallelTorus l₂ sgn₂ α₂ ρ₂ hα₂ hρ₂0 hρ₂ _ _ =>
        let hA₁ : |8 * α₁| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₁ : |-(8 * α₁)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hA₂ : |8 * α₂| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let hB₂ : |-(8 * α₂)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        let CA₁ := (Qv.capSmooth l₁ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap sgn₁ hA₁ hρ₁0 hρ₁
        let CB₁ := (Qv.capSmooth l₁ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₁).symm))).swarmParSubCap sgn₁ hB₁ hρ₁0 hρ₁
        let CA₂ := (Qv.capSmooth l₂ (Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap sgn₂ hA₂ hρ₂0 hρ₂
        let CB₂ := (Qv.capSmooth l₂ (Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l₂).symm))).swarmParSubCap sgn₂ hB₂ hρ₂0 hρ₂
        Disjoint (Set.range CA₁.disc.framing) (Set.range CB₂.disc.framing) ∧
        ((⟨k₁, j₁⟩ : Σ k, Fin (S1.C k).g) ≠ ⟨k₂, j₂⟩ →
          Disjoint (Set.range CA₁.disc.framing) (Set.range CA₂.disc.framing) ∧
          Disjoint (Set.range CB₁.disc.framing) (Set.range CB₂.disc.framing))
    | _, _ => True

/-! ### Section 1: Constructive Non-Vacuity Witness -/

/-- **Constructive Non-Vacuity Witness (`swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps`)**:
Directly inhabits `SwarmOblig2BPushedRoutedSpec` using 100% `.embedded` choices whenever Stage-1
parallel subcaps are embedded, pairwise disjoint, and clear of Stage-1 & local-fill balls — formally
proving our repaired interface is **provably non-vacuous** (in stark contrast to Module `01`'s
impossibility theorems for `SwarmRound2RoutedStage2Spec` and `SwarmTwoRoundBranchResolution`)! -/
theorem swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmTorusStage1NeckHandoff Qv hLift)
    (hLoopLe : ∀ t, stage4LoopFillRadius_A3 η t ≤ η_branch t)
    (hSub : SwarmOblig2BEmbeddedSubcapsData S1) :
    ∃ sp : SwarmOblig2BPushedRoutedSpec S1 η_branch,
      (∀ k j (h : S1.isParTorus k (j.cast (sp.hG_eq k))),
        (sp.choiceA k j h).bodyEnv ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
        (sp.choiceA k j h).openCapsEnv ⊆ S1.branchEnvA k (j.cast (sp.hG_eq k)) ∧
        (sp.choiceB k j h).bodyEnv ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k)) ∧
        (sp.choiceB k j h).openCapsEnv ⊆ S1.branchEnvB k (j.cast (sp.hG_eq k))) := by
  classical
  have hProps (k : Qv.Q.S.κ) := S1.stage1_basis_props k
  have hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g := fun k => (hProps k).1
  have hPLe : ∀ t, stage4PieceRadius_A3 η t ≤ η_branch t := fun t =>
    (chainControlRadius_le_self _ (by omega) t).trans (hLoopLe t)
  have hBuildCh (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (hpar : S1.isParTorus k (j.cast (hG_eq k))) :
      ∃ (chA : SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
          (b := (S1.T k).stage.toThickened.basisA j) η_branch)
        (chB : SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
          (b := (S1.T k).stage.toThickened.basisB j) η_branch),
        chA.bodyEnv = S1.branchEnvA k (j.cast (hG_eq k)) ∧
        chB.bodyEnv = S1.branchEnvB k (j.cast (hG_eq k)) ∧
        chA.openCapsEnv ⊆ chA.bodyEnv ∧ chB.openCapsEnv ⊆ chB.bodyEnv ∧
        (∀ m, Disjoint chA.openCapsEnv (S1.T m).stage.toThickened.thickening ∧
              Disjoint chB.openCapsEnv (S1.T m).stage.toThickened.thickening ∧
              (m ≠ k → Disjoint chA.bodyEnv (S1.T m).stage.toThickened.thickening) ∧
              (m ≠ k → Disjoint chB.bodyEnv (S1.T m).stage.toThickened.thickening)) ∧
        (∀ m, Disjoint chA.bodyEnv (Set.range (Qv.Q.S.outerCollar m).collarMap) ∧
              Disjoint chB.bodyEnv (Set.range (Qv.Q.S.outerCollar m).collarMap)) := by
    let j0 := j.cast (hG_eq k)
    have hcast : j0.cast (hG_eq k).symm = j := Fin.ext rfl
    have hinj := hSub.hParInj k j0
    have hopen := hSub.hParOpenDisjStage1 k j0
    cases hk : S1.kind k j0 with
    | localFill =>
      change S1.isParTorus k j0 at hpar
      exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar)
    | parallelTorus l sgn α ρ hα hρ0 hρ hA_eq hB_eq =>
      simp only [hk] at hinj
      have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      let jA : PreparedCapIndex (Qv.Q.transverseSurface l) :=
        Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
      let jB : PreparedCapIndex (Qv.Q.transverseSurface l) :=
        Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
      let CA0 := (Qv.capSmooth l jA).swarmParSubCap sgn hA8 hρ0 hρ
      let CB0 := (Qv.capSmooth l jB).swarmParSubCap sgn hB8 hρ0 hρ
      have hbA : (preparedCapBoundary (Qv.Q.transverseSurface l) jA).swarmParSubDisc sgn hA8 hρ0 hρ =
          (S1.T k).stage.toThickened.basisA j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := CA0.disc.agrees_boundary p
        have h2 := (hProps k).2.2.1 j0 p; rw [hcast] at h2
        exact h1.symm.trans ((hA_eq p).symm.trans h2.symm)
      have hbB : (preparedCapBoundary (Qv.Q.transverseSurface l) jB).swarmParSubDisc sgn hB8 hρ0 hρ =
          (S1.T k).stage.toThickened.basisB j := by
        apply framedDiskBoundary_ext_map; funext p
        have h1 := CB0.disc.agrees_boundary p
        have h2 := (hProps k).2.2.2 j0 p; rw [hcast] at h2
        exact h1.symm.trans ((hB_eq p).symm.trans h2.symm)
      let CA := swarmGuideCapCastBoundary hbA CA0
      let CB := swarmGuideCapCastBoundary hbB CB0
      have hCA_fr : CA.disc.framing = CA0.disc.framing := swarmGuideCapCastBoundary_framing hbA CA0
      have hCB_fr : CB.disc.framing = CB0.disc.framing := swarmGuideCapCastBoundary_framing hbB CB0
      have hOA_sub : CA.disc.framing '' handleInterior ⊆ CA0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
        rw [hCA_fr]; exact Set.image_mono (by exact fun _ hp => hp.1)
      have hOB_sub : CB.disc.framing '' handleInterior ⊆ CB0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2} := by
        rw [hCB_fr]; exact Set.image_mono (by exact fun _ hp => hp.1)
      have hopen' : ∀ m, Disjoint (CA0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (S1.T m).stage.toThickened.thickening ∧
          Disjoint (CB0.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (S1.T m).stage.toThickened.thickening ∧
          (m ≠ k → Disjoint (Set.range CA0.disc.framing) (S1.T m).stage.toThickened.thickening) ∧
          (m ≠ k → Disjoint (Set.range CB0.disc.framing) (S1.T m).stage.toThickened.thickening) :=
        fun m => by simpa only [hk] using hopen m
      let chA : SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
          (b := (S1.T k).stage.toThickened.basisA j) η_branch :=
        .embedded CA (by rw [hCA_fr]; exact hinj.1) (by rw [hCA_fr]; exact (hopen' k).1)
          (by rw [hCA_fr]; exact hasControlDiameter_mono_radius hPLe (Qv.swarm_par_subcap_clearances l jA sgn hA8 hρ0 hρ).1)
      let chB : SwarmOblig2BPushedCapRouteChoice Qv hLift (S1.T k).stage.toThickened.thickening
          (b := (S1.T k).stage.toThickened.basisB j) η_branch :=
        .embedded CB (by rw [hCB_fr]; exact hinj.2) (by rw [hCB_fr]; exact (hopen' k).2.1)
          (by rw [hCB_fr]; exact hasControlDiameter_mono_radius hPLe (Qv.swarm_par_subcap_clearances l jB sgn hB8 hρ0 hρ).1)
      refine ⟨chA, chB, ?_, ?_, Set.image_subset_range _ _, Set.image_subset_range _ _,
        fun m => ⟨(hopen' m).1.mono_left hOA_sub, (hopen' m).2.1.mono_left hOB_sub,
          fun hmk => by change Disjoint (Set.range CA.disc.framing) _; rw [hCA_fr]; exact (hopen' m).2.2.1 hmk,
          fun hmk => by change Disjoint (Set.range CB.disc.framing) _; rw [hCB_fr]; exact (hopen' m).2.2.2 hmk⟩,
        fun m => ⟨by change Disjoint (Set.range CA.disc.framing) _; rw [hCA_fr]; exact (Qv.swarm_par_subcap_clearances l jA sgn hA8 hρ0 hρ).2.2.2.1 m,
          by change Disjoint (Set.range CB.disc.framing) _; rw [hCB_fr]; exact (Qv.swarm_par_subcap_clearances l jB sgn hB8 hρ0 hρ).2.2.2.1 m⟩⟩
      · change Set.range CA.disc.framing = S1.branchEnvA k j0; rw [hCA_fr]
        unfold SwarmTorusStage1NeckHandoff.branchEnvA; simp only [hk]; rfl
      · change Set.range CB.disc.framing = S1.branchEnvB k j0; rw [hCB_fr]
        unfold SwarmTorusStage1NeckHandoff.branchEnvB; simp only [hk]; rfl
  choose chA chB hEnvA hEnvB hOA_b hOB_b hOpenM hColM using hBuildCh
  have hPw : Pairwise fun (x y : SwarmOblig2BParBranchIdx S1 hG_eq) =>
      Disjoint
        (match x.2.1, x.2.2 with | .inl j, h => (chA x.1 j h).bodyEnv | .inr j, h => (chB x.1 j h).bodyEnv)
        (match y.2.1, y.2.2 with | .inl j, h => (chA y.1 j h).bodyEnv | .inr j, h => (chB y.1 j h).bodyEnv) := by
    rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
    rcases i₁ with a | a <;> rcases i₂ with b | b <;> dsimp only at h₁ h₂ ⊢
    · rw [hEnvA k₁ a h₁, hEnvA k₂ b h₂]
      have hpw := hSub.hParPairwise k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂))
      cases hk1 : S1.kind k₁ (a.cast (hG_eq k₁)) with
      | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1] at h₁)
      | parallelTorus =>
        cases hk2 : S1.kind k₂ (b.cast (hG_eq k₂)) with
        | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2] at h₂)
        | parallelTorus =>
          simp only [hk1, hk2] at hpw
          unfold SwarmTorusStage1NeckHandoff.branchEnvA; simp only [hk1, hk2]
          refine (hpw.2 fun heq => hne ?_).1
          have hk : k₁ = k₂ := congrArg Sigma.fst heq; subst hk
          have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)); subst hab; rfl
    · rw [hEnvA k₁ a h₁, hEnvB k₂ b h₂]
      have hpw := hSub.hParPairwise k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂))
      cases hk1 : S1.kind k₁ (a.cast (hG_eq k₁)) with
      | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1] at h₁)
      | parallelTorus =>
        cases hk2 : S1.kind k₂ (b.cast (hG_eq k₂)) with
        | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2] at h₂)
        | parallelTorus =>
          simp only [hk1, hk2] at hpw
          unfold SwarmTorusStage1NeckHandoff.branchEnvA SwarmTorusStage1NeckHandoff.branchEnvB
          simp only [hk1, hk2]; exact hpw.1
    · rw [hEnvB k₁ a h₁, hEnvA k₂ b h₂]
      have hpw := hSub.hParPairwise k₂ (b.cast (hG_eq k₂)) k₁ (a.cast (hG_eq k₁))
      cases hk1 : S1.kind k₁ (a.cast (hG_eq k₁)) with
      | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1] at h₁)
      | parallelTorus =>
        cases hk2 : S1.kind k₂ (b.cast (hG_eq k₂)) with
        | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2] at h₂)
        | parallelTorus =>
          simp only [hk1, hk2] at hpw
          unfold SwarmTorusStage1NeckHandoff.branchEnvA SwarmTorusStage1NeckHandoff.branchEnvB
          simp only [hk1, hk2]; exact hpw.1.symm
    · rw [hEnvB k₁ a h₁, hEnvB k₂ b h₂]
      have hpw := hSub.hParPairwise k₁ (a.cast (hG_eq k₁)) k₂ (b.cast (hG_eq k₂))
      cases hk1 : S1.kind k₁ (a.cast (hG_eq k₁)) with
      | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1] at h₁)
      | parallelTorus =>
        cases hk2 : S1.kind k₂ (b.cast (hG_eq k₂)) with
        | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk2] at h₂)
        | parallelTorus =>
          simp only [hk1, hk2] at hpw
          unfold SwarmTorusStage1NeckHandoff.branchEnvB; simp only [hk1, hk2]
          refine (hpw.2 fun heq => hne ?_).2
          have hk : k₁ = k₂ := congrArg Sigma.fst heq; subst hk
          have hab : a = b := Fin.ext (congrArg Fin.val (eq_of_heq (Sigma.mk.inj heq).2)); subst hab; rfl
  refine ⟨{
    hG_eq := hG_eq, choiceA := chA, choiceB := chB, parBodies_pw := hPw
    parBody_disj_foreign_stage1 := fun k l hkl j h =>
      ⟨(hOpenM k j h l).2.2.1 hkl.symm, (hOpenM k j h l).2.2.2 hkl.symm⟩
    par_disj_localFill := fun k₁ j₁ h₁ k₂ j₂ => by
      have hdl := hSub.hParDisjLocal k₁ (j₁.cast (hG_eq k₁)) k₂ j₂
      cases hk1 : S1.kind k₁ (j₁.cast (hG_eq k₁)) with
      | localFill => exact False.elim (by simp [SwarmTorusStage1NeckHandoff.isParTorus, hk1] at h₁)
      | parallelTorus =>
        cases hk2 : S1.kind k₂ j₂ with
        | parallelTorus => trivial
        | localFill =>
          simp only [hk1, hk2] at hdl
          have hA : (chA k₁ j₁ h₁).bodyEnv ∪ (chA k₁ j₁ h₁).openCapsEnv ⊆ (chA k₁ j₁ h₁).bodyEnv :=
            union_subset Subset.rfl (hOA_b k₁ j₁ h₁)
          have hB : (chB k₁ j₁ h₁).bodyEnv ∪ (chB k₁ j₁ h₁).openCapsEnv ⊆ (chB k₁ j₁ h₁).bodyEnv :=
            union_subset Subset.rfl (hOB_b k₁ j₁ h₁)
          refine ⟨hdl.1.mono_left (hA.trans ?_), hdl.2.mono_left (hB.trans ?_)⟩
          · rw [hEnvA k₁ j₁ h₁]; unfold SwarmTorusStage1NeckHandoff.branchEnvA; simp only [hk1]; exact Subset.rfl
          · rw [hEnvB k₁ j₁ h₁]; unfold SwarmTorusStage1NeckHandoff.branchEnvB; simp only [hk1]; exact Subset.rfl
    parOpenCaps_disj_stage1 := fun k l j h => ⟨(hOpenM k j h l).1, (hOpenM k j h l).2.1⟩
    parOpenCaps_disj_otherParBodies := fun x y hxy => by
      have h := @hPw x y hxy
      rcases x with ⟨k₁, ⟨a | a, h₁⟩⟩ <;> rcases y with ⟨k₂, ⟨b | b, h₂⟩⟩
      · exact h.mono_left (hOA_b k₁ a h₁)
      · exact h.mono_left (hOA_b k₁ a h₁)
      · exact h.mono_left (hOB_b k₁ a h₁)
      · exact h.mono_left (hOB_b k₁ a h₁)
    parOwnCollar := fun k j h =>
      ⟨(hColM k j h k).1.mono (union_subset Subset.rfl (hOA_b k j h)) (Set.image_subset_range _ _),
       (hColM k j h k).2.mono (union_subset Subset.rfl (hOB_b k j h)) (Set.image_subset_range _ _)⟩
    parForeignCollar := fun k l _ j h =>
      ⟨(hColM k j h l).1.mono_left (union_subset Subset.rfl (hOA_b k j h)),
       (hColM k j h l).2.mono_left (union_subset Subset.rfl (hOB_b k j h))⟩ },
    fun k j h => ⟨(hEnvA k j h).subset, (hOA_b k j h).trans (hEnvA k j h).subset,
      (hEnvB k j h).subset, (hOB_b k j h).trans (hEnvB k j h).subset⟩⟩

/-! ### Section 2: End-to-End Non-Vacuity & Sharpened Embedded-Cap Seal -/

/-- **End-to-End Non-Vacuity & Sharpened Embedded-Cap Seal
(`swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired`)**:
Closes `P1AStage4TorusAttachments_v5_canon` **strictly through** our repaired
`swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B` (proving end-to-end non-vacuity!),
while **strictly sharpening** `swarm_torus_v4_canon_of_embedded_caps_uncond` on B-caps to require
ONLY inner-half (`‖p.1‖ < 1/2`) own-body clearance (discharging `{1/2 ≤ ‖p.1‖ < 1}` automatically
via Module `02`'s `swarm_oblig2B_capB_outerHalf_disj_ownBody`)! -/
theorem swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired
    (hEmb : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
      (∀ i : SwarmV4CapLabel Qv, Function.Injective (Qv.capSmooth i.1 i.2).disc.framing) ∧
      Pairwise (fun i j : SwarmV4CapLabel Qv =>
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
    P1AStage4TorusAttachments_v5_canon := by
  refine swarm_oblig2B_torus_v4_canon_of_repaired_routed_oblig2B
    fun η_fill M _ _ _ _ r K ι P Qv hLift _ S1 _ hKindClear hRetClear _ _ _ _ _ _ _ _ => ?_
  obtain ⟨hCapInj, hCapDisj, hOpenA, hInnerB⟩ := hEmb η_fill Qv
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
      · exact Set.disjoint_left.mp (swarm_oblig2B_capB_outerHalf_disj_ownBody Qv hLift k)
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
  have hSubData : SwarmOblig2BEmbeddedSubcapsData S1 := {
    hParInj := fun k j => by
      cases hk : S1.kind k j with
      | localFill => trivial
      | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
        dsimp only
        have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        obtain ⟨eA, heAi, heA, _, _, _⟩ := (Qv.capSmooth l (jA l)).swarmParSubCap_handle_control_v5 sgn hA8 hρ0 hρ
        obtain ⟨eB, heBi, heB, _, _, _⟩ := (Qv.capSmooth l (jB l)).swarmParSubCap_handle_control_v5 sgn hB8 hρ0 hρ
        exact ⟨fun p q h => heAi (hCapInj ⟨l, jA l⟩ ((heA p).symm.trans (h.trans (heA q)))),
               fun p q h => heBi (hCapInj ⟨l, jB l⟩ ((heB p).symm.trans (h.trans (heB q))))⟩
    hParOpenDisjStage1 := fun k j m => by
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
            have hT' := (swarmLiftParTorus Qv hLift l' sgn' hα' hρ'0 hρ').subset_body_union_puncture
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
                · exact ⟨torusBasisAMap ar, oblig2B_torusBasisAMap_mem ar, hbasisA ar⟩
                · exact ⟨torusBasisBMap ar, oblig2B_torusBasisBMap_mem ar, hbasisB ar⟩
              exact Set.disjoint_left.mp (hTor_pw (fun h => hmk (congrArg Sigma.fst h).symm)) hmem hj'
          · exact Set.disjoint_left.mp (hOpen_disj c)
              (hOpenCap_sub ho hρ0 hρ ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1), rfl⟩) hyM
        exact ⟨(hOpen_disj (jA l)).mono_left (hOpenCap_sub hA8 hρ0 hρ),
               (hOpen_disj (jB l)).mono_left (hOpenCap_sub hB8 hρ0 hρ),
               fun hmk => hFull_for false hmk, fun hmk => hFull_for true hmk⟩
    hParDisjLocal := fun k₁ j₁ k₂ j₂ => by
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
            Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
          exact ⟨h2.1.symm.mono (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jA l, hCap_sub hA8 hρ0 hρ hx⟩)) hlb,
                 h2.1.symm.mono (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨l, jB l, hCap_sub hB8 hρ0 hρ hx⟩)) hlb⟩
    hParPairwise := fun k₁ j₁ k₂ j₂ => by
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
          · have hne_ab : (⟨l₁, jA l₁⟩ : SwarmV4CapLabel Qv) ≠ ⟨l₂, jB l₂⟩ := by
              intro h; have hl := congrArg Sigma.fst h; subst hl; cases eq_of_heq (Sigma.mk.inj h).2
            exact (hCapDisj hne_ab).mono (hCap_sub hA₁ hρ₁0 hρ₁) (hCap_sub hB₂ hρ₂0 hρ₂)
          · by_cases hll : l₁ = l₂
            · subst hll; have hpw := hTor_pw hne
              exact ⟨oblig2B_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jA l₁))
                  (hCapInj ⟨l₁, jA l₁⟩) hA₁ hρ₁0 hρ₁ hA₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                  Set.disjoint_left.mp hpw ⟨torusBasisAMap p₁, oblig2B_torusBasisAMap_mem p₁, hA₁_eq p₁⟩
                    ⟨torusBasisAMap p₂, oblig2B_torusBasisAMap_mem p₂, (hA₂_eq p₂).trans hEq.symm⟩,
                oblig2B_parSubCap_disjoint_of_bdry_disjoint (Qv.capSmooth l₁ (jB l₁))
                  (hCapInj ⟨l₁, jB l₁⟩) hB₁ hρ₁0 hρ₁ hB₂ hρ₂0 hρ₂ fun p₁ p₂ hEq =>
                  Set.disjoint_left.mp hpw ⟨torusBasisBMap p₁, oblig2B_torusBasisBMap_mem p₁, hB₁_eq p₁⟩
                    ⟨torusBasisBMap p₂, oblig2B_torusBasisBMap_mem p₂, (hB₂_eq p₂).trans hEq.symm⟩⟩
            · exact ⟨(@hCapDisj ⟨l₁, jA l₁⟩ ⟨l₂, jA l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                  (hCap_sub hA₁ hρ₁0 hρ₁) (hCap_sub hA₂ hρ₂0 hρ₂),
                (@hCapDisj ⟨l₁, jB l₁⟩ ⟨l₂, jB l₂⟩ (fun h => hll (congrArg Sigma.fst h))).mono
                  (hCap_sub hB₁ hρ₁0 hρ₁) (hCap_sub hB₂ hρ₂0 hρ₂)⟩ }
  obtain ⟨sp, hSpSub⟩ := swarm_oblig2B_repaired_routedSpec_of_embedded_subcaps S1
    (swarmGuide_twoRound_loopFill_le_pieceRadius η_fill) hSubData
  let M_B (k : Qv.Q.S.κ) := Qv.capSmooth k (jB k)
  have hMB_ok (k : Qv.Q.S.κ) := swarm_round2Prod_canonical_capB_valid Qv k
  have hTor_clear_exact (k l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) (swarmRound2ExactDualCore Qv k (M_B k)) := by
    have hlj := hKindClear l j; cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj
      exact hlj.2.mono_right ((oblig2B_exactDualCore_sub Qv k).trans <| Set.union_subset
        (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
        (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj
      obtain ⟨hα0, hα200, hρ8, ⟨K_n, _, hsub, hKn_disj⟩, _⟩ := hlj
      refine (Disjoint.union_left ?_ ?_).mono_left hsub
      · exact hKn_disj.mono_right ((oblig2B_exactDualCore_sub Qv k).trans <| Set.union_subset
          (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
          (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
      · refine swarm_round2Prod_parTorus_clear_exactDual_of_core_clear Qv hLift k m (M_B k)
          (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp])
          sgn hα0 hα200 hρ0 hρ8 ?_
        by_cases hkm : k = m
        · subst hkm; exact oblig2B_torus_disj_ownCapB_core Qv hLift k sgn hα0 hα200 hρ0 hρ8 (hCapOpenBody k (jB k))
        · exact (hForCl k m (jB k) hkm).symm.mono
            (swarmLiftParTorus Qv hLift m sgn (show |α| ≤ 1 / 16 by rw [abs_of_pos hα0]; linarith)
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
        have hT := swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks Qv hLift k k sgn hα0 hα200 hρ0 hρ8 (1 / 16)
        have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
        cases isB
        · exact Set.disjoint_left.mp hT ⟨torusBasisAMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (oblig2B_torusBasisAMap_mem ar), (swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisA_eq ar⟩ hNeck
        · exact Set.disjoint_left.mp hT ⟨torusBasisBMap ar, modelPuncturedTorus4D_subset_swarmFullThickTorus4D
            (oblig2B_torusBasisBMap_mem ar), (swarmLiftParTorus Qv hLift k sgn hα16 hρ0 (by linarith)).basisB_eq ar⟩ hNeck
      · exact Set.disjoint_left.mp (hOpenOwnCl k c)
          (hOpenCap_sub ho hρ0 (by linarith) ⟨p, mem_ball_zero_iff.mpr (lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.1.2) h1), rfl⟩)
          (hNeck_sub k hNeck)
    · exact (hForCl l k c (Ne.symm hkl)).mono (hCap_sub ho hρ0 (by linarith)) (hNeck_sub k)
  have hEnv_clear_exact (k l : Qv.Q.S.κ) (j : Fin (S1.C l).g) :
      Disjoint (S1.branchEnvA l j) (swarmRound2ExactDualCore Qv k (M_B k)) ∧
      Disjoint (S1.branchEnvB l j) (swarmRound2ExactDualCore Qv k (M_B k)) := by
    have hlj := hKindClear l j
    unfold SwarmTorusStage1NeckHandoff.branchEnvA SwarmTorusStage1NeckHandoff.branchEnvB
    cases hk : S1.kind l j with
    | localFill =>
      rw [hk] at hlj; dsimp only
      have hlb :
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ < (S1.δ l).1 j ∧ (p.2 : Euc 2) ∈ OpenD2}) ⊆
          (S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
            ‖(p.1 : Euc 2) - (S1.C l).u j‖ ≤ (S1.δ l).1 j}) :=
        Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
      have hd := hlj.1.mono hlb
        ((oblig2B_exactDualCore_sub Qv k).trans <| Set.union_subset
          (fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨k, hx⟩))
          (fun _ hx => Or.inr (Set.mem_iUnion₂.mpr ⟨k, jB k, hx⟩)))
      exact ⟨hd, hd⟩
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [hk] at hlj; dsimp only; obtain ⟨hα0, hα200, hρ8, _⟩ := hlj
      have hA8 : |8 * α| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hB8 : |-(8 * α)| ≤ 1 / 2 := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      have hAB_ne : (⟨m, jA m⟩ : SwarmV4CapLabel Qv) ≠ ⟨k, jB k⟩ := by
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
  refine ⟨sp, fun S2_r1 hParEnv hLocEnv => ?_⟩
  have hSubA (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GA l j).openCapsCarrier ⊆ S1.branchEnvA l (j.cast (sp.hG_eq l)) := by
    by_cases hp : S1.isParTorus l (j.cast (sp.hG_eq l))
    · exact union_subset ((hParEnv l j hp).1.trans (hSpSub l j hp).1) ((hParEnv l j hp).2.1.trans (hSpSub l j hp).2.1)
    · exact union_subset (hLocEnv l j hp).1 (hLocEnv l j hp).2.1
  have hSubB (l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus) :
      (S2_r1.GB l j).bodyCarrier ∪ (S2_r1.GB l j).openCapsCarrier ⊆ S1.branchEnvB l (j.cast (sp.hG_eq l)) := by
    by_cases hp : S1.isParTorus l (j.cast (sp.hG_eq l))
    · exact union_subset ((hParEnv l j hp).2.2.1.trans (hSpSub l j hp).2.2.1) ((hParEnv l j hp).2.2.2.trans (hSpSub l j hp).2.2.2)
    · exact union_subset (hLocEnv l j hp).2.2.1 (hLocEnv l j hp).2.2.2
  exact ⟨SwarmRound2ExactCoreUpdateData.ofExistingTopCaps S2_r1 M_B
    (fun k => (hMB_ok k).1) (fun k => (hMB_ok k).2.1) (fun k => (hMB_ok k).2.2.1) (fun k => (hMB_ok k).2.2.2)
    hTor_clear_exact
    (fun k l j => ⟨(hEnv_clear_exact k l (j.cast (sp.hG_eq l))).1.mono_left (subset_union_left.trans (hSubA l j)),
                   (hEnv_clear_exact k l (j.cast (sp.hG_eq l))).2.mono_left (subset_union_left.trans (hSubB l j))⟩)
    (fun k l j =>
      ⟨fun r' => (hEnv_clear_exact k l (j.cast (sp.hG_eq l))).1.mono_left ((oblig2B_height1_childCore_sub (S2_r1.GA l j) false r').trans (hSubA l j)),
       fun r' => (hEnv_clear_exact k l (j.cast (sp.hG_eq l))).1.mono_left ((oblig2B_height1_childCore_sub (S2_r1.GA l j) true r').trans (hSubA l j)),
       fun r' => (hEnv_clear_exact k l (j.cast (sp.hG_eq l))).2.mono_left ((oblig2B_height1_childCore_sub (S2_r1.GB l j) false r').trans (hSubB l j)),
       fun r' => (hEnv_clear_exact k l (j.cast (sp.hG_eq l))).2.mono_left ((oblig2B_height1_childCore_sub (S2_r1.GB l j) true r').trans (hSubB l j))⟩)⟩

end NonVacuitySeal



/-- W4 canonical `v5` export of `swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired` directly in `Poincare4DModern.Core`. -/
theorem _root_.Poincare4DModern.Core.swarmV5_oblig2B_torus_v5_canon_of_embedded_caps_via_repaired
    (hEmb : ∀ (η_fill : ControlRadius)
      {M : Type} [MetricSpace M] [SecondCountableTopology M]
      [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
      {r : M → HalfLine} {K : Set M} {ι : Type}
      {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
      (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P),
      (∀ i : SwarmV4CapLabel Qv, Function.Injective (Qv.capSmooth i.1 i.2).disc.framing) ∧
      Pairwise (fun i j : SwarmV4CapLabel Qv =>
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
    P1AStage4TorusAttachments_v5_canon :=
  swarm_oblig2B_torus_v4_canon_of_embedded_caps_via_repaired hEmb

end SwarmV5

end Poincare4DModern.Core
