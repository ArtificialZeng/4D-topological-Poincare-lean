import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_Obstruction16_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_01A_ChartPushAndNeckSep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — Module 04C1: Formal Obstruction 16B (Blocking Even `-w₂` Detours)
(`BKKPR15_16Stage4_SwarmP1AExtra_05E_04C1_Obstruction16Detour4D`)

Resolves the Obstruction-16 `-w₂` detour check requested in Claude Msg 23 §2 / Obstruction 16:
proves unconditionally (zero `sorry`, strictly `[propext, Classical.choice, Quot.sound]`) that in
**Case B (`isB = true`)**, even an arbitrary continuous local `-w₂` detour bump (or arbitrary
continuous 2D meridian deformation in the `(vn₀, vn₁)` plane inside `Qv.Q.cornerChart m`, staying
in the outer `‖u‖ ≥ 5/7` collar of `M_B1 m`) **CANNOT** clear full `‖w‖ ≤ 1` `b_B m` without
colliding with either:
1. the Stage-1 `.parallelTorus` torus `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D`, or
2. the exact dual outer slab `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ SwarmV5.swarmRound2ExactDualCore Qv m M_B`.

### Formally Verified Theorems
1. **`extra05E_04C1_obstruction16B_bridge_in_bB`**:
   At `Θ'' = -e₀, Φ'' = -e₀` inside `Qv.Q.cornerChart m`, the unit-circle arc
   `β ↦ extra05E_04C1_meridianLift Qv m (-Real.cos β, Real.sin β)` (`β ∈ [0, α]`) lies **100%
   inside full `‖w‖ ≤ 1` `b_B m`**, with:
   - lower endpoint `β = 0` inside `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`
     (`⊆ SwarmV5.swarmRound2ExactDualCore Qv m M_B`), and
   - upper endpoint `β = α` inside `(S1.t k).torusMap j '' modelPuncturedTorus4D` (`T_1`).
2. **`extra05E_04C1_obstruction16B_1d_detour_blocked`**:
   Any continuous `-w₂` (or `+w₂`) angular detour `β : ℝ → ℝ` on `[0, 1]` starting at `β 0 ∈ (0, α)`
   (between `M_B` at `w₂ = 0` and `T_1` at `w₂ = -8α`) and ending at any full-`b_B`-cleared target
   `|β 1| > 1 / 8` (`|w₂| > 1`) MUST hit `T_1` (if `β 1 > 1 / 8`, `-w₂` detour) or
   `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (if `β 1 < -1 / 8`, `+w₂` detour).
3. **`extra05E_04C1_obstruction16B_2d_meridian_detour_blocked`**:
   Even allowing an **arbitrary continuous 2D meridian curve** `γ : ℝ → Euc 2` on `[0, 1]` in the
   `(vn₀, vn₁)` plane inside `Qv.Q.cornerChart m` (with `γ t 0 < 0` on `(0, 1)` and `γ t 0 - γ t 1 ≥ -19`,
   i.e., `r₂ ≥ 45/64`, covering `|vn₁| ≤ 9`, `72×` wider than `b_B m`!), starting in the sealed lower
   region `Ω_sealed := {(x, y) | (x² + y² < 1 ∧ y < sin α) ∨ x + y < -1}` (e.g. below `T_1` inside
   the unit disk) and ending outside `Ω_sealed` (e.g. above `T_1` or at any `-w₂` detour with `y > sin(1/8)`),
   there exists `t₀ ∈ [0, 1]` where `extra05E_04C1_meridianLift Qv m (γ t₀)` collides with:
   - `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D`, OR
   - `full b_B m = Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map`, OR
   - `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`.

Combined with `S2B_04B2A_Obstruction16_4D` and `S2B_04B2A_GenericCapsAndVoronoi4D.s2b_exists_bB_thin_rho`,
this proves that thinning `b_B m` to `s2bThinCapBdyB Qv ρ_B` (`0 < ρ_B m ≤ 1 / 2`) — which cuts the
bridge `A_bridge` before `w₂ = -8α` while keeping a full 3D open collar around `∂(M_B1 m).core` — is
**topologically forced** for `Sub2.5`, while literal `V0Round1WitnessV2` (`V0CanonicalInv2V2`) is
100% Obstruction-16-free!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Obstruction16BDetour

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Canonical `(vn₀, vn₁)` meridian slice inside `Qv.Q.cornerChart m` at `Θ'' = -e₀, Φ'' = -e₀`
(so `-Θ'' = e₀` and `-Φ'' = e₀` in `swarmPsiShift`). -/
def extra05E_04C1_meridianModel (vn : Euc 2) : Euc4 :=
  swarmPsiShift (euc2ProdToEuc4
    ((1 + (vn 0 + vn 1) / 64) • torusBaseE0,
     (1 + (vn 0 - vn 1) / 64) • torusBaseE0))

/-- Lifted `(vn₀, vn₁)` meridian slice in the ambient 4-manifold `M` via `Qv.Q.cornerChart m`. -/
def extra05E_04C1_meridianLift
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ) (vn : Euc 2) : M :=
  (Qv.Q.cornerChart m).chart.scaledEmbed (extra05E_04C1_meridianModel vn)

/-- Sealed lower-left meridian open region bounded by `L_T1 ⊂ T_1`, `A_bridge ⊂ full b_B m`,
and `L_slab ⊂ v0ModelOuterSlab`. -/
def extra05E_04C1_sealedRegion (α : ℝ) : Set (Euc 2) :=
  {vn : Euc 2 | (vn 0 ^ 2 + vn 1 ^ 2 < 1 ∧ vn 1 < Real.sin α) ∨ vn 0 + vn 1 < -1}

lemma extra05E_04C1_isOpen_sealedRegion (α : ℝ) : IsOpen (extra05E_04C1_sealedRegion α) := by
  have hp0 : Continuous (fun vn : Euc 2 => vn 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hp1 : Continuous (fun vn : Euc 2 => vn 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact ((isOpen_lt ((hp0.pow 2).add (hp1.pow 2)) continuous_const).inter
      (isOpen_lt hp1 continuous_const)).union
    (isOpen_lt (hp0.add hp1) continuous_const)

private lemma extra05E_04C1_neg_torusAntiE0 : -torusAntiE0 = torusBaseE0 := by
  ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]

/-- Every unit-circle meridian point `(-cos β, sin β)` with `|β| ≤ 1 / 8` lies in full `‖w‖ ≤ 1` `b_B m`. -/
lemma extra05E_04C1_meridianLift_unit_mem_bB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (m : Qv.Q.S.κ) {β : ℝ} (hβ : |β| ≤ 1 / 8) :
    extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-Real.cos β, Real.sin β]) ∈
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  let w_att : Euc 2 := WithLp.toLp 2 ![(0 : ℝ), -8 * β]
  have hw_att : ‖w_att‖ ≤ 1 := by
    have hsq : ‖w_att‖ ^ 2 = (-8 * β) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [w_att, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs, sq_abs]
    have hab : |-8 * β| ≤ 1 := by
      rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hβ]
    have h2 : (-8 * β) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [hab, abs_nonneg (-8 * β)]
    nlinarith only [hsq, h2, norm_nonneg w_att]
  let p_att : attachingRegion :=
    ⟨(⟨torusAntiE0, mem_closedBall_zero_iff.mpr norm_torusAntiE0.le⟩,
      ⟨w_att, mem_closedBall_zero_iff.mpr hw_att⟩),
     mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
  refine ⟨p_att, ?_⟩
  rw [hLift.basisB_map_eq m p_att, ← swarmModelMeridianB.agrees_boundary p_att]
  unfold extra05E_04C1_meridianLift extra05E_04C1_meridianModel
  congr 1
  have hr1_eq : 1 + (-Real.cos β + Real.sin β) / 64 = 1 - (Real.cos (-β) + Real.sin (-β)) / 64 := by
    rw [Real.cos_neg, Real.sin_neg]; ring
  have hr2_eq : 1 + (-Real.cos β - Real.sin β) / 64 = 1 - (Real.cos (-β) - Real.sin (-β)) / 64 := by
    rw [Real.cos_neg, Real.sin_neg]; ring
  have hr1_pos : 0 < 1 - (Real.cos (-β) + Real.sin (-β)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (-β))).2, (abs_le.mp (Real.abs_sin_le_one (-β))).2]
  have hr2_pos : 0 < 1 - (Real.cos (-β) - Real.sin (-β)) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one (-β))).2, (abs_le.mp (Real.abs_sin_le_one (-β))).1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hr1_eq, hr2_eq]
  change swarmMeridianBExt (handleToEuc4 p_att.1) = _
  unfold swarmMeridianBExt swarmPsiShift
  dsimp only
  have hp0 : (euc4SndCLM (handleToEuc4 p_att.1)) 0 / 8 = 0 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]
  have hp1 : (euc4SndCLM (handleToEuc4 p_att.1)) 1 / 8 = -β := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att, w_att]; ring
  have hpf : euc4FstCLM (handleToEuc4 p_att.1) = torusAntiE0 := by
    simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_att]
  rw [hp0, hp1, hpf, extra05E_04C1_neg_torusAntiE0, swarmDiskShift2D_on_sphere norm_torusBaseE0]
  congr 1; apply Prod.ext
  · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    simpa [rotAngle2D_zero] using (swarmAngleShift2D_smul_rotBase hr1_pos 0).symm
  · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    exact (swarmAngleShift2D_smul_pos hr2_pos torusBaseE0).symm

/-- Every point `(-1 - y, y)` with `0 ≤ y ≤ 9` lies in `v0ModelOuterSlab`, hence its lift lies in
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ⊆ SwarmV5.swarmRound2ExactDualCore Qv m M_B`. -/
lemma extra05E_04C1_meridianLift_slab_mem_exactNeckAndSlab
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (m : Qv.Q.S.κ)
    {y : ℝ} (hy0 : 0 ≤ y) (hy9 : y ≤ 9) :
    extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-1 - y, y]) ∈
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  let s : ℝ := 1 - 2 * y / 63
  have hs_lo : (5 / 7 : ℝ) ≤ s := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
  let u_s : Euc 2 := s • torusAntiE0
  have hu_norm : ‖u_s‖ = s := by
    dsimp only [u_s]; rw [norm_smul, Real.norm_of_nonneg hs_pos.le, norm_torusAntiE0, mul_one]
  let p_s : StandardHandle :=
    (⟨u_s, mem_closedBall_zero_iff.mpr (hu_norm.le.trans hs_le1)⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  right
  refine ⟨swarmModelMeridianB.framing p_s, ⟨p_s, ⟨by change (1 / 2 : ℝ) ≤ ‖u_s‖; rw [hu_norm]; linarith, rfl⟩, rfl⟩, ?_⟩
  unfold extra05E_04C1_meridianLift extra05E_04C1_meridianModel
  congr 1
  change swarmMeridianBExt (handleToEuc4 p_s) = _
  unfold swarmMeridianBExt swarmPsiShift
  dsimp only
  have hp0 : (euc4SndCLM (handleToEuc4 p_s)) 0 / 8 = 0 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  have hp1 : (euc4SndCLM (handleToEuc4 p_s)) 1 / 8 = 0 := by
    simp [handleToEuc4, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  have hpf : euc4FstCLM (handleToEuc4 p_s) = u_s := by
    simp [handleToEuc4, euc4FstCLM, euc4ToEuc2Prod_euc2ProdToEuc4, p_s]
  have hneg_u : -u_s = s • torusBaseE0 := by
    dsimp only [u_s]; rw [← smul_neg, extra05E_04C1_neg_torusAntiE0]
  have hnorm_neg_u : ‖-u_s‖ = s := by rw [norm_neg, hu_norm]
  have hsq_half : (1 / 2 : ℝ) ≤ ‖-u_s‖ ^ 2 := by rw [hnorm_neg_u]; nlinarith
  have hdisk_eq : swarmDiskShift2D (-u_s) = s • swarmAngleShift2D torusBaseE0 := by
    unfold swarmDiskShift2D
    have hne : -u_s ≠ 0 := norm_pos_iff.mp (hnorm_neg_u.symm ▸ hs_pos)
    rw [ite_eq_right (fun h => (hne h).elim), swarmDiskCutoff_one_of_ge hsq_half, one_mul, hneg_u]
    have hrat : (s • torusBaseE0) 1 / ‖s • torusBaseE0‖ = 0 := by
      simp [torusBaseE0]
    rw [hrat, mul_zero, sub_zero]
    have hrot : rotAngle2D (1 / 16 : ℝ) (s • torusBaseE0) = s • rotAngle2D (1 / 16 : ℝ) torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0] <;> ring
    rw [hrot]
    have hsh : swarmAngleShift2D torusBaseE0 = rotAngle2D (1 / 16 : ℝ) torusBaseE0 := by
      simpa [swarmShiftAngle_zero, rotAngle2D_zero, one_smul] using swarmAngleShift2D_smul_rotBase zero_lt_one 0
    rw [hsh]
  rw [hp0, hp1, hpf, hdisk_eq, Real.cos_zero, Real.sin_zero]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero]
  have hr1 : 1 + (-1 - y + y) / 64 = (63 / 64 : ℝ) := by ring
  have hr2 : 1 + (-1 - y - y) / 64 = (63 / 64 : ℝ) * s := by dsimp only [s]; ring
  have hr2_pos : 0 < (63 / 64 : ℝ) * s := by positivity
  rw [hr1, hr2]
  congr 1; apply Prod.ext
  · simp only [euc4FstCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    have h63 : (1 : ℝ) - 1 / 64 = 63 / 64 := by norm_num
    rw [h63]
    simpa [rotAngle2D_zero] using (swarmAngleShift2D_smul_rotBase (by norm_num : (0 : ℝ) < 63 / 64) 0).symm
  · simp only [euc4SndCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      euc4ToEuc2Prod_euc2ProdToEuc4]
    have h63 : (1 : ℝ) - 1 / 64 = 63 / 64 := by norm_num
    rw [h63, smul_smul]
    exact (swarmAngleShift2D_smul_pos hr2_pos torusBaseE0).symm

/-- Every point on the horizontal chord `(x, sin α)` with `|x| ≤ cos α` lies in the Stage-1
`.parallelTorus` torus `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
lemma extra05E_04C1_meridianLift_chord_mem_stage1ParTorus
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {x : ℝ} (hx : |x| ≤ Real.cos α) :
    extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![x, Real.sin α]) ∈
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi], by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
  have hExt_k := hExt k j; rw [hk] at hExt_k
  obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hExt_k
  let v₀ : ℝ := x / Real.cos α
  have hv₀_abs : |v₀| ≤ 1 := by
    dsimp only [v₀]; rw [abs_div, abs_of_pos hcos_pos, div_le_one hcos_pos]; exact hx
  let v_in : Euc 2 := WithLp.toLp 2 ![v₀, (0 : ℝ)]
  have hv_norm : ‖v_in‖ ≤ 1 := by
    have hsq : ‖v_in‖ ^ 2 = v₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [v_in, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.norm_eq_abs, sq_abs]
    have h1 : v₀ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg v₀]
    nlinarith [norm_nonneg v_in]
  have hQ_gt : (7 / 16 : ℝ) ^ 2 < ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2 := by
    have h4 : ‖torusAntiE0 - torusBaseE0‖ ^ 2 = 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [torusAntiE0, torusBaseE0]; norm_num
    rw [h4]; norm_num
  let z : Euc4 := torusThickMap torusAntiE0 torusAntiE0 v_in
  have hz_mod : z ∈ modelPuncturedTorus4D := by
    refine ⟨((⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩,
              ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩),
             ⟨v_in, mem_closedBall_zero_iff.mpr hv_norm⟩), ⟨?_, trivial⟩, rfl⟩
    change (1 / 16 : ℝ) ≤ ‖torusAntiE0 - torusBaseE0‖ ^ 2 + ‖torusAntiE0 - torusBaseE0‖ ^ 2
    nlinarith only [hQ_gt]
  refine ⟨z, hz_mod, ?_⟩
  have hEq_lift := (hEq_ext ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩
    ⟨torusAntiE0, mem_sphere_zero_iff_norm.mpr norm_torusAntiE0⟩ v_in hQ_gt (by linarith)).2
  change (S1.t k).torusMap j z = _ at hEq_lift
  rw [hEq_lift]
  change (Qv.Q.cornerChart m).chart.scaledEmbed
    (swarmParTorusMap sgnV1 α ρ (torusThickMap torusAntiE0 torusAntiE0 v_in)) = _
  unfold extra05E_04C1_meridianLift extra05E_04C1_meridianModel
  congr 1
  have hvf_eq : swarmParFlipV1 sgnV1 v_in = v_in := by
    ext i; fin_cases i
    · exact swarmParFlipV1_apply0 sgnV1 v_in
    · change (swarmParFlipV1 sgnV1 v_in) 1 = v_in 1
      rw [swarmParFlipV1_apply1]; split_ifs <;> simp [v_in]
  have hvn_eq : normalStripMap α ρ v_in = WithLp.toLp 2 ![x, Real.sin α] := by
    have hsd0 : stripDeriv 0 = 1 := by rw [stripDeriv_eq_arcsin_deriv (by simp)]; norm_num
    have hsa0 : stripAngle 0 = 0 := stripAngle_zero
    ext i; fin_cases i
    · change v_in 0 * Real.cos (α + ρ * stripAngle (v_in 1)) * stripDeriv (v_in 1) = x
      have hv1 : v_in 1 = 0 := rfl
      have hv0 : v_in 0 = x / Real.cos α := rfl
      rw [hv0, hv1, hsa0, hsd0, mul_zero, add_zero, mul_one, div_mul_cancel₀ _ hcos_pos.ne']
    · change Real.sin (α + ρ * stripAngle (v_in 1)) = Real.sin α
      have hv1 : v_in 1 = 0 := rfl
      rw [hv1, hsa0, mul_zero, add_zero]
  have hanti_fix (lam : ℝ) :
      swarmNarrowPinchMap lam (swarmPuncDiskDiffeo2D.toEquiv torusAntiE0) = torusAntiE0 := by
    have h0 : torusAntiE0 = rotAngle2D 0 torusAntiE0 := (rotAngle2D_zero _).symm
    rw [h0, swarmPuncDiskDiffeo2D_eq_id_near_anti (by norm_num),
      swarmNarrowPinchMap_rotAntiE0 lam (by norm_num), mul_zero, rotAngle2D_zero]
  have hv0_lt : |v_in 0| < 2 := by change |v₀| < 2; linarith
  have hv1_lt : |v_in 1| < 2 := by change |(0 : ℝ)| < 2; norm_num
  have hinv_in := torusThickInv_leftInverse_open norm_torusAntiE0 norm_torusAntiE0 hv0_lt hv1_lt
  have hinv_pre := torusThickInv_leftInverse_open
    (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0])
    (by rw [norm_swarmPuncDiskDiffeo2D, norm_torusAntiE0])
    hv0_lt hv1_lt
  have hstrip : swarmParStrip4D sgnV1 α ρ (torusThickMap torusAntiE0 torusAntiE0 v_in) =
      torusThickMap torusAntiE0 torusAntiE0 (WithLp.toLp 2 ![x, Real.sin α]) := by
    unfold swarmParStrip4D swarmNarrowStrip4D swarmParPreMap
    rw [hinv_in.1, hinv_in.2.1, hinv_in.2.2.1, hvf_eq, hinv_pre.1, hinv_pre.2.1, hinv_pre.2.2.1]
    dsimp only; rw [hanti_fix, hanti_fix, hvn_eq]
  unfold swarmParTorusMap
  rw [hstrip]
  have hx_lt2 : |(WithLp.toLp 2 ![x, Real.sin α] : Euc 2) 0| < 2 := by
    simp only [Matrix.cons_val_zero]; linarith [Real.cos_le_one α]
  have hy_lt2 : |(WithLp.toLp 2 ![x, Real.sin α] : Euc 2) 1| < 2 := by
    simp only [Matrix.cons_val_one]; exact (Real.abs_sin_le_one α).trans_lt (by norm_num)
  rw [a4CliffordTwist_torusThickMap norm_torusAntiE0 norm_torusAntiE0 hx_lt2 hy_lt2,
    extra05E_04C1_neg_torusAntiE0]

/-- **Obstruction 16B — Part 1 (`extra05E_04C1_obstruction16B_bridge_in_bB`)**:
The connecting bridge `β ↦ extra05E_04C1_meridianLift Qv m (-cos β, sin β)` (`β ∈ [0, α]`)
lies 100% inside full `‖w‖ ≤ 1` `b_B m`, with lower endpoint `β = 0` inside
`SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` and upper endpoint `β = α` inside the Stage-1
`.parallelTorus` torus `T_1 = (S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
theorem extra05E_04C1_obstruction16B_bridge_in_bB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB) :
    (∀ β ∈ Set.Icc (0 : ℝ) α,
      extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-Real.cos β, Real.sin β]) ∈
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map) ∧
    extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-Real.cos 0, Real.sin 0]) ∈
      SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m ∧
    extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-Real.cos α, Real.sin α]) ∈
      (S1.t k).torusMap j '' modelPuncturedTorus4D := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  refine ⟨fun β hβ => extra05E_04C1_meridianLift_unit_mem_bB Qv hLift m
      (by rw [abs_of_nonneg hβ.1]; linarith only [hβ.2, hα200]), ?_, ?_⟩
  · have hEq : (WithLp.toLp 2 ![-Real.cos 0, Real.sin 0] : Euc 2) = WithLp.toLp 2 ![-1 - 0, (0 : ℝ)] := by
      ext i; fin_cases i <;> simp
    rw [hEq]
    exact extra05E_04C1_meridianLift_slab_mem_exactNeckAndSlab Qv m le_rfl (by norm_num)
  · refine extra05E_04C1_meridianLift_chord_mem_stage1ParTorus Qv hLift S1 hExt hk ?_
    rw [abs_neg, abs_of_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi], by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩)]

/-- **Obstruction 16B — Part 2 (`extra05E_04C1_obstruction16B_1d_detour_blocked`)**:
Any continuous `-w₂` (or `+w₂`) angular detour `β : ℝ → ℝ` on `[0, 1]` deforming the lower
Case-B crossing from `β 0 ∈ (0, α)` (between `M_B` at `w₂ = 0` and `T_1` at `w₂ = -8α`) to ANY
full-`b_B`-cleared target `|β 1| > 1 / 8` (`|w₂| > 1`) collides with `T_1` (for a `-w₂` detour
`β 1 > 1 / 8`) or `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m` (for a `+w₂` detour `β 1 < -1 / 8`). -/
theorem extra05E_04C1_obstruction16B_1d_detour_blocked
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {β : ℝ → ℝ} (hβ_cont : ContinuousOn β (Set.Icc 0 1))
    (hβ0 : β 0 ∈ Set.Ioo (0 : ℝ) α) (hβ1 : 1 / 8 < |β 1|) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      extra05E_04C1_meridianLift Qv m (WithLp.toLp 2 ![-Real.cos (β s), Real.sin (β s)]) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
          SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  obtain ⟨_, hM0, hP1⟩ := extra05E_04C1_obstruction16B_bridge_in_bB Qv hLift S1 hKind hExt hk
  rcases lt_or_gt_of_ne (show β 1 ≠ 0 from fun h => by rw [h, abs_zero] at hβ1; norm_num at hβ1) with hneg | hpos
  · have hβ1_lt : β 1 < -(1 / 8 : ℝ) := by rw [abs_of_neg hneg] at hβ1; linarith
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hβ_cont
      ⟨by linarith only [hβ1_lt], hβ0.1.le⟩
    exact ⟨s, hs, Or.inr (hs0.symm ▸ hM0)⟩
  · have hβ1_gt : (1 / 8 : ℝ) < β 1 := by rw [abs_of_pos hpos] at hβ1; exact hβ1
    obtain ⟨s, hs, hsα⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hβ_cont
      ⟨hβ0.2.le, by linarith only [hα200, hβ1_gt]⟩
    exact ⟨s, hs, Or.inl (hsα.symm ▸ hP1)⟩

/-- **Obstruction 16B — Part 3 (`extra05E_04C1_obstruction16B_2d_meridian_detour_blocked`)**:
Even an **arbitrary continuous 2D meridian deformation** `γ : ℝ → Euc 2` on `[0, 1]` inside
`Qv.Q.cornerChart m` (keeping `γ t 0 < 0` on `(0, 1]` and `γ t 0 - γ t 1 ≥ -19`, i.e., `r₂ ≥ 45/64`,
covering `|vn₁| ≤ 9`, `72×` wider than `b_B m`) that starts in the sealed lower-left region
`extra05E_04C1_sealedRegion α` (below `T_1` inside the unit disk) and exits it (e.g. above `T_1`
or at any `-w₂` detour `y > sin(1/8)`) MUST collide at some `t₀ ∈ [0, 1]` with:
`T_1` OR full `‖w‖ ≤ 1` `b_B m` OR `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`! -/
theorem extra05E_04C1_obstruction16B_2d_meridian_detour_blocked
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1 / 16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1 / 32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB)
    {γ : ℝ → Euc 2} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ0 : γ 0 ∈ extra05E_04C1_sealedRegion α)
    (hγ1 : γ 1 ∉ extra05E_04C1_sealedRegion α)
    (hγ_left : ∀ t ∈ Set.Ioc (0 : ℝ) 1, γ t 0 < 0)
    (hγ_col : ∀ t ∈ Set.Icc (0 : ℝ) 1, (-19 : ℝ) ≤ γ t 0 - γ t 1) :
    ∃ t₀ ∈ Set.Icc (0 : ℝ) 1,
      extra05E_04C1_meridianLift Qv m (γ t₀) ∈
        ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map ∪
        SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m := by
  have hKd := hKind k j; rw [hk] at hKd; obtain ⟨hα0, hα200, _, _, _⟩ := hKd
  let Ω := extra05E_04C1_sealedRegion α
  have hΩ_open : IsOpen Ω := extra05E_04C1_isOpen_sealedRegion α
  let E : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' Ωᶜ
  have hE_cl : IsClosed E :=
    hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc hΩ_open.isClosed_compl
  have hE_ne : E.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, hγ1⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1.1⟩
  let t₀ : ℝ := sInf E
  have ht₀_mem : t₀ ∈ E := hE_cl.csInf_mem hE_ne hE_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 (fun h => ht₀_mem.2 (h ▸ hγ0))
  have ht₀_Ioc : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_mem.1.2⟩
  set x : ℝ := γ t₀ 0
  set y : ℝ := γ t₀ 1
  have hx_neg : x < 0 := hγ_left t₀ ht₀_Ioc
  have hcol : (-19 : ℝ) ≤ x - y := hγ_col t₀ ht₀_mem.1
  have hnot_Ω : ¬ ((x ^ 2 + y ^ 2 < 1 ∧ y < Real.sin α) ∨ x + y < -1) := ht₀_mem.2
  have hnot1 : ¬ (x ^ 2 + y ^ 2 < 1 ∧ y < Real.sin α) := fun h => hnot_Ω (Or.inl h)
  have hxy_ge : -1 ≤ x + y := not_lt.mp fun h => hnot_Ω (Or.inr h)
  -- Since `t₀ = sInf E > 0`, every `t ∈ [0, t₀)` lies in `γ ⁻¹' Ω`, so `γ t₀ ∈ closure Ω`!
  have hcl_Ω : γ t₀ ∈ closure Ω := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hcont_at : ContinuousWithinAt γ (Set.Icc 0 1) t₀ := hγ_cont t₀ ht₀_mem.1
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨δ, hδ0, hδ⟩ := hcont_at ε hε
    let t' : ℝ := max 0 (t₀ - δ / 2)
    have ht'_lt : t' < t₀ := max_lt ht₀_pos (by linarith)
    have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans ht₀_mem.1.2⟩
    have ht'_Ω : γ t' ∈ Ω := by
      by_contra hnot
      exact not_lt_of_ge (csInf_le hE_bdd ⟨ht'_Icc, hnot⟩) ht'_lt
    refine ⟨γ t', ht'_Ω, ?_⟩
    rw [dist_comm]
    refine hδ ht'_Icc ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith only [ht'_lt])]
    have hle : t₀ - δ / 2 ≤ t' := le_max_right _ _
    linarith only [hle, hδ0]
  -- Decompose `closure Ω = closure U₁ ∪ closure U₂` into closed inequalities.
  have hcl_disj : (x ^ 2 + y ^ 2 ≤ 1 ∧ y ≤ Real.sin α) ∨ x + y ≤ -1 := by
    let C : Set (Euc 2) := {vn : Euc 2 | (vn 0 ^ 2 + vn 1 ^ 2 ≤ 1 ∧ vn 1 ≤ Real.sin α) ∨ vn 0 + vn 1 ≤ -1}
    have hp0 : Continuous (fun vn : Euc 2 => vn 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have hp1 : Continuous (fun vn : Euc 2 => vn 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    have hC_cl : IsClosed C :=
      ((isClosed_le ((hp0.pow 2).add (hp1.pow 2)) continuous_const).inter
        (isClosed_le hp1 continuous_const)).union (isClosed_le (hp0.add hp1) continuous_const)
    have hΩ_sub : Ω ⊆ C := by
      rintro vn (⟨h1, h2⟩ | h3)
      · exact Or.inl ⟨h1.le, h2.le⟩
      · exact Or.inr h3.le
    exact closure_minimal hΩ_sub hC_cl hcl_Ω
  have hγ_eq : γ t₀ = WithLp.toLp 2 ![x, y] := by ext i; fin_cases i <;> rfl
  refine ⟨t₀, ht₀_mem.1, ?_⟩
  rw [hγ_eq]
  rcases hcl_disj with ⟨hnorm_le, hy_le⟩ | hxy_le
  · -- Case 1: `x² + y² ≤ 1 ∧ y ≤ sin α ∧ ¬(x² + y² < 1 ∧ y < sin α) ∧ -1 ≤ x + y`
    by_cases hy_eq : y = Real.sin α
    · -- Subcase 1a: `y = sin α`, so `|x| ≤ cos α` → hits `T_1`!
      rw [hy_eq] at hnorm_le ⊢
      have hx_cos : |x| ≤ Real.cos α := by
        have hcs := Real.cos_sq_add_sin_sq α
        have hcos_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi], by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
        have hx2 : x ^ 2 ≤ Real.cos α ^ 2 := by nlinarith
        rw [← sq_abs] at hx2
        nlinarith [abs_nonneg x]
      exact Or.inl (Or.inl (extra05E_04C1_meridianLift_chord_mem_stage1ParTorus Qv hLift S1 hExt hk hx_cos))
    · -- Subcase 1b: `y < sin α`, so `x² + y² = 1` AND `0 ≤ y ≤ sin α` → hits full `b_B m`!
      have hy_lt : y < Real.sin α := lt_of_le_of_ne hy_le hy_eq
      have hnorm_eq : x ^ 2 + y ^ 2 = 1 := le_antisymm hnorm_le (not_lt.mp fun hlt => hnot1 ⟨hlt, hy_lt⟩)
      have hy_nn : 0 ≤ y := by
        by_contra hy_neg
        push Not at hy_neg
        -- On `x² + y² = 1` with `x < 0` and `y < 0`, `x + y = -1` fails since `(x + y)² = 1 + 2xy > 1`!
        have hxy_neg : x + y < 0 := by linarith
        have hsq : (x + y) ^ 2 > 1 := by nlinarith
        nlinarith
      let β : ℝ := Real.arcsin y
      have hsin_le1 : Real.sin α ≤ 1 := Real.sin_le_one α
      have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hsinβ : Real.sin β = y := Real.sin_arcsin hy_mem.1 hy_mem.2
      have hcosβ_nn : 0 ≤ Real.cos β := Real.cos_arcsin_nonneg y
      have hcosβ_eq : -Real.cos β = x := by
        have hcs := Real.cos_sq_add_sin_sq β
        rw [hsinβ] at hcs
        nlinarith
      have hβ_nn : 0 ≤ β := Real.arcsin_nonneg.mpr hy_nn
      have hβ_le : β ≤ α := by
        have hα_mem : α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [(abs_le.mp hα).1, Real.two_le_pi], by linarith [(abs_le.mp hα).2, Real.two_le_pi]⟩
        rw [← Real.arcsin_sin hα_mem.1 hα_mem.2]
        exact Real.arcsin_le_arcsin hy_le
      have hEq_b : (WithLp.toLp 2 ![x, y] : Euc 2) = WithLp.toLp 2 ![-Real.cos β, Real.sin β] := by
        ext i; fin_cases i <;> simp [hcosβ_eq, hsinβ]
      rw [hEq_b]
      exact Or.inl (Or.inr (extra05E_04C1_meridianLift_unit_mem_bB Qv hLift m
        (by rw [abs_of_nonneg hβ_nn]; linarith only [hβ_le, hα200])))
  · -- Case 2: `x + y = -1`, so `x = -1 - y`, `0 ≤ y ≤ 9` → hits `v0ModelOuterSlab ⊆ exactNeckAndSlab`!
    have hxy_eq : x + y = -1 := le_antisymm hxy_le hxy_ge
    have hx_eq : x = -1 - y := by linarith
    have hy_nn : 0 ≤ y := by
      by_contra hy_neg
      push Not at hy_neg
      have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [hα200, Real.two_le_pi])
      have hy_gt_neg1 : -1 < y := by linarith
      have hsq_lt : x ^ 2 + y ^ 2 < 1 := by
        rw [hx_eq]; nlinarith
      exact hnot1 ⟨hsq_lt, by linarith⟩
    have hy_le9 : y ≤ 9 := by linarith
    have hEq_s : (WithLp.toLp 2 ![x, y] : Euc 2) = WithLp.toLp 2 ![-1 - y, y] := by
      ext i; fin_cases i <;> simp [hx_eq]
    rw [hEq_s]
    exact Or.inr (extra05E_04C1_meridianLift_slab_mem_exactNeckAndSlab Qv m hy_nn hy_le9)

end Obstruction16BDetour

#print axioms extra05E_04C1_obstruction16B_bridge_in_bB
#print axioms extra05E_04C1_obstruction16B_1d_detour_blocked
#print axioms extra05E_04C1_obstruction16B_2d_meridian_detour_blocked

end Poincare4DModern.Core
