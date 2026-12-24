import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05E_04C1_Obstruction16Detour4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
An exterior meridian corridor, at fixed angular coordinates and on the
strictly positive side of the Stage-1 sheet. This establishes local
clearance, not the existence of a glued Stage-2 shell with prescribed seams.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Squared radial displacement in the twisted Clifford normal coordinates. -/
def cdxUltra25_radialSq (z : Euc4) : ℝ :=
  (32 * (‖euc4FstCLM z‖ + ‖euc4SndCLM z‖ - 2)) ^ 2 +
  (32 * (‖euc4FstCLM z‖ - ‖euc4SndCLM z‖)) ^ 2

private lemma cdxUltra25_meridian_norms {x y : ℝ}
    (h1 : 0 ≤ 1 + (x+y)/64) (h2 : 0 ≤ 1 + (x-y)/64) :
    ‖euc4FstCLM (extra05E_04C1_meridianModel (WithLp.toLp 2 ![x,y]))‖ = 1 + (x+y)/64 ∧
    ‖euc4SndCLM (extra05E_04C1_meridianModel (WithLp.toLp 2 ![x,y]))‖ = 1 + (x-y)/64 := by
  unfold extra05E_04C1_meridianModel
  rw [(swarmPsiShift_norms _).1, (swarmPsiShift_norms _).2]
  constructor
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖(1+(x+y)/64) • torusBaseE0‖ = _
    rw [norm_smul, Real.norm_of_nonneg h1, norm_torusBaseE0, mul_one]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    change ‖(1+(x-y)/64) • torusBaseE0‖ = _
    rw [norm_smul, Real.norm_of_nonneg h2, norm_torusBaseE0, mul_one]

private lemma cdxUltra25_radialSq_twisted_thick {θ φ v : Euc 2}
    (hθ : ‖θ‖ = 1) (hφ : ‖φ‖ = 1) (hv : ‖v‖ ≤ 1) :
    cdxUltra25_radialSq (swarmPsiShift (a4CliffordTwist (torusThickMap θ φ v))) ≤ 1 := by
  have hv0 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans hv
  have hv1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans hv
  rw [a4CliffordTwist_torusThickMap hθ hφ (by linarith) (by linarith)]
  unfold cdxUltra25_radialSq
  rw [(swarmPsiShift_norms _).1, (swarmPsiShift_norms _).2]
  have ha : ‖euc4FstCLM (euc2ProdToEuc4
      ((1+(v 0+v 1)/64) • (-θ), (1+(v 0-v 1)/64) • (-φ)))‖ = 1+(v 0+v 1)/64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hv0).1, (abs_le.mp hv1).1]), norm_neg, hθ, mul_one]
  have hb : ‖euc4SndCLM (euc2ProdToEuc4
      ((1+(v 0+v 1)/64) • (-θ), (1+(v 0-v 1)/64) • (-φ)))‖ = 1+(v 0-v 1)/64 := by
    change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hv0).1, (abs_le.mp hv1).2]), norm_neg, hφ, mul_one]
  rw [ha,hb]
  have hn := EuclideanSpace.norm_sq_eq v
  rw [Fin.sum_univ_two] at hn
  simp only [Real.norm_eq_abs, sq_abs] at hn
  nlinarith [norm_nonneg v]

/-- The entire original shifted Clifford punctured-torus thickening is
contained in the radial normal unit disk. Includes its base annulus. -/
theorem cdxUltra25_originalTorus_radialSq {z : Euc4}
    (hz : z ∈ swarmModelStage.toThickened.thickening) :
    cdxUltra25_radialSq z ≤ 1 := by
  rcases hz with ⟨z', hz', rfl⟩
  change z' ∈ a4ModelStage.toThickened.thickening at hz'
  rw [a4ModelStage.thickening_eq] at hz'
  rcases hz' with ⟨_, ⟨q, hq, rfl⟩, rfl⟩ | hU
  · have hq1_ge : (1/16 : ℝ) ≤ ‖(q.1 : Euc 2)‖ := by
      have h0 := hq (0 : Fin 1)
      have hc : punctureCenter 1 (0 : Fin 1) = 0 := by ext i; fin_cases i <;> simp [punctureCenter]
      have hr : punctureRadius 1 = 1/16 := by unfold punctureRadius; norm_num
      simpa [hc,hr] using h0
    let invq := EuclideanGeometry.inversion (0 : Euc2) (1/8) (q.1 : Euc 2)
    have hinv_norm : ‖invq‖ = (1/64 : ℝ) / ‖(q.1 : Euc 2)‖ := by
      dsimp only [invq]
      have h := EuclideanGeometry.dist_inversion_center (0 : Euc2) (q.1 : Euc 2) (1/8 : ℝ)
      rw [dist_zero_right, dist_zero_right, show (1/8 : ℝ)^2 = 1/64 by norm_num] at h
      exact h
    have hinv_le : ‖invq‖ ≤ 1/4 := by rw [hinv_norm, div_le_iff₀ (by linarith)]; linarith
    have hi0 : |invq 0| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 0).trans (by linarith)
    have hi1 : |invq 1| ≤ 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le invq 1).trans (by linarith)
    have hbase : a4ModelStage.baseMap (handleToEuc4 q) =
        a4CliffordTwist (torusThickMap (chordS1 (invq 0)) (chordS1 (invq 1)) q.2.1) := by
      change a4CliffordTwist (a4RawBaseMap (handleToEuc4 q)) = _
      congr 1
      have hbase0 : a4RawBaseMap (handleToEuc4 q) =
          torusChordMap (euc2ProdToEuc4
            (EuclideanGeometry.inversion (0 : Euc2) (1/8) (euc4FstCLM (handleToEuc4 q)),
              euc4SndCLM (handleToEuc4 q))) := rfl
      rw [hbase0]
      simp [torusChordMap,invq,handleToEuc4,euc4FstCLM,euc4SndCLM,euc4ToEuc2Prod_euc2ProdToEuc4]

    rw [hbase]
    exact cdxUltra25_radialSq_twisted_thick (norm_chordS1 hi0) (norm_chordS1 hi1) (mem_closedBall_zero_iff.mp q.2.2)
  · rcases mem_iUnion.mp hU with ⟨j, _, ⟨⟨⟨θ, φ⟩, v⟩, _, rfl⟩, rfl⟩
    change cdxUltra25_radialSq (swarmPsiShift (a4CliffordTwist (torusThickMap θ.1 φ.1 v.1))) ≤ 1
    exact cdxUltra25_radialSq_twisted_thick (mem_sphere_zero_iff_norm.mp θ.2)
      (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)

/-- Every point of the unmodified full Stage-1 parallel-torus model
has radial normal squared displacement at most one. -/
theorem cdxUltra25_parTorus_radialSq (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32)
    {z : Euc4} (hz : z ∈ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D) :
    cdxUltra25_radialSq z ≤ 1 := by
  rcases hz with ⟨_, ⟨θ,φ,v,hθ,hφ,hv,rfl⟩,rfl⟩
  have h := swarmParTorusMap_norms sgn hα hρ0 hρ hθ hφ hv
  let vn := normalStripMap α ρ (swarmParFlipV1 sgn v)
  change ‖euc4FstCLM (swarmParTorusMap sgn α ρ (torusThickMap θ φ v))‖ = 1+(vn 0+vn 1)/64 ∧
      ‖euc4SndCLM (swarmParTorusMap sgn α ρ (torusThickMap θ φ v))‖ = 1+(vn 0-vn 1)/64 at h
  have hvn : ‖vn‖ ≤ 1 := normalStripMap_maps_closedD2 hα hρ0 hρ (by rw [norm_swarmParFlipV1]; exact hv)
  unfold cdxUltra25_radialSq
  rw [h.1,h.2]
  have hn := EuclideanSpace.norm_sq_eq vn
  rw [Fin.sum_univ_two] at hn
  simp only [Real.norm_eq_abs,sq_abs] at hn
  nlinarith [norm_nonneg vn]

/-- An exterior normal corridor with simultaneous clearance of the fixed neck and slab. -/
theorem cdxUltra25_outside_meridian_model_general (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32)
    {x y : ℝ} (hx : -1 ≤ x) (hx0 : x ≤ 0) (hy : 0 < y) (hy1 : y ≤ 1)
    (hRadSq : 1 < x^2+y^2) (hdiff : x-y < -1) :
    let z := extra05E_04C1_meridianModel (WithLp.toLp 2 ![x,y])
    z ∈ Metric.ball (0 : Euc4) 2 ∧
    z ∉ swarmModelStage.toThickened.thickening ∧
    z ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧
    z ∉ v0ModelNeckAndSlab ∧ z ∉ Set.range swarmModelMeridianA.framing := by
  intro z
  have hns := cdxUltra25_meridian_norms (x := x) (y := y) (by linarith) (by linarith)
  change ‖euc4FstCLM z‖ = 1+(x+y)/64 ∧ ‖euc4SndCLM z‖ = 1+(x-y)/64 at hns
  have hRad : cdxUltra25_radialSq z > 1 := by
    unfold cdxUltra25_radialSq
    rw [hns.1,hns.2]
    nlinarith
  refine ⟨?_, fun h => (not_le_of_gt hRad) (cdxUltra25_originalTorus_radialSq h),
    fun h => (not_le_of_gt hRad) (cdxUltra25_parTorus_radialSq sgn hα hρ0 hρ h), ?_, ?_⟩
  · rw [mem_ball_zero_iff]
    have hn := v0_euc4_norm_sq_split z
    rw [hns.1,hns.2] at hn
    nlinarith [norm_nonneg z, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx0), mul_nonneg hy.le (sub_nonneg.mpr hy1)]
  · rintro (⟨u,hu,huEq⟩ | ⟨p,hp,hpEq⟩)
    · have h := (v0ModelExactNeck_fst_snd hu).2.2
      change swarmBlendNeckShifted (1/16) (u.1,0) = z at huEq
      rw [huEq] at h
      linarith [h.1,h.2.1,hns.2]
    · have hfst : ‖euc4FstCLM (swarmModelMeridianB.framing p)‖ = 63/64 := by
        change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ = _
        unfold swarmMeridianBExt
        simp only [handleToEuc4,euc4FstCLM,euc4SndCLM,ContinuousLinearMap.coe_mk',
          LinearMap.coe_mk,AddHom.coe_mk,euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hp.2,zero_div,Real.cos_zero,Real.sin_zero,norm_smul,norm_rotAngle2D,norm_torusBaseE0,mul_one]
        norm_num
      rw [hpEq] at hfst
      linarith [hns.1]
  · rintro ⟨p, hp⟩
    have h := swarmModelMeridianA_snd_norm_gt_one p
    rw [hp] at h
    change 1 < ‖euc4SndCLM z‖ at h
    linarith [hns.2]


/-- A nonempty explicit exterior meridian corridor, including points with
second radial coordinate beyond the full attaching-disc angular budget.
The positive parameter can start arbitrarily close to zero, but it is
not the image of the unmodified pinched shell's inward crossing. -/
theorem cdxUltra25_outside_meridian_model (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32)
    {y : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) :
    let z := extra05E_04C1_meridianModel (WithLp.toLp 2 ![(-1 : ℝ),y])
    z ∈ Metric.ball (0 : Euc4) 2 ∧
    z ∉ swarmModelStage.toThickened.thickening ∧
    z ∉ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D ∧
    z ∉ v0ModelNeckAndSlab ∧ z ∉ Set.range swarmModelMeridianA.framing := by
  exact cdxUltra25_outside_meridian_model_general sgn hα hρ0 hρ
    (x := -1) (y := y) (by norm_num) (by norm_num) hy hy1
    (by nlinarith [sq_pos_of_pos hy]) (by linarith)

/-- The visible exterior corridor in the fixed meridian plane. Its start
has second radial coordinate 1/16 and its endpoint 1/4. -/
def cdxUltra25_exteriorPath (t : ℝ) : Euc2 :=
  WithLp.toLp 2 ![(-1 : ℝ), 1/16 + (3/16)*t]

theorem cdxUltra25_exteriorPath_props {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1/16) :
    Continuous cdxUltra25_exteriorPath ∧
    (∀ t ∈ Icc (0:ℝ) 1, cdxUltra25_exteriorPath t ∉ extra05E_04C1_sealedRegion α) ∧
    Real.sin α ≤ cdxUltra25_exteriorPath 0 1 ∧
    Real.sin (1/8) < cdxUltra25_exteriorPath 1 1 := by
  refine ⟨?_,?_,?_,?_⟩
  · change Continuous (fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(-1:ℝ),1/16+(3/16)*t])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul continuous_id)
  · intro t ht
    change ¬ (((-1:ℝ)^2+(1/16+(3/16)*t)^2 < 1 ∧ _) ∨ -1+(1/16+(3/16)*t) < -1)
    push Not
    exact ⟨fun h => False.elim (by nlinarith [sq_nonneg (1/16+(3/16)*t)]), by linarith [ht.1]⟩
  · change Real.sin α ≤ 1/16 + (3/16)*0
    simpa using (Real.sin_le hα0).trans hα
  · change Real.sin (1/8) < 1/16 + (3/16)*1
    exact (Real.sin_le (by norm_num)).trans_lt (by norm_num)

/-- Straight exterior meridian path departing the fixed Stage-1/full-B
common seam at its leftmost radial direction. Only the initial seam
point is on the original torus. -/
def cdxUltra25_seamPath (α t : ℝ) : Euc2 :=
  WithLp.toLp 2 ![-((1-t)*Real.cos α + t), (1-t)*Real.sin α+t/4]

theorem cdxUltra25_seamPath_props {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 1/16) :
    cdxUltra25_seamPath α 0 = WithLp.toLp 2 ![-Real.cos α, Real.sin α] ∧
    cdxUltra25_seamPath α 1 = WithLp.toLp 2 ![(-1:ℝ),1/4] ∧
    Continuous (cdxUltra25_seamPath α) ∧
    (∀ t ∈ Ioc (0:ℝ) 1,
      let v := cdxUltra25_seamPath α t;
      -1 ≤ v 0 ∧ v 0 ≤ 0 ∧ 0 < v 1 ∧ v 1 ≤ 1 ∧
      1 < v 0 ^2+v 1 ^2 ∧ v 0-v 1 < -1 ∧
      v ∉ extra05E_04C1_sealedRegion α) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext j; fin_cases j <;> simp [cdxUltra25_seamPath]
  · ext j; fin_cases j <;> simp [cdxUltra25_seamPath]
  · change Continuous (fun t : ℝ => (EuclideanSpace.equiv (Fin 2) ℝ).symm
      ![-((1-t)*Real.cos α+t),(1-t)*Real.sin α+t/4])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun j => ?_)
    fin_cases j
    · exact (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id).neg
    · exact (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.div_const 4))
  · intro t ht v
    have hp := Real.pi_gt_three
    have hcos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hcosle := Real.cos_le_one α
    have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
    have hsinle : Real.sin α ≤ 1/16 := (Real.sin_le hα0.le).trans hα
    have hcs := Real.cos_sq_add_sin_sq α
    have hcs_gt : 1 < Real.cos α + Real.sin α := by
      have hprod := mul_pos hcos hsin
      nlinarith
    let x := -((1-t)*Real.cos α+t)
    let y := (1-t)*Real.sin α+t/4
    change -1 ≤ x ∧ x ≤ 0 ∧ 0 < y ∧ y ≤ 1 ∧
      1 < x^2+y^2 ∧ x-y < -1 ∧
        ¬ ((x^2+y^2 < 1 ∧ y < Real.sin α) ∨ x+y < -1)
    have hxlo : -1 ≤ x := by dsimp [x]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hcosle)]
    have hxhi : x ≤ -Real.cos α := by dsimp [x]; nlinarith [mul_nonneg ht.1.le (sub_nonneg.mpr hcosle)]
    have hylo : Real.sin α < y := by dsimp [y]; nlinarith [mul_pos ht.1 (show 0 < 1/4 - Real.sin α by linarith)]
    have hyhi : y ≤ 1/4 := by dsimp [y]; nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (show 0 ≤ 1/4 - Real.sin α by linarith)]
    have hR : 1 < x^2+y^2 := by
      have hx2 := mul_nonneg (show 0 ≤ -x-Real.cos α by linarith) (show 0 ≤ -x+Real.cos α by linarith)
      have hy2 := mul_pos (show 0 < y-Real.sin α by linarith) (show 0 < y+Real.sin α by linarith)
      nlinarith
    exact ⟨hxlo,by linarith,by linarith,by linarith,hR,by linarith,
      fun h => h.elim (fun h => (not_lt_of_gt hR) h.1) (fun h => by linarith)⟩

section Lift

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- Every point of the entire lifted exterior corridor stays in the
corner chart within both frozen control radii. The corridor avoids all
original tori and all full B attaching regions, the full parallel torus
model, and the fixed neck/slab in its own chart. This assertion does not
give an attachment-compatible shell, nor clearance of pushed cores or
arbitrary foreign Stage-1 neck pieces. -/
theorem cdxUltra25_outside_meridian_lift
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    let A := extra05E_04C1_meridianLift Qv m '' (cdxUltra25_exteriorPath '' Icc 0 1)
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  intro A
  let C := (Qv.Q.cornerChart m).chart
  have hModel (t : ℝ) (ht : t ∈ Icc 0 1) :=
    cdxUltra25_outside_meridian_model sgn hα hρ0 hρ
      (y := 1/16+(3/16)*t) (by linarith [ht.1]) (by linarith [ht.2])
  have hBall4 {z : Euc4} (hz : z ∈ Metric.ball (0:Euc4) 2) :
      z ∈ Metric.closedBall (0:Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hz)
  have hA_sub : A ⊆ C.imgBall := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact C.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_,hBall4 (hModel t ht).1,rfl⟩
  refine ⟨(hasControlDiameter_mono_radius (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill))
    (Qv.Q.cornerChart m).imgBall_small).mono hA_sub,
    (hasControlDiameter_mono_radius (SwarmV5.swarmGuide_twoRound_piece_le_pieceRadius η_fill)
      (Qv.Q.cornerChart m).imgBall_small).mono hA_sub,?_,?_,?_,?_⟩
  · intro n
    rw [hLift.body_thickening_eq n, Set.disjoint_left]
    rintro x hx ⟨w,hw,hweq⟩
    by_cases hnm : n = m
    · subst n
      rcases hx with ⟨_,⟨t,ht,rfl⟩,rfl⟩
      change C.scaledEmbed w = C.scaledEmbed (extra05E_04C1_meridianModel (cdxUltra25_exteriorPath t)) at hweq
      have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hBall4 (swarmModelStage_thickening_subset_ball2 hw)) (hBall4 (hModel t ht).1) hweq
      exact (hModel t ht).2.1 (heq ▸ hw)
    · have hwchart : x ∈ (Qv.Q.cornerChart n).chart.imgBall :=
        (Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w,hBall4 (swarmModelStage_thickening_subset_ball2 hw),hweq⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx) hwchart
  · intro n
    rw [Set.disjoint_left]
    intro x hx hb
    have hbdy : x ∈ (Qv.Q.transverseSurface n).body.thickening :=
      (Qv.Q.transverseSurface n).body.basisB_subset _ hb
    have hbody := hLift.body_thickening_eq n
    rw [hbody] at hbdy
    obtain ⟨w,hw,hweq⟩ := hbdy
    by_cases hnm : n = m
    · subst n
      rcases hx with ⟨_,⟨t,ht,rfl⟩,rfl⟩
      change C.scaledEmbed w = C.scaledEmbed (extra05E_04C1_meridianModel (cdxUltra25_exteriorPath t)) at hweq
      have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hBall4 (swarmModelStage_thickening_subset_ball2 hw)) (hBall4 (hModel t ht).1) hweq
      exact (hModel t ht).2.1 (heq ▸ hw)
    · have hwchart : x ∈ (Qv.Q.cornerChart n).chart.imgBall :=
        (Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w,hBall4 (swarmModelStage_thickening_subset_ball2 hw),hweq⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx) hwchart
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩ ⟨w,hw,hweq⟩
    change C.scaledEmbed (swarmParTorusMap sgn α ρ w) =
      C.scaledEmbed (extra05E_04C1_meridianModel (cdxUltra25_exteriorPath t)) at hweq
    have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hBall4 (swarmParTorusMap_mem_ball2 sgn hα hρ0 hρ hw)) (hBall4 (hModel t ht).1) hweq
    exact (hModel t ht).2.2.1 ⟨w,hw,heq⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩ hx
    have hx' : C.scaledEmbed (extra05E_04C1_meridianModel (cdxUltra25_exteriorPath t)) ∈ C.scaledEmbed '' v0ModelNeckAndSlab := by
      rcases hx with ⟨u,hu,heq⟩ | ⟨z,hz,heq⟩
      · exact ⟨_,Or.inl ⟨u,hu,rfl⟩,heq⟩
      · exact ⟨z,Or.inr hz,heq⟩
    obtain ⟨z,hz,hzeq⟩ := hx'
    have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hBall4 (v0ModelNeckAndSlab_subset_ball2 hz)) (hBall4 (hModel t ht).1) hzeq
    exact (hModel t ht).2.2.2.1 (heq ▸ hz)

/-- Every positive-time point of the lifted departure from the actual seam stays in the
corner chart within both frozen control radii. The corridor avoids all
original tori and all full B attaching regions, the full parallel torus
model, and the fixed neck/slab in its own chart. This assertion does not
give an attachment-compatible shell, nor clearance of pushed cores or
arbitrary foreign Stage-1 neck pieces. -/
theorem cdxUltra25_outside_seam_lift
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (m : Qv.Q.S.κ) (sgn : Bool) {α ρ : ℝ}
    (hα0 : 0 < α) (hα : |α| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    let A := extra05E_04C1_meridianLift Qv m '' (cdxUltra25_seamPath α '' Ioc 0 1)
    HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) A ∧
    HasControlDiameter r (SwarmV5.swarmGuidePieceRadius η_fill) A ∧
    (∀ n, Disjoint A (Qv.Q.transverseSurface n).body.thickening) ∧
    (∀ n, Disjoint A (Set.range (preparedCapBoundary (Qv.Q.transverseSurface n) (extra05_capBIdx Qv n)).map)) ∧
    Disjoint A ((SwarmV5.swarmLiftParTorus Qv hLift m sgn hα hρ0 hρ).torusMap '' swarmFullThickTorus4D) ∧
    Disjoint A (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
  intro A
  let C := (Qv.Q.cornerChart m).chart
  have hModel (t : ℝ) (ht : t ∈ Ioc 0 1) :=
    let h := (cdxUltra25_seamPath_props hα0 (abs_le.mp hα).2).2.2.2 t ht
    cdxUltra25_outside_meridian_model_general sgn hα hρ0 hρ
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
  have hBall4 {z : Euc4} (hz : z ∈ Metric.ball (0:Euc4) 2) :
      z ∈ Metric.closedBall (0:Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2:ℝ) ≤ 4) hz)
  have hA_sub : A ⊆ C.imgBall := by
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact C.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le
      ⟨_,hBall4 (hModel t ht).1,rfl⟩
  refine ⟨(hasControlDiameter_mono_radius (stage4PieceRadius_le_fill (stage4TwoRoundEta_v4 η_fill))
    (Qv.Q.cornerChart m).imgBall_small).mono hA_sub,
    (hasControlDiameter_mono_radius (SwarmV5.swarmGuide_twoRound_piece_le_pieceRadius η_fill)
      (Qv.Q.cornerChart m).imgBall_small).mono hA_sub,?_,?_,?_,?_⟩
  · intro n
    rw [hLift.body_thickening_eq n, Set.disjoint_left]
    rintro x hx ⟨w,hw,hweq⟩
    by_cases hnm : n = m
    · subst n
      rcases hx with ⟨_,⟨t,ht,rfl⟩,rfl⟩
      change C.scaledEmbed w = C.scaledEmbed (extra05E_04C1_meridianModel ((cdxUltra25_seamPath α t))) at hweq
      have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hBall4 (swarmModelStage_thickening_subset_ball2 hw)) (hBall4 (hModel t ht).1) hweq
      exact (hModel t ht).2.1 (heq ▸ hw)
    · have hwchart : x ∈ (Qv.Q.cornerChart n).chart.imgBall :=
        (Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w,hBall4 (swarmModelStage_thickening_subset_ball2 hw),hweq⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx) hwchart
  · intro n
    rw [Set.disjoint_left]
    intro x hx hb
    have hbdy : x ∈ (Qv.Q.transverseSurface n).body.thickening :=
      (Qv.Q.transverseSurface n).body.basisB_subset _ hb
    have hbody := hLift.body_thickening_eq n
    rw [hbody] at hbdy
    obtain ⟨w,hw,hweq⟩ := hbdy
    by_cases hnm : n = m
    · subst n
      rcases hx with ⟨_,⟨t,ht,rfl⟩,rfl⟩
      change C.scaledEmbed w = C.scaledEmbed (extra05E_04C1_meridianModel ((cdxUltra25_seamPath α t))) at hweq
      have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
        (hBall4 (swarmModelStage_thickening_subset_ball2 hw)) (hBall4 (hModel t ht).1) hweq
      exact (hModel t ht).2.1 (heq ▸ hw)
    · have hwchart : x ∈ (Qv.Q.cornerChart n).chart.imgBall :=
        (Qv.Q.cornerChart n).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart n).scale_four.le
          ⟨w,hBall4 (swarmModelStage_thickening_subset_ball2 hw),hweq⟩
      exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hnm)) (hA_sub hx) hwchart
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩ ⟨w,hw,hweq⟩
    change C.scaledEmbed (swarmParTorusMap sgn α ρ w) =
      C.scaledEmbed (extra05E_04C1_meridianModel ((cdxUltra25_seamPath α t))) at hweq
    have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hBall4 (swarmParTorusMap_mem_ball2 sgn hα hρ0 hρ hw)) (hBall4 (hModel t ht).1) hweq
    exact (hModel t ht).2.2.1 ⟨w,hw,heq⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩ hx
    have hx' : C.scaledEmbed (extra05E_04C1_meridianModel ((cdxUltra25_seamPath α t))) ∈ C.scaledEmbed '' v0ModelNeckAndSlab := by
      rcases hx with ⟨u,hu,heq⟩ | ⟨z,hz,heq⟩
      · exact ⟨_,Or.inl ⟨u,hu,rfl⟩,heq⟩
      · exact ⟨z,Or.inr hz,heq⟩
    obtain ⟨z,hz,hzeq⟩ := hx'
    have heq := C.scaledEmbed_injOn (Qv.Q.cornerChart m).scale_four.le
      (hBall4 (v0ModelNeckAndSlab_subset_ball2 hz)) (hBall4 (hModel t ht).1) hzeq
    exact (hModel t ht).2.2.2.1 (heq ▸ hz)


/-- The starting point of the new exterior route is the actual common
boundary point of Stage-1 and the full original B attaching region. -/
theorem cdxUltra25_seamPath_start_common
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    {m : Qv.Q.S.κ} {sgn : Bool} {α ρ : ℝ}
    {hα : |α| ≤ 1/16} {hρ0 : 0 < ρ} {hρ : ρ ≤ 1/32} {hA hB}
    (hk : S1.kind k j = .parallelTorus m sgn α ρ hα hρ0 hρ hA hB) :
    extra05E_04C1_meridianLift Qv m (cdxUltra25_seamPath α 0) ∈
      ((S1.t k).torusMap j '' modelPuncturedTorus4D) ∩
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map := by
  have hkd := hKind k j
  rw [hk] at hkd
  have hα0 := hkd.1
  rw [(cdxUltra25_seamPath_props hα0 (abs_le.mp hα).2).1]
  have h := extra05E_04C1_obstruction16B_bridge_in_bB Qv hLift S1 hKind hExt hk
  exact ⟨h.2.2, h.1 α ⟨hα0.le,le_rfl⟩⟩

end Lift

#print axioms cdxUltra25_outside_meridian_model_general
#print axioms cdxUltra25_seamPath_props
#print axioms cdxUltra25_seamPath_start_common
#print axioms cdxUltra25_outside_seam_lift
#print axioms cdxUltra25_originalTorus_radialSq
#print axioms cdxUltra25_parTorus_radialSq
#print axioms cdxUltra25_outside_meridian_model
#print axioms cdxUltra25_exteriorPath_props
#print axioms cdxUltra25_outside_meridian_lift

end Poincare4DModern.Core
