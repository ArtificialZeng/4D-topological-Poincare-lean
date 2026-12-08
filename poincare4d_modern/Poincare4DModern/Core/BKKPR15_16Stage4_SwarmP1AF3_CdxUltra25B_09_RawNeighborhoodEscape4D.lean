import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D

/-!
# Uniform open-neighborhood escape from the raw B-meridian carrier

Even a repair leaving the exact raw carrier is insufficient if it
remains in a certain open neighborhood. The actual half-collar
boundary has degree one in the normal projection of the forbidden
first sheet, after a norm-preserving parametrization. A metric
thickening of the whole raw carrier fits inside this neighborhood.
The positive escape scale depends on the corner, not the separator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- The first projection of the whole raw B-meridian framing lies
strictly inside the unit disk. Unlike the prior center-fibre estimate,
no restriction on the core parameter is needed. -/
theorem cdxUltra25B_raw_first_norm_lt_one (p : StandardHandle) :
    ‖(euc4ToEuc2Prod (swarmModelMeridianB.framing p)).1‖ < 1 := by
  have hw1 : |(p.2 : Euc 2) 1 / 8| ≤ 1 / 8 := by
    have h := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p.2 : Euc 2) 1).trans
      (mem_closedBall_zero_iff.mp p.2.2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
  let t := (p.2 : Euc 2) 1 / 8
  have hs := abs_le.mp (Real.abs_sin_le_abs.trans hw1)
  have hc := Real.one_sub_sq_div_two_le_cos (x := t)
  have ht2 : t ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
    rw [← sq_abs]; nlinarith [hw1,abs_nonneg t]
  have hsum : 0 < Real.cos t + Real.sin t := by
    dsimp [t] at hc ht2 ⊢
    linarith [hs.1]
  have hpos : 0 ≤ 1 - (Real.cos t + Real.sin t) / 64 := by
    linarith [(abs_le.mp (Real.abs_cos_le_one t)).2,(abs_le.mp (Real.abs_sin_le_one t)).2]
  have hrot : ‖rotAngle2D (swarmShiftAngle ((p.2 : Euc 2) 0 / 8)) torusBaseE0‖ = 1 := by
    rw [norm_rotAngle2D]
    simp [torusBaseE0,EuclideanSpace.norm_eq]
  change ‖(euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 p))).1‖ < _
  unfold swarmMeridianBExt
  simp only [handleToEuc4,euc4FstCLM,euc4SndCLM,ContinuousLinearMap.coe_mk',
    LinearMap.coe_mk,AddHom.coe_mk,euc4ToEuc2Prod_euc2ProdToEuc4]
  rw [norm_smul,hrot,mul_one,Real.norm_of_nonneg hpos]
  linarith

/-- A fixed open coordinate neighborhood containing every point of
the raw B carrier and having no extra first-plane zeros beyond the
certified sheet patch. -/
def cdxUltra25BRawZone : Set Euc4 :=
  Metric.ball (0 : Euc4) 2 ∩ {z | ‖(euc4ToEuc2Prod z).1‖ < 1}

theorem cdxUltra25B_rawZone_open : IsOpen cdxUltra25BRawZone :=
  Metric.isOpen_ball.inter (isOpen_lt
    (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous).norm continuous_const)

theorem cdxUltra25B_rawZone_contains_model (p : StandardHandle) :
    swarmModelMeridianB.framing p ∈ cdxUltra25BRawZone :=
  ⟨swarmModelMeridianB_framing_subset_ball2 ⟨p,rfl⟩,cdxUltra25B_raw_first_norm_lt_one p⟩

private theorem cdxUltra25B_zone_normal_zero
    {z : Euc4} (hz : z ∈ cdxUltra25BRawZone) (h0 : (euc4ToEuc2Prod z).2 = 0) :
    z ∈ PlaneA ∩ Metric.closedBall (0 : Euc4) 1 := by
  have ha : z ∈ PlaneA := by
    exact ⟨congrArg (fun w : Euc2 => w 0) h0,congrArg (fun w : Euc2 => w 1) h0⟩
  have hsquare : ‖z‖ ^ 2 = ‖(euc4ToEuc2Prod z).1‖ ^ 2 + ‖(euc4ToEuc2Prod z).2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four,Fin.sum_univ_two,Fin.sum_univ_two]
    simp [euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  rw [h0,norm_zero] at hsquare
  refine ⟨ha,mem_closedBall_zero_iff.mpr ?_⟩
  have hlt : ‖(euc4ToEuc2Prod z).1‖ < 1 := hz.2
  nlinarith [norm_nonneg z,norm_nonneg (euc4ToEuc2Prod z).1]

section Actual

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

theorem cdxUltra25B_rawZone_lift_open (m : Qv.Q.S.κ) :
    IsOpen ((Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25BRawZone) := by
  let C := (Qv.Q.cornerChart m).chart
  apply C.scaledEmbed_isOpen_of_subset_ball cdxUltra25B_rawZone_open
  intro z hz
  rw [mem_ball_zero_iff]
  have hlt : ‖z‖ < 2 := mem_ball_zero_iff.mp hz.1
  have hR : (2 : ℝ) < C.radius / C.scale :=
    (lt_div_iff₀ C.scale_pos).mpr (by linarith [(Qv.Q.cornerChart m).scale_four,C.scale_pos])
  exact hlt.trans hR

/-- The actual half-circle boundary already forces some strict inner
point of every separated B cap out of the open raw zone. This uses the
sheet obstruction, not collective injectivity. -/
theorem cdxUltra25B_parallelB_inner_escapes_rawZone
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
    (h : S1.isParTorus k (j.cast (sep.hG_eq k))) :
    let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
    ∃ u : ClosedD2, ‖(u : Euc 2)‖ < 1/2 ∧
      (sep.C_parB k j h).disc.core u ∉ (Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25BRawZone := by
  dsimp only
  let m := S1.parTorusLabel k (j.cast (sep.hG_eq k)) h
  let C := (Qv.Q.cornerChart m).chart
  let D := sep.C_parB k j h
  let U := C.scaledEmbed '' cdxUltra25BRawZone
  let q₀ (u : ClosedD2) : ClosedD2 :=
    ⟨(-1/2 : ℝ) • u.1, by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs]
      norm_num
      linarith [mem_closedBall_zero_iff.mp u.2]⟩
  let q (u : ClosedD2) := cdxUltra25B_unpunctureDisk (q₀ u)
  have hq0cont : Continuous q₀ :=
    ((continuous_const (y := (-1/2 : ℝ))).smul continuous_subtype_val).subtype_mk _
  have hqcont : Continuous q := cdxUltra25B_unpunctureDisk_continuous.comp hq0cont
  have hqinv (u : ClosedD2) :
      swarmPuncDiskDiffeo2D.toEquiv (q u).1 = (-1/2 : ℝ) • u.1 :=
    swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply _
  have hqnorm (u : ClosedD2) : ‖(q u : Euc 2)‖ = (1/2 : ℝ) * ‖u.1‖ := by
    rw [← norm_swarmPuncDiskDiffeo2D (q u).1,hqinv,norm_smul,Real.norm_eq_abs]
    norm_num
  have hqle (u : ClosedD2) : ‖(q u : Euc 2)‖ ≤ 1/2 := by
    rw [hqnorm]; linarith [mem_closedBall_zero_iff.mp u.2]
  let χ (y : M) := C.scaledAffineHomeo.symm (C.e y)
  have hχ : ContinuousOn χ C.e.source :=
    C.scaledAffineHomeo.symm.continuous.comp_continuousOn C.e.continuousOn
  have h4 (z : Euc4) (hz : z ∈ cdxUltra25BRawZone) :
      z ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) hz.1)
  have hχinv (z : Euc4) (hz : z ∈ cdxUltra25BRawZone) :
      χ (C.scaledEmbed z) = z := by
    change C.scaledAffineHomeo.symm (C.e (C.e.symm (C.scaledAffine z))) = z
    rw [C.e.right_inv (C.closedBall_subset_target (C.scaledAffine_mem_closedBall
      (Qv.Q.cornerChart m).scale_four.le (h4 z hz)))]
    exact C.scaledAffineHomeo.symm_apply_apply z
  have hUS : U ⊆ C.e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact C.e.map_target (C.closedBall_subset_target (C.scaledAffine_mem_closedBall
      (Qv.Q.cornerChart m).scale_four.le (h4 z hz)))
  by_contra! hNo
  have hSub (u : ClosedD2) : D.disc.core (q u) ∈ U := by
    by_cases hu : ‖(q u : Euc 2)‖ < 1/2
    · exact hNo (q u) hu
    · obtain ⟨v,w,_,he⟩ := cdxUltra25B_parallelB_outer_raw (sep := sep) k j h
        (q u) (not_lt.mp hu)
      exact ⟨swarmModelMeridianB.framing (v,w),cdxUltra25B_rawZone_contains_model (v,w),he.symm⟩
  let π (u : ClosedD2) : Euc2 := (euc4ToEuc2Prod (χ (D.disc.core (q u)))).2
  have hπ : Continuous π := (continuous_snd.comp contDiff_euc4ToEuc2Prod.continuous).comp
    (hχ.comp_continuous (D.disc.core.continuous.comp hqcont) (fun u => hUS (hSub u)))
  have hπne (u : ClosedD2) : π u ≠ 0 := by
    intro h0
    obtain ⟨z,hz,he⟩ := hSub u
    have he' : χ (D.disc.core (q u)) = z := by rw [← he,hχinv z hz]
    change (euc4ToEuc2Prod (χ (D.disc.core (q u)))).2 = 0 at h0
    rw [he'] at h0
    have hs := (Qv.Q.cornerChart m).planeA_subset
      ⟨z,cdxUltra25B_zone_normal_zero hz h0,he⟩
    exact Set.disjoint_left.mp D.disc.disjoint_K (D.disc.range_core_subset ⟨q u,rfl⟩)
      (Or.inr (mem_iUnion.mpr ⟨(Qv.Q.S.whitneyPair m).firstDisc,hs⟩))
  let f (u : ClosedD2) : Euc2 := ‖π u‖⁻¹ • π u
  have hf : Continuous f := (hπ.norm.inv₀ (fun u => norm_ne_zero_iff.mpr (hπne u))).smul hπ
  have hfb (z : BoundaryS1) : f (boundaryS1ToD2 z) = z.1 := by
    let u := boundaryS1ToD2 z
    have hun : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
    have hqge : (1/2 : ℝ) ≤ ‖(q u : Euc 2)‖ := by rw [hqnorm,hun,mul_one]
    obtain ⟨v,w,hv,he⟩ := cdxUltra25B_parallelB_outer_raw (sep := sep) k j h (q u) hqge
    have hv' : v.1 = (-1/2 : ℝ) • u.1 := hv.trans (hqinv u)
    have hχe : χ (D.disc.core (q u)) = swarmModelMeridianB.framing (v,w) := by
      rw [he]; exact hχinv _ (cdxUltra25B_rawZone_contains_model (v,w))
    have hw1 : |(w : Euc2) 1 / 8| ≤ 1/8 := by
      have H := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (w : Euc 2) 1).trans
        (mem_closedBall_zero_iff.mp w.2)
      rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    let a := 1 - (Real.cos ((w : Euc2) 1 / 8) - Real.sin ((w : Euc2) 1 / 8)) / 64
    have ha : 0 < a := by
      dsimp [a]
      linarith [(abs_le.mp (Real.abs_cos_le_one ((w : Euc2) 1 / 8))).2,
        (abs_le.mp (Real.abs_sin_le_one ((w : Euc2) 1 / 8))).1]
    have hevnorm : ‖-(v.1 : Euc2)‖ ≤ 1/2 := by
      rw [norm_neg,hv',norm_smul,Real.norm_eq_abs,hun]; norm_num
    have hπe : π u = (a / 2) • u.1 := by
      change (euc4ToEuc2Prod (χ (D.disc.core (q u)))).2 = _
      rw [hχe]
      change (euc4ToEuc2Prod (swarmMeridianBExt (handleToEuc4 (v,w)))).2 = _
      unfold swarmMeridianBExt
      simp only [handleToEuc4,euc4FstCLM,euc4SndCLM,ContinuousLinearMap.coe_mk',
        LinearMap.coe_mk,AddHom.coe_mk,euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [swarmDiskShift2D_eq_self hevnorm,hv',← neg_smul,smul_smul]
      congr 1
      dsimp [a]; ring
    change ‖π u‖⁻¹ • π u = u.1
    rw [hπe,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ a/2),hun,mul_one,smul_smul,
      inv_mul_cancel₀ (by linarith : a/2 ≠ 0),one_smul]
  obtain ⟨u,hu⟩ := cdx25B_disk_extension_hits_zero f hf hfb
  have hfn : ‖f u‖ = 1 := by
    change ‖‖π u‖⁻¹ • π u‖ = 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hπne u))]
  rw [hu,norm_zero] at hfn
  norm_num at hfn

/-- For each target corner there is one positive metric escape
threshold, valid for every admissible separated B cap targeting it.
In particular no sequence of witnesses can stay in arbitrarily
small metric thickenings of the raw carrier on its inner half. -/
theorem cdxUltra25B_rawCarrier_positive_escape (m : Qv.Q.S.κ) :
    ∃ δ > 0, ∀ (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
      (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus)
      (h : S1.isParTorus k (j.cast (sep.hG_eq k))),
      S1.parTorusLabel k (j.cast (sep.hG_eq k)) h = m →
      ∃ u : ClosedD2, ‖(u : Euc 2)‖ < 1/2 ∧
        ∀ p : StandardHandle, δ ≤ dist (cdxUltra25B_rawModel (Qv := Qv) m p) ((sep.C_parB k j h).disc.core u) := by
  let L := Set.range (cdxUltra25B_rawModel (Qv := Qv) m)
  let U := (Qv.Q.cornerChart m).chart.scaledEmbed '' cdxUltra25BRawZone
  have hL : IsCompact L := isCompact_range (cdxUltra25B_rawModel_embedding (Qv := Qv) m).continuous
  have hLU : L ⊆ U := by
    rintro _ ⟨p,rfl⟩
    exact ⟨_,cdxUltra25B_rawZone_contains_model p,rfl⟩
  obtain ⟨δ,hδ,hThick⟩ := hL.exists_thickening_subset_open
    (cdxUltra25B_rawZone_lift_open (Qv := Qv) m) hLU
  refine ⟨δ,hδ,?_⟩
  intro sep k j h hl
  obtain ⟨u,hu,hAway⟩ := cdxUltra25B_parallelB_inner_escapes_rawZone sep k j h
  rw [hl] at hAway
  refine ⟨u,hu,fun p => le_of_not_gt fun hnear => hAway (hThick
    (Metric.mem_thickening_iff.mpr ⟨cdxUltra25B_rawModel (Qv := Qv) m p,⟨p,rfl⟩,
      (dist_comm _ _).trans_lt hnear⟩))⟩

end Actual

#print axioms cdxUltra25B_raw_first_norm_lt_one
#print axioms cdxUltra25BRawZone
#print axioms cdxUltra25B_rawZone_open
#print axioms cdxUltra25B_rawZone_contains_model
#print axioms cdxUltra25B_rawZone_lift_open
#print axioms cdxUltra25B_parallelB_inner_escapes_rawZone
#print axioms cdxUltra25B_rawCarrier_positive_escape
end Poincare4DModern.Core
