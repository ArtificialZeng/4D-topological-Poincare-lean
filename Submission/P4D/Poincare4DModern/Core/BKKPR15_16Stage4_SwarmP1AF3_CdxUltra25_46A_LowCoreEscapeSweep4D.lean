import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_03_CaseB4DLoopObstruction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
A large radial meridian gives an actual low-radius Case-B sweep in the
complement of the fixed model obstacles. Its unavoidable raw B-core hit
is strictly below the fixed outer half-slab. Thus the radial lower
bound in the fixed-obstacle winding theorem cannot simply be discarded.
The sweep is not asserted to glue to a prescribed finger or to clear
an arbitrary pushed B core.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A radius-3/4 meridian around the actual T1 radial center,
with the free first longitude and the second direction fixed at -e0. -/
def cdxUltra25_lowSweep (α : ℝ) (p : Euc 2 × Euc 2) : Euc4 :=
  euc2ProdToEuc4
    (((outCorT1Center α) 0 + (3/4 : ℝ) * p.2 0) • p.1,
      ((outCorT1Center α) 1 + (3/4 : ℝ) * p.2 1) • torusAntiE0)

private lemma low_center_bounds (α : ℝ) (i : Fin 2) :
    (63/64 : ℝ) ≤ outCorT1Center α i ∧ outCorT1Center α i ≤ 65/64 := by
  have hh := abs_le.mp (Real.abs_sin_le_one α)
  fin_cases i <;> simp [outCorT1Center] <;> constructor <;> linarith

private lemma low_sweep_radii_bounds (α : ℝ) {q : Euc 2} (hq : ‖q‖ = 1) (i : Fin 2) :
    (15/64 : ℝ) ≤ (outCorT1Center α) i + (3/4 : ℝ) * q i ∧
    (outCorT1Center α) i + (3/4 : ℝ) * q i ≤ 113/64 := by
  have h := abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q i).trans (le_of_eq hq))
  obtain ⟨hl,hu⟩ := low_center_bounds α i
  constructor <;> linarith [h.1,h.2]

theorem cdxUltra25_lowSweep_norms (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1) :
    ‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ = (outCorT1Center α) 0 + (3/4 : ℝ) * p.2 0 ∧
    ‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ = (outCorT1Center α) 1 + (3/4 : ℝ) * p.2 1 := by
  unfold cdxUltra25_lowSweep
  have hanti : ‖torusAntiE0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [torusAntiE0]
  constructor
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by linarith [(low_sweep_radii_bounds α hq 0).1]),hp,mul_one]
  · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by linarith [(low_sweep_radii_bounds α hq 1).1]),hanti,mul_one]

theorem cdxUltra25_lowSweep_contDiff (α : ℝ) : ContDiff ℝ ∞ (cdxUltra25_lowSweep α) := by
  unfold cdxUltra25_lowSweep
  apply euc2ProdToEuc4CLM.contDiff.comp
  exact (((contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd))).smul contDiff_fst).prodMk
    ((contDiff_const.add (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd))).smul contDiff_const))

/-- Smooth injective torus parametrization (both parameters on unit circles). -/
theorem cdxUltra25_lowSweep_injOn (α : ℝ) :
    InjOn (cdxUltra25_lowSweep α) (sphere (0 : Euc 2) 1 ×ˢ sphere (0 : Euc 2) 1) := by
  intro p hp q hq h
  have hp1 := mem_sphere_zero_iff_norm.mp hp.1
  have hp2 := mem_sphere_zero_iff_norm.mp hp.2
  have hq1 := mem_sphere_zero_iff_norm.mp hq.1
  have hq2 := mem_sphere_zero_iff_norm.mp hq.2
  have hn1 := congrArg (fun z => ‖euc4FstCLM z‖) h
  have hn2 := congrArg (fun z => ‖euc4SndCLM z‖) h
  rw [(cdxUltra25_lowSweep_norms α p hp1 hp2).1,(cdxUltra25_lowSweep_norms α q hq1 hq2).1] at hn1
  rw [(cdxUltra25_lowSweep_norms α p hp1 hp2).2,(cdxUltra25_lowSweep_norms α q hq1 hq2).2] at hn2
  have he : p.2 = q.2 := by
    ext i; fin_cases i
    · change p.2 0 = q.2 0
      linarith only [hn1]
    · change p.2 1 = q.2 1
      linarith only [hn2]
  have hfst := congrArg (fun z => (euc4ToEuc2Prod z).1) h
  unfold cdxUltra25_lowSweep at hfst
  rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4,← he] at hfst
  exact Prod.ext (smul_right_injective _ (by linarith [(low_sweep_radii_bounds α hp2 0).1]) hfst) he

theorem cdxUltra25_lowSweep_ball4 (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1) :
    cdxUltra25_lowSweep α p ∈ ball (0 : Euc4) 4 := by
  have h := v0_euc4_norm_sq_split (cdxUltra25_lowSweep α p)
  rw [(cdxUltra25_lowSweep_norms α p hp hq).1,(cdxUltra25_lowSweep_norms α p hp hq).2] at h
  obtain ⟨hl0,hu0⟩ := low_sweep_radii_bounds α hq 0
  obtain ⟨hl1,hu1⟩ := low_sweep_radii_bounds α hq 1
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (cdxUltra25_lowSweep α p),
    mul_nonneg (sub_nonneg.mpr hu0) (by linarith : 0 ≤ 113/64 + (outCorT1Center α) 0 + (3/4 : ℝ) * p.2 0),
    mul_nonneg (sub_nonneg.mpr hu1) (by linarith : 0 ≤ 113/64 + (outCorT1Center α) 1 + (3/4 : ℝ) * p.2 1)]

private lemma low_profile_sq (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1) :
    (‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 0)^2 +
    (‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 1)^2 = (3/4 : ℝ)^2 := by
  rw [(cdxUltra25_lowSweep_norms α p hp hq).1,(cdxUltra25_lowSweep_norms α p hp hq).2]
  have hh := EuclideanSpace.norm_sq_eq p.2
  rw [hq, Fin.sum_univ_two] at hh
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at hh
  nlinarith

private lemma lowSweep_outsideBox (α : ℝ) (p : Euc 2 × Euc 2) (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1)
    (h1 : (15/16 : ℝ) ≤ ‖euc4FstCLM (cdxUltra25_lowSweep α p)‖)
    (h2 : ‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ ≤ 17/16)
    (h3 : (7/16 : ℝ) ≤ ‖euc4SndCLM (cdxUltra25_lowSweep α p)‖)
    (h4 : ‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ ≤ 17/16) : False := by
  have hs := low_profile_sq α p hp hq
  obtain ⟨hl0,hu0⟩ := low_center_bounds α 0
  obtain ⟨hl1,hu1⟩ := low_center_bounds α 1
  have h0 : |‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 0| ≤ 5/64 := by
    rw [abs_le]; constructor <;> linarith
  have h1' : |‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 1| ≤ 37/64 := by
    rw [abs_le]; constructor <;> linarith
  have hs0 := mul_nonneg (sub_nonneg.mpr h0) (show 0 ≤ 5/64 + |‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 0| by positivity)
  have hs1 := mul_nonneg (sub_nonneg.mpr h1') (show 0 ≤ 37/64 + |‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 1| by positivity)
  nlinarith [sq_abs (‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 0),
    sq_abs (‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - outCorT1Center α 1)]

/-- No point of the sweep meets any radial-unit-model obstacle. -/
theorem cdxUltra25_lowSweep_radialExterior (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1) :
    1 < cdxUltra25_radialSq (cdxUltra25_lowSweep α p) := by
  by_contra! h
  unfold cdxUltra25_radialSq at h
  have hsum : (‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - 1)^2 +
      (‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - 1)^2 ≤ 1/2048 := by
    nlinarith
  apply lowSweep_outsideBox α p hp hq <;>
    nlinarith [sq_nonneg (‖euc4FstCLM (cdxUltra25_lowSweep α p)‖ - 1),
      sq_nonneg (‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ - 1)]

/-- Fixed slab avoidance survives the full longitude and meridian sweep. -/
theorem cdxUltra25_lowSweep_clear_slab (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1) :
    cdxUltra25_lowSweep α p ∉ v0ModelOuterSlab := by
  intro h
  have hf := outCor_outerSlab_fst_norm h
  obtain ⟨a,ha,he⟩ := h
  have hs := (SwarmV5Geom.swarmModelMeridianB_norms a).2
  rw [ha.2,zero_div,Real.cos_zero,Real.sin_zero,sub_zero] at hs
  rw [he] at hs
  have hn := mem_closedBall_zero_iff.mp a.1.2
  exact lowSweep_outsideBox α p hp hq (by linarith) (by linarith)
    (by linarith [ha.1]) (by linarith)
 
/-- The only raw B-core intersections must lie strictly inside the
unfixed half of that model core. -/
theorem cdxUltra25_lowSweep_rawCore_hit_low (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1)
    (h : cdxUltra25_lowSweep α p ∈ Set.range swarmModelMeridianB.core) :
    ‖euc4SndCLM (cdxUltra25_lowSweep α p)‖ < 63/128 := by
  obtain ⟨a,ha⟩ := h
  by_contra! hh
  have hslab : cdxUltra25_lowSweep α p ∈ v0ModelOuterSlab := by
    let w : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
    have he : swarmModelMeridianB.framing (a,w) = cdxUltra25_lowSweep α p := ha
    have hn := (SwarmV5Geom.swarmModelMeridianB_norms (a,w)).2
    rw [he] at hn
    simp [w] at hn
    refine ⟨(a,w),⟨?_,rfl⟩,he⟩
    linarith
  exact cdxUltra25_lowSweep_clear_slab α p hp hq hslab

/-- Simultaneous fixed-model clearance, including full B attaching wall,
not just its one-dimensional boundary core. -/
theorem cdxUltra25_lowSweep_clear_fixedModel (α : ℝ) (p : Euc 2 × Euc 2)
    (hp : ‖p.1‖ = 1) (hq : ‖p.2‖ = 1)
    (sgn : Bool) {a ρ : ℝ} (ha : |a| ≤ 1/16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/32) :
    let z := cdxUltra25_lowSweep α p
    z ∉ swarmModelStage.toThickened.thickening ∧
    z ∉ swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D ∧
    z ∉ Set.range (swarmModelStage.toThickened.basisB swarmModelIdx0).map ∧
    z ∉ v0ModelNeckAndSlab ∧ z ∉ v0ModelArchedCrescent ∧
    z ∉ Set.range swarmModelMeridianA.framing ∧ z ∉ PlaneA ∧ z ∉ PlaneB ∧
    z ∉ ModelWhitneyQuarter := by
  intro z
  have hr := cdxUltra25_lowSweep_radialExterior α p hp hq
  have hT : z ∉ swarmModelStage.toThickened.thickening := fun h => not_le_of_gt hr (cdxUltra25_originalTorus_radialSq h)
  have hP : z ∉ swarmParTorusMap sgn a ρ '' swarmFullThickTorus4D :=
    fun h => not_le_of_gt hr (cdxUltra25_parTorus_radialSq sgn ha hρ0 hρ h)
  have hneg : z 2 < 0 := by
    change ((euc2ProdToEuc4 _) : Euc4) 2 < 0
    simp [euc2ProdToEuc4,torusAntiE0]
    linarith [(low_sweep_radii_bounds α hq 1).1]
  refine ⟨hT,hP,fun h => hT (swarmModelStage.toThickened.basisB_subset swarmModelIdx0 h), ?_,
    fun h => not_le_of_gt hr (outCor_archedCrescent_radialSq_le_one h), ?_, ?_, ?_, ?_⟩
  · rintro (h|h)
    · exact not_le_of_gt hr (outCor_exactNeck_radialSq_le_one h)
    · exact cdxUltra25_lowSweep_clear_slab α p hp hq h
  · rintro ⟨q,he⟩
    rw [← he] at hneg
    linarith [(swarmModelMeridianA_framing_pos q).1]
  · intro h
    exact (ne_of_lt hneg) h.1
  · intro h
    have hz : euc4FstCLM z = 0 := by
      ext i; fin_cases i
      · exact h.1
      · exact h.2
    have hc := (cdxUltra25_lowSweep_norms α p hp hq).1
    change ‖euc4FstCLM z‖ = _ at hc
    rw [hz,norm_zero] at hc
    linarith [(low_sweep_radii_bounds α hq 0).1]
  · intro h
    linarith [h.2.2.1]

/-- The meridian in the obstructed half-hyperplane does have exactly
nonzero radial winding, despite avoiding the fixed model obstacles. -/
theorem cdxUltra25_lowSweep_caseB_winding (α : ℝ) :
    let γ : ℝ → Euc4 := fun t => cdxUltra25_lowSweep α
      (rotAngle2D (1/16) torusBaseE0, outCorUnitVec t)
    Continuous γ ∧ γ (2*Real.pi) = γ 0 ∧
    (∀ t, γ t ∈ outCorHalfHyperplaneB) ∧
    (∀ t, outCorRadialProfile (γ t) - outCorT1Center α =
      ‖outCorRadialProfile (γ t) - outCorT1Center α‖ • outCorUnitVec t) ∧
    (2*Real.pi - 0 : ℝ) ≠ 0 := by
  intro γ
  let u := rotAngle2D (1/16) torusBaseE0
  have hu : ‖u‖ = 1 := by dsimp [u]; rw [norm_rotAngle2D,norm_torusBaseE0]
  have hv : Continuous outCorUnitVec := (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun i => by fin_cases i; exact Real.continuous_cos; exact Real.continuous_sin)
  refine ⟨(cdxUltra25_lowSweep_contDiff α).continuous.comp (continuous_const.prodMk hv), ?_, ?_, ?_,
    by linarith [Real.pi_pos]⟩
  · have he : outCorUnitVec (2*Real.pi) = outCorUnitVec 0 := by
      ext i; fin_cases i <;> simp [outCorUnitVec,Real.cos_two_pi,Real.sin_two_pi]
    change cdxUltra25_lowSweep α (u,outCorUnitVec (2*Real.pi)) = cdxUltra25_lowSweep α (u,outCorUnitVec 0)
    rw [he]
  · intro t
    refine ⟨outCorT1Center α 0 + (3/4 : ℝ) * outCorUnitVec t 0,
      by linarith [(low_sweep_radii_bounds α (outCorUnitVec_norm t) 0).1], ?_⟩
    change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · intro t
    have hn := cdxUltra25_lowSweep_norms α (u,outCorUnitVec t) hu (outCorUnitVec_norm t)
    have he : outCorRadialProfile (γ t) - outCorT1Center α = (3/4 : ℝ) • outCorUnitVec t := by
      ext i; fin_cases i
      · change ‖euc4FstCLM (γ t)‖ - outCorT1Center α 0 = _
        change ‖euc4FstCLM (cdxUltra25_lowSweep α (u,outCorUnitVec t))‖ - outCorT1Center α 0 = (3/4 : ℝ) * outCorUnitVec t 0
        rw [hn.1]; ring
      · change ‖euc4SndCLM (γ t)‖ - outCorT1Center α 1 = (3/4 : ℝ) * outCorUnitVec t 1
        change ‖euc4SndCLM (cdxUltra25_lowSweep α (u,outCorUnitVec t))‖ - outCorT1Center α 1 = _
        rw [hn.2]; ring
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4),outCorUnitVec_norm,mul_one]

#print axioms cdxUltra25_lowSweep_norms
#print axioms cdxUltra25_lowSweep_contDiff
#print axioms cdxUltra25_lowSweep_injOn
#print axioms cdxUltra25_lowSweep_ball4
#print axioms cdxUltra25_lowSweep_radialExterior
#print axioms cdxUltra25_lowSweep_clear_slab
#print axioms cdxUltra25_lowSweep_rawCore_hit_low
#print axioms cdxUltra25_lowSweep_clear_fixedModel
#print axioms cdxUltra25_lowSweep_caseB_winding
end Poincare4DModern.Core
