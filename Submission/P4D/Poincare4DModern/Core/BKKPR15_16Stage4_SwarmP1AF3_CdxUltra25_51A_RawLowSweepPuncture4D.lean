import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Exact raw-model intersection audit. The complete low sweep meets
the raw B core in precisely one point. Deleting a parameter patch
containing its unique preimage removes all raw B-core hits. The raw
core is not an admissible separated B cap, and no prescribed seam
gluing or moved-cap clearance is claimed. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

private lemma raw_center_bounds51 (α : ℝ) (i : Fin 2) :
    (63/64 : ℝ) ≤ outCorT1Center α i ∧ outCorT1Center α i ≤ 65/64 := by
  have hh := abs_le.mp (Real.abs_sin_le_one α)
  fin_cases i <;> simp [outCorT1Center] <;> constructor <;> linarith

private lemma raw_collision_data51 (α : ℝ) {z : Euc4}
    (hz : z ∈ cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1))
    (hB : z ∈ Set.range swarmModelMeridianB.core) :
    euc4FstCLM z = swarmMeridianNormalB ∧
    euc4SndCLM z = ‖euc4SndCLM z‖ • torusAntiE0 ∧
    ((63/64:ℝ) - outCorT1Center α 0)^2 +
      (‖euc4SndCLM z‖ - outCorT1Center α 1)^2 = (3/4:ℝ)^2 ∧
    ‖euc4SndCLM z‖ < 63/128 := by
  obtain ⟨p,hp,rfl⟩ := hz
  have hp1 := mem_sphere_zero_iff_norm.mp hp.1
  have hp2 := mem_sphere_zero_iff_norm.mp hp.2
  have h := cdxUltra25_lowSweep_norms α p hp1 hp2
  have hl := cdxUltra25_lowSweep_rawCore_hit_low α p hp1 hp2 hB
  have hfst := outCor_meridianB_core_fst_norm hB
  have hh := EuclideanSpace.norm_sq_eq p.2
  rw [hp2,Fin.sum_univ_two] at hh
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at hh
  have hB' := hB
  rw [swarmModelMeridianB_core_range] at hB'
  refine ⟨hB'.1,?_,?_,hl⟩
  · rw [h.2]; change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  · have he : (63/64:ℝ)-outCorT1Center α 0 = (3/4:ℝ)*p.2 0 := by
      linarith [h.1,hfst]
    rw [h.2,he]
    nlinarith only [hh]

theorem cdxUltra25_lowSweep_rawB_unique (α : ℝ) {z w : Euc4}
    (hz : z ∈ (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) ∩
      Set.range swarmModelMeridianB.core)
    (hw : w ∈ (cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) ∩
      Set.range swarmModelMeridianB.core) : z = w := by
  obtain ⟨hz1,hz2,hz3,hz4⟩ := raw_collision_data51 α hz.1 hz.2
  obtain ⟨hw1,hw2,hw3,hw4⟩ := raw_collision_data51 α hw.1 hw.2
  have hlo := (raw_center_bounds51 α 1).1
  have he : ‖euc4SndCLM z‖ = ‖euc4SndCLM w‖ := by
    have hp : (‖euc4SndCLM z‖-‖euc4SndCLM w‖) *
      (‖euc4SndCLM z‖+‖euc4SndCLM w‖-2*outCorT1Center α 1) = 0 := by
      nlinarith only [hz3,hw3]
    rcases mul_eq_zero.mp hp with h|h
    · linarith
    · linarith
  have hS : euc4SndCLM z = euc4SndCLM w := by rw [hz2,hw2,he]
  have hF : euc4FstCLM z = euc4FstCLM w := hz1.trans hw1.symm
  rw [← euc2ProdToEuc4_euc4ToEuc2Prod z,← euc2ProdToEuc4_euc4ToEuc2Prod w]
  congr 1
  exact Prod.ext hF hS

theorem cdxUltra25_lowSweep_rawB_nonempty (α : ℝ) :
    ((cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) ∩
      Set.range swarmModelMeridianB.core).Nonempty := by
  let a := ((63/64:ℝ)-outCorT1Center α 0)/(3/4)
  have ha : -(1/24:ℝ) ≤ a ∧ a ≤ 0 := by
    obtain ⟨hl,hu⟩ := raw_center_bounds51 α 0
    dsimp [a]; constructor <;> linarith
  have ha2 : a^2 ≤ (1/24:ℝ)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ a+1/24 by linarith [ha.1]) (show 0 ≤ 1/24-a by linarith [ha.2])]
  have hs : 0 ≤ 1-a^2 := by linarith
  let q : Euc 2 := WithLp.toLp 2 ![a,-Real.sqrt (1-a^2)]
  let p := rotAngle2D (1/16) torusBaseE0
  have hp : ‖p‖ = 1 := by dsimp [p]; rw [norm_rotAngle2D,norm_torusBaseE0]
  have hq : ‖q‖ = 1 := by
    have hsq : ‖q‖^2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [q,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hs]
    nlinarith [norm_nonneg q]
  let z := cdxUltra25_lowSweep α (p,q)
  refine ⟨z,⟨(p,q),⟨mem_sphere_zero_iff_norm.mpr hp,mem_sphere_zero_iff_norm.mpr hq⟩,rfl⟩,?_⟩
  rw [swarmModelMeridianB_core_range]
  have hR : swarmMeridianRadiusB = 63/64 := by norm_num [swarmMeridianRadiusB]
  have hF : outCorT1Center α 0 + (3/4:ℝ)*q 0 = 63/64 := by dsimp [q,a]; ring
  have hsqrt : 3/4 ≤ Real.sqrt (1-a^2) := by
    by_contra! hh
    nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg (1-a^2),mul_nonneg (show 0 ≤ 3/4-Real.sqrt (1-a^2) by linarith) (show 0 ≤ 3/4+Real.sqrt (1-a^2) by positivity)]
  refine ⟨?_,?_⟩
  · change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,hF]
    unfold swarmMeridianNormalB
    norm_num [p]
  · change ‖euc4SndCLM z‖ ≤ swarmMeridianRadiusB
    rw [hR,(cdxUltra25_lowSweep_norms α (p,q) hp hq).2]
    change outCorT1Center α 1 + (3/4:ℝ)*(-Real.sqrt (1-a^2)) ≤ 63/64
    linarith [(raw_center_bounds51 α 1).2]

/-- There is exactly one raw core collision, and it lies in the inner half. -/
theorem cdxUltra25_lowSweep_rawB_singleton (α : ℝ) :
    ∃ z : Euc4,
      ((cdxUltra25_lowSweep α '' (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1)) ∩
        Set.range swarmModelMeridianB.core) = {z} ∧
      ‖euc4SndCLM z‖ < 63/128 := by
  obtain ⟨z,hz⟩ := cdxUltra25_lowSweep_rawB_nonempty α
  refine ⟨z,?_ ,(raw_collision_data51 α hz.1 hz.2).2.2.2⟩
  ext w; constructor
  · intro hw
    exact mem_singleton_iff.mpr (cdxUltra25_lowSweep_rawB_unique α hw hz)
  · intro hw
    rw [mem_singleton_iff.mp hw]
    exact hz

/-- The raw-model intersection can be removed by excluding a single
parameter point (or any larger open patch containing it). This is why
a complete-sweep obstruction cannot be promoted to arbitrary punctured
shells without a retained-domain argument. -/
theorem cdxUltra25_lowSweep_rawB_delete_one (α : ℝ) :
    ∃ p ∈ sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1,
       Disjoint (cdxUltra25_lowSweep α '' ((sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1) \ {p}))
        (Set.range swarmModelMeridianB.core) := by
  obtain ⟨z,hz⟩ := cdxUltra25_lowSweep_rawB_nonempty α
  obtain ⟨p,hp,hpz⟩ := hz.1
  refine ⟨p,hp,?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨q,hq,rfl⟩ hB
  have he := cdxUltra25_lowSweep_rawB_unique α
    ⟨⟨q,hq.1,rfl⟩,hB⟩ hz
  have hqp := cdxUltra25_lowSweep_injOn α hq.1 hp (he.trans hpz.symm)
  exact hq.2 (mem_singleton_iff.mpr hqp)

#print axioms cdxUltra25_lowSweep_rawB_unique
#print axioms cdxUltra25_lowSweep_rawB_nonempty
#print axioms cdxUltra25_lowSweep_rawB_singleton
#print axioms cdxUltra25_lowSweep_rawB_delete_one
end Poincare4DModern.Core
