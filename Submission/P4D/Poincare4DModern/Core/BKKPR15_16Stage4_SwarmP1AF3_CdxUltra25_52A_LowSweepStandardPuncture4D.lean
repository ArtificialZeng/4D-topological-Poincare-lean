import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A genuine standard round puncture of the full low sweep removes
its unique raw B-core contact while preserving the two-circle embedding
and all fixed-model clearances.  This is stronger than deletion of a
single point but it neither prescribes the seam nor clears a moved B cap. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Rotation by a specified unit vector, rather than an angle. -/
def cdxUltra25_rotByUnit (a u : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![a 0*u 0-a 1*u 1,a 1*u 0+a 0*u 1]

private theorem rotByUnit_norm (a u : Euc 2) (ha : ‖a‖ = 1) :
    ‖cdxUltra25_rotByUnit a u‖ = ‖u‖ := by
  have h := EuclideanSpace.norm_sq_eq a
  rw [ha,Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at h
  have hsq : ‖cdxUltra25_rotByUnit a u‖^2 = ‖u‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two,Real.norm_eq_abs,sq_abs,cdxUltra25_rotByUnit,
      WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
    calc
      _ = (a 0 ^ 2 + a 1 ^ 2)*(u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = _ := by rw [← h]; ring
  nlinarith [norm_nonneg (cdxUltra25_rotByUnit a u),norm_nonneg u]

private theorem rotByUnit_left_inv (a u : Euc 2) (ha : ‖a‖ = 1) :
    cdxUltra25_rotByUnit (WithLp.toLp 2 ![a 0,-a 1]) (cdxUltra25_rotByUnit a u) = u := by
  have h := EuclideanSpace.norm_sq_eq a
  rw [ha,Fin.sum_univ_two] at h
  simp only [Real.norm_eq_abs,sq_abs,one_pow] at h
  ext i; fin_cases i
  · change a 0*(a 0*u 0-a 1*u 1)-(-a 1)*(a 1*u 0+a 0*u 1)=u 0
    calc
      _ = (a 0^2+a 1^2)*u 0 := by ring
      _ = _ := by rw [← h]; ring
  · change -a 1*(a 0*u 0-a 1*u 1)+a 0*(a 1*u 0+a 0*u 1)=u 1
    calc
      _ = (a 0^2+a 1^2)*u 1 := by ring
      _ = _ := by rw [← h]; ring

private theorem rotByUnit_injective (a : Euc 2) (ha : ‖a‖ = 1) :
    Injective (cdxUltra25_rotByUnit a) :=
  Function.LeftInverse.injective (fun u => rotByUnit_left_inv a u ha)

private theorem rotByUnit_base (a : Euc 2) :
    cdxUltra25_rotByUnit a torusBaseE0 = a := by
  ext i; fin_cases i <;> simp [cdxUltra25_rotByUnit,torusBaseE0]

private theorem rotByUnit_contDiff (a : Euc 2) :
    ContDiff ℝ ∞ (cdxUltra25_rotByUnit a) := by
  apply PiLp.contDiff_toLp.comp
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).sub
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
  · exact (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
      (contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)

/-- Full sweep with the standard model puncture centered at the chosen
sweep parameter point. -/
def cdxUltra25_rotatedLowSweep (α : ℝ) (a b : Euc 2) (p : Euc 2 × Euc 2) : Euc4 :=
  cdxUltra25_lowSweep α (cdxUltra25_rotByUnit a p.1,cdxUltra25_rotByUnit b p.2)

theorem cdxUltra25_rotatedLowSweep_contDiff (α : ℝ) (a b : Euc 2) :
    ContDiff ℝ ∞ (cdxUltra25_rotatedLowSweep α a b) :=
  (cdxUltra25_lowSweep_contDiff α).comp
    (((rotByUnit_contDiff a).comp contDiff_fst).prodMk
      ((rotByUnit_contDiff b).comp contDiff_snd))

theorem cdxUltra25_rotatedLowSweep_injOn (α : ℝ) (a b : Euc 2)
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    InjOn (cdxUltra25_rotatedLowSweep α a b) (sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1) := by
  intro p hp q hq h
  have hmem (t : Euc 2 × Euc 2) (ht : t ∈ sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1) :
      (cdxUltra25_rotByUnit a t.1, cdxUltra25_rotByUnit b t.2) ∈
        sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1 :=
    ⟨mem_sphere_zero_iff_norm.mpr (by rw [rotByUnit_norm a t.1 ha]; exact mem_sphere_zero_iff_norm.mp ht.1),
     mem_sphere_zero_iff_norm.mpr (by rw [rotByUnit_norm b t.2 hb]; exact mem_sphere_zero_iff_norm.mp ht.2)⟩
  have hrot := cdxUltra25_lowSweep_injOn α (hmem p hp) (hmem q hq) h
  exact Prod.ext (rotByUnit_injective a ha (congrArg Prod.fst hrot))
    (rotByUnit_injective b hb (congrArg Prod.snd hrot))

/-- Literal round puncture domain from the standard model. -/
def cdxUltra25_roundPunctureDomain : Set (Euc 2 × Euc 2) :=
  {p ∈ sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1 |
    (1/16:ℝ) ≤ ‖p.1-torusBaseE0‖^2+‖p.2-torusBaseE0‖^2}

/-- One-round-puncture version: the punctured torus (including its
boundary) is disjoint from the raw B cap, not merely deleting one
point. -/
theorem cdxUltra25_exists_roundPuncturedLowSweep_clear_rawB (α : ℝ) :
    ∃ a b : Euc 2, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      Disjoint (cdxUltra25_rotatedLowSweep α a b '' cdxUltra25_roundPunctureDomain)
        (Set.range swarmModelMeridianB.core) := by
  obtain ⟨p,hp,hD⟩ := cdxUltra25_lowSweep_rawB_delete_one α
  refine ⟨p.1,p.2,mem_sphere_zero_iff_norm.mp hp.1,mem_sphere_zero_iff_norm.mp hp.2,?_⟩
  apply hD.mono_left
  rintro _ ⟨q,hq,rfl⟩
  let t := (cdxUltra25_rotByUnit p.1 q.1,cdxUltra25_rotByUnit p.2 q.2)
  have htn : t ∈ sphere (0:Euc 2) 1 ×ˢ sphere (0:Euc 2) 1 :=
    ⟨mem_sphere_zero_iff_norm.mpr (by
       change ‖cdxUltra25_rotByUnit p.1 q.1‖ = 1
       rw [rotByUnit_norm _ _ (mem_sphere_zero_iff_norm.mp hp.1)]
       exact mem_sphere_zero_iff_norm.mp hq.1.1),
     mem_sphere_zero_iff_norm.mpr (by
       change ‖cdxUltra25_rotByUnit p.2 q.2‖ = 1
       rw [rotByUnit_norm _ _ (mem_sphere_zero_iff_norm.mp hp.2)]
       exact mem_sphere_zero_iff_norm.mp hq.1.2)⟩
  refine ⟨t,⟨htn,?_⟩,rfl⟩
  intro htp
  have ht' : t = p := mem_singleton_iff.mp htp
  have hq1 : q.1 = torusBaseE0 := rotByUnit_injective p.1 (mem_sphere_zero_iff_norm.mp hp.1)
    ((congrArg Prod.fst ht').trans (rotByUnit_base p.1).symm)
  have hq2 : q.2 = torusBaseE0 := rotByUnit_injective p.2 (mem_sphere_zero_iff_norm.mp hp.2)
    ((congrArg Prod.snd ht').trans (rotByUnit_base p.2).symm)
  have hq' := hq.2
  rw [hq1,hq2,sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero] at hq'
  norm_num at hq'

#print axioms cdxUltra25_rotatedLowSweep_contDiff
#print axioms cdxUltra25_rotatedLowSweep_injOn
#print axioms cdxUltra25_exists_roundPuncturedLowSweep_clear_rawB
end Poincare4DModern.Core
