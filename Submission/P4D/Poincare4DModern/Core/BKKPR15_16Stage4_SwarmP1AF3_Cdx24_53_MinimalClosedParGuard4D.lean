import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open SwarmV5Geom
open scoped Manifold ContDiff Classical

def cdx24ModelFullParUnion : Set Euc4 :=
  {z | ∃ (sgn : Bool) (α ρ : ℝ), 0 < α ∧ α ≤ 1 / 200 ∧ 0 < ρ ∧ ρ ≤ α / 8 ∧
    z ∈ swarmParTorusMap sgn α ρ '' swarmFullThickTorus4D}

def cdx24RadialDataDomain : Set ((ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 200 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / 8} ×ˢ
  (Metric.closedBall (0 : Euc 2) 1 ×ˢ
    (Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.sphere (0 : Euc 2) 1))

def cdx24RadialDataMap (p : (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2) : Euc4 :=
  let vn := normalStripMap p.1.1 p.1.2 p.2.1
  euc2ProdToEuc4 ((1 + (vn 0 + vn 1) / 64) • p.2.2.1,
    (1 + (vn 0 - vn 1) / 64) • p.2.2.2)

def cdx24ModelExactClosedParGuard : Set Euc4 :=
  cdx24RadialDataMap '' cdx24RadialDataDomain

theorem cdx24_radialDataDomain_compact : IsCompact cdx24RadialDataDomain := by
  have hParam : IsCompact {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 200 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / 8} := by
    have he : {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 / 200 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / 8} =
        (Icc (0 : ℝ) (1 / 200) ×ˢ Icc (0 : ℝ) (1 / 1600)) ∩ {p : ℝ × ℝ | p.2 ≤ p.1 / 8} := by
      ext p; constructor
      · rintro ⟨h0,h1,h2,h3⟩
        exact ⟨⟨⟨h0,h1⟩,⟨h2,by linarith⟩⟩,h3⟩
      · rintro ⟨⟨⟨h0,h1⟩,⟨h2,_⟩⟩,h3⟩
        exact ⟨h0,h1,h2,h3⟩
    rw [he]
    exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd (continuous_fst.div_const _))
  exact hParam.prod ((isCompact_closedBall _ _).prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _)))

theorem cdx24_radialDataMap_continuous : Continuous cdx24RadialDataMap := by
  let X := (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2
  let V0 : X → ℝ := fun p => p.2.1 0
  let V1 : X → ℝ := fun p => p.2.1 1
  have h0 : Continuous V0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  have h1 : Continuous V1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_fst.comp continuous_snd)
  let β : X → ℝ := fun p => p.1.1 + p.1.2 * stripAngle (V1 p)
  have hβ : Continuous β := (continuous_fst.comp continuous_fst).add
    ((continuous_snd.comp continuous_fst).mul (contDiff_stripAngle.continuous.comp h1))
  let N0 : X → ℝ := fun p => V0 p * Real.cos (β p) * stripDeriv (V1 p)
  let N1 : X → ℝ := fun p => Real.sin (β p)
  have hN0 : Continuous N0 := (h0.mul (Real.continuous_cos.comp hβ)).mul (contDiff_stripDeriv.continuous.comp h1)
  have hN1 : Continuous N1 := Real.continuous_sin.comp hβ
  change Continuous (fun p : X => euc2ProdToEuc4 ((1 + (N0 p + N1 p) / 64) • p.2.2.1,
    (1 + (N0 p - N1 p) / 64) • p.2.2.2))
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add ((hN0.add hN1).div_const _)).smul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
      ((continuous_const.add ((hN0.sub hN1).div_const _)).smul (continuous_snd.comp (continuous_snd.comp continuous_snd))))

theorem cdx24_modelExactClosedParGuard_compact : IsCompact cdx24ModelExactClosedParGuard :=
  cdx24_radialDataDomain_compact.image cdx24_radialDataMap_continuous

theorem cdx24_modelFullParUnion_subset_exactClosed : cdx24ModelFullParUnion ⊆ cdx24ModelExactClosedParGuard := by
  rintro z ⟨sgn,α,ρ,hα0,hα,hρ0,hρ,hz⟩
  rw [cdx24_fullParTor_eq_radial_image sgn (extra05_abs_le_16_of_le hα0 hα) hρ0
    (extra05_rho_le_32_of_le hα hρ)] at hz
  obtain ⟨⟨v,a,b⟩,hp,he⟩ := hz
  exact ⟨((α,ρ),v,a,b),⟨⟨hα0.le,hα,hρ0.le,hρ⟩,hp⟩,he⟩

theorem cdx24_radialDataMap_mem_actual {p : (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2}
    (hp : p ∈ cdx24RadialDataDomain) (hα0 : 0 < p.1.1) (hρ0 : 0 < p.1.2) :
    cdx24RadialDataMap p ∈ cdx24ModelFullParUnion := by
  rcases hp with ⟨⟨_,hα,_,hρ⟩,hv,ha,hb⟩
  exact ⟨false,p.1.1,p.1.2,hα0,hα,hρ0,hρ,cdx24_fullParTor_radial_slice false
    (extra05_abs_le_16_of_le hα0 hα) hρ0 (extra05_rho_le_32_of_le hα hρ)
    _ _ _ (mem_closedBall_zero_iff.mp hv) (mem_sphere_zero_iff_norm.mp ha) (mem_sphere_zero_iff_norm.mp hb)⟩

/-- Minimal closed model obstacle containing all allowed full parallel copies.
The zero-offset and zero-width boundary values are genuine limits, not
additional arbitrary shell points. -/
theorem cdx24_modelExactClosedParGuard_eq_closure :
    cdx24ModelExactClosedParGuard = closure cdx24ModelFullParUnion := by
  refine le_antisymm ?_
    (closure_minimal cdx24_modelFullParUnion_subset_exactClosed cdx24_modelExactClosedParGuard_compact.isClosed)
  rintro z ⟨p,hp,rfl⟩
  let q : ℝ → (ℝ × ℝ) × Euc 2 × Euc 2 × Euc 2 := fun t =>
    (((1-t)*p.1.1+t*(1/200), (1-t)*p.1.2+t*(1/1600)),p.2)
  have hqc : Continuous q := (( (continuous_const.sub continuous_id).mul continuous_const |>.add
    (continuous_id.mul continuous_const)).prodMk
    (((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const))).prodMk continuous_const
  have hqzero : q 0 = p := by simp [q]
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht0 (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have ht1 (n : ℕ) : t n ≤ 1 := by dsimp [t]; exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have htend : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim := cdx24_radialDataMap_continuous.continuousAt.tendsto.comp (hqc.continuousAt.tendsto.comp htend)
  rw [hqzero] at hlim
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  rcases hp with ⟨⟨hα0,hα,hρ0,hρ⟩,hV⟩
  have htn := ht0 n
  have htbar : 0 ≤ 1 - t n := sub_nonneg.mpr (ht1 n)
  have hα' : 0 < (q (t n)).1.1 := by
    change 0 < (1 - t n) * p.1.1 + t n * (1/200)
    positivity
  have hρ' : 0 < (q (t n)).1.2 := by
    change 0 < (1 - t n) * p.1.2 + t n * (1/1600)
    positivity
  refine cdx24_radialDataMap_mem_actual ?_ hα' hρ'
  refine ⟨⟨hα'.le,?_,hρ'.le,?_⟩,hV⟩
  · change (1-t n)*p.1.1+t n*(1/200) ≤ 1/200
    nlinarith [mul_nonneg htbar (sub_nonneg.mpr hα)]
  · change (1-t n)*p.1.2+t n*(1/1600) ≤ ((1-t n)*p.1.1+t n*(1/200))/8
    nlinarith [mul_nonneg htbar (sub_nonneg.mpr hρ)]

theorem cdx24_modelExactClosedParGuard_sub_narrow :
    cdx24ModelExactClosedParGuard ⊆ s24cNarrowParShellCl := by
  rw [cdx24_modelExactClosedParGuard_eq_closure]
  refine closure_minimal ?_ ?_
  · rintro z ⟨sgn,α,ρ,hα0,hα,hρ0,hρ,hz⟩
    have h := cdx24_parTorus_subset_narrowShell sgn hα0 hα hρ0 hρ hz
    exact ⟨h.1,h.2.2⟩
  · exact isCompact_s24cModelParTorusShell.isClosed.inter
      (isClosed_le (euc4FstCLM.continuous.norm.sub euc4SndCLM.continuous.norm) continuous_const)

#print axioms cdx24_radialDataDomain_compact
#print axioms cdx24_radialDataMap_continuous
#print axioms cdx24_modelExactClosedParGuard_compact
#print axioms cdx24_modelFullParUnion_subset_exactClosed
#print axioms cdx24_radialDataMap_mem_actual
#print axioms cdx24_modelExactClosedParGuard_eq_closure
#print axioms cdx24_modelExactClosedParGuard_sub_narrow
end Poincare4DModern.Core
