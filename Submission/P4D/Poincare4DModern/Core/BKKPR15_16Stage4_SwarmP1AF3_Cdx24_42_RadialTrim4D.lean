import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- A variable radial ceiling on each normal ray. It is positive everywhere,
equals one on the protected compact trace, and is strictly smaller than one
at every unit-normal point outside that trace. -/
def cdx24NormalCeiling (T : Set (Euc 2 × Euc 2)) (u w : Euc 2) : ℝ :=
  1 - min (1 / 2) (Metric.infDist (u,w) T / 2)

lemma cdx24_normalCeiling_bounds (T : Set (Euc 2 × Euc 2)) (u w : Euc 2) :
    (1 / 2 : ℝ) ≤ cdx24NormalCeiling T u w ∧ cdx24NormalCeiling T u w ≤ 1 := by
  unfold cdx24NormalCeiling
  exact ⟨by linarith [min_le_left (1/2 : ℝ) (Metric.infDist (u,w) T / 2)],
    by linarith [le_min (by norm_num : (0:ℝ) ≤ 1/2) (show 0 ≤ Metric.infDist (u,w) T / 2 from
      div_nonneg Metric.infDist_nonneg (by norm_num))]⟩

lemma cdx24_normalCeiling_continuous (T : Set (Euc 2 × Euc 2)) :
    Continuous (fun p : Euc 2 × Euc 2 => cdx24NormalCeiling T p.1 p.2) :=
  continuous_const.sub (continuous_const.min ((Metric.continuous_infDist_pt T).div_const 2))

lemma cdx24_normalCeiling_eq_one_mem {T : Set (Euc 2 × Euc 2)}
    (hT : IsClosed T) (hne : T.Nonempty) {u w : Euc 2}
    (h : cdx24NormalCeiling T u w = 1) : (u,w) ∈ T := by
  have hd : Metric.infDist (u,w) T = 0 := by
    unfold cdx24NormalCeiling at h
    rcases min_cases (1/2 : ℝ) (Metric.infDist (u,w) T / 2) with hh | hh <;> linarith
  exact (hT.mem_iff_infDist_zero hne).mpr hd

/-- Keep every radial segment from zero up to the variable ceiling. The
parameter-space definition is useful at the zero normal vector as well. -/
def cdx24RadialTrim (A T : Set (Euc 2 × Euc 2)) : Set (Euc 2 × Euc 2) :=
  {p | ∃ w : Euc 2, ∃ t : ℝ, (p.1,w) ∈ A ∧ ‖w‖ = 1 ∧
    0 ≤ t ∧ t ≤ cdx24NormalCeiling T p.1 w ∧ p.2 = t • w}

/-- Every radial trim of a compact unit-normal cylinder is compact. -/
theorem cdx24_radialTrim_isCompact {D : Set (Euc 2)} (hD : IsCompact D)
    (T : Set (Euc 2 × Euc 2)) :
    IsCompact (cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T) := by
  let B : Set ((Euc 2 × Euc 2) × ℝ) :=
    ((D ×ˢ Metric.sphere (0 : Euc 2) 1) ×ˢ Set.Icc 0 1) ∩
      {p | p.2 ≤ cdx24NormalCeiling T p.1.1 p.1.2}
  have hBc : IsCompact B :=
    ((hD.prod (isCompact_sphere _ _)).prod isCompact_Icc).inter_right
      (isClosed_le continuous_snd ((cdx24_normalCeiling_continuous T).comp continuous_fst))
  let f : (Euc 2 × Euc 2) × ℝ → Euc 2 × Euc 2 := fun p => (p.1.1,p.2 • p.1.2)
  have hfc : Continuous f :=
    (continuous_fst.comp continuous_fst).prodMk (continuous_snd.smul (continuous_snd.comp continuous_fst))
  have he : f '' B = cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T := by
    ext p; constructor
    · rintro ⟨⟨⟨u,w⟩,t⟩,⟨⟨hA, ht⟩, hce⟩,rfl⟩
      exact ⟨w,t,hA,mem_sphere_zero_iff_norm.mp hA.2,ht.1,hce,rfl⟩
    · rintro ⟨w,t,hA,hw,ht,hce,he⟩
      refine ⟨((p.1,w),t), ⟨⟨hA, ⟨ht, hce.trans (cdx24_normalCeiling_bounds T _ _).2⟩⟩,hce⟩, ?_⟩
      exact Prod.ext rfl he.symm
  rw [← he]
  exact hBc.image hfc

theorem cdx24_radialTrim_sub {D : Set (Euc 2)} {T : Set (Euc 2 × Euc 2)} :
    cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T ⊆
      D ×ˢ Metric.closedBall (0 : Euc 2) 1 := by
  rintro p ⟨w,t,hA,hw,ht,hce,he⟩
  refine ⟨hA.1, mem_closedBall_zero_iff.mpr ?_⟩
  rw [he,norm_smul, Real.norm_of_nonneg ht,hw,mul_one]
  exact hce.trans (cdx24_normalCeiling_bounds T _ _).2

/-- A protected point never gets removed: the distance from its unit-normal
ray endpoint to T is at most the remaining radial distance to the endpoint. -/
theorem cdx24_radialTrim_contains {D : Set (Euc 2)} {T : Set (Euc 2 × Euc 2)}
    (hsub : T ⊆ D ×ˢ Metric.closedBall (0 : Euc 2) 1) :
    T ⊆ cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T := by
  intro p hp
  have hD := (hsub hp).1
  have hv := mem_closedBall_zero_iff.mp (hsub hp).2
  by_cases hzero : p.2 = 0
  · refine ⟨torusBaseE0,0,⟨hD,mem_sphere_zero_iff_norm.mpr norm_torusBaseE0⟩,
      norm_torusBaseE0,le_rfl, ?_,by rw [hzero,zero_smul]⟩
    linarith [(cdx24_normalCeiling_bounds T p.1 torusBaseE0).1]
  · let w : Euc 2 := ‖p.2‖⁻¹ • p.2
    have hv0 : 0 < ‖p.2‖ := norm_pos_iff.mpr hzero
    have hw : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hv0,inv_mul_cancel₀ hv0.ne']
    have he : p.2 = ‖p.2‖ • w := by
      dsimp [w]; rw [smul_smul,mul_inv_cancel₀ hv0.ne',one_smul]
    have hd : dist (p.1,w) p = 1 - ‖p.2‖ := by
      rcases p with ⟨u,v⟩
      change max (dist u u) (dist w v) = 1 - ‖v‖
      change v = ‖v‖ • w at he
      rw [dist_self,max_eq_right dist_nonneg,dist_eq_norm]
      calc
        ‖w - v‖ = ‖(1 - ‖v‖) • w‖ := by
          rw [sub_smul,one_smul]
          exact congrArg (fun q : Euc 2 => ‖w - q‖) he
        _ = 1 - ‖v‖ := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ‖v‖),hw,mul_one]
    have hInf := Metric.infDist_le_dist_of_mem (x := (p.1,w)) hp
    rw [hd] at hInf
    refine ⟨w,‖p.2‖,⟨hD,mem_sphere_zero_iff_norm.mpr hw⟩,hw,hv0.le,?_,he⟩
    unfold cdx24NormalCeiling
    linarith [min_le_right (1/2 : ℝ) (Metric.infDist (p.1,w) T / 2)]

/-- The trim excludes every unit-normal contact outside the protected trace. -/
theorem cdx24_radialTrim_normalFace_sub {D : Set (Euc 2)} {T : Set (Euc 2 × Euc 2)}
    (hT : IsClosed T) (hne : T.Nonempty) :
    cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T ∩ {p | ‖p.2‖ = 1} ⊆ T := by
  rintro p ⟨⟨w,t,hA,hw,ht,hce,he⟩,hp⟩
  change ‖p.2‖ = 1 at hp
  rw [he,norm_smul,Real.norm_of_nonneg ht,hw,mul_one] at hp
  subst t
  rw [one_smul] at he
  have hceil : cdx24NormalCeiling T p.1 w = 1 :=
    le_antisymm (cdx24_normalCeiling_bounds T _ _).2 hce
  have hmem := cdx24_normalCeiling_eq_one_mem hT hne hceil
  rwa [← he] at hmem

/-- Compact fiberwise radial trimming repairs closed normal-face contacts
without deleting a protected torus/seam trace. No smoothness of this radial
ceiling is asserted. -/
theorem cdx24_exists_radialTrim_disj {D : Set (Euc 2)} (hD : IsCompact D)
    {T C : Set (Euc 2 × Euc 2)}
    (hT : IsCompact T) (hne : T.Nonempty)
    (hsub : T ⊆ D ×ˢ Metric.closedBall (0 : Euc 2) 1)
    (hTC : Disjoint T C)
    (hContact : (D ×ˢ Metric.closedBall (0 : Euc 2) 1) ∩ C ⊆ {p | ‖p.2‖ = 1}) :
    ∃ B : Set (Euc 2 × Euc 2), IsCompact B ∧
      T ⊆ B ∧ B ⊆ D ×ˢ Metric.closedBall (0 : Euc 2) 1 ∧ Disjoint B C := by
  refine ⟨cdx24RadialTrim (D ×ˢ Metric.sphere (0 : Euc 2) 1) T,
    cdx24_radialTrim_isCompact hD T, cdx24_radialTrim_contains hsub,
    cdx24_radialTrim_sub, ?_⟩
  rw [Set.disjoint_left]
  intro p hp hc
  exact Set.disjoint_left.mp hTC
    (cdx24_radialTrim_normalFace_sub hT.isClosed hne
      ⟨hp,hContact ⟨cdx24_radialTrim_sub hp,hc⟩⟩) hc

#print axioms cdx24_normalCeiling_bounds
#print axioms cdx24_normalCeiling_continuous
#print axioms cdx24_normalCeiling_eq_one_mem
#print axioms cdx24_radialTrim_isCompact
#print axioms cdx24_radialTrim_sub
#print axioms cdx24_radialTrim_contains
#print axioms cdx24_radialTrim_normalFace_sub
#print axioms cdx24_exists_radialTrim_disj
end Poincare4DModern.Core
