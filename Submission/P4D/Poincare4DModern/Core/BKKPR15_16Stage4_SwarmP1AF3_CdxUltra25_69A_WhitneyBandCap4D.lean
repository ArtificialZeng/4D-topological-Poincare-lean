import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A normal thinning of the central Whitney framing makes it a literal
smooth cap, while preserving the core map, the actual carrier inclusion
and any prescribed outer band above the existing regular band start. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

theorem cdxUltra25_whitney_band_cap
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ)
    {a : ℝ} (ha : Qv.Q.bandStart k < a) (ha' : a < 1/2) :
    ∃ D : SmoothCap4D (Qv.Q.S.b_W k),
      (∀ u : Euc2, discCoreMap4D D.disc u = discCoreMap4D (Qv.Q.S.whitney k) u) ∧
      (∀ u : ClosedD2, D.disc.core u = (Qv.Q.S.whitney k).core u) ∧
      Set.range D.disc.framing ⊆ Set.range (Qv.Q.S.whitney k).framing ∧
      (∀ p : StandardHandle, a ≤ ‖(p.1 : Euc2)‖ →
        D.disc.framing p = (Qv.Q.S.whitney k).framing p) := by
  classical
  let W := Qv.Q.S.whitney k
  let s := Qv.Q.bandStart k
  have hs : 0 < s := Qv.Q.bandStart_pos k
  have ha0 : 0 < a := hs.trans ha
  have hs1 : s < 1 := (Qv.Q.bandStart_lt_half k).trans (by norm_num)
  have hclear (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ < 1)
      (hband : (p.2 : Euc2) = 0 ∨ s ≤ ‖(p.1 : Euc2)‖) :
      W.framing p ∉ Set.range (Qv.Q.S.b_W k).map := by
    rintro ⟨q,hq⟩
    have hq1 : ‖(q.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have heq : W.framing p = W.framing q.1 := hq.symm.trans (W.agrees_boundary q).symm
    by_cases hpz : (p.2 : Euc2) = 0
    · by_cases hqz : (q.1.2 : Euc2) = 0
      · have hp' : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hpz
        have hq' : q.1.2 = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext hqz
        have hp'' : p = (p.1,⟨0,mem_closedBall_self zero_le_one⟩) := Prod.ext rfl hp'
        have hq'' : q.1 = (q.1.1,⟨0,mem_closedBall_self zero_le_one⟩) := Prod.ext rfl hq'
        have hco : W.core p.1 = W.core q.1.1 := by
          change W.framing (p.1,⟨0,mem_closedBall_self zero_le_one⟩) =
            W.framing (q.1.1,⟨0,mem_closedBall_self zero_le_one⟩)
          exact hp'' ▸ hq'' ▸ heq
        have hne : (k,q.1.1) ≠ (k,p.1) := by
          intro h
          have hqeq : q.1.1 = p.1 := congrArg Prod.snd h
          rw [hqeq] at hq1
          linarith
        have hb := Qv.badCentral k q.1.1 ⟨k,p.1,hne,hco.symm⟩
        linarith
      · have h := Qv.Q.band_regular_injective k p q.1 hband
          (Or.inr (by rw [hq1]; exact hs1.le)) (Or.inr hqz) heq
        have hn := congrArg (fun p : StandardHandle => ‖(p.1 : Euc2)‖) h
        linarith
    · have h := Qv.Q.band_regular_injective k p q.1 hband
        (Or.inr (by rw [hq1]; exact hs1.le)) (Or.inl hpz) heq
      have hn := congrArg (fun p : StandardHandle => ‖(p.1 : Euc2)‖) h
      linarith
  let _ : CompactSpace StandardHandle := swarmW04E_compactSpace_handle
  let _ : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  let Bad : Set StandardHandle := {p | ‖(p.1 : Euc2)‖ ≤ s ∧
    W.framing p ∈ Set.range (Qv.Q.S.b_W k).map}
  have hBad : IsCompact Bad := by
    have hZ : IsClosed (Set.range (Qv.Q.S.b_W k).map) :=
      (isCompact_range (Qv.Q.S.b_W k).isEmbedding.continuous).isClosed
    exact ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
      (hZ.preimage W.framing.continuous)).isCompact
  obtain ⟨ρ,hρ,hρ1,hsmall⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ s → ‖(p.2 : Euc2)‖ ≤ ρ →
        W.framing p ∉ Set.range (Qv.Q.S.b_W k).map := by
    by_cases hne : Bad.Nonempty
    · obtain ⟨p,hp,hmin⟩ := hBad.exists_isMinOn hne
        ((continuous_subtype_val.comp continuous_snd).norm.continuousOn)
      have hpos : 0 < ‖(p.2 : Euc2)‖ := by
        rw [norm_pos_iff]
        intro hz
        exact hclear p (hp.1.trans_lt hs1) (Or.inl hz) hp.2
      let ρ : ℝ := min 1 (‖(p.2 : Euc2)‖ / 2)
      have hlt : ρ < ‖(p.2 : Euc2)‖ := (min_le_right _ _).trans_lt (half_lt_self hpos)
      refine ⟨ρ,lt_min one_pos (half_pos hpos),min_le_left _ _,fun q hq1 hq2 hq => ?_⟩
      have hle : ‖(p.2 : Euc2)‖ ≤ ‖(q.2 : Euc2)‖ := hmin ⟨hq1,hq⟩
      exact (not_lt_of_ge (hle.trans hq2)) hlt
    · exact ⟨1,one_pos,le_rfl,fun p hp _ h => hne ⟨p,hp,h⟩⟩
  let lam : ℝ := a⁻¹
  have hlam : 0 < lam := inv_pos.mpr ha0
  have hslam : 0 < lam * s := mul_pos hlam hs
  have hslam1 : lam * s < 1 := by
    dsimp [lam]
    rw [←div_eq_inv_mul, div_lt_one ha0]
    exact ha
  let T : Euc4 → Euc4 := affDisc4DInv 0 lam ∘ thinNormalMap4D ρ (lam * s) ∘ affDisc4D 0 lam
  have hT_cd : ContDiff ℝ ∞ T := (contDiff_affDisc4DInv 0 lam).comp
    ((contDiff_thinNormalMap4D hslam hslam1).comp (contDiff_affDisc4D 0 lam))
  have hT_bij (z : Euc4) : Function.Bijective (fderiv ℝ T z) := by
    have hA := (contDiff_affDisc4D 0 lam).differentiable (by simp)
    have hB := (contDiff_thinNormalMap4D (ρ := ρ) hslam hslam1).differentiable (by simp)
    have hC := (contDiff_affDisc4DInv 0 lam).differentiable (by simp)
    dsimp only [T]
    rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
    exact (affDisc4DInv_bijective_fderiv 0 hlam.ne' _).comp
      ((thinNormalMap4D_bijective_fderiv hρ hρ1 hslam hslam1 _).comp
        (affDisc4D_bijective_fderiv 0 hlam.ne' _))
  have hT_prod (u w : Euc2) : T (euc2ProdToEuc4 (u,w)) =
      euc2ProdToEuc4 (u, thinNormalScale ρ (lam*s) (lam*‖u‖) • w) := by
    simp only [T, Function.comp_apply, affDisc4D, affDisc4DInv, thinNormalMap4D,
      euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero, norm_smul,
      Real.norm_eq_abs, abs_of_pos hlam, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
  let mapH : StandardHandle → StandardHandle := fun p =>
    let σ := thinNormalScale ρ (lam*s) (lam*‖(p.1 : Euc2)‖)
    (p.1, ⟨σ • p.2.1, by
      have hσ0 : 0 ≤ σ := hρ.le.trans (thinNormalScale_bounds hρ1 _).1
      have hσ1 : σ ≤ 1 := (thinNormalScale_bounds hρ1 _).2
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hσ0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc2)]⟩)
  have hmapH (p : StandardHandle) : T (handleToEuc4 p) = handleToEuc4 (mapH p) := hT_prod _ _
  have hmapH_out (p : StandardHandle) (hp : a ≤ ‖(p.1 : Euc2)‖) : mapH p = p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change thinNormalScale ρ (lam*s) (lam*‖(p.1 : Euc2)‖) • p.2.1 = p.2.1
    have hlama : lam * a = 1 := inv_mul_cancel₀ ha0.ne'
    have hge : 1 ≤ lam * ‖(p.1 : Euc2)‖ := hlama ▸ mul_le_mul_of_nonneg_left hp hlam.le
    rw [thinNormalScale_eq_one hslam1 (by linarith : (1+lam*s)/2 ≤ lam*‖(p.1:Euc2)‖),one_smul]
  have hmapH_clear (p : StandardHandle) (hp : ‖(p.1 : Euc2)‖ < 1) :
      W.framing (mapH p) ∉ Set.range (Qv.Q.S.b_W k).map := by
    by_cases h : s ≤ ‖(p.1 : Euc2)‖
    · exact hclear (mapH p) hp (Or.inr h)
    · have h' : ‖(p.1 : Euc2)‖ ≤ s := le_of_lt (lt_of_not_ge h)
      apply hsmall (mapH p) h'
      change ‖thinNormalScale ρ (lam*s) (lam*‖(p.1 : Euc2)‖) • p.2.1‖ ≤ ρ
      rw [thinNormalScale_eq_rho hslam1 (mul_le_mul_of_nonneg_left h' hlam.le),
        norm_smul, Real.norm_of_nonneg hρ.le]
      exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2)
  let E : Euc4 → M := W.extMap ∘ T
  have hE_cd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E :=
    W.contMDiff_extMap.comp hT_cd.contMDiff
  have hE_bij (p : StandardHandle) : Function.Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    have hbij : Function.Bijective
        (fderiv ℝ (chartAt Euc4 (W.extMap (T (handleToEuc4 p))) ∘ W.extMap) (T (handleToEuc4 p))) := by
      rw [hmapH p]; exact Qv.Q.S.whitney_bij_fderiv k (mapH p)
    exact swarmW04D_bij_comp W.contMDiff_extMap.contMDiffAt hbij
      (hT_cd.differentiable (by simp) _) (hT_bij _)
  let D : CInfFramedDisc (Qv.Q.S.b_W k) := {
    framing := ⟨fun p => E (handleToEuc4 p),hE_cd.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      change W.extMap (T (handleToEuc4 p.1)) = _
      rw [hmapH, hmapH_out p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; linarith),W.extMap_eq]
      exact W.agrees_boundary p
    disjoint_K := W.disjoint_K.mono_left (by
      rintro _ ⟨p,rfl⟩
      change W.extMap (T (handleToEuc4 p)) ∈ _
      rw [hmapH,W.extMap_eq]; exact ⟨mapH p,rfl⟩)
    locally_injective := locally_injective_of_bij_fderiv_disc hE_cd hE_bij
    extMap := E
    contMDiff_extMap := hE_cd
    extMap_eq := fun _ => rfl }
  have hD_eq (p : StandardHandle) : D.framing p = W.framing (mapH p) := by
    change W.extMap (T (handleToEuc4 p)) = _
    rw [hmapH,W.extMap_eq]
  let C : SmoothCap4D (Qv.Q.S.b_W k) :=
    ⟨D,hE_bij,by
      rw [Set.disjoint_left]
      rintro _ ⟨p,hp,rfl⟩
      rw [hD_eq]
      exact hmapH_clear p (mem_ball_zero_iff.mp hp)⟩
  refine ⟨C,?_,?_,?_,?_⟩
  · intro u
    change W.extMap (T (euc2ProdToEuc4 (u,0))) = W.extMap (euc2ProdToEuc4 (u,0))
    rw [hT_prod,smul_zero]
  · intro u
    change D.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hD_eq]
    change W.framing (_, ⟨thinNormalScale ρ (lam*s) (lam*‖(u : Euc2)‖) • (0:Euc2),_⟩) = W.framing (_, ⟨0,_⟩)
    simp
  · rintro _ ⟨p,rfl⟩
    exact ⟨mapH p,(hD_eq p).symm⟩
  · intro p hp
    change D.framing p = W.framing p
    rw [hD_eq,hmapH_out p hp]

#print axioms cdxUltra25_whitney_band_cap
end Poincare4DModern.Core
