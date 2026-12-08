import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_BalancedWhitneyModel4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_WhitneyInsertionRoom4D

/-! A smooth modification of the zero section on a legal prepared input. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Filter Metric Function Poincare4DModern.DiffTop
open scoped Manifold ContDiff Topology Classical

private def plane := euc2ProdToEuc4CLM.comp
  ((ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2))

private theorem plane_eq (v : Euc 2) : plane v = flatPlane v := by
  apply vec4_ext <;> rfl

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}

private theorem scaled_insert (Qv : P1APreparedStage3Output_v5 η P)
    (k : Qv.Q.S.κ) (u : ClosedD2) {b d R : ℝ} (hd : 0 < d) (hR : 0 < R)
    (hu : ‖u.1‖ + d < 1) (hObs : Disjoint (closedBall ((Qv.Q.S.whitney k).core u) R)
      (cdxAstra25_whitneyInsertObs Qv k u b d)) :
    let W := Qv.Q.S.whitney k
    ∃ (F : Euc 2 → M) (v : Bool → Bool → ClosedD2),
      ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ F ∧
      (∀ z, d ≤ ‖z - u.1‖ → F z = discCoreMap4D W z) ∧
      F '' ClosedD2 ⊆ Set.range W.framing ∧
      (∀ z : ClosedD2, F z.1 ≠ W.core z → F z.1 ∉ cdxAstra25_whitneyInsertObs Qv k u b d) ∧
      (∀ s side, ‖(v s side).1 - u.1‖ < d) ∧
      (∀ s, v s true ≠ v s false ∧ F (v s true).1 = F (v s false).1 ∧
          IsManifoldTransverseAt 4 F F (v s true).1 (v s false).1) ∧
      F (v true true).1 ≠ F (v false true).1 ∧
      (∀ z : ClosedD2, Injective (fderiv ℝ (chartAt Euc4 (F z.1) ∘ F) z.1)) := by
  intro W
  let z₀ := plane u.1
  have hz₀ : W.extMap z₀ = W.core u := W.extMap_eq (u,⟨0,mem_closedBall_self zero_le_one⟩)
  have hbij := Qv.Q.S.whitney_bij_fderiv k (u,⟨0,mem_closedBall_self zero_le_one⟩)
  obtain ⟨V,hV,hVInj⟩ := locally_inj_of_bijective_fderiv W.contMDiff_extMap.contMDiffAt hbij
  obtain ⟨j,hj,hball⟩ := Metric.mem_nhds_iff.mp hV
  have hInj : InjOn W.extMap (ball z₀ j) := hVInj.mono hball
  let U := (ball z₀ j ∩ {p : Euc4 | ‖euc4FstCLM p‖ < 1 ∧ ‖euc4SndCLM p‖ < 1}) ∩
    W.extMap ⁻¹' ball (W.core u) R
  have hU : IsOpen U := (isOpen_ball.inter
    ((isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
      (isOpen_lt euc4SndCLM.continuous.norm continuous_const))).inter
        (isOpen_ball.preimage W.contMDiff_extMap.continuous)
  have hzU : z₀ ∈ U := by
    refine ⟨⟨mem_ball_self hj,?_⟩,?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).1‖ < 1 ∧ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (u.1,0))).2‖ < 1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨by linarith,by simp⟩
    · change W.extMap z₀ ∈ ball (W.core u) R; rw [hz₀]; exact mem_ball_self hR
  obtain ⟨a,ha,haU⟩ := Metric.isOpen_iff.mp hU z₀ hzU
  let m := cdxAstra25_balancedWhitneyModel
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Euc 2) 7).exists_bound_of_continuousOn
    cdxAstra25_balancedWhitney_regular.1.continuous.continuousOn
  let L := max B 1 + 7
  have hL : 0 < L := by dsimp [L]; linarith [le_max_right B 1]
  let t := min a d / (2*L)
  have ht : 0 < t := div_pos (lt_min ha hd) (by positivity)
  have htL : t*(2*L) = min a d := div_mul_cancel₀ _ (by positivity)
  have h7 : t*7 < d := by
    have h : 7 < 2*L := by dsimp [L]; linarith [le_max_right B 1]
    linarith [mul_lt_mul_of_pos_left h ht,min_le_right a d]
  let arg (z : Euc 2) := t⁻¹ • (z - u.1)
  let H (z : Euc 2) := z₀ + t • m (arg z)
  let F := W.extMap ∘ H
  have harg (z : Euc 2) : t*‖arg z‖ = ‖z-u.1‖ := by
    simp [arg,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ht.le),ht.ne']
  have hInner (z : Euc 2) (hz : ‖arg z‖ ≤ 7) : H z ∈ U := by
    apply haU
    rw [Metric.mem_ball,dist_eq_norm]
    simp only [H,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le]
    have hh := hB (arg z) (mem_closedBall_zero_iff.mpr hz)
    have h : B < 2*L := by dsimp [L]; linarith [le_max_left B 1,le_max_right B 1]
    linarith [mul_lt_mul_of_pos_left (hh.trans_lt h) ht,min_le_left a d]
  have hflat (z : Euc 2) (hz : 7 ≤ ‖arg z‖) : H z = plane z := by
    change plane u.1 + t • cdxAstra25_balancedWhitneyModel (arg z) = _
    rw [cdxAstra25_balancedWhitney_flat hz,← plane_eq,← map_smul,← map_add]
    simp [arg,smul_smul,ht.ne']
  have hHandle (z : ClosedD2) : ∃ p : StandardHandle, handleToEuc4 p = H z.1 := by
    by_cases h : 7 ≤ ‖arg z.1‖
    · exact ⟨(z,⟨0,mem_closedBall_self zero_le_one⟩),(hflat _ h).symm⟩
    · have hq := (hInner _ (le_of_not_ge h)).1.2
      exact ⟨(⟨_,mem_closedBall_zero_iff.mpr hq.1.le⟩,⟨_,mem_closedBall_zero_iff.mpr hq.2.le⟩),
        euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  let lift (s side : Bool) := u.1 + t • cdxAstra25_kinkPreimage s side
  have hdist (s side : Bool) : ‖lift s side - u.1‖ < d := by
    simpa [lift,norm_smul,Real.norm_of_nonneg ht.le] using
      (mul_lt_mul_of_pos_left (cdxAstra25_balancedWhitney_preimage_norm s side) ht).trans h7
  let v (s side : Bool) : ClosedD2 :=
    ⟨lift s side, mem_closedBall_zero_iff.mpr (by linarith [hdist s side,norm_le_norm_sub_add (lift s side) u.1])⟩
  have hargV (s side : Bool) : arg (v s side).1 = cdxAstra25_kinkPreimage s side := by
    simp [arg,v,lift,smul_smul,ht.ne']
  have hHcd : ContDiff ℝ ∞ H := contDiff_const.add ((cdxAstra25_balancedWhitney_regular.1.comp
    ((contDiff_id.sub contDiff_const).const_smul t⁻¹)).const_smul t)
  have hDH (z : Euc 2) : fderiv ℝ H z = fderiv ℝ m (arg z) := by
    have hm := (cdxAstra25_balancedWhitney_regular.1.differentiable (by simp) (arg z)).hasFDerivAt
    have hD := ((hm.comp z (((hasFDerivAt_id z).sub_const u.1).const_smul t⁻¹)).const_smul t).const_add z₀
    rw [show fderiv ℝ H z = _ from hD.fderiv]
    ext1 w
    change t • (fderiv ℝ m (arg z)) (t⁻¹ • w) = _
    rw [map_smul,smul_smul,mul_inv_cancel₀ ht.ne',one_smul]
  have hbijH (z : ClosedD2) : Bijective (fderiv ℝ (chartAt Euc4 (F z.1) ∘ W.extMap) (H z.1)) := by
    obtain ⟨p,hp⟩ := hHandle z
    have hb := Qv.Q.S.whitney_bij_fderiv k p
    change Bijective (fderiv ℝ (chartAt Euc4 (W.extMap _) ∘ W.extMap) (handleToEuc4 p)) at hb
    rwa [hp] at hb
  have hchain (z : ClosedD2) :
      fderiv ℝ (chartAt Euc4 (F z.1) ∘ F) z.1 =
        (fderiv ℝ (chartAt Euc4 (F z.1) ∘ W.extMap) (H z.1)).comp (fderiv ℝ m (arg z.1)) := by
    change fderiv ℝ ((chartAt Euc4 (F z.1) ∘ W.extMap) ∘ H) _ = _
    rw [fderiv_comp _ (differentiableAt_of_fderiv_injective (hbijH z).1) (hHcd.differentiable (by simp) _),hDH]
  refine ⟨F,v,W.contMDiff_extMap.comp hHcd.contMDiff,?_,?_,?_,hdist,?_,?_,?_⟩
  · intro z hz
    have he : 7 ≤ ‖arg z‖ := by nlinarith [harg z]
    exact congrArg W.extMap (hflat _ he)
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨p,hp⟩ := hHandle ⟨z,hz⟩
    exact ⟨p,(W.extMap_eq p).symm.trans (congrArg W.extMap hp)⟩
  · intro z he
    have h : ‖arg z.1‖ < 7 := lt_of_not_ge fun h => he ((congrArg W.extMap (hflat _ h)).trans (discCoreMap4D_eq_core W z))
    exact disjoint_left.mp hObs (ball_subset_closedBall ((hInner _ h.le).2))
  · intro s
    obtain ⟨hn,he,hsg⟩ := cdxAstra25_balancedWhitney_crossings s
    have heH : H (v s true).1 = H (v s false).1 := by
      change z₀+t • m _ = z₀+t • m _
      rw [hargV,hargV]; exact congrArg (fun y => z₀+t • y) he
    have heF := congrArg W.extMap heH
    refine ⟨fun eq => hn (by rw [← hargV s true,← hargV s false,eq]),heF,?_⟩
    have hdet : LinearMap.det (transverseDiffMap rfl m m (cdxAstra25_kinkPreimage s true)
        (cdxAstra25_kinkPreimage s false)).toLinearMap ≠ 0 := by
      intro h0
      unfold transverseSign at hsg
      change (if 0 < _ then (1:ℤ) else if _ < 0 then -1 else 0) = _ at hsg
      change LinearMap.det (transverseDiffMap rfl cdxAstra25_balancedWhitneyModel cdxAstra25_balancedWhitneyModel _ _).toLinearMap = 0 at h0
      rw [h0] at hsg
      cases s <;> norm_num at hsg
    have hspan := (transverseDiffMap_det_ne_zero_iff rfl m m _ _).mp hdet
    intro hhit
    change LinearMap.range (fderiv ℝ (chartAt Euc4 (F (v s true).1) ∘ F) _).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (chartAt Euc4 (F (v s true).1) ∘ F) _).toLinearMap = ⊤
    rw [hchain (v s true),hhit,hchain (v s false),heH,hargV,hargV]
    let A := (fderiv ℝ (chartAt Euc4 (F (v s false).1) ∘ W.extMap) (H (v s false).1)).toLinearMap
    change LinearMap.range (A.comp (fderiv ℝ m (cdxAstra25_kinkPreimage s true)).toLinearMap) ⊔
      LinearMap.range (A.comp (fderiv ℝ m (cdxAstra25_kinkPreimage s false)).toLinearMap) = ⊤
    rw [LinearMap.range_comp,LinearMap.range_comp,← Submodule.map_sup,hspan,Submodule.map_top,LinearMap.range_eq_top]
    exact (hbijH (v s false)).2
  · intro eq
    have hV (s : Bool) : H (v s true).1 ∈ ball z₀ j :=
      (hInner _ (by rw [hargV]; exact (cdxAstra25_balancedWhitney_preimage_norm _ _).le)).1.1
    have he : H (v true true).1 = H (v false true).1 := hInj (hV _) (hV _) eq
    have hy := congrArg (fun z : Euc4 => (t⁻¹ • (z - z₀)) 1) he
    simp only [H,hargV,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ ht.ne',one_smul] at hy
    exact cdxAstra25_balancedWhitney_distinct_heights hy
  · intro z
    rw [hchain]
    exact (hbijH z).1.comp (cdxAstra25_balancedWhitney_regular.2 _)

/-- A concrete legal prepared input admits a regular modified zero section
with two distinct physical self-intersection points, inside the old framing.
Every altered value clears the actual protected sets at the new threshold. -/
theorem cdxAstra25_actual_whitney_core_insertion :
    let η := stage4TwoRoundEta_v4 (constControlRadius 1 one_pos)
    let P := a4WitnessDETInput (p1aPieceInputRadius η)
    ∃ (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv),
      SwarmP1AStage3ExtraFull η P Qv hLift ∧
      ∃ (k : Qv.Q.S.κ) (u : ClosedD2) (d : ℝ) (F : Euc 2 → Euc4)
        (v : Bool → Bool → ClosedD2),
        0 < d ∧ ‖u.1‖ + 4*d < Qv.Q.bandStart k ∧
        ContMDiff (𝓘(ℝ,Euc 2)) (𝓘(ℝ,Euc4)) ∞ F ∧
        (∀ z, d ≤ ‖z - u.1‖ → F z = discCoreMap4D (Qv.Q.S.whitney k) z) ∧
        F '' ClosedD2 ⊆ Set.range (Qv.Q.S.whitney k).framing ∧
        (∀ z : ClosedD2, F z.1 ≠ (Qv.Q.S.whitney k).core z →
          F z.1 ∉ cdxAstra25_whitneyInsertObs Qv k u (Qv.Q.bandStart k) d) ∧
        (∀ s side, ‖(v s side).1 - u.1‖ < d) ∧
        (∀ s, v s true ≠ v s false ∧ F (v s true).1 = F (v s false).1 ∧
          IsManifoldTransverseAt 4 F F (v s true).1 (v s false).1) ∧
        F (v true true).1 ≠ F (v false true).1 ∧
        (∀ z : ClosedD2, Injective (fderiv ℝ (chartAt Euc4 (F z.1) ∘ F) z.1)) := by
  intro η P
  obtain ⟨Qv,hLift,hFull,k,u,d,R,hd,hR,_,hu,_,hObs⟩ := cdxAstra25_euclidean_rebanded_whitney_room
  obtain ⟨F,v,h⟩ := scaled_insert Qv k u hd hR (by linarith [Qv.Q.bandStart_lt_half k]) hObs
  exact ⟨Qv,hLift,hFull,k,u,d,F,v,hd,hu,h⟩

#print axioms cdxAstra25_actual_whitney_core_insertion
end Poincare4DModern.Core
