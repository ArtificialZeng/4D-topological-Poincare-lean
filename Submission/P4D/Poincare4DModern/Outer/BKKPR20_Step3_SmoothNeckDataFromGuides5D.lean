import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapFrameMatches5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local assembly of the actual two blended necks, with a common arbitrary
small width and cap scale. This constructs every field of the smooth neck
record from the two existing regular guide tubes and their fixed old cap
charts, leaving only placement/clearance of those guide tubes to the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open scoped ContDiff Manifold Topology
open Set Metric Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer

/-- Actual regular double-tube neck data from both endpoint-blended guide charts.
The output retains the explicit guide-blend maps, not merely an arbitrary
inhabitant, so quantitative cap isolation applies to this very neck. -/
theorem exists_smoothNeckData_from_guides
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} (G₀ L₀ : AnnularCInfFramedSphere M K)
    (v₁ v₂ : Euc 2) (D₁ D₂ : NeckBlendData_A6)
    (E₁ E₂ : Euc4→M) {U₁ U₂ : Set Euc4}
    (hE₁ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E₁)
    (hE₂ : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E₂)
    (hEi₁ : Set.InjOn E₁ U₁) (hEi₂ : Set.InjOn E₂ U₂)
    (hEb₁ : ∀ z∈U₁, Function.Bijective (fderiv ℝ (chartAt Euc4 (E₁ z) ∘ E₁) z))
    (hEb₂ : ∀ z∈U₂, Function.Bijective (fderiv ℝ (chartAt Euc4 (E₂ z) ∘ E₂) z))
    {ρ₁ ρ₂ : ℝ} (hρ₁ : 0<ρ₁) (hρ₂ : 0<ρ₂)
    (hbox₁ : step3GuideBox ρ₁ ⊆ U₁) (hbox₂ : step3GuideBox ρ₂ ⊆ U₂)
    (hK₁ : ∀ z∈step3GuideBox ρ₁, (euc4ToEuc2Prod z).1≠0 → E₁ z∉K)
    (hK₂ : ∀ z∈step3GuideBox ρ₂, (euc4ToEuc2Prod z).1≠0 → E₂ z∉K)
    (hcap₁₀ : ∀ δ u, D₁.cap₀ δ u=δ•blendCapMap 0 u)
    (hcap₁₁ : ∀ δ u, D₁.cap₁ δ u=δ•blendCapMap 1 u)
    (hcap₂₀ : ∀ δ u, D₂.cap₀ δ u=δ•blendCapMap 1 u)
    (hcap₂₁ : ∀ δ u, D₂.cap₁ δ u=δ•blendCapMap 0 u)
    (hF₁₀ : ∀ z∈Metric.ball (0:Euc4) D₁.r_H,
      E₁ (D₁.H₀ z)=step3CapFrameMap G₀ neckSouthStereoInv v₁ (ContinuousLinearEquiv.refl ℝ (Euc 2)) z)
    (hF₁₁ : ∀ z∈Metric.ball (0:Euc4) D₁.r_H,
      E₁ (D₁.H₁ z)=step3CapFrameMap L₀ (neckGnomonicInv 1) 0 reflectV1Euc2CLE z)
    (hF₂₀ : ∀ z∈Metric.ball (0:Euc4) D₂.r_H,
      E₂ (D₂.H₀ z)=step3CapFrameMap L₀ (neckGnomonicInv (-1)) 0 (ContinuousLinearEquiv.refl ℝ (Euc 2)) z)
    (hF₂₁ : ∀ z∈Metric.ball (0:Euc4) D₂.r_H,
      E₂ (D₂.H₁ z)=step3CapFrameMap G₀ neckSouthStereoInv v₂ (reflectV1Euc2CLE.trans reflectV0Euc2CLE) z) :
    ∃ δ₀>0, ∃ ε₀>0, ε₀≤1/16 ∧
      ∀ δ, 0<δ → δ≤δ₀ → ∀ ε, 0<ε → ε≤ε₀ →
      ∀ (Φ Ψ : SmoothS2Diffeo),
        (∀ w, Φ.toFun w=mobiusBoostZ (mobiusSouthParam δ) w) →
        (∀ w, Ψ.toFun w=sphereLatStretch δ⁻¹ w) →
      ∀ (hb₀ : ‖(0:Euc 2)‖+δ*ε≤1) (hb₁ : ‖v₁‖+δ*ε≤1) (hb₂ : ‖v₂‖+δ*ε≤1),
      ∀ (hr : 0<δ*ε),
      let L := (L₀.reparamS2 Ψ).shiftFrame 0 (δ*ε) hr hb₀
      let G := G₀.reparamS2 Φ
      ∃ N : SmoothDoubleTubeNeckData L G v₁ v₂ (δ*ε) hr hb₁ hb₂,
        N.ε₁=ε ∧ N.ε₂=ε ∧ N.ψ₁=E₁∘D₁.Φ_final δ ∧ N.ψ₂=E₂∘D₂.Φ_final δ ∧
        Set.InjOn N.ψ₁ D₁.B_cyl ∧ Set.InjOn N.ψ₂ D₂.B_cyl ∧
        (∀ z∈D₁.B_cyl, D₁.Φ_final δ z∈step3GuideBox ρ₁) ∧
        (∀ z∈D₂.B_cyl, D₂.Φ_final δ z∈step3GuideBox ρ₂) := by
  obtain ⟨d₁,hd₁,hblend₁⟩ := D₁.exists_neckBlend_in_guide E₁ hE₁ hEi₁ hEb₁ hρ₁ hbox₁
  obtain ⟨d₂,hd₂,hblend₂⟩ := D₂.exists_neckBlend_in_guide E₂ hE₂ hEi₂ hEb₂ hρ₂ hbox₂
  obtain ⟨d₃,hd₃,hflat₁⟩ := D₁.exists_neckBlend_guide_flatStrips E₁ _ _ hF₁₀ hF₁₁
  obtain ⟨d₄,hd₄,hflat₂⟩ := D₂.exists_neckBlend_guide_flatStrips E₂ _ _ hF₂₀ hF₂₁
  obtain ⟨η,hη,hreg⟩ := exists_neckModelMapZ_uniform_width
  let δ₀ := min (min d₁ d₂) (min d₃ d₄)
  let ε₀ := min (min D₁.ε D₂.ε) η
  have hδ₀ : 0<δ₀ := lt_min (lt_min hd₁ hd₂) (lt_min hd₃ hd₄)
  have hε₀ : 0<ε₀ := lt_min (lt_min D₁.ε_pos D₂.ε_pos) hη
  have hε₀le : ε₀≤1/16 := (min_le_left _ _).trans ((min_le_left _ _).trans D₁.ε_le)
  refine ⟨δ₀,hδ₀,ε₀,hε₀,hε₀le,?_⟩
  intro δ hδ hδle ε hε hεle Φ Ψ hΦ hΨ hb₀ hb₁ hb₂ hr
  have hε₁ : ε≤D₁.ε := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : ε≤D₂.ε := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεη : ε≤η := hεle.trans (min_le_right _ _)
  have hε16 : ε≤1/16 := hεle.trans hε₀le
  let L := (L₀.reparamS2 Ψ).shiftFrame 0 (δ*ε) hr hb₀
  let G := G₀.reparamS2 Φ
  let ψ₁ := E₁∘D₁.Φ_final δ
  let ψ₂ := E₂∘D₂.Φ_final δ
  obtain ⟨hsm₁,hinj₁,hb₁raw,hshaft₁⟩ := hblend₁ δ hδ (hδle.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨hsm₂,hinj₂,hb₂raw,hshaft₂⟩ := hblend₂ δ hδ (hδle.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨hlo₁,hhi₁⟩ := hflat₁ δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_left _ _))) ε hε hε₁
  obtain ⟨hlo₂,hhi₂⟩ := hflat₂ δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_right _ _))) ε hε hε₂
  have hp₁ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2-1/2|≤1/8) :
      neckModelMapZ (1/2) ε (p.1.1,p.2.1)∈D₁.B_cyl :=
    D₁.neck_source_mem_cyl (Or.inl rfl) hε hε₁ p.1 p.2.1 (hp.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
  have hp₂ (p : SphereS2 × ClosedD2) (hp : |p.1.1 2+1/2|≤1/8) :
      neckModelMapZ (-1/2) ε (p.1.1,p.2.1)∈D₂.B_cyl := by
    have hp' : |p.1.1 2-(-1/2)|≤1/8 := by simpa [show (-1/2:ℝ)= -(1/2) by ring,sub_neg_eq_add] using hp
    exact D₂.neck_source_mem_cyl (Or.inr rfl) hε hε₂ p.1 p.2.1 (hp'.trans (by norm_num))
      ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))
  have hK₁' (p : SphereS2 × ClosedD2) (hp : |p.1.1 2-1/2|≤1/8) :
      ψ₁ (neckModelMapZ (1/2) ε (p.1.1,p.2.1))∉K := by
    let z := neckModelMapZ (1/2) ε (p.1.1,p.2.1)
    have hshaft := (neckModelMapZ_blendCylinder (Or.inl rfl) hε hε16 p.1 p.2.1
      (hp.trans (by norm_num)) ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))).1
    exact hK₁ _ (hb₁raw z (hp₁ p hp)).1 (hshaft₁ z (hp₁ p hp) hshaft.le)
  have hK₂' (p : SphereS2 × ClosedD2) (hp : |p.1.1 2+1/2|≤1/8) :
      ψ₂ (neckModelMapZ (-1/2) ε (p.1.1,p.2.1))∉K := by
    let z := neckModelMapZ (-1/2) ε (p.1.1,p.2.1)
    have hp' : |p.1.1 2-(-1/2)|≤1/8 := by simpa [show (-1/2:ℝ)= -(1/2) by ring,sub_neg_eq_add] using hp
    have hshaft := (neckModelMapZ_blendCylinder (Or.inr rfl) hε hε16 p.1 p.2.1
      (hp'.trans (by norm_num)) ((mem_closedBall_zero_iff.mp p.2.2).trans (by norm_num))).1
    exact hK₂ _ (hb₂raw z (hp₂ p hp)).1 (hshaft₂ z (hp₂ p hp) hshaft.le)
  have hreg₁ := hreg ε hε hεη (1/2) (Or.inl rfl)
  have hreg₂ : ∀ p : SphereS2 × ClosedD2, |p.1.1 2+1/2|≤1/8 →
      Function.Bijective (fderiv ℝ (fun z : Euc4 => neckModelMapZ (-1/2) ε
        (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
        (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))) := by
    intro p hp
    apply hreg ε hε hεη (-1/2) (Or.inr rfl) p
    simpa [show (-1/2:ℝ)= -(1/2) by ring,sub_neg_eq_add] using hp
  have hflat₁₀ (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      ψ₁ (neckFlatLower ε u v)=(G.shiftFrame v₁ (δ*ε) hr hb₁).extMap (smoothSouthCapDisk u,v) := by
    have h := hlo₁ u v hu hv
    rw [hcap₁₀] at h
    exact h.trans (step3_capFrame_match_Gpos G₀ hδ Φ hΦ v₁ (δ*ε) hr hb₁ u v (hu.trans_lt (by norm_num)))
  have hflat₁₁ (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      ψ₁ (neckFlatUpper ε u v)=L.extMap (smoothNorthCapDiskL u,v) := by
    have h := hhi₁ u v hu hv
    rw [hcap₁₁] at h
    exact h.trans (step3_capFrame_match_Lnorth L₀ hδ Ψ hΨ (δ*ε) hr hb₀ u v (hu.trans_lt (by norm_num)))
  have hflat₂₀ (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      ψ₂ (neckFlatLower ε u v)=L.extMap (smoothSouthCapDiskL u,v) := by
    have h := hlo₂ u v hu hv
    rw [hcap₂₀] at h
    exact h.trans (step3_capFrame_match_Lsouth L₀ hδ Ψ hΨ (δ*ε) hr hb₀ u v (hu.trans_lt (by norm_num)))
  have hflat₂₁ (u v : Euc 2) (hu : ‖u‖≤5/2) (hv : ‖v‖≤3/2) :
      ψ₂ (neckFlatUpper ε u v)=(G.shiftFrame v₂ (δ*ε) hr hb₂).reverseOrientZ4D.extMap
        (reflectZEuc3CLE (smoothSouthCapDisk u),v) := by
    have h := hhi₂ u v hu hv
    rw [hcap₂₁] at h
    exact h.trans (step3_capFrame_match_Gneg G₀ hδ Φ hΦ v₂ (δ*ε) hr hb₂ u v (hu.trans_lt (by norm_num)))
  let N := SmoothDoubleTubeNeckData.ofFlatStrips L G v₁ v₂ (δ*ε) hr hb₁ hb₂
    hε hε hε16 hε16 hreg₁ hreg₂ ψ₁ ψ₂ hsm₁ hsm₂ hK₁' hK₂'
    (fun p hp => (hb₁raw _ (hp₁ p hp)).2) (fun p hp => (hb₂raw _ (hp₂ p hp)).2)
    hflat₁₀ hflat₁₁ hflat₂₀ hflat₂₁
  exact ⟨N,rfl,rfl,rfl,rfl,hinj₁,hinj₂,fun z hz => (hb₁raw z hz).1,fun z hz => (hb₂raw z hz).1⟩

#print axioms exists_smoothNeckData_from_guides
end Poincare4DModern.Outer
