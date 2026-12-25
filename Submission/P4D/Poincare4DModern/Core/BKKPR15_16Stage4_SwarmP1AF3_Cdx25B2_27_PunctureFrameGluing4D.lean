import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_25_NeckFrameExactPatch4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Glue the actual relative neck framing into the stereographically
parametrized complement of the sphere. Agreement on an open overlap
is literal in all four coordinates. A compactness step gives a
single positive framing width on the entire closed punctured disk. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

theorem cdx25B2_product_param_regular
    {f g : Euc 2 → Euc 2} {u w : Euc 2}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g w)
    (hfb : Bijective (fderiv ℝ f u)) (hgb : Bijective (fderiv ℝ g w)) :
    Bijective (fderiv ℝ (fun z : Euc4 =>
      euc2ProdToEuc4 (f (euc4FstCLM z),g (euc4SndCLM z))) (euc2ProdToEuc4 (u,w))) := by
  let z := euc2ProdToEuc4 (u,w)
  have hE : euc4ToEuc2Prod z = (u,w) := euc4ToEuc2Prod_euc2ProdToEuc4 _
  have h₁ : euc4FstCLM z = u := congrArg Prod.fst hE
  have h₂ : euc4SndCLM z = w := congrArg Prod.snd hE
  have hf' : HasFDerivAt f (fderiv ℝ f u) (euc4FstCLM z) := by rw [h₁]; exact hf.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g w) (euc4SndCLM z) := by rw [h₂]; exact hg.hasFDerivAt
  have hfd := euc2ProdToEuc4CLM.hasFDerivAt.comp z
    ((hf'.comp z euc4FstCLM.hasFDerivAt).prodMk (hg'.comp z euc4SndCLM.hasFDerivAt))
  change Bijective (fderiv ℝ (fun z : Euc4 => euc2ProdToEuc4
    (f (euc4FstCLM z),g (euc4SndCLM z))) z)
  have he : (fun z : Euc4 => euc2ProdToEuc4 (f (euc4FstCLM z),g (euc4SndCLM z))) =
      euc2ProdToEuc4CLM ∘ fun z => ((f ∘ euc4FstCLM) z,(g ∘ euc4SndCLM) z) := rfl
  rw [he,hfd.fderiv]
  exact euc4ProdCLE.symm.bijective.comp ((hfb.prodMap hgb).comp euc4ProdCLE.bijective)

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Assemble the neck patch with the raw sphere frame on the complement.
The only geometric inputs to this theorem are the two spherical
parameter charts and the overlap relation; the rank-four smoothness
and the uniform normal-width conclusion are proved. -/
theorem cdx25B2_glue_puncture_frame
    {K : Set M} (G : CInfFramedSphere M K)
    (hG : ∀ (q : SphereS2) (w : ClosedD2), Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (q,w)) ∘ sphereLocalFramedMap4D G q)
        (euc2ProdToEuc4 (sphereLocalCoord4D q,w.1))))
    (σ γ : Euc 2 → Euc 3) {I O : Set (Euc 2)}
    (hI : IsOpen I) (hO : IsOpen O)
    (hIO : Metric.closedBall (0 : Euc 2) 1 ⊆ I ∪ O)
    (hσcd : ContDiffOn ℝ ∞ σ (I ∪ O))
    (hσS : ∀ u ∈ I ∪ O, ‖σ u‖ = 1)
    (hσimm : ∀ u ∈ I ∪ O, Injective (fderiv ℝ σ u))
    (v : Euc 2 → Euc 2) (hvcd : ContDiffOn ℝ ∞ v O)
    (hvbij : ∀ u ∈ O, Bijective (fderiv ℝ v u))
    {a b d R : ℝ} (hd : 0 < d)
    (hV : ∀ u ∈ O, ‖v u‖ ≤ b ∧ σ u = γ (v u))
    (hOverlap : ∀ u ∈ I ∩ O, (a+b)/2 ≤ ‖v u‖)
    (hBdy : ∀ u : Euc 2, ‖u‖ = 1 → u ∈ O ∧ v u = R • u ∧ ‖v u‖ ≤ a)
    {J : Set Euc4} (H : Euc4 → M) (n : Euc 2 → Euc 2)
    (hJ : IsOpen J)
    (hSub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) b ×ˢ
      Metric.closedBall (0 : Euc 2) d) ⊆ J)
    (hHcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ H J)
    (hHbij : ∀ z ∈ J, Bijective (fderiv ℝ (chartAt Euc4 (H z) ∘ H) z))
    (hHrange : H '' J ⊆ Set.range G.framing)
    (hHcore : ∀ u : Euc 2, ‖u‖ ≤ b → H (euc2ProdToEuc4 (u,0)) = G.extMap (γ u,0))
    (Fstr : Euc4 → M) (x : Euc 2)
    (hHinner : ∀ u w : Euc 2, ‖u‖ ≤ a → ‖w‖ ≤ d →
      H (euc2ProdToEuc4 (u,w)) = Fstr (euc2ProdToEuc4 (x+w,u)))
    (hHouter : ∀ u w : Euc 2, (a+b)/2 ≤ ‖u‖ → ‖u‖ ≤ b → ‖w‖ ≤ d →
      H (euc2ProdToEuc4 (u,w)) = G.extMap (γ u,n w))
    (hn0 : n 0 = 0) (hnb : Bijective (fderiv ℝ n 0))
    {Vn : Set (Euc 2)} (hVn : IsOpen Vn) (hVn0 : 0 ∈ Vn) (hncd : ContDiffOn ℝ ∞ n Vn) :
    ∃ (ρ : ℝ) (W : Set Euc4) (F : Euc4 → M),
      0 < ρ ∧ IsOpen W ∧
      euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) ρ) ⊆ W ∧
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F W ∧
      (∀ z ∈ W, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      F '' W ⊆ Set.range G.framing ∧
      (∀ u : Euc 2, ‖u‖ ≤ 1 → F (euc2ProdToEuc4 (u,0)) = G.extMap (σ u,0)) ∧
      (∀ u w : Euc 2, ‖u‖ ≤ 1 → u ∈ O → ‖v u‖ ≤ a → ‖w‖ ≤ ρ →
        F (euc2ProdToEuc4 (u,w)) = Fstr (euc2ProdToEuc4 (x+w,v u))) ∧
      (∀ u w : Euc 2, ‖u‖ = 1 → ‖w‖ ≤ ρ →
        F (euc2ProdToEuc4 (u,w)) = Fstr (euc2ProdToEuc4 (x+w,R • u))) := by
  let N := Vn ∩ n ⁻¹' Metric.ball (0 : Euc 2) 1 ∩ Metric.ball (0 : Euc 2) d
  have hN : IsOpen N := (hncd.continuousOn.isOpen_inter_preimage hVn Metric.isOpen_ball).inter Metric.isOpen_ball
  have hnN : (0 : Euc 2) ∈ N := ⟨⟨hVn0,by rw [Set.mem_preimage,hn0]; exact Metric.mem_ball_self zero_lt_one⟩,Metric.mem_ball_self hd⟩
  let Ui := euc4FstCLM ⁻¹' I ∩ euc4SndCLM ⁻¹' N
  let Uo := euc4FstCLM ⁻¹' O ∩ euc4SndCLM ⁻¹' N
  have hUi : IsOpen Ui := (hI.preimage euc4FstCLM.continuous).inter (hN.preimage euc4SndCLM.continuous)
  have hUo : IsOpen Uo := (hO.preimage euc4FstCLM.continuous).inter (hN.preimage euc4SndCLM.continuous)
  let L : Euc4 → M := fun z => G.extMap (σ (euc4FstCLM z),euc4SndCLM z)
  let Tn : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z,n (euc4SndCLM z))
  let Tv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (v (euc4FstCLM z),euc4SndCLM z)
  let Fi := L ∘ Tn
  let Fo := H ∘ Tv
  let F : Euc4 → M := fun z => if euc4FstCLM z ∈ I then Fi z else Fo z
  have hFi (z : Euc4) : Fi z = G.extMap (σ (euc4FstCLM z),n (euc4SndCLM z)) := by
    change G.extMap (σ (euc4ToEuc2Prod (Tn z)).1,(euc4ToEuc2Prod (Tn z)).2) = _
    rw [show Tn z = euc2ProdToEuc4 (euc4FstCLM z,n (euc4SndCLM z)) from rfl,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hTv (z : Euc4) (hz : z ∈ Uo) : Tv z ∈ J :=
    hSub ⟨(v (euc4FstCLM z),euc4SndCLM z),
      ⟨mem_closedBall_zero_iff.mpr (hV _ hz.1).1,
        Metric.ball_subset_closedBall hz.2.2⟩,rfl⟩
  have hAgree (z : Euc4) (hzi : z ∈ Ui) (hzo : z ∈ Uo) : Fi z = Fo z := by
    rw [hFi]
    change G.extMap (σ (euc4FstCLM z),n (euc4SndCLM z)) = H (Tv z)
    rw [(hV _ hzo.1).2]
    exact (hHouter _ _ (hOverlap _ ⟨hzi.1,hzo.1⟩) (hV _ hzo.1).1
      (mem_ball_zero_iff.mp hzo.2.2).le).symm
  have hEqI (z : Euc4) (hz : z ∈ Ui) : F z = Fi z := ite_eq_left hz.1
  have hEqO (z : Euc4) (hz : z ∈ Uo) : F z = Fo z := by
    by_cases h : euc4FstCLM z ∈ I
    · exact (hEqI z ⟨h,hz.2⟩).trans (hAgree z ⟨h,hz.2⟩ hz)
    · exact ite_eq_right h
  have hFicd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Fi Ui := by
    have hcd : ContDiffOn ℝ ∞ (fun z : Euc4 => (σ (euc4FstCLM z),n (euc4SndCLM z))) Ui :=
      (hσcd.comp euc4FstCLM.contDiff.contDiffOn (by exact fun z hz => Or.inl hz.1)).prodMk
        (hncd.comp euc4SndCLM.contDiff.contDiffOn (by exact fun z hz => hz.2.1.1))
    exact (G.contMDiff_extMap.comp_contMDiffOn hcd.contMDiffOn).congr (fun z _ => hFi z)
  have hTvcd : ContDiffOn ℝ ∞ Tv Uo :=
    euc2ProdToEuc4CLM.contDiff.comp_contDiffOn
      ((hvcd.comp euc4FstCLM.contDiff.contDiffOn (by exact fun z hz => hz.1)).prodMk
        euc4SndCLM.contDiff.contDiffOn)
  have hFocd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Fo Uo :=
    hHcd.comp hTvcd.contMDiffOn hTv
  have hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F (Ui ∪ Uo) :=
    ContMDiffOn.union_of_isOpen (hFicd.congr hEqI) (hFocd.congr hEqO) hUi hUo
  have hFicore (u : Euc 2) (hu : u ∈ I) :
      Bijective (fderiv ℝ (chartAt Euc4 (Fi (euc2ProdToEuc4 (u,0))) ∘ Fi) (euc2ProdToEuc4 (u,0))) := by
    let z := euc2ProdToEuc4 (u,0)
    let c := chartAt Euc4 (Fi z)
    have hTz : Tn z = z := by
      change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,n (euc4ToEuc2Prod z).2) = _
      rw [show euc4ToEuc2Prod z = (u,0) from euc4ToEuc2Prod_euc2ProdToEuc4 _,hn0]
    have hσat := hσcd.contDiffAt ((hI.union hO).mem_nhds (Or.inl hu))
    have hLbij := cdx25B2_lift_sphere_param_regular G hG
      ⟨0,mem_closedBall_self zero_le_one⟩ hσat
      (by filter_upwards [(hI.union hO).mem_nhds (Or.inl hu)] with q hq using hσS q hq)
      (hσimm u (Or.inl hu))
    have hLcd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ L z := by
      have h1 : euc4FstCLM z = u := congrArg Prod.fst (euc4ToEuc2Prod_euc2ProdToEuc4 (u,0))
      have hc : ContDiffAt ℝ ∞ (σ ∘ euc4FstCLM) z :=
        (h1.symm ▸ hσat).comp z euc4FstCLM.contDiff.contDiffAt
      exact G.contMDiff_extMap.contMDiffAt.comp z (hc.prodMk euc4SndCLM.contDiff.contDiffAt).contMDiffAt
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (L z) := by
      have he : Fi z = L z := congrArg L hTz
      rw [← he]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hD : DifferentiableAt ℝ (c ∘ L) z :=
      ((hc.comp _ hLcd).contDiffAt).differentiableAt (by simp)
    have hbT := cdx25B2_product_param_regular (f := id) (u := u) (w := 0) differentiableAt_id
      ((hncd.contDiffAt (hVn.mem_nhds hVn0)).differentiableAt (by simp))
      (by rw [fderiv_id]; exact Function.bijective_id) hnb
    have hTd : DifferentiableAt ℝ Tn z := by
      have h2 : euc4SndCLM z = 0 := congrArg Prod.snd (euc4ToEuc2Prod_euc2ProdToEuc4 (u,0))
      have hc : ContDiffAt ℝ ∞ (n ∘ euc4SndCLM) z :=
        (h2.symm ▸ hncd.contDiffAt (hVn.mem_nhds hVn0)).comp z euc4SndCLM.contDiff.contDiffAt
      exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
        (euc4FstCLM.contDiff.contDiffAt.prodMk hc)).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((c ∘ L) ∘ Tn) z)
    have hD' : DifferentiableAt ℝ (c ∘ L) (Tn z) := by rw [hTz]; exact hD
    rw [fderiv_comp z hD' hTd,hTz]
    have hcl : c = chartAt Euc4 (L z) := congrArg (chartAt Euc4) (congrArg L hTz)
    rw [hcl]
    exact hLbij.comp hbT
  have hFocore (u : Euc 2) (hu : u ∈ O) :
      Bijective (fderiv ℝ (chartAt Euc4 (Fo (euc2ProdToEuc4 (u,0))) ∘ Fo) (euc2ProdToEuc4 (u,0))) := by
    let z := euc2ProdToEuc4 (u,0)
    have hzo : z ∈ Uo := by
      change euc4FstCLM z ∈ O ∧ euc4SndCLM z ∈ N
      change (euc4ToEuc2Prod z).1 ∈ O ∧ (euc4ToEuc2Prod z).2 ∈ N
      rw [show euc4ToEuc2Prod z = (u,0) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
      exact ⟨hu,hnN⟩
    have hTvb := cdx25B2_product_param_regular (g := id) (u := u) (w := 0)
      ((hvcd.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)) differentiableAt_id
      (hvbij u hu) (by rw [fderiv_id]; exact Function.bijective_id)
    let c := chartAt Euc4 (Fo z)
    have hHc : DifferentiableAt ℝ (c ∘ H) (Tv z) := by
      have hcd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (H (Tv z)) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
      exact ((hcd.comp _ (hHcd.contMDiffAt (hJ.mem_nhds (hTv z hzo)))).contDiffAt).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((c ∘ H) ∘ Tv) z)
    rw [fderiv_comp z hHc ((hTvcd.contDiffAt (hUo.mem_nhds hzo)).differentiableAt (by simp))]
    exact (hHbij _ (hTv z hzo)).comp hTvb
  let T := euc2ProdToEuc4 '' (Metric.closedBall (0:Euc 2) 1 ×ˢ ({0}:Set (Euc 2)))
  have hT : IsCompact T := ((isCompact_closedBall _ _).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hTU : T ⊆ Ui ∪ Uo := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    rcases hIO hu with hi|ho
    · exact Or.inl (by change (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∈ I ∧ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2 ∈ N; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨hi,hnN⟩)
    · exact Or.inr (by change (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∈ O ∧ (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2 ∈ N; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact ⟨ho,hnN⟩)
  have hTbij : ∀ z ∈ T, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    let z := euc2ProdToEuc4 (u,0)
    have hz : z ∈ T := ⟨(u,0),⟨hu,by simp⟩,rfl⟩
    rcases hTU hz with hi|ho
    · have hei : F =ᶠ[𝓝 z] Fi := by filter_upwards [hUi.mem_nhds hi] with p hp using hEqI p hp
      rw [hEqI z hi,(hei.fun_comp (chartAt Euc4 (Fi z))).fderiv_eq]
      exact hFicore u (by have h : (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∈ I := hi.1; rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h)
    · have heo : F =ᶠ[𝓝 z] Fo := by filter_upwards [hUo.mem_nhds ho] with p hp using hEqO p hp
      rw [hEqO z ho,(heo.fun_comp (chartAt Euc4 (Fo z))).fderiv_eq]
      exact hFocore u (by have h : (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∈ O := ho.1; rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h)
  have hLoc (z : T) : ∃ U : Set Euc4, IsOpen U ∧ z.1 ∈ U ∧ U ⊆ Ui ∪ Uo ∧
      ∀ p ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (F p) ∘ F) p) :=
    exists_open_bij_fderiv_mfld (hUi.union hUo) hFcd (hTU z.2) (hTbij _ z.2)
  choose U hUopen hUmem hUsub hUbij using hLoc
  let W := ⋃ z : T, U z
  have hW : IsOpen W := isOpen_iUnion hUopen
  have hWT : T ⊆ W := fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,hUmem _⟩
  have hWU : W ⊆ Ui ∪ Uo := iUnion_subset hUsub
  obtain ⟨δ,hδ,hδsub⟩ := hT.exists_thickening_subset_open hW hWT
  let ρ := min (δ/2) (d/2)
  have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hd)
  have hρd : ρ ≤ d := (min_le_right _ _).trans (by linarith)
  have hWsub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ
      Metric.closedBall (0 : Euc 2) ρ) ⊆ W := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    apply hδsub
    refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,0),⟨(u,0),⟨hu,by simp⟩,rfl⟩,?_⟩
    rw [dist_eq_norm]
    have h := norm_euc2ProdToEuc4_sub_le u w u 0
    rw [sub_self,norm_zero,zero_add,sub_zero] at h
    exact h.trans_lt ((mem_closedBall_zero_iff.mp hw).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
  have hRange : F '' W ⊆ Set.range G.framing := by
    rintro _ ⟨z,hz,rfl⟩
    rcases hWU hz with hi|ho
    · rw [hEqI z hi,hFi]
      let q : SphereS2 := ⟨σ (euc4FstCLM z),mem_sphere_zero_iff_norm.mpr (hσS _ (Or.inl hi.1))⟩
      let w : ClosedD2 := ⟨n (euc4SndCLM z),Metric.ball_subset_closedBall hi.2.1.2⟩
      exact ⟨(q,w),(G.extMap_eq q w).symm⟩
    · rw [hEqO z ho]
      exact hHrange ⟨Tv z,hTv z ho,rfl⟩
  have hAt (u w : Euc 2) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ ρ) :
      euc2ProdToEuc4 (u,w) ∈ W := hWsub ⟨(u,w),⟨mem_closedBall_zero_iff.mpr hu,mem_closedBall_zero_iff.mpr hw⟩,rfl⟩
  have hOuter (u w : Euc 2) (hu : ‖u‖ ≤ 1) (ho : u ∈ O) (hw : ‖w‖ ≤ ρ) :
      F (euc2ProdToEuc4 (u,w)) = H (euc2ProdToEuc4 (v u,w)) := by
    let z := euc2ProdToEuc4 (u,w)
    have hz := hAt u w hu hw
    have hNmem : euc4SndCLM z ∈ N := (hWU hz).elim And.right And.right
    have hzo : z ∈ Uo := ⟨by change (euc4ToEuc2Prod z).1 ∈ O; rw [show euc4ToEuc2Prod z = (u,w) from euc4ToEuc2Prod_euc2ProdToEuc4 _]; exact ho,hNmem⟩
    rw [hEqO z hzo]
    change H (euc2ProdToEuc4 (v (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2)) = _
    rw [show euc4ToEuc2Prod z = (u,w) from euc4ToEuc2Prod_euc2ProdToEuc4 _]
  refine ⟨ρ,W,F,hρ,hW,hWsub,hFcd.mono hWU,?_,hRange,?_,?_,?_⟩
  · intro z hz
    obtain ⟨p,hp⟩ := mem_iUnion.mp hz
    exact hUbij p z hp
  · intro u hu
    let z := euc2ProdToEuc4 (u,0)
    rcases hWU (hAt u 0 hu (by simpa using hρ.le)) with hi|ho
    · rw [hEqI z hi,hFi]
      change G.extMap (σ (euc4ToEuc2Prod z).1,n (euc4ToEuc2Prod z).2) = _
      rw [show euc4ToEuc2Prod z = (u,0) from euc4ToEuc2Prod_euc2ProdToEuc4 _,hn0]
    · have huo : u ∈ O := by have h : (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1 ∈ O := ho.1; rwa [euc4ToEuc2Prod_euc2ProdToEuc4] at h
      rw [hOuter u 0 hu huo (by simpa using hρ.le),hHcore _ (hV u huo).1,(hV u huo).2]
  · intro u w hu ho hv hw
    rw [hOuter u w hu ho hw,hHinner _ _ hv (hw.trans hρd)]
  · intro u w hu hw
    obtain ⟨ho,hv,hva⟩ := hBdy u hu
    rw [hOuter u w hu.le ho hw,hHinner _ _ hva (hw.trans hρd),hv]

#print axioms cdx25B2_product_param_regular
#print axioms cdx25B2_glue_puncture_frame
end Poincare4DModern.Core
