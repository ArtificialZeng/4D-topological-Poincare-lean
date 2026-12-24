import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_27_PunctureFrameGluing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_26_FullPunctureShellClear4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Convert the regular relative local map into the literal vertical
punctured cap. Compact inner-core clearance and the exact outer
collar give full open-framing clearance before the cap is packaged,
so the boundary-disjointness requirement is not assumed circularly. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

theorem cdx25B2_exact_puncture_cap
    {K : Set M} (G : CInfFramedSphere M K)
    (F : Euc4 → M) {U : Set Euc4} (hU : IsOpen U)
    {d : ℝ} (hd : 0 < d)
    (hSub : euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) 1 ×ˢ
      Metric.closedBall (0 : Euc 2) d) ⊆ U)
    (hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F U)
    (hFbij : ∀ z ∈ U, Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hFRange : F '' U ⊆ Set.range G.framing)
    (Fstr : Euc4 → M) {Ustr : Set Euc4}
    (hFstrcd : ContinuousOn Fstr Ustr) (hFstrinj : InjOn Fstr Ustr)
    (A : Set (Euc 2)) (hA : IsCompact A) (x : Euc 2) {R b₀ : ℝ}
    (hR : 1 < R) (hb₀ : 0 < b₀) (hBox : Metric.closedBall x b₀ ⊆ A)
    (hStrSub : euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R) ⊆ Ustr)
    (hBdyMap : ∀ u w : Euc 2, ‖u‖ = 1 → ‖w‖ ≤ d →
      F (euc2ProdToEuc4 (u,w)) = Fstr (euc2ProdToEuc4 (x+w,R • u)))
    (hCoreClear : ∀ u : Euc 2, ‖u‖ < 1 →
      F (euc2ProdToEuc4 (u,0)) ∉ Fstr '' (euc2ProdToEuc4 '' (A ×ˢ
        Metric.closedBall (0 : Euc 2) R)))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hTail : ∀ u w : Euc 2, a ≤ ‖u‖ → ‖u‖ < 1 → ‖w‖ ≤ d →
      ∃ z : Euc4, z ∈ Ustr ∧ R < ‖(euc4ToEuc2Prod z).2‖ ∧ F (euc2ProdToEuc4 (u,w)) = Fstr z) :
    ∃ (ρ : ℝ) (b : FramedDiskBoundary M K) (D : SmoothCap4D b),
      0 < ρ ∧ ρ < b₀ ∧
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (x+ρ • q.1.2.1,R • q.1.1.1))) ∧
      (∀ p : StandardHandle, D.disc.framing p = F (euc2ProdToEuc4 (p.1.1,ρ • p.2.1))) ∧
      (∀ u : ClosedD2, D.disc.core u = F (euc2ProdToEuc4 (u.1,0))) ∧
      Set.range D.disc.framing ⊆ Set.range G.framing ∧
      Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
        (Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R))) ∧
      Disjoint (Set.range D.disc.framing)
        (Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1))) := by
  let Z := Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R))
  let Zret := Fstr '' (euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) 1))
  have hZ : IsClosed Z :=
    (((hA.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous).image_of_continuousOn
      (hFstrcd.mono hStrSub)).isClosed
  have hZretSub : Zret ⊆ Z := Set.image_mono (Set.image_mono
    (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall hR.le)))
  let T := euc2ProdToEuc4 '' (Metric.closedBall (0 : Euc 2) a ×ˢ ({0} : Set (Euc 2)))
  have hT : IsCompact T := ((isCompact_closedBall _ _).prod isCompact_singleton).image
    euc2ProdToEuc4CLM.continuous
  let V := U ∩ F ⁻¹' Zᶜ
  have hV : IsOpen V := hFcd.continuousOn.isOpen_inter_preimage hU hZ.isOpen_compl
  have hTV : T ⊆ V := by
    rintro _ ⟨⟨u,w⟩,⟨hu,hw⟩,rfl⟩
    have hw0 : w = 0 := hw
    subst w
    refine ⟨hSub ⟨(u,0),⟨Metric.closedBall_subset_closedBall ha1.le hu,
      Metric.mem_closedBall_self hd.le⟩,rfl⟩,?_⟩
    exact hCoreClear u ((mem_closedBall_zero_iff.mp hu).trans_lt ha1)
  obtain ⟨δ,hδ,hδsub⟩ := hT.exists_thickening_subset_open hV hTV
  let ρ := min (δ/2) (min d (b₀/2))
  have hρ : 0 < ρ := lt_min (half_pos hδ) (lt_min hd (half_pos hb₀))
  have hρd : ρ ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have hρb : ρ < b₀ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hb₀)
  have hρδ : ρ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hMem (u w : Euc 2) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ ρ) :
      euc2ProdToEuc4 (u,w) ∈ U :=
    hSub ⟨(u,w),⟨mem_closedBall_zero_iff.mpr hu,mem_closedBall_zero_iff.mpr (hw.trans hρd)⟩,rfl⟩
  have hOpen (u w : Euc 2) (hu : ‖u‖ < 1) (hw : ‖w‖ ≤ ρ) :
      F (euc2ProdToEuc4 (u,w)) ∉ Z := by
    by_cases h : ‖u‖ ≤ a
    · have hVmem : euc2ProdToEuc4 (u,w) ∈ V := by
        apply hδsub
        refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u,0),
          ⟨(u,0),⟨mem_closedBall_zero_iff.mpr h,by simp⟩,rfl⟩,?_⟩
        rw [dist_eq_norm]
        have ht := norm_euc2ProdToEuc4_sub_le u w u 0
        rw [sub_self,norm_zero,zero_add,sub_zero] at ht
        exact ht.trans_lt (hw.trans_lt hρδ)
      exact hVmem.2
    · obtain ⟨z,hz,hzR,hze⟩ := hTail u w (le_of_not_ge h) hu (hw.trans hρd)
      rintro ⟨y,hy,hye⟩
      have hEq := hFstrinj (hStrSub hy) hz (hye.trans hze)
      have hyR : ‖(euc4ToEuc2Prod y).2‖ ≤ R := by
        obtain ⟨⟨p,q⟩,⟨hp,hq⟩,rfl⟩ := hy
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp hq
      rw [hEq] at hyR
      exact not_lt_of_ge hyR hzR
  let S := SmoothEucDiffeo.v3NormalLift (swarmNormalScale2D ρ hρ)
  let F₁ := F ∘ S.toEquiv
  let U₁ := S.toEquiv ⁻¹' U
  have hU₁ : IsOpen U₁ := hU.preimage S.contDiff_toFun.continuous
  have hS (u w : Euc 2) : S.toEquiv (euc2ProdToEuc4 (u,w)) =
      euc2ProdToEuc4 (u,ρ • w) := by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).1,
      ρ • (euc4ToEuc2Prod (euc2ProdToEuc4 (u,w))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hSh (p : StandardHandle) : S.toEquiv (handleToEuc4 p) ∈ U := by
    change S.toEquiv (euc2ProdToEuc4 (p.1.1,p.2.1)) ∈ U
    rw [hS]
    apply hMem _ _ (mem_closedBall_zero_iff.mp p.1.2)
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2)
  have hHF : handleToEuc4 '' (univ : Set StandardHandle) ⊆ U₁ := by
    rintro _ ⟨p,_,rfl⟩; exact hSh p
  have hF₁cd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F₁ U₁ :=
    hFcd.comp S.contDiff_toFun.contMDiff.contMDiffOn (fun z hz => hz)
  have hF₁bij (p : StandardHandle) :
      Bijective (fderiv ℝ (chartAt Euc4 (F₁ (handleToEuc4 p)) ∘ F₁) (handleToEuc4 p)) := by
    let z := handleToEuc4 p
    let c := chartAt Euc4 (F (S.toEquiv z))
    have hc : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ c (F (S.toEquiv z)) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source _ _)
    have hf : DifferentiableAt ℝ (c ∘ F) (S.toEquiv z) :=
      ((hc.comp _ (hFcd.contMDiffAt (hU.mem_nhds (hSh p)))).contDiffAt).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((c ∘ F) ∘ S.toEquiv) z)
    rw [fderiv_comp z hf (S.contDiff_toFun.differentiable (by simp) z)]
    exact (hFbij _ (hSh p)).comp (S.bijective_fderiv z)
  let Tq : attachingRegion → Euc4 := fun q =>
    euc2ProdToEuc4 (x+ρ • q.1.2.1,R • q.1.1.1)
  have hTq (q : attachingRegion) : Tq q ∈ euc2ProdToEuc4 '' (A ×ˢ Metric.closedBall (0 : Euc 2) R) := by
    refine ⟨_,⟨hBox ?_,?_⟩,rfl⟩
    · rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hρ.le]
      exact (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans hρb.le
    · rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ R),
        mem_sphere_zero_iff_norm.mp q.2,mul_one]
  have hTqcd : Continuous Tq := euc2ProdToEuc4CLM.continuous.comp
    ((continuous_const.add (((continuous_subtype_val.comp continuous_snd).comp
      continuous_subtype_val).const_smul ρ)).prodMk
      (((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).const_smul R))
  have hTqi : Injective Tq := by
    intro p q he
    have h := euc4ProdCLE.symm.injective he
    have h₁ : x+ρ • p.1.2.1 = x+ρ • q.1.2.1 := congrArg Prod.fst h
    have h₂ : R • p.1.1.1 = R • q.1.1.1 := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Subtype.ext (smul_right_injective _ (by linarith : R ≠ 0) h₂))
      (Subtype.ext (smul_right_injective _ hρ.ne' (add_left_cancel h₁))))
  have hFq (q : attachingRegion) : F₁ (handleToEuc4 q.1) = Fstr (Tq q) := by
    change F (S.toEquiv (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = _
    rw [hS]
    apply hBdyMap _ _ (mem_sphere_zero_iff_norm.mp q.2)
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans hρd
  have hRF : Set.range (F₁ ∘ handleToEuc4) ⊆ Set.range G.framing := by
    rintro _ ⟨p,rfl⟩
    exact hFRange ⟨S.toEquiv (handleToEuc4 p),hSh p,rfl⟩
  have hCq := hFstrcd.comp_continuous hTqcd (fun q => hStrSub (hTq q))
  have hIq : Injective (Fstr ∘ Tq) :=
    fun p q he => hTqi (hFstrinj (hStrSub (hTq p)) (hStrSub (hTq q)) he)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let b : FramedDiskBoundary M K := {
    map := Fstr ∘ Tq
    isEmbedding := (hCq.isClosedEmbedding hIq).isEmbedding
    disjoint_obstacle := G.disjoint_K.mono_left (by rintro _ ⟨q,rfl⟩; exact hRF ⟨q.1,hFq q⟩) }
  have hBsub : Set.range b.map ⊆ Z := by
    rintro _ ⟨q,rfl⟩
    exact ⟨Tq q,hTq q,rfl⟩
  have hOpen₁ : Disjoint ((F₁ ∘ handleToEuc4) '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z := by
    rw [Set.disjoint_left]
    rintro _ ⟨p,hp,rfl⟩
    change F (S.toEquiv (euc2ProdToEuc4 (p.1.1,p.2.1))) ∉ Z
    rw [hS]
    apply hOpen _ _ (mem_ball_zero_iff.mp hp)
    rw [norm_smul,Real.norm_of_nonneg hρ.le]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2)
  obtain ⟨D,hext,hD⟩ := cdx25B2_cap_of_puncture_map b F₁ hU₁ hHF hF₁cd hF₁bij hFq
    (G.disjoint_K.mono_left hRF) (hOpen₁.mono_right hBsub)
  have hFr (p : StandardHandle) : D.disc.framing p = F (euc2ProdToEuc4 (p.1.1,ρ • p.2.1)) := by
    rw [hD p]
    change F (S.toEquiv (euc2ProdToEuc4 (p.1.1,p.2.1))) = _
    rw [hS]
  have hDopen : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) Z :=
    hOpen₁.mono_left (by rintro _ ⟨p,hp,rfl⟩; exact ⟨p,hp,(hD p).symm⟩)
  refine ⟨ρ,b,D,hρ,hρb,fun _ => rfl,hFr,?_,?_,hDopen,?_⟩
  · intro u
    change D.disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hFr]
    simp
  · rintro _ ⟨p,rfl⟩
    exact hRF ⟨p,(hD p).symm⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨p,rfl⟩ hRet
    by_cases hp : ‖(p.1 : Euc 2)‖ < 1
    · exact Set.disjoint_left.mp hDopen ⟨p,mem_ball_zero_iff.mpr hp,rfl⟩ (hZretSub hRet)
    · let q : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr
        (le_antisymm (mem_closedBall_zero_iff.mp p.1.2) (le_of_not_gt hp))⟩
      obtain ⟨y,hy,hye⟩ := hRet
      have hyU := hStrSub (Set.image_mono (Set.prod_mono Subset.rfl (Metric.closedBall_subset_closedBall hR.le)) hy)
      have hEq := hFstrinj hyU (hStrSub (hTq q)) (hye.trans (D.disc.agrees_boundary q))
      have hy1 : ‖(euc4ToEuc2Prod y).2‖ ≤ 1 := by
        obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := hy
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact mem_closedBall_zero_iff.mp hv
      rw [hEq] at hy1
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x+ρ • q.1.2.1,R • q.1.1.1))).2‖ ≤ 1 at hy1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ R),
        mem_sphere_zero_iff_norm.mp q.2,mul_one] at hy1
      exact not_lt_of_ge hy1 hR

#print axioms cdx25B2_exact_puncture_cap
end Poincare4DModern.Core
