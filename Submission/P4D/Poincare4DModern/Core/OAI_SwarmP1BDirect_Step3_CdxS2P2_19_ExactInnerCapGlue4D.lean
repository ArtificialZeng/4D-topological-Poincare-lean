import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_18_LocallyFiniteDriver4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Function Filter Topology Metric
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators Real
open private cinfFramedDisc_of_global_smooth_l4 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private m2_04a_cinfFramedDisc_to_smoothCap from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDrv_M2_04A_DiscPatchGropeTubing4D
open private fplus06c1_subCap_zero_framing from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C1_UnembedAndPatchNecks4D

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def cdxNormalClip (v : Euc2) : Euc2 :=
  ((1 / 32 : ℝ) * (1 - Real.smoothTransition (‖v‖ ^ 2 - 2))) • v

private lemma cdxNormalClip_cd : ContDiff ℝ ∞ cdxNormalClip := by
  unfold cdxNormalClip
  exact (contDiff_const.mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_norm_sq ℝ).sub contDiff_const)))).smul contDiff_id

private lemma cdxNormalClip_eq {v : Euc2} (hv : ‖v‖ ^ 2 < 2) :
    cdxNormalClip v = (1 / 32 : ℝ) • v := by
  unfold cdxNormalClip
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero,mul_one]

private lemma cdxNormalClip_lt (v : Euc2) : ‖cdxNormalClip v‖ < 1 := by
  unfold cdxNormalClip
  by_cases hv : 3 ≤ ‖v‖ ^ 2
  · rw [Real.smoothTransition.one_of_one_le (by linarith),sub_self,mul_zero,zero_smul,norm_zero]
    norm_num
  · have h1 : ‖v‖ < 2 := by
      by_contra h; push Not at h; nlinarith
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by
      have := Real.smoothTransition.le_one (‖v‖ ^ 2 - 2); positivity)]
    have h2 := Real.smoothTransition.nonneg (‖v‖ ^ 2 - 2)
    nlinarith [norm_nonneg v]

set_option maxHeartbeats 1500000 in
/-- Glue a modified embedded inner cap to its original outer collar. The
matching annulus is matched pointwise at full normal thickness before a
uniform positive normal reduction. The outer annulus afterwards has exactly
constant normal scaling, not just core agreement. -/
theorem cdxS2P2_glue_inner_embedded_exact
    {K : Set M} {b b_in : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (I : SmoothCap4D b_in)
    (hC : Injective C.disc.framing) (hI : Injective I.disc.framing)
    {r₀ s : ℝ} (hr0 : 0 < r₀) (hr1 : r₀ < 1) (hs0 : 0 < s) (hs1 : s < 1)
    (hAnn : ∀ p : StandardHandle, s ≤ ‖(p.1 : Euc2)‖ →
      I.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (r₀ • p.1.1, p.2.1)))
    (hSep : Disjoint
      (I.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖})) :
    ∃ G : SmoothCap4D (b.subDisc (α := 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl),
      Injective G.disc.framing ∧
      (∀ p : StandardHandle, r₀ ≤ ‖(p.1 : Euc2)‖ →
        G.disc.framing p = C.disc.extMap (euc2ProdToEuc4 (p.1.1, (1 / 32 : ℝ) • p.2.1))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc2)‖ ≤ r₀ →
        G.disc.framing p = I.disc.extMap (euc2ProdToEuc4 (r₀⁻¹ • p.1.1, (1 / 32 : ℝ) • p.2.1))) ∧
      range G.disc.framing ⊆ range I.disc.framing ∪
        C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} := by
  classical
  let d := r₀ * ((s + 1) / 2)
  have hdlo : r₀ * s < d := by dsimp [d]; nlinarith
  have hdhi : d < r₀ := by dsimp [d]; nlinarith
  let u (z : Euc4) := (euc4ToEuc2Prod z).1
  let v (z : Euc4) := (euc4ToEuc2Prod z).2
  let L (z : Euc4) := euc2ProdToEuc4 (r₀⁻¹ • u z, cdxNormalClip (v z))
  let R (z : Euc4) := euc2ProdToEuc4 (u z, cdxNormalClip (v z))
  let E (z : Euc4) := if ‖u z‖ < d then I.disc.extMap (L z) else C.disc.extMap (R z)
  have hLcd : ContDiff ℝ ∞ L :=
    contDiff_euc2ProdToEuc4.comp ((euc4FstCLM.contDiff.const_smul _).prodMk (cdxNormalClip_cd.comp euc4SndCLM.contDiff))
  have hRcd : ContDiff ℝ ∞ R :=
    contDiff_euc2ProdToEuc4.comp (euc4FstCLM.contDiff.prodMk (cdxNormalClip_cd.comp euc4SndCLM.contDiff))
  have hOverlap (z : Euc4) (hlo : r₀ * s ≤ ‖u z‖) (hhi : ‖u z‖ ≤ r₀) :
      I.disc.extMap (L z) = C.disc.extMap (R z) := by
    have hnorm : ‖r₀⁻¹ • u z‖ = r₀⁻¹ * ‖u z‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le)]
    let p : StandardHandle := (⟨r₀⁻¹ • u z, mem_closedBall_zero_iff.mpr (by
      rw [hnorm, inv_mul_le_iff₀ hr0, mul_one]; exact hhi)⟩,
      ⟨cdxNormalClip (v z), mem_closedBall_zero_iff.mpr (cdxNormalClip_lt _).le⟩)
    have hp : s ≤ ‖(p.1 : Euc2)‖ := by
      change s ≤ ‖r₀⁻¹ • u z‖
      rw [hnorm, le_inv_mul_iff₀ hr0]; exact by simpa [mul_comm] using hlo
    have hh := hAnn p hp
    rw [← I.disc.extMap_eq] at hh
    change I.disc.extMap (L z) = C.disc.extMap (euc2ProdToEuc4 (r₀ • (r₀⁻¹ • u z), cdxNormalClip (v z))) at hh
    rwa [smul_smul,mul_inv_cancel₀ hr0.ne',one_smul] at hh
  have hEleft (z : Euc4) (hz : ‖u z‖ < r₀) :
      E =ᶠ[𝓝 z] (I.disc.extMap ∘ L) := by
    filter_upwards [(isOpen_lt (continuous_norm.comp euc4FstCLM.continuous) continuous_const).mem_nhds hz] with w hw
    by_cases h : ‖u w‖ < d
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (hOverlap w (hdlo.le.trans (not_lt.mp h)) hw.le).symm
  have hEright (z : Euc4) (hz : r₀ * s < ‖u z‖) :
      E =ᶠ[𝓝 z] (C.disc.extMap ∘ R) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp euc4FstCLM.continuous)).mem_nhds hz] with w hw
    by_cases h : ‖u w‖ < d
    · exact (ite_eq_left h).trans (hOverlap w hw.le (h.trans hdhi).le)
    · exact ite_eq_right h
  have hEcd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ E := by
    intro z
    by_cases hz : ‖u z‖ < r₀
    · exact ((I.disc.contMDiff_extMap.comp hLcd.contMDiff).contMDiffAt).congr_of_eventuallyEq (hEleft z hz)
    · exact ((C.disc.contMDiff_extMap.comp hRcd.contMDiff).contMDiffAt).congr_of_eventuallyEq
        (hEright z (hdlo.trans (hdhi.trans_le (not_lt.mp hz))))
  -- Both sides use an exact invertible linear map on a neighborhood of
  -- every standard-handle point.
  let lin (a : ℝ) : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((a • euc4FstCLM).prod ((1 / 32 : ℝ) • euc4SndCLM))
  have hlin (a : ℝ) (z : Euc4) : lin a z = euc2ProdToEuc4 (a • u z,(1 / 32 : ℝ) • v z) := rfl
  have hlin_bij (a : ℝ) (ha : a ≠ 0) : Bijective (lin a) := by
    constructor
    · intro x y he
      rw [hlin,hlin] at he
      have hp := congrArg euc4ToEuc2Prod he
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4] at hp
      have h1 := smul_right_injective Euc2 ha (congrArg Prod.fst hp)
      have h2 := smul_right_injective Euc2 (by norm_num : (1 / 32 : ℝ) ≠ 0) (congrArg Prod.snd hp)
      exact (euc2ProdToEuc4_euc4ToEuc2Prod x).symm.trans
        ((congrArg euc2ProdToEuc4 (Prod.ext h1 h2)).trans (euc2ProdToEuc4_euc4ToEuc2Prod y))
    · intro z
      refine ⟨euc2ProdToEuc4 (a⁻¹ • u z,(32 : ℝ) • v z),?_⟩
      rw [hlin]
      simp only [u,v,euc4ToEuc2Prod_euc2ProdToEuc4,smul_smul,mul_inv_cancel₀ ha,one_smul]
      norm_num
  have hClip (p : StandardHandle) : ∀ᶠ z in 𝓝 (handleToEuc4 p), ‖v z‖ ^ 2 < 2 := by
    apply (isOpen_lt ((continuous_norm.comp euc4SndCLM.continuous).pow 2) continuous_const).mem_nhds
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ^ 2 < 2
    rw [euc4ToEuc2Prod_handleToEuc4]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2,norm_nonneg (p.2 : Euc2)]
  have hLnear (p : StandardHandle) : L =ᶠ[𝓝 (handleToEuc4 p)] lin r₀⁻¹ := by
    filter_upwards [hClip p] with z hz
    rw [hlin]; change euc2ProdToEuc4 (_,cdxNormalClip _) = _
    rw [cdxNormalClip_eq hz]
  have hRnear (p : StandardHandle) : R =ᶠ[𝓝 (handleToEuc4 p)] lin 1 := by
    filter_upwards [hClip p] with z hz
    rw [hlin]; change euc2ProdToEuc4 (_,cdxNormalClip _) = _
    rw [cdxNormalClip_eq hz,one_smul]
  have hScale (p : StandardHandle) (a : ℝ) (ha : ‖a • p.1.1‖ ≤ 1) :
      ∃ q : StandardHandle, lin a (handleToEuc4 p) = handleToEuc4 q := by
    let q : StandardHandle := (⟨a • p.1.1,mem_closedBall_zero_iff.mpr ha⟩,
      ⟨(1 / 32 : ℝ) • p.2.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32)]
        nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
    exact ⟨q,by rw [hlin]; simp [u,v,handleToEuc4,q]⟩
  have hEfr (p : StandardHandle) :
      (‖p.1.1‖ ≤ r₀ → E (handleToEuc4 p) = I.disc.extMap (lin r₀⁻¹ (handleToEuc4 p))) ∧
      (r₀ ≤ ‖p.1.1‖ → E (handleToEuc4 p) = C.disc.extMap (lin 1 (handleToEuc4 p))) := by
    have hu : u (handleToEuc4 p) = p.1.1 := by simp [u,euc4ToEuc2Prod_handleToEuc4]
    constructor
    · intro hp
      by_cases hp' : ‖p.1.1‖ < r₀
      · rw [(hEleft _ (hu.symm ▸ hp')).eq_of_nhds]
        exact congrArg I.disc.extMap (hLnear p).eq_of_nhds
      · have heq := le_antisymm hp (not_lt.mp hp')
        have hh := hOverlap (handleToEuc4 p) (by rw [hu,heq]; exact hdlo.le.trans hdhi.le) (hu.symm ▸ hp)
        have he := (hEright _ (by rw [hu,heq]; exact hdlo.trans hdhi)).eq_of_nhds
        exact he.trans (hh.symm.trans (congrArg I.disc.extMap (hLnear p).eq_of_nhds))
    · intro hp
      exact ((hEright _ (by rw [hu]; exact (hdlo.trans hdhi).trans_le hp)).eq_of_nhds).trans
        (congrArg C.disc.extMap (hRnear p).eq_of_nhds)
  -- Complete the framed-disc constructor and separation.
  have hEinj : Injective (E ∘ handleToEuc4) := by
    intro p q he
    have hx : ∀ a : StandardHandle, ‖a.1.1‖ ≤ r₀ →
        ∃ p' : StandardHandle, E (handleToEuc4 a) = I.disc.framing p' ∧
          p'.1.1 = r₀⁻¹ • a.1.1 ∧ p'.2.1 = (1 / 32 : ℝ) • a.2.1 := by
      intro a ha
      obtain ⟨p',hp'⟩ := hScale a r₀⁻¹ (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),inv_mul_le_iff₀ hr0,mul_one]; exact ha)
      have hxy := congrArg euc4ToEuc2Prod hp'
      rw [hlin,euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_handleToEuc4] at hxy
      refine ⟨p',by rw [(hEfr a).1 ha,hp',I.disc.extMap_eq],?_,?_⟩
      · simpa [u,euc4ToEuc2Prod_handleToEuc4] using (congrArg Prod.fst hxy).symm
      · simpa [v,euc4ToEuc2Prod_handleToEuc4] using (congrArg Prod.snd hxy).symm
    have hy : ∀ a : StandardHandle, r₀ ≤ ‖a.1.1‖ →
        ∃ p' : StandardHandle, E (handleToEuc4 a) = C.disc.framing p' ∧
          p'.1.1 = a.1.1 ∧ p'.2.1 = (1 / 32 : ℝ) • a.2.1 := by
      intro a ha
      obtain ⟨p',hp'⟩ := hScale a 1 (by rw [one_smul]; exact mem_closedBall_zero_iff.mp a.1.2)
      have hxy := congrArg euc4ToEuc2Prod hp'
      rw [hlin,euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_handleToEuc4] at hxy
      refine ⟨p',by rw [(hEfr a).2 ha,hp',C.disc.extMap_eq],?_,?_⟩
      · simpa [u,euc4ToEuc2Prod_handleToEuc4] using (congrArg Prod.fst hxy).symm
      · simpa [v,euc4ToEuc2Prod_handleToEuc4] using (congrArg Prod.snd hxy).symm
    change E (handleToEuc4 p) = E (handleToEuc4 q) at he
    by_cases hp : ‖p.1.1‖ < r₀ <;> by_cases hq : ‖q.1.1‖ < r₀
    · obtain ⟨p',h1,h2,h3⟩ := hx p hp.le
      obtain ⟨q',g1,g2,g3⟩ := hx q hq.le
      rw [h1,g1] at he
      have he' := hI he
      subst q'
      exact Prod.ext (Subtype.ext (smul_right_injective Euc2 (inv_ne_zero hr0.ne') (h2.symm.trans g2)))
        (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 32 : ℝ) ≠ 0) (h3.symm.trans g3)))
    · obtain ⟨p',h1,h2,h3⟩ := hx p hp.le
      obtain ⟨q',g1,g2,g3⟩ := hy q (not_lt.mp hq)
      have hp' : (p'.1 : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff,h2,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),inv_mul_lt_iff₀ hr0,mul_one]
        exact hp
      exact (disjoint_left.mp hSep ⟨p',hp',h1.symm⟩
        ⟨q',by change r₀ ≤ ‖q'.1.1‖; rw [g2]; exact not_lt.mp hq, g1.symm.trans he.symm⟩).elim
    · obtain ⟨p',h1,h2,h3⟩ := hy p (not_lt.mp hp)
      obtain ⟨q',g1,g2,g3⟩ := hx q hq.le
      have hq' : (q'.1 : Euc2) ∈ OpenD2 := by
        rw [mem_ball_zero_iff,g2,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),inv_mul_lt_iff₀ hr0,mul_one]
        exact hq
      exact (disjoint_left.mp hSep ⟨q',hq',g1.symm⟩
        ⟨p',by change r₀ ≤ ‖p'.1.1‖; rw [h2]; exact not_lt.mp hp,h1.symm.trans he⟩).elim
    · obtain ⟨p',h1,h2,h3⟩ := hy p (not_lt.mp hp)
      obtain ⟨q',g1,g2,g3⟩ := hy q (not_lt.mp hq)
      rw [h1,g1] at he
      have he' := hC he
      subst q'
      exact Prod.ext (Subtype.ext (h2.symm.trans g2))
        (Subtype.ext (smul_right_injective Euc2 (by norm_num : (1 / 32 : ℝ) ≠ 0) (h3.symm.trans g3)))
  have hEsub : range (E ∘ handleToEuc4) ⊆ range I.disc.framing ∪
      C.disc.framing '' {p : StandardHandle | r₀ ≤ ‖(p.1 : Euc2)‖} := by
    rintro _ ⟨p,rfl⟩
    by_cases hp : ‖p.1.1‖ ≤ r₀
    · obtain ⟨q,hq⟩ := hScale p r₀⁻¹ (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),inv_mul_le_iff₀ hr0,mul_one]; exact hp)
      exact Or.inl ⟨q,by change _ = E _; rw [(hEfr p).1 hp,hq,I.disc.extMap_eq]⟩
    · obtain ⟨q,hq⟩ := hScale p 1 (by rw [one_smul]; exact mem_closedBall_zero_iff.mp p.1.2)
      have hqf : q.1.1 = p.1.1 := by
        have hh := congrArg (fun z => (euc4ToEuc2Prod z).1) hq
        rw [hlin,euc4ToEuc2Prod_euc2ProdToEuc4,euc4ToEuc2Prod_handleToEuc4,one_smul] at hh
        exact (by simpa [u,euc4ToEuc2Prod_handleToEuc4] using hh.symm)
      exact Or.inr ⟨q,by change r₀ ≤ ‖q.1.1‖; rw [hqf]; exact (not_le.mp hp).le,by change _ = E _; rw [(hEfr p).2 (not_le.mp hp).le,hq,C.disc.extMap_eq]⟩
  have hEbij (p : StandardHandle) : Bijective
      (fderiv ℝ (chartAt Euc4 (E (handleToEuc4 p)) ∘ E) (handleToEuc4 p)) := by
    let z := handleToEuc4 p
    let e := chartAt Euc4 (E z)
    have hAux (D : SmoothCap4D b_in) (a : ℝ) (ha : a ≠ 0)
        (q : StandardHandle) (hq : lin a z = handleToEuc4 q)
        (hev : E =ᶠ[𝓝 z] D.disc.extMap ∘ lin a) :
        Bijective (fderiv ℝ (e ∘ E) z) := by
      have hpt := hev.eq_of_nhds
      have heq : e = chartAt Euc4 (D.disc.extMap (handleToEuc4 q)) := by
        dsimp [e]; rw [hpt]; change chartAt Euc4 (D.disc.extMap (lin a z)) = _; rw [hq]
      have hEv : (e ∘ E) =ᶠ[𝓝 z] ((e ∘ D.disc.extMap) ∘ lin a) := hev.mono fun w hw => congrArg e hw
      have hd : DifferentiableAt ℝ (e ∘ D.disc.extMap) (lin a z) := by
        rw [heq,hq]
        exact ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          D.disc.contMDiff_extMap.contMDiffAt).contDiffAt.differentiableAt (by simp)
      rw [hEv.fderiv_eq,fderiv_comp z hd (lin a).differentiableAt,(lin a).fderiv,heq,hq]
      exact (D.bij_fderiv q).comp (hlin_bij a ha)
    by_cases hp : ‖p.1.1‖ < r₀
    · obtain ⟨q,hq⟩ := hScale p r₀⁻¹ (by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr0.le),inv_mul_le_iff₀ hr0,mul_one]; exact hp.le)
      apply hAux I r₀⁻¹ (inv_ne_zero hr0.ne') q hq
      exact (hEleft z (by simpa [u,z,euc4ToEuc2Prod_handleToEuc4] using hp)).trans ((hLnear p).mono fun _ he => congrArg I.disc.extMap he)
    · obtain ⟨q,hq⟩ := hScale p 1 (by rw [one_smul]; exact mem_closedBall_zero_iff.mp p.1.2)
      -- Same derivative argument for the outer cap.
      have hev : E =ᶠ[𝓝 z] C.disc.extMap ∘ lin 1 :=
        (hEright z (by simpa [u,z,euc4ToEuc2Prod_handleToEuc4] using (hdlo.trans hdhi).trans_le (not_lt.mp hp))).trans
          ((hRnear p).mono fun _ he => congrArg C.disc.extMap he)
      have hpt := hev.eq_of_nhds
      have heq : e = chartAt Euc4 (C.disc.extMap (handleToEuc4 q)) := by
        dsimp [e]; rw [hpt]; change chartAt Euc4 (C.disc.extMap (lin 1 z)) = _; rw [hq]
      have hEv : (e ∘ E) =ᶠ[𝓝 z] ((e ∘ C.disc.extMap) ∘ lin 1) := hev.mono fun w hw => congrArg e hw
      have hd : DifferentiableAt ℝ (e ∘ C.disc.extMap) (lin 1 z) := by
        rw [heq,hq]
        exact ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt).contDiffAt.differentiableAt (by simp)
      rw [hEv.fderiv_eq,fderiv_comp z hd (lin 1).differentiableAt,(lin 1).fderiv,heq,hq]
      exact (C.bij_fderiv q).comp (hlin_bij 1 one_ne_zero)
  let b' := b.subDisc (α := 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl
  have hb (p : attachingRegion) : E (handleToEuc4 p.1) = b'.map p := by
    have hp : r₀ ≤ ‖p.1.1.1‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; exact hr1.le
    rw [(hEfr p.1).2 hp,hlin,one_smul]
    have hh := fplus06c1_subCap_zero_framing C (by norm_num : (0 : ℝ) < 1 / 32) le_rfl p.1
    rw [(C.subCap (α := 0) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 32) le_rfl).disc.agrees_boundary p] at hh
    simpa [b',u,v,euc4ToEuc2Prod_handleToEuc4] using hh.symm
  have hEK : Disjoint (E '' (handleToEuc4 '' (univ : Set StandardHandle))) K := by
    rw [disjoint_left]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩ hK
    rcases hEsub ⟨p,rfl⟩ with hi | hc
    · exact disjoint_left.mp I.disc.disjoint_K hi hK
    · exact disjoint_left.mp C.disc.disjoint_K (image_subset_range _ _ hc) hK
  let F := cinfFramedDisc_of_global_smooth_l4 b' E hEcd hb hEK hEbij
  let G := m2_04a_cinfFramedDisc_to_smoothCap F hEinj hEbij
  refine ⟨G,hEinj,?_,?_,hEsub⟩
  · intro p hp; change E (handleToEuc4 p) = _
    rw [(hEfr p).2 hp,hlin,one_smul]
    simp [u,v,euc4ToEuc2Prod_handleToEuc4]
  · intro p hp; change E (handleToEuc4 p) = _
    rw [(hEfr p).1 hp,hlin]
    simp [u,v,euc4ToEuc2Prod_handleToEuc4]

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_glue_inner_embedded_exact
