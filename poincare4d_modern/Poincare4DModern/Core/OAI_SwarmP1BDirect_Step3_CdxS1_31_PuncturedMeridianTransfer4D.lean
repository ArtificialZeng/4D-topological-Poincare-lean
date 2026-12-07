import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_30_LocalSlideCap4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_29_ScaledCentralIntersections4D

/-! Transfer the annular part of an embedded meridian to its balanced complementary cap. -/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M}

private theorem cdxS1_extMap_mem_handle {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (u v : Euc2) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    C.disc.extMap (euc2ProdToEuc4 (u,v)) =
      C.disc.framing (⟨u,mem_closedBall_zero_iff.mpr hu⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩) :=
  C.disc.extMap_eq (⟨u,mem_closedBall_zero_iff.mpr hu⟩,⟨v,mem_closedBall_zero_iff.mpr hv⟩)

/-- The exact circle-inverted meridian annulus can be joined to the
complement using the existing punctured-meridian gluing theorem.
The new equator is at radius `s`; the common normal factor is `-1/2`. -/
theorem cdxS1_transfer_punctured_meridian
    (orient : SmoothOrientation4D M) {b b' : FramedDiskBoundary M K}
    (C D : SmoothCap4D b)
    (H : SmoothCap4D b')
    (hC : Injective C.disc.framing)
    {s : ℝ} (hs : 0 < s) (hs4 : s < 1 / 4)
    (hH : ∀ p : StandardHandle, H.disc.framing p =
      C.disc.framing (cdxS1_scaleHandle s (-(1 / 2)) (by rw [abs_of_pos hs]; linarith) (by norm_num) p))
    (hDisj : Disjoint (D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
    (hSign : ∀ x y : ClosedD2, x ≠ y → D.disc.core x = D.disc.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D.disc) (discCoreMap4D D.disc) x.1 y.1 ≠ 0)
    (hFin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.disc.core p.1 = D.disc.core p.2}.Finite)
    (hNt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D.disc.core x = D.disc.core y →
      D.disc.core x ≠ D.disc.core z)
    (hBal : discSelfInterSignSum orient D.disc = 0)
    (V B : Set M) (hVo : IsOpen V) (hbV : range b.map ⊆ V) (hVK : Disjoint V K)
    (hVH : Disjoint V (range H.disc.framing))
    (hVB : Disjoint V B) (hDB : Disjoint (range D.disc.framing) B)
    (hAnn : Disjoint (C.disc.framing '' {p : StandardHandle | s ≤ ‖(p.1 : Euc2)‖}) B) :
    ∃ E : SmoothCap4D b',
      range E.disc.framing ⊆ range D.disc.framing ∪ range C.disc.framing ∪ V ∧
      Disjoint (range E.disc.framing) B ∧
      Disjoint (E.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (range H.disc.framing) ∧
      (∀ x y : ClosedD2, x ≠ y → E.disc.core x = E.disc.core y →
        manifoldTransverseSign4D orient (discCoreMap4D E.disc) (discCoreMap4D E.disc) x.1 y.1 ≠ 0) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ E.disc.core p.1 = E.disc.core p.2}.Finite ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → E.disc.core x = E.disc.core y →
        E.disc.core x ≠ E.disc.core z) ∧
      discSelfInterSignSum orient E.disc = 0 := by
  classical
  have hε : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hneg (w : Euc2) : normalTubeSignCLE (-1) hε w = -w := by
    ext i; fin_cases i <;> simp [normalTubeSignCLE]
  obtain ⟨δ,F,Q,hδ0,hδ8,hQr,_,hQcol,hQsign,hQfin,hQnt,hQbal,hFcd,hFbij,hFK,
    hFinMap,hFoutMap,hFseam,hFann,hFcoreInj,hFsep,hFrng⟩ :=
    exists_punctured_merid_contr_cap_ST orient C (fun p q _ _ he => hC he) D
      hDisj hSign hFin hNt hBal hs hs4.le hε V hVo hbV hVK
  let W : Set Euc4 := {z | ‖(euc4ToEuc2Prod z).1‖ < 9 / 8 ∧ ‖(euc4ToEuc2Prod z).2‖ < 2}
  let G := F ∘ scaleV4D (1/2)
  let z (p : StandardHandle) := scaleV4D (1/2) (handleToEuc4 p)
  have hz (p : StandardHandle) : z p = euc2ProdToEuc4 (p.1.1,(1/2 : ℝ) • p.2.1) := by
    simp [z,scaleV4D,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz1 (p : StandardHandle) : (euc4ToEuc2Prod (z p)).1 = p.1.1 := by
    rw [hz,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hz2 (p : StandardHandle) : (euc4ToEuc2Prod (z p)).2 = (1/2 : ℝ) • p.2.1 := by
    rw [hz,euc4ToEuc2Prod_euc2ProdToEuc4]
  have hzn (p : StandardHandle) : ‖(euc4ToEuc2Prod (z p)).2‖ ≤ 1/2 := by
    rw [hz2,norm_smul,Real.norm_of_nonneg (by norm_num)]
    nlinarith [mem_closedBall_zero_iff.mp p.2.2]
  have hWo : IsOpen W := (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
    (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
  have hHW : handleToEuc4 '' (univ : Set StandardHandle) ⊆ W := by
    rintro _ ⟨p,_,rfl⟩
    simp only [W,mem_ofPred_eq,handleToEuc4,euc4ToEuc2Prod_euc2ProdToEuc4]
    exact ⟨(mem_closedBall_zero_iff.mp p.1.2).trans_lt (by norm_num),
      (mem_closedBall_zero_iff.mp p.2.2).trans_lt (by norm_num)⟩
  have hsc (x : Euc4) (hx : x ∈ W) :
      ‖(euc4ToEuc2Prod (scaleV4D (1/2) x)).1‖ < 9/8 ∧
      ‖(euc4ToEuc2Prod (scaleV4D (1/2) x)).2‖ < 1 := by
    change ‖(euc4ToEuc2Prod x).1‖ < 9/8 ∧ ‖(euc4ToEuc2Prod x).2‖ < 2 at hx
    simp only [scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    exact ⟨hx.1,by linarith [hx.2]⟩
  have hGcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ G W :=
    hFcd.comp (contDiff_scaleV4D (1/2)).contMDiff.contMDiffOn hsc
  have hGbij (p : StandardHandle) :
      Bijective (fderiv ℝ (chartAt Euc4 (G (handleToEuc4 p)) ∘ G) (handleToEuc4 p)) := by
    have hm := hsc _ (hHW ⟨p,mem_univ _,rfl⟩)
    have hU : IsOpen {y : Euc4 | ‖(euc4ToEuc2Prod y).1‖ < 9/8 ∧ ‖(euc4ToEuc2Prod y).2‖ < 1} :=
      (isOpen_lt euc4FstCLM.continuous.norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)
    have hF_at := hFcd.contMDiffAt (hU.mem_nhds hm)
    have hd : DifferentiableAt ℝ (chartAt Euc4 (F (z p)) ∘ F) (z p) :=
      (contMDiffAt_iff_contDiffAt.mp
        ((contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds
          (mem_chart_source Euc4 _))).comp (z p) hF_at)).differentiableAt (by simp)
    change Bijective (fderiv ℝ ((chartAt Euc4 (F (z p)) ∘ F) ∘ scaleV4D (1/2)) (handleToEuc4 p))
    rw [fderiv_comp (handleToEuc4 p) hd ((contDiff_scaleV4D (1/2)).differentiable (by simp) _)]
    exact (hFbij _ hm).comp (scaleV4D_bijective_fderiv (by norm_num) _)
  let R (p : StandardHandle) := ‖(p.1 : Euc2)‖
  have hOut (p : StandardHandle) (hp : (5/4 : ℝ)*s ≤ R p) :
      ∃ q : StandardHandle, G (handleToEuc4 p) = C.disc.framing q ∧
        ‖(q.1 : Euc2)‖ = s / R p := by
    have hpos : 0 < R p := by dsimp [R] at hp ⊢; nlinarith
    have hnorm : ‖s • circleInv2D p.1.1‖ = s / R p := by
      rw [norm_smul,Real.norm_of_nonneg hs.le,circleInv2D_norm (norm_pos_iff.mp hpos)]
      rfl
    have hQ1 : ‖s • circleInv2D p.1.1‖ ≤ 1 := by
      rw [hnorm,div_le_one hpos]; linarith
    have hQ2 : ‖(-(1/2) : ℝ) • p.2.1‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs]; norm_num
      nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    let q : StandardHandle := (⟨_,mem_closedBall_zero_iff.mpr hQ1⟩,⟨_,mem_closedBall_zero_iff.mpr hQ2⟩)
    refine ⟨q,?_,hnorm⟩
    change F (z p) = _
    rw [hFoutMap _ (by rwa [hz1]) (by rw [hz1]; exact (mem_closedBall_zero_iff.mp p.1.2).trans_lt (by norm_num))
      ((hzn p).trans_lt (by norm_num)),hz1,hz2,hneg,← neg_smul]
    exact cdxS1_extMap_mem_handle C _ _ hQ1 hQ2
  have hbG (p : attachingRegion) : G (handleToEuc4 p.1) = b'.map p := by
    have hp : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    change F (z p.1) = _
    rw [hFoutMap _ (by rw [hz1,hp]; linarith) (by rw [hz1,hp]; norm_num)
      ((hzn p.1).trans_lt (by norm_num)),hz1,hz2,hneg,← neg_smul,circleInv2D_eq_self_of_norm_one hp,
      ← H.disc.agrees_boundary p,hH,← C.disc.extMap_eq]
    simp [handleToEuc4,cdxS1_scaleHandle]
  let A := C.disc.framing '' {p : StandardHandle | s ≤ R p}
  let Ao := C.disc.framing '' {p : StandardHandle | s < R p}
  have hClass (p : StandardHandle) :
      G (handleToEuc4 p) ∈ range D.disc.framing ∪ V ∪ A := by
    by_cases h₁ : R p ≤ (1-δ)*s
    · have hq1 : ‖s⁻¹ • p.1.1‖ ≤ 1 := by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_le_iff₀ hs]
        dsimp [R] at h₁; nlinarith
      have hq2 : ‖(-(1/2) : ℝ) • p.2.1‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs]; norm_num
        nlinarith [mem_closedBall_zero_iff.mp p.2.2]
      left; left
      rw [← hQr]
      change F (z p) ∈ _
      rw [hFinMap _ (by rwa [hz1]) ((hzn p).trans_lt (by norm_num)),hz1,hz2,hneg,← neg_smul,
        cdxS1_extMap_mem_handle Q _ _ hq1 hq2]
      exact mem_range_self _
    · by_cases h₂ : R p ≤ s
      · exact Or.inl (Or.inr (hFseam _ (by rw [hz1]; exact (not_le.mp h₁).le)
          (by rwa [hz1]) ((hzn p).trans (by norm_num))))
      · by_cases h₃ : R p ≤ (5/4)*s
        · obtain ⟨q,hq,he⟩ := hFann _ (by rw [hz1]; exact (not_le.mp h₂).le) (by rwa [hz1])
            ((hzn p).trans (by norm_num))
          exact Or.inr ⟨q,by change 2/3 ≤ ‖(q.1 : Euc2)‖ at hq; change s ≤ ‖(q.1 : Euc2)‖; linarith,he⟩
        · obtain ⟨q,he,hq⟩ := hOut p (not_le.mp h₃).le
          exact Or.inr ⟨q,by
            change s ≤ ‖(q.1 : Euc2)‖
            rw [hq,le_div_iff₀ (by dsimp [R] at h₂ ⊢; linarith)]
            dsimp [R]; nlinarith [mem_closedBall_zero_iff.mp p.1.2],he.symm⟩
  have hClassOpen (p : StandardHandle) (hp : (p.1 : Euc2) ∈ OpenD2) :
      G (handleToEuc4 p) ∈ range D.disc.framing ∪ V ∪ Ao := by
    by_cases hout : (5/4)*s ≤ R p
    · obtain ⟨q,he,hq⟩ := hOut p hout
      exact Or.inr ⟨q,by
        change s < ‖(q.1 : Euc2)‖
        rw [hq,lt_div_iff₀ (by dsimp [R] at hout ⊢; nlinarith)]
        dsimp [R]; nlinarith [mem_ball_zero_iff.mp hp],he.symm⟩
    · by_cases hin : R p ≤ s
      · rcases hClass p with hd | ha
        · exact Or.inl hd
        · -- in the inner region the exact formula or the seam applies
          by_cases hx : R p ≤ (1-δ)*s
          · have hq1 : ‖s⁻¹ • p.1.1‖ ≤ 1 := by
              rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hs.le),inv_mul_le_iff₀ hs]
              dsimp [R] at hx; nlinarith
            have hq2 : ‖(-(1/2) : ℝ) • p.2.1‖ ≤ 1 := by
              rw [norm_smul,Real.norm_eq_abs]; norm_num
              nlinarith [mem_closedBall_zero_iff.mp p.2.2]
            left; left
            rw [← hQr]
            change F (z p) ∈ _
            rw [hFinMap _ (by rwa [hz1]) ((hzn p).trans_lt (by norm_num)),hz1,hz2,hneg,← neg_smul,
              cdxS1_extMap_mem_handle Q _ _ hq1 hq2]
            exact mem_range_self _
          · exact Or.inl (Or.inr (hFseam _ (by rw [hz1]; exact (not_le.mp hx).le)
              (by rwa [hz1]) ((hzn p).trans (by norm_num))))
      · obtain ⟨q,hq,he⟩ := hFann _ (by rw [hz1]; exact (not_le.mp hin).le)
          (by rw [hz1]; exact (not_le.mp hout).le) ((hzn p).trans (by norm_num))
        exact Or.inr ⟨q,by change 2/3 ≤ ‖(q.1 : Euc2)‖ at hq; change s < ‖(q.1 : Euc2)‖; linarith,he⟩
  have hHsmall : range H.disc.framing ⊆ C.disc.framing '' {p : StandardHandle | R p ≤ s} := by
    rintro _ ⟨p,rfl⟩
    rw [hH]
    refine ⟨_,?_,rfl⟩
    change ‖s • p.1.1‖ ≤ s
    rw [norm_smul,Real.norm_of_nonneg hs.le]
    nlinarith [mem_closedBall_zero_iff.mp p.1.2,norm_nonneg p.1.1]
  have hD_H : Disjoint (range D.disc.framing) (range H.disc.framing) := by
    refine Disjoint.mono_right hHsmall ?_
    rw [disjoint_left]
    rintro _ ⟨p,rfl⟩ ⟨q,hq,he⟩
    have hqopen : (q.1 : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (hq.trans_lt (by linarith))
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.1.2) with hp | hp
    · exact disjoint_left.mp hDisj ⟨p,mem_ball_zero_iff.mpr hp,rfl⟩ ⟨q,hqopen,he⟩
    · let a : attachingRegion := ⟨p,mem_sphere_zero_iff_norm.mpr hp⟩
      exact disjoint_left.mp C.open_disj_bdy ⟨q,hqopen,he⟩
        ⟨a,(D.disc.agrees_boundary a).symm⟩
  have hAoH : Disjoint Ao (range H.disc.framing) := by
    refine Disjoint.mono_right hHsmall ?_
    rw [disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,he⟩
    have heq := hC he
    rw [heq] at hq
    exact (not_lt_of_ge (show R p ≤ s from hq)) (show s < R p from hp)
  have hOpenH : Disjoint (G '' (handleToEuc4 '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}))
      (range H.disc.framing) :=
    ((hD_H.union_left hVH).union_left hAoH).mono_left (by
      rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩; exact hClassOpen p hp)
  have hbH : range b'.map ⊆ range H.disc.framing := by
    rintro _ ⟨p,rfl⟩; exact ⟨p.1,H.disc.agrees_boundary p⟩
  have hGK : Disjoint (G '' (handleToEuc4 '' (univ : Set StandardHandle))) K := by
    rw [disjoint_left]
    rintro _ ⟨_,⟨p,_,rfl⟩,rfl⟩
    exact hFK _ (hsc _ (hHW ⟨p,mem_univ _,rfl⟩)) (by rw [hz1]; exact mem_closedBall_zero_iff.mp p.1.2)
  obtain ⟨E,hEev,hEfr⟩ := cdxS1_cap_of_local_regular_map b' G W hWo hHW hGcd hGbij hbG hGK
    (hOpenH.mono_right hbH)
  have hEpoint (u : ClosedD2) : discCoreMap4D E.disc u.1 = F (euc2ProdToEuc4 (u.1,0)) := by
    rw [discCoreMap4D_eq_core]
    change E.disc.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) = _
    rw [hEfr]
    change F (z (u,⟨0,mem_closedBall_self zero_le_one⟩)) = _
    rw [hz,smul_zero]
  have hLocal (u : Euc2) (hu : ‖u‖ < s/2) :
      discCoreMap4D E.disc =ᶠ[𝓝 u] fun w : Euc2 => discCoreMap4D Q.disc (s⁻¹ • w) := by
    let p : StandardHandle := (⟨u,mem_closedBall_zero_iff.mpr (hu.le.trans (by linarith))⟩,⟨0,mem_closedBall_self zero_le_one⟩)
    have hev := (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds (hEev p)
    filter_upwards [hev,(isOpen_ball : IsOpen (ball (0:Euc2) (s/2))).mem_nhds (mem_ball_zero_iff.mpr hu)] with w hw hw'
    change E.disc.extMap (euc2ProdToEuc4 (w,0)) = G (euc2ProdToEuc4 (w,0)) at hw
    change E.disc.extMap (euc2ProdToEuc4 (w,0)) = _
    rw [hw]
    change F (scaleV4D (1/2) (euc2ProdToEuc4 (w,0))) = _
    simp only [scaleV4D,euc4ToEuc2Prod_euc2ProdToEuc4,smul_zero]
    rw [hFinMap _ (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; have hh := mem_ball_zero_iff.mp hw'; nlinarith)
      (by rw [euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]; norm_num),
      euc4ToEuc2Prod_euc2ProdToEuc4,map_zero]
    rfl
  have hQdp : ∀ p ∈ orderedDPSet4D (discCoreMap4D Q.disc), ‖p.1‖ < 1/2 ∧ ‖p.2‖ < 1/2 := by
    rintro ⟨x,y⟩ ⟨hx,hy,hne,he⟩
    have h := hQsign ⟨x,hx⟩ ⟨y,hy⟩ (fun h => hne (congrArg Subtype.val h))
      (by rwa [← discCoreMap4D_eq_core,← discCoreMap4D_eq_core])
    exact ⟨h.1,h.2.1⟩
  have hEdp : ∀ p ∈ orderedDPSet4D (discCoreMap4D E.disc), ‖p.1‖ < s/2 ∧ ‖p.2‖ < s/2 := by
    rintro ⟨x,y⟩ ⟨hx,hy,hne,he⟩
    have hxe := hEpoint ⟨x,hx⟩
    have hye := hEpoint ⟨y,hy⟩
    have hxy : F (euc2ProdToEuc4 (x,0)) = F (euc2ProdToEuc4 (y,0)) :=
      hxe.symm.trans (he.trans hye)
    have hOne (u v : Euc2) (hu : u ∈ ClosedD2) (hv : v ∈ ClosedD2) (hn : u ≠ v)
        (heq : F (euc2ProdToEuc4 (u,0)) = F (euc2ProdToEuc4 (v,0))) : ‖u‖ < s/2 := by
      by_contra h
      have hu' := not_lt.mp h
      by_cases hv' : ‖v‖ < s/2
      · exact disjoint_left.mp hFsep
          ⟨_,by rw [mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4,norm_zero]; constructor <;> linarith, rfl⟩
          ⟨_,by simp [euc4ToEuc2Prod_euc2ProdToEuc4,mem_closedBall_zero_iff.mp hu]; constructor <;> linarith,heq⟩
      · exact hn (hFcoreInj ⟨by linarith,mem_closedBall_zero_iff.mp hu⟩
          ⟨by linarith [not_lt.mp hv'],mem_closedBall_zero_iff.mp hv⟩ heq)
    exact ⟨hOne x y hx hy hne hxy,hOne y x hy hx hne.symm hxy.symm⟩
  obtain ⟨hES,hEF,hEN,hEB⟩ := cdxS1_scaled_central_intersections orient Q E hs (by linarith) hLocal
    hQdp hEdp (fun x y hn he => (hQsign x y hn he).2.2) hQfin hQnt
  have hEclass : range E.disc.framing ⊆ range D.disc.framing ∪ V ∪ A := by
    rintro _ ⟨p,rfl⟩; rw [hEfr]; exact hClass p
  refine ⟨E,?_,?_,?_,hES,hEF,hEN,hEB.trans hQbal⟩
  · intro x hx
    rcases hEclass hx with (hd | hv) | ha
    · exact Or.inl (Or.inl hd)
    · exact Or.inr hv
    · exact Or.inl (Or.inr (image_subset_range _ _ ha))
  · exact ((hDB.union_left hVB).union_left hAnn).mono_left hEclass
  · exact hOpenH.mono_left (by rintro _ ⟨p,hp,rfl⟩; rw [hEfr]; exact ⟨_,⟨p,hp,rfl⟩,rfl⟩)

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS1_transfer_punctured_meridian
