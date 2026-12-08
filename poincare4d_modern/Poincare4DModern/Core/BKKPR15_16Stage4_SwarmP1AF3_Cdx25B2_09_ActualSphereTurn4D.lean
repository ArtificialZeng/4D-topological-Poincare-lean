import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_08_LocalQuarterTurn4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_06_UniformSphereCapThin4D

/-! Literal lift of the model quarter-turn into the V2 sphere's
straightened arrival cylinder. The original cap is uniformly thinned
to match the full vertical seam. The outgoing endpoint is a horizontal
variable-radius frame displaced from the puncture center, rather than
the impossible unturned endpoint at the center itself. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}

set_option maxHeartbeats 1500000 in
/-- Actual regular quarter-turn annulus at the punctured sphere. The
entire framed annulus lies in the certified V2 arrival cylinder, avoids
the open sphere framing and all fixed arrival obstacles, and has the
exact full vertical seam of a cap with the same global core map. -/
theorem cdx25B2_actual_sphere_turn
    {Z_body : Set M} {k : Qv.Q.S.κ}
    (Sph : S31CSub25PuncturedDualSphereV2 Qv hLift S1 sep Z_body k) :
    let Fstr := (S1.B.base k).F (S1.ρ k) ∘ Sph.Φ_str.toEquiv
    ∃ (δ a R_base : ℝ) (b : FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F'))
      (D : SmoothCap4D b) (A : Cdx25B2RegularAnnulus M),
      0 < δ ∧ δ ≤ Sph.ρ_punc ∧ 0 < a ∧ 1 < R_base-δ ∧ R_base+δ < 1+Sph.ε_punc ∧
      (∀ q : attachingRegion, b.map q =
        Fstr (euc2ProdToEuc4 (Sph.x_hit.1+δ • q.1.2.1,(1+Sph.ε_punc) • q.1.1.1))) ∧
      D.disc.core = Sph.D_sph.disc.core ∧ discCoreMap4D D.disc = discCoreMap4D Sph.D_sph.disc ∧
      Set.range D.disc.framing ⊆ Set.range Sph.D_sph.disc.framing ∧
      D.disc.doublePoints.Finite ∧
      InjOn D.disc.extMap {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
        ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = b.map q) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        Fstr (euc2ProdToEuc4 (WithLp.toLp 2 ![Sph.x_hit.1 0-a,Sph.x_hit.1 1+δ*q.1.2.1 1],
          (R_base-δ*q.1.2.1 0) • q.1.1.1))) ∧
      A.F '' cdx25B_annulus ⊆ (Qv.Q.cornerChart k).chart.imgBall ∧
      HasControlDiameter r (stage4TwoRoundEta_v4 η_fill) (A.F '' cdx25B_annulus) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (stage3WhitneyObstacle P Qv.Q.S.F' ∪ Z_body ∪
          (⋃ l : Qv.Q.S.κ, (S1.T l).stage.toThickened.thickening) ∪
          (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) ∪
          s2bLocalFillGropeUnion S1 ∪
          (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
      Disjoint (A.F '' cdx25B_annulus)
        (D.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) := by
  intro Fstr
  let L := min (Sph.ε_punc/8) (Sph.ρ_punc/8)
  have hL : 0 < L := lt_min (by linarith [Sph.hε_pos]) (by linarith [Sph.hρ_pos])
  have hLε : L ≤ Sph.ε_punc/8 := min_le_left _ _
  have hLρ : L ≤ Sph.ρ_punc/8 := min_le_right _ _
  obtain ⟨δ,a,R,U,Φ,hδ,hδL,ha,ha',hRlo,hRhi,hU,hUSub,hΦcd,hΦbij,hΦinj,hIn,hOut,hBounds⟩ :=
    cdx25B2_local_quarter_turn Sph.x_hit.1 hL (show 1+4*L < 1+Sph.ε_punc by linarith [Sph.hε_pos])
  have hδρ : δ ≤ Sph.ρ_punc := by linarith [Sph.hρ_pos]
  let c := δ/Sph.ρ_punc
  have hc : 0 < c := div_pos hδ Sph.hρ_pos
  have hc1 : c ≤ 1 := (div_le_one Sph.hρ_pos).mpr hδρ
  obtain ⟨b,D,hext,hb,hCore,hCoreMap,hRange,hOpen⟩ := cdx25B2_thin_sphere_cap Sph.D_sph hc hc1
  have hbEq (q : attachingRegion) : b.map q =
      Fstr (euc2ProdToEuc4 (Sph.x_hit.1+δ • q.1.2.1,(1+Sph.ε_punc) • q.1.1.1)) := by
    rw [hb,Sph.hb_punc_eq]
    change Fstr (euc2ProdToEuc4 (Sph.x_hit.1+Sph.ρ_punc • (c • q.1.2.1),
      (1+Sph.ε_punc) • q.1.1.1)) = _
    rw [smul_smul,show Sph.ρ_punc*c = δ by dsimp [c]; field_simp [Sph.hρ_pos.ne']]
  have hDP : D.disc.doublePoints.Finite := by
    unfold CInfFramedDisc.doublePoints
    rw [hCore]
    exact Sph.hFin
  have hCol : InjOn D.disc.extMap {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} := by
    let J : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1,c • (euc4ToEuc2Prod z).2)
    let E := {z : Euc4 | 1/2 ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1}
    have hJ : MapsTo J E E := by
      intro z hz
      simp only [E,J,mem_ofPred_eq,euc4ToEuc2Prod_euc2ProdToEuc4]
      refine ⟨hz.1,hz.2.1,?_⟩
      rw [norm_smul,Real.norm_of_nonneg hc.le]
      exact (mul_le_of_le_one_right hc.le hz.2.2).trans hc1
    intro z hz w hw he
    have h := Sph.hCollar_inj (hJ hz) (hJ hw) (by rw [hext,hext] at he; exact he)
    have hE := congrArg euc4ToEuc2Prod h
    simp only [J,euc4ToEuc2Prod_euc2ProdToEuc4] at hE
    have hfst := congrArg Prod.fst hE
    change (euc4ToEuc2Prod z).1 = (euc4ToEuc2Prod w).1 at hfst
    have hsnd : (euc4ToEuc2Prod z).2 = (euc4ToEuc2Prod w).2 :=
      smul_right_injective (Euc 2) hc.ne' (congrArg Prod.snd hE)
    rw [← euc2ProdToEuc4_euc4ToEuc2Prod z,← euc2ProdToEuc4_euc4ToEuc2Prod w,Prod.ext hfst hsnd]
  let Cyl := euc2ProdToEuc4 '' (Metric.closedBall Sph.x_hit.1 Sph.ρ_punc ×ˢ
    {v : Euc 2 | 1 < ‖v‖ ∧ ‖v‖ ≤ 1+Sph.ε_punc})
  have hΦCyl : Φ '' cdx25B_annulus ⊆ Cyl := by
    rintro y ⟨z,hz,rfl⟩
    obtain ⟨hrlo,hrhi,hx0,hx1⟩ := hBounds z hz
    let u := (euc4ToEuc2Prod (Φ z)).1
    have hnorm : ‖u-Sph.x_hit.1‖ ≤ |u 0-Sph.x_hit.1 0|+|u 1-Sph.x_hit.1 1| := by
      have hsq : ‖u-Sph.x_hit.1‖^2 =
          (u 0-Sph.x_hit.1 0)^2+(u 1-Sph.x_hit.1 1)^2 := by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        simp [Real.norm_eq_abs,sq_abs]
      nlinarith [norm_nonneg (u-Sph.x_hit.1),abs_nonneg (u 0-Sph.x_hit.1 0),
        abs_nonneg (u 1-Sph.x_hit.1 1),sq_abs (u 0-Sph.x_hit.1 0),sq_abs (u 1-Sph.x_hit.1 1),
        mul_nonneg (abs_nonneg (u 0-Sph.x_hit.1 0)) (abs_nonneg (u 1-Sph.x_hit.1 1))]
    have hu : u ∈ Metric.closedBall Sph.x_hit.1 Sph.ρ_punc := by
      rw [Metric.mem_closedBall,dist_eq_norm]
      have hu0 : |u 0-Sph.x_hit.1 0| ≤ 2*L := hx0
      have hu1 : |u 1-Sph.x_hit.1 1| ≤ δ := hx1
      linarith [hnorm,hu0,hu1,Sph.hρ_pos]
    exact ⟨euc4ToEuc2Prod (Φ z),⟨hu,hrlo,hrhi⟩,euc2ProdToEuc4_euc4ToEuc2Prod _⟩
  obtain ⟨V,hV,hVS,hFcd,hFbij,hFinj⟩ := Sph.hFstr_open_dom
  have hCylV : Cyl ⊆ V := by
    rintro _ ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    have hbox := Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph.hρ_lt_box,Sph.hρ_pos]) hu)
    exact hVS ⟨(u,v),⟨⟨hbox.1.le,fun j => (hbox.2 j).le⟩,mem_closedBall_zero_iff.mpr
      (by linarith [hv.2,Sph.hε_pos])⟩,rfl⟩
  obtain ⟨hAfU,hAfcd,hAfbij⟩ :=
    cdx25B2_precomp_regular hU hV hFcd hFbij hΦcd hΦbij
  have hΦV {z : Euc4} (hz : z ∈ cdx25B_annulus) : Φ z ∈ V :=
    hCylV (hΦCyl ⟨z,hz,rfl⟩)
  let A : Cdx25B2RegularAnnulus M := {
    U := U ∩ Φ ⁻¹' V
    F := Fstr ∘ Φ
    hU := hAfU
    hSub := fun z hz => ⟨hUSub hz,hΦV hz⟩
    hcd := hAfcd
    hbij := hAfbij
    hinj := fun z hz w hw he => hΦinj hz hw (hFinj (hΦV hz) (hΦV hw) he) }
  have hAC : A.F '' cdx25B_annulus ⊆ Fstr '' Cyl := by
    rw [show A.F = Fstr ∘ Φ by rfl,Set.image_comp]
    exact Set.image_mono hΦCyl
  have hA_cball := hAC.trans Sph.hArr_sub_cball
  refine ⟨δ,a,R,b,D,A,hδ,hδρ,by linarith,hRlo,hRhi,hbEq,hCore,hCoreMap,hRange,hDP,hCol,?_,?_,
    hA_cball,((s31c_sub25_cball_props Qv sep k).1).mono hA_cball,
    Sph.hArr_disj_obs.mono_left hAC,?_⟩
  · intro q
    change Fstr (Φ (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))) = b.map q
    have h := hIn 1 le_rfl (by norm_num) q
    simp only [one_smul,sub_self,mul_zero,sub_zero] at h
    rw [h,hbEq]
  · intro q
    change Fstr (Φ _) = _
    rw [hOut (3/2) (by norm_num) le_rfl q]
    simp only [sub_self,mul_zero,sub_zero]
  · apply (Sph.hOpen_disj_innerShell.mono_left hOpen).symm.mono_left
    apply hAC.trans
    apply Set.image_mono
    apply Set.image_mono
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have hbox := Sph.hBox_ret u (Metric.closedBall_subset_closedBall (by linarith [Sph.hρ_lt_box,Sph.hρ_pos]) hu)
    exact ⟨⟨hbox.1.le,fun j => (hbox.2 j).le⟩,hv⟩

#print axioms cdx25B2_actual_sphere_turn
end Poincare4DModern.Core
