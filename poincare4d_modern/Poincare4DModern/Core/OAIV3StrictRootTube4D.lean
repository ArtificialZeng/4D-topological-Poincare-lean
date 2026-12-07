import Poincare4DModern.Core.OAIV3RootTube4D
import Poincare4DModern.Core.OAIRootBaseGuideDisc4D
import Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D

/-! A root-crossing tube with the guide supplied by the actual smooth
height-two grope. The remaining transverse crossings retain their
germs, not just their images, and the result is a regular smooth cap. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem P1BGeometricHandoffV3.exists_tube_strictBaseCrossing
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {r : M → HalfLine} {δ_geom δ_out η_fill : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    {OG : TwoScaleProp16_1Output P δ_out η_fill}
    {N₀ : OG.κ → Set M}
    {G_W : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)}
    (Q : P1BGeometricHandoffV3 OG N₀ G_W) (k : OG.κ)
    {b_D : FramedDiskBoundary M OG.obstacleW}
    (D : SmoothCap4D b_D) {y p : Euc2} (hy : y ∈ OpenD2)
    (hp : p ∈ strictRootPuncturedBase (G_W k).stage1.toThickened.genus)
    (hCross : discCoreMap4D D.disc y = (G_W k).stage1.baseMap (euc2ProdToEuc4 (p,0)))
    (hTr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc)
      (fun u : Euc2 => (G_W k).stage1.baseMap (euc2ProdToEuc4 (u,0))) y p ≠ 0)
    (hEnd : (G_W k).stage1.baseMap (euc2ProdToEuc4 (Q.hitBase k,0)) ∉ range D.disc.core)
    (hSingle : ∀ x : ClosedD2, D.disc.core x = discCoreMap4D D.disc y → x.1 = y)
    (hRootFin : {u : ClosedD2 | D.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface}.Finite)
    (hBroot : Disjoint (range b_D.map) (G_W k).stage1.toThickened.thickening)
    (hBdual : Disjoint (range b_D.map) (range (Q.dual k).framing)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ range D.disc.framing ∪ (G_W k).stage1.toThickened.thickening ∪
        range (Q.dual k).framing ∧
      range D'.disc.core ∩ (G_W k).stage1.toThickened.coreSurface =
        (range D.disc.core ∩ (G_W k).stage1.toThickened.coreSurface) \ {discCoreMap4D D.disc y} ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2A j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ j, range D'.disc.core ∩ ((G_W k).stage2B j).toThickened.thickening ⊆ range D.disc.core) ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ (G_W k).stage1.toThickened.coreSurface →
        D'.disc.core u = D.disc.core u ∧
        (u.1 ∈ OpenD2 → discCoreMap4D D'.disc =ᶠ[𝓝 u.1] discCoreMap4D D.disc)) := by
  classical
  let G := G_W k
  let S := G.stage1
  have hq : Q.hitBase k ∈ strictRootPuncturedBase S.toThickened.genus := by
    refine ⟨?_,fun j => ?_⟩
    · linarith [Q.hit_room k,Q.patchRadius_pos k]
    · linarith [Q.hit_avoids_punctures k j,Q.patchRadius_pos k]
  have hpq : p ≠ Q.hitBase k := by
    intro he
    apply hEnd
    refine ⟨⟨y,ball_subset_closedBall hy⟩,?_⟩
    rw [← discCoreMap4D_eq_core,hCross,he]
  obtain ⟨bF,F,ψ,a,c,ha,hc,hac,hpa,hqc,hψ,hF,hFa,hFc,hFi,hFreg,_,_,_⟩ :=
    G.exists_rootBaseGuideDisc hp hq hpq (Z := ∅) finite_empty (by simp) (by simp)
  let Fcap : SmoothCap4D bF := ⟨F,hFreg,by
    rw [Set.disjoint_left]
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv⟩
    have he : F.framing v.1 = F.framing u := (F.agrees_boundary v).trans hv
    have hw := congrArg Prod.fst (hFi he)
    have hn : ‖(u.1 : Euc2)‖ = 1 := by
      rw [← hw]
      exact mem_sphere_zero_iff_norm.mp v.2
    exact (mem_ball_zero_iff.mp hu).ne hn⟩
  have hFmap (w : StandardHandle) : Fcap.disc.framing w =
      S.baseMap (euc2ProdToEuc4 (ψ.toEquiv w.1.1,(1/2:ℝ) • w.2.1)) :=
    (F.extMap_eq w).symm.trans (hF w)
  have hFcore (u : ClosedD2) : F.core u ∈ S.toThickened.coreSurface := by
    change F.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) ∈ _
    rw [show F.framing (u,⟨0,mem_closedBall_self zero_le_one⟩) =
        S.baseMap (euc2ProdToEuc4 (ψ.toEquiv u.1,(1/2:ℝ) • (0:Euc2))) from
        hFmap _]
    rw [smul_zero]
    exact (G.strictBase_core_and_higher ((hψ u.1 (mem_closedBall_zero_iff.mp u.2)).1)
      ⟨0,mem_closedBall_self zero_le_one⟩).2.1.mpr rfl
  have hFcoreInj : Injective F.core := fun u v he => congrArg Prod.fst (hFi he)
  have hGuideFin : {u : ClosedD2 | F.core u ∈ range D.disc.core}.Finite := by
    apply ((hRootFin.image D.disc.core).preimage hFcoreInj.injOn).subset
    rintro u ⟨v,hv⟩
    exact ⟨v,show D.disc.core v ∈ S.toThickened.coreSurface from hv.symm ▸ hFcore u,hv⟩
  have hDF : discCoreMap4D D.disc y = discCoreMap4D F a := hCross.trans hFa.symm
  have hDFtr : manifoldTransverseSign4D P.orient (discCoreMap4D D.disc) (discCoreMap4D F) y a ≠ 0 := by
    rw [S.guideDisc_sign_change_right ψ F hF P.orient _ ha
      ((hψ a (mem_ball_zero_iff.mp ha).le).1) (by rw [hpa]; exact hCross.symm),hpa]
    exact mul_ne_zero (by split_ifs <;> norm_num) hTr
  have hFgtr := Q.guideDisc_hit_sign k ψ F hF hc hqc
  obtain ⟨D₁,hreg,hfr,hroot,hA,hB,hfrin,ρ,hρ,hret,havoid,hstrict⟩ :=
    Q.exists_tube_rootCoreCrossing_withRetention k Fcap D ψ.toEquiv (1/2:ℝ)
      (by norm_num) (by norm_num) (fun u hu => (hψ u (mem_closedBall_zero_iff.mp hu)).1)
      hFmap hFi ha hc hy hac hqc hDF hDFtr hFgtr (hFc ▸ hEnd) hSingle hGuideFin hRootFin
  obtain ⟨D₂,hthin,hthinIn,hreg₂,_,hcoreMap,hcore⟩ := D₁.exists_coreFixed_strictNormalThinning hreg
  have hD₂in : Disjoint (D₂.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
      (range b_D.map) := by
    apply Disjoint.mono_left (hthinIn.trans hfrin)
    rw [Set.disjoint_union_left,Set.disjoint_union_left]
    exact ⟨⟨D.open_disj_bdy.mono_left (image_mono fun _ h => h.1),hBroot.symm⟩,hBdual.symm⟩
  let D' : SmoothCap4D b_D := ⟨D₂,hreg₂,hD₂in⟩
  have hRangeCore : range D'.disc.core = range D₁.core := by
    exact congrArg range (funext hcore)
  refine ⟨D',hthin.trans hfr,?_,?_,?_,?_⟩
  · rw [hRangeCore]; exact hroot
  · intro j; rw [hRangeCore]; exact hA j
  · intro j; rw [hRangeCore]; exact hB j
  · intro u hu
    have hu₁ : D₁.core u ∈ S.toThickened.coreSurface := (hcore u) ▸ hu
    have hdist := hstrict u hu₁
    refine ⟨(hcore u).trans (hret u hdist.le),fun hui => ?_⟩
    change discCoreMap4D D₂ =ᶠ[𝓝 u.1] discCoreMap4D D.disc
    rw [hcoreMap]
    have hopen : IsOpen {x : Euc2 | ρ < ‖x-y‖} :=
      isOpen_lt continuous_const (continuous_id.sub continuous_const).norm
    filter_upwards [Metric.isOpen_ball.mem_nhds hui,hopen.mem_nhds hdist] with x hx hdx
    rw [discCoreMap4D_eq_core D₁ ⟨x,ball_subset_closedBall hx⟩,
      discCoreMap4D_eq_core D.disc ⟨x,ball_subset_closedBall hx⟩]
    exact hret _ hdx.le

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.P1BGeometricHandoffV3.exists_tube_strictBaseCrossing
