import Poincare4DModern.Core.BKKPR17_18LocalGuideCoverage4D
import Poincare4DModern.Core.BKKPR17_18RelativeGenericCap4D
import Poincare4DModern.Core.BKKPR17_18StrictBaseSheetChart4D

/-! Finite local root guides plus relative thinning give a moving cap
whose *actual* strict root-base crossings are simple and transverse.
No guide-boundary separation hypothesis is left: their widths are
chosen first and the moving cap is thinned, without moving its core. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private def strictBaseAffineDiffeo (p : Euc2) (r : ℝ) (hr : 0 < r) : SmoothEucDiffeo 2 where
  toEquiv :=
    { toFun := fun u => p+r • u
      invFun := fun u => r⁻¹ • (u-p)
      left_inv := by intro u; simp [add_sub_cancel_left,smul_smul,hr.ne']
      right_inv := by intro u; simp [smul_smul,hr.ne',add_comm p] }
  contDiff_toFun := contDiff_const.add (contDiff_id.const_smul r)
  contDiff_invFun := (contDiff_id.sub contDiff_const).const_smul r⁻¹

private lemma guideSign_congr_left
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {α₁ α₂ β : Euc2 → M} {x y : Euc2}
    (hα : α₁ =ᶠ[𝓝 x] α₂) :
    manifoldTransverseSign4D orient α₁ β x y = manifoldTransverseSign4D orient α₂ β x y := by
  unfold manifoldTransverseSign4D
  rw [hα.eq_of_nhds]
  unfold transverseSign
  have h : fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₁) x = fderiv ℝ (chartAt Euc4 (α₂ x) ∘ α₂) x :=
    (hα.fun_comp (chartAt Euc4 (α₂ x))).fderiv_eq
  simp only [transverseDiffMap,h]
  rfl

/-- Transfer a guide's nonzero signed intersection to the actual
model base. Only the core formula on the closed disk is needed, since
a crossing is strictly interior. -/
private theorem strictBaseGuide_sign
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b bF : FramedDiskBoundary M K}
    (S : SmoothModelSurfaceStage4D b) (F : CInfFramedDisc bF)
    (p : Euc2) (r : ℝ) (hr : 0 < r)
    (hF : ∀ u : ClosedD2, F.core u = S.baseMap (euc2ProdToEuc4 (p+r • u.1,0)))
    (orient : SmoothOrientation4D M) (β : Euc2 → M) (v : ClosedD2) (y : Euc2)
    (hv : v.1 ∈ OpenD2) (hc : p+r • v.1 ∈ strictRootPuncturedBase S.toThickened.genus)
    (heq : β y = F.core v)
    (hsign : manifoldTransverseSign4D orient β (discCoreMap4D F) y v.1 ≠ 0) :
    manifoldTransverseSign4D orient β (fun t : Euc2 => S.baseMap (euc2ProdToEuc4 (t,0)))
      y (p+r • v.1) ≠ 0 := by
  let ψ := strictBaseAffineDiffeo p r hr
  let A : Euc2 → Euc4 := fun u => euc2ProdToEuc4 (u,0)
  let α : Euc2 → M := S.baseMap ∘ A
  have hCoreEq : discCoreMap4D F v.1 = α (ψ.toEquiv v.1) :=
    (discCoreMap4D_eq_core F v).trans (hF v)
  have hev : discCoreMap4D F =ᶠ[𝓝 v.1] (α ∘ ψ.toEquiv) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with u hu
    exact (discCoreMap4D_eq_core F ⟨u,ball_subset_closedBall hu⟩).trans
      (hF ⟨u,ball_subset_closedBall hu⟩)
  let P : StandardHandle := (⟨ψ.toEquiv v.1,mem_closedBall_zero_iff.mpr hc.1.le⟩,
    ⟨0,mem_closedBall_self zero_le_one⟩)
  have hP : P ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hc.2 j).le
  have hDom : A (ψ.toEquiv v.1) ∈ S.baseOpenDom := S.base_subset_dom ⟨P,hP,rfl⟩
  have hA : ContDiff ℝ ∞ A := contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)
  have hα : ContMDiffAt (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ α (ψ.toEquiv v.1) :=
    (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hDom)).comp _
      hA.contMDiff.contMDiffAt
  have hαdiff : DifferentiableAt ℝ (chartAt Euc4 (α (ψ.toEquiv v.1)) ∘ α) (ψ.toEquiv v.1) := by
    have h := (contMDiffAt_iff.mp hα).2
    simpa [modelWithCornersSelf_coe,Function.comp_def] using
      (h.differentiableWithinAt (by simp)).differentiableAt (by simp [modelWithCornersSelf_coe])
  have hApproach : discCoreMap4D F v.1 = β y :=
    (discCoreMap4D_eq_core F v).trans heq.symm
  have hSwap := manifoldTransverseSign4D_swap orient hApproach
  rw [hSwap] at hsign
  rw [guideSign_congr_left orient hev,
    manifoldTransverseSign4D_comp_diffeo_left orient hαdiff
      ((ψ.contDiff_toFun.differentiable (by simp)) _)
      (det_ne_zero_of_bijective_euc2 (ψ.bijective_fderiv v.1))] at hsign
  have hs : α (ψ.toEquiv v.1) = β y := hCoreEq.symm.trans hApproach
  intro hzero
  change manifoldTransverseSign4D orient β α y (ψ.toEquiv v.1)=0 at hzero
  rw [manifoldTransverseSign4D_swap orient hs] at hzero
  exact hsign (by rw [hzero,mul_zero])

/-- Actual general-position improvement relative to a finite strict
root-base crossing locus, with open control and a finite forbidden
point set. The output's root crossing hypotheses are those of the
finite root-tube iteration. -/
theorem SmoothModelHeight2Grope4D.exists_relative_genericCap_strictBase
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b b_D : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) (orient : SmoothOrientation4D M)
    (D : SmoothCap4D b_D)
    (hFin : (range D.disc.core ∩ G.stage1.toThickened.coreSurface).Finite)
    (hStrict : ∀ u ∈ range D.disc.core ∩ G.stage1.toThickened.coreSurface,
      ∃ p ∈ strictRootPuncturedBase G.stage1.toThickened.genus,
        G.stage1.baseMap (euc2ProdToEuc4 (p,0))=u)
    (hBroot : Disjoint (range b_D.map) G.stage1.toThickened.thickening)
    (V Z Z_avoid : Set M) (hVo : IsOpen V)
    (hD_V : D.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V)
    (hVK : Disjoint V K) (hVb : Disjoint V (range b_D.map))
    (hVZ : Disjoint V Z) (hbZ : Disjoint (range b_D.map) Z)
    (hZfin : Z_avoid.Finite) (hZb : Disjoint Z_avoid (range b_D.map)) :
    ∃ D' : SmoothCap4D b_D,
      range D'.disc.framing ⊆ V ∪ range b_D.map ∧
      D'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V ∧
      (∀ p : attachingRegion, D'.disc.framing p.1 = D.disc.framing p.1) ∧
      Disjoint (range D'.disc.framing) Z ∧ Disjoint (range D'.disc.core) Z_avoid ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ G.stage1.toThickened.coreSurface →
        u.1 ∈ OpenD2 ∧ ∃ p ∈ strictRootPuncturedBase G.stage1.toThickened.genus,
          discCoreMap4D D'.disc u.1 = G.stage1.baseMap (euc2ProdToEuc4 (p,0)) ∧
          manifoldTransverseSign4D orient (discCoreMap4D D'.disc)
            (fun t : Euc2 => G.stage1.baseMap (euc2ProdToEuc4 (t,0))) u.1 p ≠ 0) ∧
      (∀ u : ClosedD2, D'.disc.core u ∈ G.stage1.toThickened.coreSurface →
        ∀ v : ClosedD2, D'.disc.core v = D'.disc.core u → v=u) ∧
      {u : ClosedD2 | D'.disc.core u ∈ G.stage1.toThickened.coreSurface}.Finite := by
  classical
  let S := G.stage1
  let R := S.toThickened.coreSurface
  let A := range D.disc.core
  let B := range b_D.map
  have hBR : Disjoint B R := hBroot.mono_right S.toThickened.coreSurface_subset
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace StandardHandle := inferInstance
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  have hAc : IsClosed A := (isCompact_range D.disc.core.continuous).isClosed
  have hBc : IsClosed B := (isCompact_range b_D.isEmbedding.continuous).isClosed
  have hRc : IsClosed R := S.toThickened.isCompact_coreSurface.isClosed
  let : Fintype (A ∩ R : Set M) := hFin.fintype
  let n := Fintype.card (A ∩ R : Set M)
  let e := Fintype.equivFin (A ∩ R : Set M)
  choose p hp hpex using fun j : Fin n => hStrict (e.symm j).1 (e.symm j).2
  choose W hWo hWp hWcd hWbij hWinj hWK hWR hWstrict using fun j : Fin n =>
    G.exists_strictBase_sheetChart (hp j)
  have hguide (j : Fin n) :=
    exists_local_framedGuide_of_isolated_sheet_crossing (K := K) hAc hBc
      (e.symm j).2.1 (e.symm j).2.2
      (fun h => Set.disjoint_left.mp hBR h (e.symm j).2.2) hFin
      S.baseMap (W j) (p j) (hWo j) (hWp j) (hpex j) (hWcd j) (hWbij j)
      (hWinj j) (hWK j) (hWR j)
  choose bF F O hOo hOmem hOR hFsub hbFA hFB _hFi _hFbij r hr hFdata using hguide
  let T : Set M := (R \ ⋃ j, O j) ∪ ⋃ j, range (bF j).map
  have hTc : IsClosed T := (hRc.sdiff (isOpen_iUnion hOo)).union
    (isClosed_iUnion_of_finite fun j => (isCompact_range (bF j).isEmbedding.continuous).isClosed)
  have hARsub : A ∩ R ⊆ ⋃ j, O j := by
    intro x hx
    exact mem_iUnion.mpr ⟨e ⟨x,hx⟩,by simpa using hOmem (e ⟨x,hx⟩)⟩
  have hAT : Disjoint A T := by
    rw [Set.disjoint_left]
    intro x hx hT
    rcases hT with hR | hF
    · exact hR.2 (hARsub ⟨hx,hR.1⟩)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hF
      exact Set.disjoint_left.mp (hbFA j) hj hx
  have hBT : Disjoint B T := by
    rw [Set.disjoint_left]
    intro x hx hT
    rcases hT with hR | hF
    · exact Set.disjoint_left.mp hBR hx hR.1
    · obtain ⟨j,q,rfl⟩ := mem_iUnion.mp hF
      exact Set.disjoint_left.mp (hFB j)
        ⟨q.1,(F j).agrees_boundary q⟩ hx
  obtain ⟨D₀,hD₀T,hD₀sub,hD₀open,_,_,_⟩ :=
    D.exists_thinning_into_open hTc.isOpen_compl (fun x hx hT =>
      hx.elim (fun h => Set.disjoint_left.mp hAT h hT) (fun h => Set.disjoint_left.mp hBT h hT))
  let V₀ := V ∩ Tᶜ
  have hV₀o : IsOpen V₀ := hVo.inter hTc.isOpen_compl
  have hD₀V : D₀.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ V₀ := by
    intro x hx
    exact ⟨hD_V (hD₀open hx),hD₀T (image_subset_range _ _ hx)⟩
  have hV₀F (j : Fin n) : Disjoint V₀ (range (bF j).map) := by
    rw [Set.disjoint_left]
    intro x hx hF
    exact hx.2 (Or.inr (mem_iUnion.mpr ⟨j,hF⟩))
  obtain ⟨D',hD'Fr,hD'V,hD'att,hD'Z,hD'avoid,_,_,hD'sign,hD'fin,hD'Fb,_,hD'single⟩ :=
    exists_relative_genericCap_for_fixedGuides orient D₀ F V₀ Z Z_avoid hV₀o hD₀V
      (hVK.mono_left inter_subset_left) (hVb.mono_left inter_subset_left)
      hV₀F hFB (hVZ.mono_left inter_subset_left) hbZ hZfin hZb
  have hRootCover (u : ClosedD2) (hu : D'.disc.core u ∈ R) :
      ∃ j, ∃ v : ClosedD2, D'.disc.core u = (F j).core v := by
    have hmem : D'.disc.core u ∈ V₀ ∪ B := hD'Fr (D'.disc.range_core_subset ⟨u,rfl⟩)
    have hV : D'.disc.core u ∈ V₀ := hmem.resolve_right (fun h => Set.disjoint_left.mp hBR h hu)
    have hO : D'.disc.core u ∈ ⋃ j, O j := by
      by_contra h
      exact hV.2 (Or.inl ⟨hu,h⟩)
    obtain ⟨j,hj⟩ := mem_iUnion.mp hO
    obtain ⟨v,hv⟩ := hOR j ⟨hu,hj⟩
    exact ⟨j,v,hv.symm⟩
  refine ⟨D',hD'Fr.trans (union_subset_union inter_subset_left subset_rfl),
    hD'V.trans inter_subset_left,
    fun q => (D'.disc.agrees_boundary q).trans (D.disc.agrees_boundary q).symm,
    hD'Z,hD'avoid,?_,?_,?_⟩
  · intro u hu
    obtain ⟨j,v,heq⟩ := hRootCover u hu
    have hui : u.1 ∈ OpenD2 := by
      apply mem_ball_zero_iff.mpr
      by_contra h
      have hnorm : ‖u.1‖=1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp h)
      let q : attachingRegion := ⟨(u,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hnorm⟩
      exact Set.disjoint_left.mp hBR ⟨q,(D'.disc.agrees_boundary q).symm⟩ hu
    have hvi : v.1 ∈ OpenD2 := by
      apply mem_ball_zero_iff.mpr
      by_contra h
      have hnorm : ‖v.1‖=1 := le_antisymm (mem_closedBall_zero_iff.mp v.2) (not_lt.mp h)
      let q : attachingRegion := ⟨(v,⟨0,mem_closedBall_self zero_le_one⟩),mem_sphere_zero_iff_norm.mpr hnorm⟩
      exact Set.disjoint_left.mp (hD'Fb j) (D'.disc.range_core_subset ⟨u,rfl⟩)
        ⟨q,((F j).agrees_boundary q).symm.trans heq.symm⟩
    have hcoord : p j+r j • v.1 ∈ strictRootPuncturedBase S.toThickened.genus := by
      have h := hWstrict j _ (hFdata j v).1
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at h
      exact h
    refine ⟨hui,p j+r j • v.1,hcoord,?_,?_⟩
    · rw [discCoreMap4D_eq_core D'.disc u,heq]
      exact (hFdata j v).2
    · apply strictBaseGuide_sign S (F j) (p j) (r j) (hr j)
        (fun v => (hFdata j v).2) orient (discCoreMap4D D'.disc) v u.1 hvi hcoord
      · rw [discCoreMap4D_eq_core D'.disc u]; exact heq
      · exact hD'sign j u v heq
  · intro u hu v heq
    obtain ⟨j,w,hw⟩ := hRootCover u hu
    apply Subtype.ext
    exact hD'single j u.1 u.2
      ⟨w,hw.symm.trans (discCoreMap4D_eq_core D'.disc u).symm⟩ v
      (heq.trans (discCoreMap4D_eq_core D'.disc u).symm)
  · apply (Set.finite_iUnion fun j : Fin n =>
      (hD'fin j).image Prod.fst).subset
    intro u hu
    obtain ⟨j,v,hv⟩ := hRootCover u hu
    exact mem_iUnion.mpr ⟨j,⟨(u,v),hv,rfl⟩⟩

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.SmoothModelHeight2Grope4D.exists_relative_genericCap_strictBase
