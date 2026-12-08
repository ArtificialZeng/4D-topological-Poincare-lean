import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_02_AnnulusSeam4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitLift4D

/-! Seam composition with the actual positive-time wide B meridian exit.
An incoming annular corridor that matches the full lifted exit disk now
extends smoothly to the literal B attachment; no smoothness or
injectivity of the composite is assumed. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {r : M → HalfLine}

set_option maxHeartbeats 1000000 in
theorem cdx25B2_join_wide_exit
    {b : FramedDiskBoundary M K}
    (F : Euc4 → M)
    (hFcd : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F swarmParTorusOpenDom)
    (hFbij : ∀ z ∈ swarmParTorusOpenDom,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z))
    (hFinj : InjOn F swarmParTorusOpenDom)
    (hSeam : ∀ q : attachingRegion, F (torusBasisBMap q) = b.map q)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/16)
    (A : Cdx25B2RegularAnnulus M)
    (hMatch : ∀ q : attachingRegion,
      A.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) =
        F (cdxUltra25_wideExitRawFramed d (1,q)))
    (hDisj : Disjoint (A.F '' cdx25B_openAnnulus)
      ((F ∘ cdxUltra25_meridianExitAnnulusModel d) '' cdx25B_annulus))
    {Z W : Set M} (hZ : IsClosed Z) (hW : IsOpen W)
    (hAclear : Disjoint (A.F '' cdx25B_annulus) (Z ∪ F '' swarmFullThickTorus4D))
    (hFclear : Disjoint (F '' swarmParTorusOpenDom) Z)
    (hAroom : A.F '' cdx25B_annulus ⊆ W)
    (hFroom : F '' swarmParTorusOpenDom ⊆ W)
    (η : ControlRadius) (hSmall : HasControlDiameter r η W) :
    ∃ C : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion, C.F (handleToEuc4 q.1) = A.F (handleToEuc4 q.1)) ∧
      (∀ q : attachingRegion,
        C.F (euc2ProdToEuc4 ((3/2:ℝ) • q.1.1.1,q.1.2.1)) = b.map q) ∧
      C.F '' cdx25B_annulus ⊆ W ∧
      Disjoint (C.F '' cdx25B_annulus) Z ∧
      Disjoint (C.F '' cdx25B_openAnnulus) (F '' swarmFullThickTorus4D) ∧
      HasControlDiameter r η (C.F '' cdx25B_annulus) := by
  obtain ⟨hU,hsub,hcd,hbij,hinj,hOut,hIn,hOpen,hClear,_,_⟩ :=
    cdxUltra25_meridianExitAnnulus_lift F hFcd hFbij hFinj hSeam Z hFclear η η
      (hSmall.mono hFroom) (hSmall.mono hFroom) hd hd'
  let B : Cdx25B2RegularAnnulus M := {
    U := cdxUltra25_meridianExitAnnulusDom
    F := F ∘ cdxUltra25_meridianExitAnnulusModel d
    hU := hU
    hSub := hsub
    hcd := hcd
    hbij := hbij
    hinj := hinj.mono hsub }
  have hBroom : B.F '' cdx25B_annulus ⊆ W := by
    obtain ⟨_,_,_,hDom,_⟩ := cdxUltra25_meridianExitAnnulus_regular hd hd'
    rintro _ ⟨z,hz,rfl⟩
    exact hFroom ⟨_,hDom (hsub hz),rfl⟩
  have hShellcl : IsClosed (F '' swarmFullThickTorus4D) :=
    (SwarmGeom2BTransversePunctureRoute.isCompact_swarmFullThickTorus4D.image_of_continuousOn
      (hFcd.continuousOn.mono s2b_fullThick_sub_openDom)).isClosed
  let V := W ∩ (Z ∪ F '' swarmFullThickTorus4D)ᶜ
  have hV : IsOpen V := hW.inter (hZ.union hShellcl).isOpen_compl
  have hRoom (q : attachingRegion) : B.F (handleToEuc4 q.1) ∈ V := by
    have hqA : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4] using cdx25B2_param_mem (by norm_num : (1:ℝ) ≤ 1) (by norm_num) q
    have hqO : handleToEuc4 q.1 ∈ cdx25B_openAnnulus := by
      refine ⟨hqA.1,?_,hqA.2.2⟩
      change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (q.1.1.1,q.1.2.1))).1‖ < 3/2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4,mem_sphere_zero_iff_norm.mp q.2]
      norm_num
    refine ⟨hBroom ⟨_,hqA,rfl⟩,?_⟩
    rintro (hz|hz)
    · exact Set.disjoint_left.mp hClear ⟨_,hqA,rfl⟩ hz
    · exact Set.disjoint_left.mp hOpen ⟨_,hqO,rfl⟩ hz
  obtain ⟨C,hCin,hCout,hCsub,hCopen⟩ :=
    cdx25B2_join_annuli A B hV (fun q => (hMatch q).trans (hIn q).symm) hDisj hRoom
  have hCW : C.F '' cdx25B_annulus ⊆ W :=
    hCsub.trans (union_subset (union_subset hAroom inter_subset_left) hBroom)
  have hVclear : Disjoint V (Z ∪ F '' swarmFullThickTorus4D) :=
    Set.disjoint_left.mpr (fun _ hz => hz.2)
  refine ⟨C,hCin,fun q => (hCout q).trans (hOut q),hCW,?_,?_,hSmall.mono hCW⟩
  · exact (Disjoint.union_left (Disjoint.union_left
      (hAclear.mono_right subset_union_left) (hVclear.mono_right subset_union_left)) hClear).mono_left hCsub
  · exact (Disjoint.union_left (Disjoint.union_left
      (hAclear.mono_right subset_union_right) (hVclear.mono_right subset_union_right)) hOpen).mono_left hCopen

#print axioms cdx25B2_join_wide_exit
end Poincare4DModern.Core
