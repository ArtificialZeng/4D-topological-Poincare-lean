import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3MeridianGeometry4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! An exact product meridian with an arbitrary continuous embedded
patch is sufficient. Transversality follows from the regular framed
sphere and the patch's normal-fibre equality; no derivative of the
patch parametrization itself is needed. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K K_ext : Set M} {b : FramedDiskBoundary M K}

theorem v3_product_meridian_unique_and_higher
    (G : SmoothModelHeight2Grope4D b) (D : CInfFramedSphere M K_ext)
    (patch : C(ClosedD2,SphereS2)) (x : SphereS2)
    (hx : patch ⟨0,mem_closedBall_self zero_le_one⟩ = x)
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ) (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c-punctureCenter G.stage1.toThickened.genus j‖)
    (hMer : ∀ u v : ClosedD2, D.framing (patch u,v) =
      G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1)))
    (hClose : Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range patch})
      G.toEmbeddedCappedGrope4D.bodyCarrier) :
    G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.core x ∧
    range D.core ∩ G.stage1.toThickened.coreSurface = {D.core x} ∧
    (∀ w : SphereS2, D.core w ∈ G.stage1.toThickened.coreSurface → w = x) ∧
    (∀ j, Disjoint (range D.framing) (G.stage2A j).toThickened.thickening) ∧
    (∀ j, Disjoint (range D.framing) (G.stage2B j).toThickened.thickening) := by
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hEq : G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.core x := by
    have h := hMer o o
    rw [hx] at h
    change G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.framing (x,o)
    simpa [o] using h.symm
  have hcoreSub : G.stage1.toThickened.coreSurface ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    G.stage1.toThickened.coreSurface_subset.trans
      (Set.subset_union_left.trans Set.subset_union_left)
  have hUnique (w : SphereS2) (hw : D.core w ∈ G.stage1.toThickened.coreSurface) :
      w = x := by
    by_cases h : w ∈ range patch
    · obtain ⟨u,rfl⟩ := h
      change D.framing (patch u,o) ∈ G.stage1.toThickened.coreSurface at hw
      rw [hMer] at hw
      have hu := (v3_meridian_patch_core_and_higher G c hρ hroom hclear u o).2.1.mp hw
      have heu : u=o := Subtype.ext hu
      rw [heu]
      exact hx
    · exact False.elim (Set.disjoint_left.mp hClose
        ⟨(w,o),h,rfl⟩ (hcoreSub hw))
  have hpole : D.core x ∈ G.stage1.toThickened.coreSurface := by
    rw [← hEq]
    have h := (v3_meridian_patch_core_and_higher G c hρ hroom hclear o o).2.1.mpr rfl
    simpa [o] using h
  refine ⟨hEq,?_,hUnique,?_,?_⟩
  · ext z
    constructor
    · rintro ⟨⟨w,rfl⟩,hw⟩
      rw [hUnique w hw]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨⟨_,rfl⟩,hpole⟩
  · intro j
    rw [Set.disjoint_left]
    rintro z ⟨⟨w,v⟩,rfl⟩ hz
    by_cases h : w ∈ range patch
    · obtain ⟨u,rfl⟩ := h
      rw [hMer] at hz
      exact ((v3_meridian_patch_core_and_higher G c hρ hroom hclear u v).2.2.1 j) hz
    · exact Set.disjoint_left.mp hClose ⟨(w,v),h,rfl⟩
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hz⟩)))
  · intro j
    rw [Set.disjoint_left]
    rintro z ⟨⟨w,v⟩,rfl⟩ hz
    by_cases h : w ∈ range patch
    · obtain ⟨u,rfl⟩ := h
      rw [hMer] at hz
      exact ((v3_meridian_patch_core_and_higher G c hρ hroom hclear u v).2.2.2 j) hz
    · exact Set.disjoint_left.mp hClose ⟨(w,v),h,rfl⟩
        (Or.inr (mem_iUnion.mpr ⟨j,hz⟩))

private theorem v3_bij_fderiv_diff {F : Euc4 → Euc4} {z : Euc4}
    (h : Function.Bijective (fderiv ℝ F z)) : DifferentiableAt ℝ F z := by
  by_contra hn
  rw [fderiv_zero_of_not_differentiableAt hn] at h
  have heq := h.1 (a₁ := (0:Euc4)) (a₂ := WithLp.toLp 2 ![(1:ℝ),0,0,0]) (by simp)
  have hf := congrArg (fun u : Euc4 => u 0) heq
  norm_num at hf

/-- An exact normal-fibre product seam identifies the whole normal
derivative of the meridian sphere with the tangent derivative of the
root (up to a nonzero scaling). Its transverse derivative is therefore
the sphere's tangential derivative by that sphere's framed regularity.
No stereographic parameterization condition on the chosen patch. -/
theorem v3_product_meridian_transverse_of_regular
    (S : SmoothModelSurfaceStage4D b) (D : CInfFramedSphere M K_ext)
    (patch : C(ClosedD2,SphereS2)) (x : SphereS2)
    (hx : patch ⟨0,mem_closedBall_self zero_le_one⟩ = x)
    (c : Euc2) {ρ : ℝ} (hρ : 0<ρ)
    (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus + ρ < ‖c-punctureCenter S.toThickened.genus j‖)
    (hMer : ∀ u v : ClosedD2,
      D.framing (patch u,v) = S.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1)))
    (hReg : Function.Bijective (fderiv ℝ
      (chartAt Euc4 (D.core x) ∘ sphereLocalFramedMap4D D x)
      (euc2ProdToEuc4 (sphereLocalCoord4D x,0)))) :
    IsManifoldTransverseAt 4
      (fun z : Euc2 => S.baseMap (euc2ProdToEuc4 (z,0)))
      (sphereLocalCoreMap4D D x) c (sphereLocalCoord4D x) := by
  intro _
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let zR := euc2ProdToEuc4 (c,(0:Euc2))
  let zD := euc2ProdToEuc4 (sphereLocalCoord4D x,(0:Euc2))
  have hEq : D.core x = S.baseMap zR := by
    have h := hMer o o
    rw [hx] at h
    change D.framing (x,o)=S.baseMap zR
    simpa [o,zR] using h
  let e := chartAt Euc4 (S.baseMap zR)
  let R := e ∘ S.baseMap
  let F := e ∘ sphereLocalFramedMap4D D x
  let LR := fderiv ℝ R zR
  let LF := fderiv ℝ F zD
  have hRootDom : zR ∈ S.baseOpenDom := by
    let p : StandardHandle := (⟨c,mem_closedBall_zero_iff.mpr (by linarith)⟩,o)
    have hp : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := by
      intro j
      change punctureRadius S.toThickened.genus ≤ ‖c-punctureCenter S.toThickened.genus j‖
      linarith [hclear j]
    exact S.base_subset_dom ⟨p,hp,rfl⟩
  have hLR : Function.Bijective LR := S.bij_fderiv_baseMap zR hRootDom
  have hLF : Function.Bijective LF := by
    rw [hEq] at hReg
    exact hReg
  have hRd : HasFDerivAt R LR zR := (v3_bij_fderiv_diff hLR).hasFDerivAt
  have hFd : HasFDerivAt F LF zD := (v3_bij_fderiv_diff hLF).hasFDerivAt
  let A : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ Euc2).prod (0:Euc2 →L[ℝ] Euc2))
  let B : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((0:Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2))
  have hA (u : Euc2) : HasFDerivAt (fun w : Euc2 => euc2ProdToEuc4 (w,(0:Euc2))) A u :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp u ((hasFDerivAt_id u).prodMk (hasFDerivAt_const (0:Euc2) u))
  have hAR : HasFDerivAt (e ∘ fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0)))
      (LR.comp A) c := hRd.comp c (hA c)
  have hFDcore : HasFDerivAt (e ∘ sphereLocalCoreMap4D D x)
      (LF.comp A) (sphereLocalCoord4D x) := by
    have h := hFd.comp (sphereLocalCoord4D x) (hA (sphereLocalCoord4D x))
    have hFunc : F ∘ (fun u : Euc2 => euc2ProdToEuc4 (u,(0:Euc2))) =
        e ∘ sphereLocalCoreMap4D D x := by
      funext u
      change e (D.extMap (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 (u,0))).2)) = e (D.extMap (sphereLocalParam4D x u,0))
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    rw [hFunc] at h
    exact h
  let CR : Euc2 →L[ℝ] Euc4 := A.comp (ρ • ContinuousLinearMap.id ℝ Euc2)
  have hCR : HasFDerivAt (fun v : Euc2 => euc2ProdToEuc4 (c+ρ•v,(0:Euc2))) CR 0 := by
    have hAff : HasFDerivAt (fun v : Euc2 => c+ρ•v) (ρ • ContinuousLinearMap.id ℝ Euc2) 0 :=
      ((hasFDerivAt_id (𝕜 := ℝ) (0:Euc2)).const_smul ρ).const_add c
    exact (hA (c+ρ•(0:Euc2))).comp 0 hAff
  have hBr : HasFDerivAt (fun v : Euc2 => euc2ProdToEuc4 (sphereLocalCoord4D x,v)) B 0 :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp 0
      ((hasFDerivAt_const (sphereLocalCoord4D x) (0:Euc2)).prodMk (hasFDerivAt_id (0:Euc2)))
  have hAffine0 : euc2ProdToEuc4 (c+ρ•(0:Euc2),(0:Euc2)) = zR := by simp [zR]
  have hNR : HasFDerivAt (R ∘ fun v : Euc2 => euc2ProdToEuc4 (c+ρ•v,(0:Euc2))) (LR.comp CR) 0 :=
    (hAffine0.symm ▸ hRd).comp 0 hCR
  have hNF : HasFDerivAt (F ∘ fun v : Euc2 => euc2ProdToEuc4 (sphereLocalCoord4D x,v)) (LF.comp B) 0 :=
    hFd.comp 0 hBr
  have hGerm : (F ∘ fun v : Euc2 => euc2ProdToEuc4 (sphereLocalCoord4D x,v)) =ᶠ[𝓝 (0:Euc2)]
      (R ∘ fun v : Euc2 => euc2ProdToEuc4 (c+ρ•v,(0:Euc2))) := by
    filter_upwards [Metric.ball_mem_nhds (0:Euc2) zero_lt_one] with v hv
    let v' : ClosedD2 := ⟨v,ball_subset_closedBall hv⟩
    change e (D.extMap
      (sphereLocalParam4D x (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x,v))).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 (sphereLocalCoord4D x,v))).2)) =
      e (S.baseMap (euc2ProdToEuc4 (c+ρ•v,0)))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4,sphereLocalParam4D_sphereLocalCoord4D,
      D.extMap_eq x v',← hx,hMer] <;> rfl
  have hNormalEq : LF.comp B = LR.comp CR := hNF.unique (hNR.congr_of_eventuallyEq hGerm)
  change LinearMap.range (fderiv ℝ (e ∘ fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0))) c).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D x) (sphereLocalCoord4D x)).toLinearMap = ⊤
  rw [hAR.fderiv,hFDcore.fderiv,eq_top_iff]
  intro w _
  obtain ⟨p,rfl⟩ := hLF.2 w
  let uv := euc4ToEuc2Prod p
  have hsplit : B uv.2 + A uv.1 = p := by
    have hsum : ((0,uv.2) : Euc2 × Euc2)+(uv.1,0) = uv := by simp
    change euc2ProdToEuc4CLM (0,uv.2)+euc2ProdToEuc4CLM (uv.1,0)=p
    rw [← map_add,hsum]
    exact euc2ProdToEuc4_euc4ToEuc2Prod p
  have hNormal : LF (B uv.2) = LR (A (ρ • uv.2)) :=
    congrArg (fun (L : Euc2 →L[ℝ] Euc4) => L uv.2) hNormalEq
  have hsum : LR (A (ρ•uv.2)) + LF (A uv.1) = LF p := by rw [← hNormal,← map_add,hsplit]
  exact Submodule.mem_sup.mpr ⟨_,⟨ρ•uv.2,rfl⟩,_,⟨uv.1,rfl⟩,hsum⟩

#print axioms v3_product_meridian_unique_and_higher
#print axioms v3_product_meridian_transverse_of_regular
end Poincare4DModern.Core
