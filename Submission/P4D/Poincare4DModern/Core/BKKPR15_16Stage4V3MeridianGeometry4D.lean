import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PreparedTorusReduction4D
import Submission.P4D.Poincare4DModern.Core.TwoScaleProp16InterfaceV3_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Local geometry of the V3 transverse dual. A genuine closed-up
meridian through the selected smooth model root gives the exact singleton
hit and transverse sign, without assuming those fields again. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K K_ext : Set M} {b : FramedDiskBoundary M K}

/-- The stereographic meridian patch, with a scale in its source sphere.
The normal coordinate of the root is the entire closed D², not just its
core or a point of intersection. -/
def v3MeridianPatch (ρ : ℝ) : C(ClosedD2,SphereS2) where
  toFun := fun u => ⟨sphereS2HemispherePlus (ρ • u.1), sphereS2HemispherePlus_mem_sphere _⟩
  continuous_toFun := (contDiff_sphereS2HemispherePlus.continuous.comp
    (continuous_subtype_val.const_smul ρ)).subtype_mk _

def v3MeridianPole : SphereS2 :=
  ⟨sphereS2HemispherePlus 0,sphereS2HemispherePlus_mem_sphere _⟩

theorem v3MeridianPatch_center (ρ : ℝ) :
    v3MeridianPatch ρ ⟨0,mem_closedBall_self zero_le_one⟩ = v3MeridianPole := by
  apply Subtype.ext
  simp [v3MeridianPatch,v3MeridianPole]

theorem v3MeridianPatch_embedding {ρ : ℝ} (hρ : 0 < ρ) :
    IsEmbedding (v3MeridianPatch ρ) := by
  have hcpt : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  apply ((v3MeridianPatch ρ).continuous.isClosedEmbedding ?_).isEmbedding
  intro u v h
  apply Subtype.ext
  exact smul_right_injective Euc2 hρ.ne'
    (sphereS2HemispherePlus_injective (congrArg Subtype.val h))

private theorem modelPuncturedTorusCore_subset_torus :
    modelPuncturedTorusCore ⊆ modelPuncturedTorus4D := by
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨(q,⟨0,mem_closedBall_self zero_le_one⟩),⟨hq,trivial⟩,rfl⟩

/-- Points of an actual product meridian patch occur on the punctured
disc base, avoid all torus seams, hit the root core precisely at zero
normal coordinate, and avoid the entire higher-stage thickenings. All
these facts are forced by the injectivity/seam clauses of the smooth
model root and the actual two-stage attachment conditions. -/
theorem v3_meridian_patch_core_and_higher
    (G : SmoothModelHeight2Grope4D b) (c : Euc2) {ρ : ℝ}
    (hρ : 0 < ρ) (hroom : ‖c‖ + ρ < 1)
    (hclear : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c - punctureCenter G.stage1.toThickened.genus j‖)
    (u v : ClosedD2) :
    let z := G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))
    z ∈ G.stage1.toThickened.thickening ∧
    (z ∈ G.stage1.toThickened.coreSurface ↔ (u:Euc2)=0) ∧
    (∀ j, z ∉ (G.stage2A j).toThickened.thickening) ∧
    (∀ j, z ∉ (G.stage2B j).toThickened.thickening) := by
  let S := G.stage1
  let x := c + ρ • v.1
  have hv : ‖ρ • (v:Euc 2)‖ ≤ ρ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hρ]
    exact mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp v.2)
  have hx : ‖x‖ < 1 := by linarith [norm_add_le c (ρ • v.1)]
  let p : StandardHandle := (⟨x,mem_closedBall_zero_iff.mpr hx.le⟩,u)
  have hPunct (j : Fin S.toThickened.genus) :
      punctureRadius S.toThickened.genus < ‖(p.1:Euc 2) - punctureCenter S.toThickened.genus j‖ := by
    have ht := norm_sub_le (c+ρ • v.1-punctureCenter S.toThickened.genus j) (ρ • v.1)
    rw [show c+ρ • v.1-punctureCenter S.toThickened.genus j-ρ • v.1 =
      c-punctureCenter S.toThickened.genus j by abel] at ht
    exact (show punctureRadius S.toThickened.genus < ‖x-punctureCenter S.toThickened.genus j‖ by
      dsimp [x]; linarith [hclear j])
  have hp : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := fun j => (hPunct j).le
  let z := S.baseMap (handleToEuc4 p)
  have hzBase : z ∈ S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos) :=
    ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hzThick : z ∈ S.toThickened.thickening := by
    rw [S.thickening_eq]
    exact Or.inl hzBase
  have hNoTorus (j : Fin S.toThickened.genus) : z ∉ S.torusMap j '' modelPuncturedTorus4D := by
    intro hmem
    have hj : z ∈ (S.baseMap '' (handleToEuc4 '' puncturedDiscBase S.toThickened.genus S.genus_pos)) ∩
        (S.torusMap j '' modelPuncturedTorus4D) := ⟨hzBase,hmem⟩
    rw [S.base_inter_torus j] at hj
    obtain ⟨_,⟨q,hq,rfl⟩,heq⟩ := hj
    have he := S.injOn_base
      ⟨q,punctureSeam_subset_puncturedDiscBase S.genus_pos j hq,rfl⟩
      ⟨p,hp,rfl⟩ heq
    have hqp := isEmbedding_handleToEuc4.injective he
    subst q
    have hqeq : ‖(p.1:Euc 2)-punctureCenter S.toThickened.genus j‖ =
      punctureRadius S.toThickened.genus := hq
    exact (ne_of_lt (hPunct j)) hqeq.symm
  refine ⟨hzThick,?_,?_,?_⟩
  · constructor
    · intro hc
      change z ∈ S.toThickened.coreSurface at hc
      rw [S.coreSurface_eq] at hc
      rcases hc with ⟨_,⟨q,hq,rfl⟩,heq⟩ | htor
      · have he := S.injOn_base ⟨q,hq.1,rfl⟩ ⟨p,hp,rfl⟩ heq
        have hqp := isEmbedding_handleToEuc4.injective he
        subst q
        exact hq.2
      · rcases mem_iUnion.mp htor with ⟨j,hj⟩
        exact (hNoTorus j (Set.image_mono modelPuncturedTorusCore_subset_torus hj)).elim
    · intro hu
      change z ∈ S.toThickened.coreSurface
      rw [S.coreSurface_eq]
      exact Or.inl ⟨_,⟨p,⟨hp,hu⟩,rfl⟩,rfl⟩
  · intro j hj
    have he : z ∈ Set.range (S.toThickened.basisA j).map := by
      rw [← G.stage2A_inter_stage1 j]
      exact ⟨hj,hzThick⟩
    exact hNoTorus j ((S.basisA_subset_bdry j he).1)
  · intro j hj
    have he : z ∈ Set.range (S.toThickened.basisB j).map := by
      rw [← G.stage2B_inter_stage1 j]
      exact ⟨hj,hzThick⟩
    exact hNoTorus j ((S.basisB_subset_bdry j he).1)

/-- An exact closed-up meridian has a unique sphere preimage hitting the
root core. The product patch and the off-patch body avoidance also imply
the higher-stage avoidance; these need not be separate fields of a
geometric closing-disc producer. -/
theorem v3_exact_meridian_unique_and_higher
    (G : SmoothModelHeight2Grope4D b) (D : CInfFramedSphere M K_ext)
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ) (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin G.stage1.toThickened.genus,
      punctureRadius G.stage1.toThickened.genus + ρ <
        ‖c-punctureCenter G.stage1.toThickened.genus j‖)
    (hMer : ∀ u v : ClosedD2, D.framing (v3MeridianPatch ρ u,v) =
      G.stage1.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1)))
    (hClose : Disjoint (D.framing '' {p : SphereS2 × ClosedD2 | p.1 ∉ range (v3MeridianPatch ρ)})
      G.toEmbeddedCappedGrope4D.bodyCarrier) :
    G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.core v3MeridianPole ∧
    range D.core ∩ G.stage1.toThickened.coreSurface = {D.core v3MeridianPole} ∧
    (∀ w : SphereS2, D.core w ∈ G.stage1.toThickened.coreSurface → w = v3MeridianPole) ∧
    (∀ j, Disjoint (range D.framing) (G.stage2A j).toThickened.thickening) ∧
    (∀ j, Disjoint (range D.framing) (G.stage2B j).toThickened.thickening) := by
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  have hEq : G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.core v3MeridianPole := by
    have h := hMer o o
    rw [v3MeridianPatch_center] at h
    change G.stage1.baseMap (euc2ProdToEuc4 (c,0)) = D.framing (v3MeridianPole,o)
    simpa [o] using h.symm
  have hcoreSub : G.stage1.toThickened.coreSurface ⊆ G.toEmbeddedCappedGrope4D.bodyCarrier :=
    G.stage1.toThickened.coreSurface_subset.trans
      (Set.subset_union_left.trans Set.subset_union_left)
  have hUnique (w : SphereS2) (hw : D.core w ∈ G.stage1.toThickened.coreSurface) :
      w = v3MeridianPole := by
    by_cases h : w ∈ range (v3MeridianPatch ρ)
    · obtain ⟨u,rfl⟩ := h
      change D.framing (v3MeridianPatch ρ u,o) ∈ G.stage1.toThickened.coreSurface at hw
      rw [hMer] at hw
      have hu := (v3_meridian_patch_core_and_higher G c hρ hroom hclear u o).2.1.mp hw
      have heu : u=o := Subtype.ext hu
      rw [heu]
      exact v3MeridianPatch_center ρ
    · exact False.elim (Set.disjoint_left.mp hClose
        ⟨(w,o),h,rfl⟩ (hcoreSub hw))
  have hpole : D.core v3MeridianPole ∈ G.stage1.toThickened.coreSurface := by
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
    by_cases h : w ∈ range (v3MeridianPatch ρ)
    · obtain ⟨u,rfl⟩ := h
      rw [hMer] at hz
      exact ((v3_meridian_patch_core_and_higher G c hρ hroom hclear u v).2.2.1 j) hz
    · exact Set.disjoint_left.mp hClose ⟨(w,v),h,rfl⟩
        (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,hz⟩)))
  · intro j
    rw [Set.disjoint_left]
    rintro z ⟨⟨w,v⟩,rfl⟩ hz
    by_cases h : w ∈ range (v3MeridianPatch ρ)
    · obtain ⟨u,rfl⟩ := h
      rw [hMer] at hz
      exact ((v3_meridian_patch_core_and_higher G c hρ hroom hclear u v).2.2.2 j) hz
    · exact Set.disjoint_left.mp hClose ⟨(w,v),h,rfl⟩
        (Or.inr (mem_iUnion.mpr ⟨j,hz⟩))

/-- The chart orientation and nonzero determinant give absolute sign one
for every manifold-transverse intersection. This is the V3 sign field,
derived rather than an independent producer hypothesis. -/
theorem v3_abs_sign_of_transverse
    (orient : SmoothOrientation4D M) {α β : Euc2 → M} {x y : Euc2}
    (heq : α x = β y) (htr : IsManifoldTransverseAt 4 α β x y) :
    |manifoldTransverseSign4D orient α β x y| = 1 := by
  have hn := (manifoldTransverseSign4D_ne_zero_iff_transverse orient heq).mpr htr
  unfold manifoldTransverseSign4D at hn ⊢
  let e := chartAt Euc4 (α x)
  rcases orient.chartSign_eq_pm_one e (IsManifold.chart_mem_maximalAtlas _)
      (α x) (mem_chart_source Euc4 _) with h | h
  · change |orient.chartSign e (α x) * transverseSign _ (e ∘ α) (e ∘ β) x y| = 1
    change orient.chartSign e (α x) * transverseSign _ (e ∘ α) (e ∘ β) x y ≠ 0 at hn
    rw [h] at hn ⊢
    unfold transverseSign at hn ⊢
    dsimp only [] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all
  · change |orient.chartSign e (α x) * transverseSign _ (e ∘ α) (e ∘ β) x y| = 1
    change orient.chartSign e (α x) * transverseSign _ (e ∘ α) (e ∘ β) x y ≠ 0 at hn
    rw [h] at hn ⊢
    unfold transverseSign at hn ⊢
    dsimp only [] at hn ⊢
    split_ifs at hn ⊢ <;> simp_all

private theorem v3MeridianPole_coord : sphereLocalCoord4D v3MeridianPole = 0 := by
  have h2 : v3MeridianPole.1 2 = 1 := by
    simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
  have h0 : v3MeridianPole.1 0 = 0 := by
    simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
  have h1 : v3MeridianPole.1 1 = 0 := by
    simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
  unfold sphereLocalCoord4D
  rw [h2, if_pos (by norm_num : (0:ℝ) ≤ 1),h0,h1]
  ext i
  fin_cases i <;> simp

private theorem v3MeridianPole_param (u : Euc2) :
    sphereLocalParam4D v3MeridianPole u = sphereS2HemispherePlus u := by
  have h2 : v3MeridianPole.1 2 = 1 := by
    simp [v3MeridianPole,sphereS2HemispherePlus,stereoDenom]
  unfold sphereLocalParam4D
  rw [h2,if_pos (by norm_num : (0:ℝ) ≤ 1)]

/-- The exact meridian-patch equation gives tangent-plane transversality
at its centre. The base chart is regular; its two coordinate planes map
to complementary tangent planes, one of them being the local sphere
core after scaling. No transverse-intersection hypothesis is assumed. -/
theorem v3_exact_meridian_transverse
    (S : SmoothModelSurfaceStage4D b) (D : CInfFramedSphere M K_ext)
    (c : Euc2) {ρ : ℝ} (hρ : 0 < ρ) (hroom : ‖c‖+ρ<1)
    (hclear : ∀ j : Fin S.toThickened.genus,
      punctureRadius S.toThickened.genus + ρ <
        ‖c-punctureCenter S.toThickened.genus j‖)
    (hMer : ∀ u v : ClosedD2, D.framing (v3MeridianPatch ρ u,v) =
      S.baseMap (euc2ProdToEuc4 (c+ρ•v.1,u.1))) :
    IsManifoldTransverseAt 4
      (fun z : Euc2 => S.baseMap (euc2ProdToEuc4 (z,0)))
      (sphereLocalCoreMap4D D v3MeridianPole) c
      (sphereLocalCoord4D v3MeridianPole) := by
  rw [v3MeridianPole_coord]
  intro _
  let z₀ := euc2ProdToEuc4 (c,(0:Euc2))
  have hc : ‖c‖ ≤ 1 := by linarith
  let o : ClosedD2 := ⟨0,mem_closedBall_self zero_le_one⟩
  let p : StandardHandle := (⟨c,mem_closedBall_zero_iff.mpr hc⟩,o)
  have hp : p ∈ puncturedDiscBase S.toThickened.genus S.genus_pos := by
    intro j
    have hj := hclear j
    change punctureRadius S.toThickened.genus ≤ ‖c-punctureCenter S.toThickened.genus j‖
    linarith
  have hDom : z₀ ∈ S.baseOpenDom := S.base_subset_dom ⟨p,hp,rfl⟩
  let e := chartAt Euc4 (S.baseMap z₀)
  let L := fderiv ℝ (e ∘ S.baseMap) z₀
  have hL : Function.Bijective L := S.bij_fderiv_baseMap _ hDom
  have hmd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (e ∘ S.baseMap) z₀ :=
    ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
      (S.contMDiffOn_baseMap.contMDiffAt (S.isOpen_baseOpenDom.mem_nhds hDom))
  have hLd : HasFDerivAt (e ∘ S.baseMap) L z₀ :=
    ((contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)).hasFDerivAt
  let A : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((ContinuousLinearMap.id ℝ Euc2).prod (0 : Euc2 →L[ℝ] Euc2))
  let B : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp
    ((0 : Euc2 →L[ℝ] Euc2).prod (ρ⁻¹ • ContinuousLinearMap.id ℝ Euc2))
  have hA : HasFDerivAt (fun u : Euc2 => euc2ProdToEuc4 (u,(0:Euc2))) A c :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp c ((hasFDerivAt_id c).prodMk (hasFDerivAt_const (0:Euc2) c))
  have hB : HasFDerivAt (fun u : Euc2 => euc2ProdToEuc4 (c,ρ⁻¹ • u)) B 0 :=
    euc2ProdToEuc4CLM.hasFDerivAt.comp 0 ((hasFDerivAt_const c (0:Euc2)).prodMk
      ((hasFDerivAt_id (𝕜 := ℝ) (0:Euc2)).const_smul ρ⁻¹))
  have hAC : HasFDerivAt (e ∘ fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (u,0))) (L.comp A) c :=
    hLd.comp c hA
  have hBC : HasFDerivAt (e ∘ fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (c,ρ⁻¹ • u))) (L.comp B) 0 := by
    have hL0 : euc2ProdToEuc4 (c,ρ⁻¹ • (0:Euc2)) = z₀ := by simp [z₀]
    exact (hL0.symm ▸ hLd).comp 0 hB
  have hGerm : sphereLocalCoreMap4D D v3MeridianPole =ᶠ[𝓝 (0:Euc2)]
      (fun u : Euc2 => S.baseMap (euc2ProdToEuc4 (c,ρ⁻¹ • u))) := by
    filter_upwards [Metric.ball_mem_nhds (0:Euc2) hρ] with t ht
    have ht' : ‖t‖ < ρ := mem_ball_zero_iff.mp ht
    let u : ClosedD2 := ⟨ρ⁻¹ • t,mem_closedBall_zero_iff.mpr (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hρ),inv_mul_eq_div,div_le_one hρ]
      exact ht'.le)⟩
    have hu : ρ • u.1 = t := by simp [u,smul_smul,hρ.ne']
    change D.extMap (sphereLocalParam4D v3MeridianPole t,0) =
      S.baseMap (euc2ProdToEuc4 (c,ρ⁻¹ • t))
    rw [v3MeridianPole_param]
    have hhit : D.extMap (sphereS2HemispherePlus t,0) = D.framing (v3MeridianPatch ρ u,o) := by
      simpa [v3MeridianPatch,hu,o] using D.extMap_eq (v3MeridianPatch ρ u) o
    rw [hhit,hMer]
    simp [o,u]
  change LinearMap.range (fderiv ℝ (e ∘ fun u : Euc2 =>
    S.baseMap (euc2ProdToEuc4 (u,0))) c).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D v3MeridianPole) 0).toLinearMap = ⊤
  rw [hAC.fderiv,(hGerm.fun_comp e).fderiv_eq,hBC.fderiv,eq_top_iff]
  intro w _
  obtain ⟨x,rfl⟩ := hL.2 w
  let uv := euc4ToEuc2Prod x
  have hsplit : A uv.1 + B (ρ • uv.2) = x := by
    have hsum : ((uv.1,0) : Euc2 × Euc2) + (0,uv.2) = uv := by simp
    change euc2ProdToEuc4 (uv.1,0) + euc2ProdToEuc4 (0,ρ⁻¹ • (ρ • uv.2)) = x
    rw [smul_smul,inv_mul_cancel₀ hρ.ne',one_smul]
    change euc2ProdToEuc4CLM (uv.1,0) + euc2ProdToEuc4CLM (0,uv.2) = x
    rw [← map_add,hsum]
    exact euc2ProdToEuc4_euc4ToEuc2Prod x
  have hsum : L (A uv.1) + L (B (ρ • uv.2)) = L x := by rw [← map_add,hsplit]
  exact Submodule.mem_sup.mpr ⟨_,⟨uv.1,rfl⟩,_,⟨ρ • uv.2,rfl⟩,hsum⟩

#print axioms v3_meridian_patch_core_and_higher
#print axioms v3_exact_meridian_unique_and_higher
#print axioms v3_abs_sign_of_transverse
#print axioms v3_exact_meridian_transverse

end Poincare4DModern.Core
