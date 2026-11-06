import PipingCompatibleAxisChartTarget
import PipingSmoothFrameGermsTarget
import ActualPipingEndpointResidualTarget
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.PartialDiffeomorph
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Filter Topology Manifold
open scoped Manifold ContDiff Matrix.Norms.Elementwise

namespace Poincare4D.ActualPipingCompatibleAxisChart
open ManifoldArcRealization (ArcModel ArcParameters)
open RegularEmbeddedArcTube (ClosedArcTubeDomain)
open ActualNativeWhitneyPipingTransitionBlocks (PipingNormal)
open ActualPipingEndpointSignNormalization (pipingNormalMatrix)
open ActualPipingSmoothFrameGerms (NormalMatrix pipingSmoothFrameGermsTarget)
open ActualPipingEndpointResidual (actualPipingEndpointResidualTarget
  pipingEndpointNormalBase pipingEndpointResidual)

private def normalMatrixEquiv : NormalMatrix ≃L[ℝ] (PipingNormal →L[ℝ] PipingNormal) :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

private theorem normalMatrixEquiv_inverse (L : PipingNormal →L[ℝ] PipingNormal) :
    normalMatrixEquiv.symm L = pipingNormalMatrix L := rfl

private theorem normalMatrixEquiv_det (B : NormalMatrix) :
    (normalMatrixEquiv B).det = B.det :=
  LinearMap.det_toLin' B

private theorem contDiffOn_normalMatrix (a : ℝ → PipingNormal →L[ℝ] ℝ)
    (B : ℝ → PipingNormal →L[ℝ] PipingNormal) {J : Set ℝ}
    (h : ContDiffOn ℝ ∞ (fun t => (a t,B t)) J) :
    ContDiffOn ℝ ∞ (fun t => pipingNormalMatrix (B t)) J := by
  simpa only [Function.comp_def, normalMatrixEquiv_inverse] using
    normalMatrixEquiv.symm.contDiff.comp_contDiffOn h.snd

private theorem det_normalMatrix_ne_zero {B : PipingNormal →L[ℝ] PipingNormal}
    (h : ∃ L : PipingNormal ≃L[ℝ] PipingNormal, L.toContinuousLinearMap = B) :
    (pipingNormalMatrix B).det ≠ 0 := by
  obtain ⟨L,rfl⟩ := h
  rw [pipingNormalMatrix, LinearMap.det_toMatrix]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

private def axis (t : ℝ) : ArcParameters := (t,0)

private theorem contDiff_normalBase (C : ℝ → PipingNormal →L[ℝ] PipingNormal)
    (hC : ContDiff ℝ ∞ C) : ContDiff ℝ ∞ (pipingEndpointNormalBase C) := by
  have hFst : ContDiff ℝ ∞ (Prod.fst : ArcParameters → ℝ) := contDiff_fst
  have hSnd : ContDiff ℝ ∞ (Prod.snd : ArcParameters → PipingNormal) := contDiff_snd
  exact hFst.prodMk ((hC.comp hFst).clm_apply hSnd)

private theorem fderiv_normalBase_axis (C : ℝ → PipingNormal →L[ℝ] PipingNormal)
    (hC : ContDiff ℝ ∞ C) (t s : ℝ) (w : PipingNormal) :
    fderiv ℝ (pipingEndpointNormalBase C) (axis t) (s,w) = (s,C t w) := by
  let M : ArcParameters → (PipingNormal →L[ℝ] PipingNormal) := fun z => C z.1
  have hM : DifferentiableAt ℝ M (axis t) :=
    (hC.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ArcParameters → ℝ))).differentiable (by simp) (axis t)
  have hSnd : DifferentiableAt ℝ (Prod.snd : ArcParameters → PipingNormal) (axis t) :=
    differentiableAt_snd
  change fderiv ℝ (fun z : ArcParameters => (z.1,M z z.2)) (axis t) (s,w) = (s,C t w)
  rw [DifferentiableAt.fderiv_prodMk differentiableAt_fst (hM.clm_apply hSnd),
    fderiv_clm_apply hM hSnd, fderiv_fst, fderiv_snd]
  simp [M,axis]

private theorem endpoint_windows_disjoint {δ : ℝ} (hδ : δ < 1/8) :
    Disjoint (ball (0 : ℝ) δ) (ball 1 δ) := by
  apply Set.disjoint_left.mpr
  intro t h₀ h₁
  have d₀ := Metric.mem_ball.mp h₀
  have d₁ := Metric.mem_ball.mp h₁
  rw [Real.dist_eq, abs_lt] at d₀ d₁
  linarith [d₀.2,d₁.1]

private theorem mem_axis_product_ball {c ε : ℝ} {z : ArcParameters}
    (hz : z ∈ ball c ε ×ˢ ball (0 : PipingNormal) ε) : z ∈ ball (axis c) ε := by
  change dist z (c,0) < ε
  rw [Prod.dist_eq,max_lt_iff]
  exact hz

/-- Apply the existing compact local IFT to the same global splice and restrict
its target to the caller's original open region. -/
private theorem choose_axis_chart
    (F : ArcParameters → ArcParameters) (hF : ContDiff ℝ ∞ F)
    (hAxis : ∀ t, F (axis t) = axis t)
    (hInv : ∀ t ∈ Icc (0 : ℝ) 1, (fderiv ℝ F (axis t)).IsInvertible)
    (W : Set ArcParameters) (hW : IsOpen W) (hWA : ∀ t ∈ Icc (0 : ℝ) 1, axis t ∈ W) :
    ∃ (G : PartialDiffeomorph ArcModel ArcModel ArcParameters ArcParameters ∞) (r : ℝ),
      0 < r ∧ (∀ z, G z = F z) ∧ G.target ⊆ W ∧
      (∀ q : ClosedArcTubeDomain r, (q.1.val,q.2.val) ∈ G.source) ∧
      IsClosedEmbedding (fun q : ClosedArcTubeDomain r => G (q.1.val,q.2.val)) := by
  let K : Set ArcParameters := axis '' Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.image (continuous_id.prodMk continuous_const)
  have hKne : K.Nonempty := ⟨axis 0,0,by norm_num,rfl⟩
  have hLocal : IsLocalDiffeomorphOn ArcModel ArcModel ∞ F K := by
    rintro ⟨z,t,ht,rfl⟩
    have hFmodel : ContMDiff ArcModel ArcModel ∞ F := by
      dsimp only [ArcModel]
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact hF.contMDiff
    have heq : mfderiv ArcModel ArcModel F (axis t) = fderiv ℝ F (axis t) := by
      dsimp only [ArcModel]
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
      isOpen_univ (mem_univ _) hFmodel.contMDiffOn (heq ▸ hInv t ht)
  have hKi : InjOn F K := by
    rintro z ⟨t,ht,rfl⟩ y ⟨s,hs,rfl⟩ he
    simpa only [hAxis] using he
  obtain ⟨D,hKD,hDF⟩ :=
    DifferentialGeometry.IsLocalDiffeomorphOn.exists_partialDiffeomorph_of_isCompact hLocal hK hKne hKi
  let G := (DifferentialGeometry.Topology.PartialDiffeomorph.restrict D.symm W hW).symm
  have hG (z : ArcParameters) : G z = F z := congrFun hDF z
  have hGW : G.target ⊆ W := by
    change D.target ∩ W ⊆ W
    exact inter_subset_right
  have hKG : K ⊆ G.source := by
    rintro z ⟨t,ht,rfl⟩
    change axis t ∈ D.source ∩ D ⁻¹' W
    refine ⟨hKD ⟨t,ht,rfl⟩,?_⟩
    change D (axis t) ∈ W
    rw [show D (axis t) = F (axis t) from congrFun hDF _,hAxis]
    exact hWA t ht
  obtain ⟨r,hr,hThick⟩ := hK.exists_cthickening_subset_open G.open_source hKG
  have hBox (q : ClosedArcTubeDomain r) : (q.1.val,q.2.val) ∈ G.source := by
    apply hThick
    apply mem_cthickening_of_dist_le (q.1.val,q.2.val) (axis q.1.val) r K ⟨_,q.1.property,rfl⟩
    have hq : dist q.2.val 0 ≤ r := q.2.property
    simpa [axis,Prod.dist_eq] using hq
  have hEmbedding : IsClosedEmbedding (fun q : ClosedArcTubeDomain r => G (q.1.val,q.2.val)) := by
    have hc : Continuous (fun q : ClosedArcTubeDomain r => G (q.1.val,q.2.val)) :=
      G.toOpenPartialHomeomorph.continuousOn.comp_continuous (by fun_prop) hBox
    apply hc.isClosedEmbedding
    intro p q hpq
    have he := G.toPartialEquiv.injOn (hBox p) (hBox q) hpq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  exact ⟨G,r,hr,hG,hGW,hBox,hEmbedding⟩

/-- The geometric assembly consumes the exact two supplier contracts. The
exported proof discharges both with their actual source-bound proofs. -/
theorem pipingCompatibleAxisChart_of_suppliers
    (hFrames : pipingSmoothFrameGermsTarget) (hResidual : actualPipingEndpointResidualTarget) :
    pipingCompatibleAxisChartTarget := by
  intro U₀ U₁ δ₀ δ₁ a₀ a₁ B₀ B₁ hδ₀ hδ₁ hBox₀ hBox₁ hAxis₀ hAxis₁ hS₀ hS₁ hRead₀ hRead₁ hSign
    W hW hWA
  obtain ⟨B,δ,hδ,hδlt₀,hδlt₁,hδsmall,hBs,hBn,hB₀,hB₁⟩ := hFrames
    (pipingNormalMatrix ∘ B₀) (pipingNormalMatrix ∘ B₁) δ₀ δ₁ hδ₀ hδ₁
    (contDiffOn_normalMatrix a₀ B₀ hS₀) (contDiffOn_normalMatrix a₁ B₁ hS₁)
    (fun t ht => det_normalMatrix_ne_zero (hRead₀ t ht).1)
    (fun t ht => det_normalMatrix_ne_zero (hRead₁ t ht).1) hSign
  let C : ℝ → PipingNormal →L[ℝ] PipingNormal := fun t => normalMatrixEquiv (B t)
  have hCs : ContDiff ℝ ∞ C := normalMatrixEquiv.contDiff.comp hBs
  have hCne (t : ℝ) : (C t).det ≠ 0 := by
    change (normalMatrixEquiv (B t)).det ≠ 0
    rw [normalMatrixEquiv_det]
    exact hBn t
  have hC₀ (t : ℝ) (ht : t ∈ ball 0 δ) : C t = B₀ t := by
    change normalMatrixEquiv (B t) = B₀ t
    rw [hB₀ ht]
    exact normalMatrixEquiv.apply_symm_apply (B₀ t)
  have hC₁ (t : ℝ) (ht : t ∈ ball 1 δ) : C t = B₁ t := by
    change normalMatrixEquiv (B t) = B₁ t
    rw [hB₁ ht]
    exact normalMatrixEquiv.apply_symm_apply (B₁ t)
  have hSub₀ : ball (0 : ℝ) δ ⊆ ball 0 δ₀ := ball_subset_ball hδlt₀.le
  have hSub₁ : ball (1 : ℝ) δ ⊆ ball 1 δ₁ := ball_subset_ball hδlt₁.le
  obtain ⟨χ₀,ε₀,hε₀,hε₀δ,_,_,hR₀s,hR₀supp,_,hR₀axis,hR₀der,hR₀eq⟩ :=
    hResidual U₀ 0 δ a₀ B₀ hδ ((Set.prod_mono hSub₀ (ball_subset_ball hδlt₀.le)).trans hBox₀)
      (fun t ht => hAxis₀ t (hSub₀ ht)) (hS₀.mono hSub₀) (fun t ht => (hRead₀ t (hSub₀ ht)).2)
  obtain ⟨χ₁,ε₁,hε₁,hε₁δ,_,_,hR₁s,hR₁supp,_,hR₁axis,hR₁der,hR₁eq⟩ :=
    hResidual U₁ 1 δ a₁ B₁ hδ ((Set.prod_mono hSub₁ (ball_subset_ball hδlt₁.le)).trans hBox₁)
      (fun t ht => hAxis₁ t (hSub₁ ht)) (hS₁.mono hSub₁) (fun t ht => (hRead₁ t (hSub₁ ht)).2)
  let R₀ := pipingEndpointResidual U₀ B₀ χ₀
  let R₁ := pipingEndpointResidual U₁ B₁ χ₁
  let F : ArcParameters → ArcParameters := fun z => pipingEndpointNormalBase C z + R₀ z + R₁ z
  have hBase := contDiff_normalBase C hCs
  have hF : ContDiff ℝ ∞ F := (hBase.add hR₀s).add hR₁s
  have hFaxis (t : ℝ) : F (axis t) = axis t := by
    change (t,C t 0) + R₀ (t,0) + R₁ (t,0) = (t,0)
    simp only [R₀,R₁,hR₀axis,hR₁axis,map_zero,add_zero]
  have hD (t s : ℝ) (w : PipingNormal) :
      fderiv ℝ F (axis t) (s,w) = (s+χ₀ (t,0) • a₀ t w+χ₁ (t,0) • a₁ t w,C t w) := by
    have hb := hBase.differentiable (by simp) (axis t)
    have hr₀ : DifferentiableAt ℝ R₀ (axis t) := hR₀s.differentiable (by simp) (axis t)
    have hr₁ : DifferentiableAt ℝ R₁ (axis t) := hR₁s.differentiable (by simp) (axis t)
    have hAt₀ : fderiv ℝ R₀ (axis t) (s,w) = (χ₀ (t,0) • a₀ t w,0) := by
      change fderiv ℝ (pipingEndpointResidual U₀ B₀ χ₀) (t,0) (s,w) = _
      simpa only [smul_apply] using hR₀der t s w
    have hAt₁ : fderiv ℝ R₁ (axis t) (s,w) = (χ₁ (t,0) • a₁ t w,0) := by
      change fderiv ℝ (pipingEndpointResidual U₁ B₁ χ₁) (t,0) (s,w) = _
      simpa only [smul_apply] using hR₁der t s w
    change fderiv ℝ (pipingEndpointNormalBase C + R₀ + R₁) (axis t) (s,w) = _
    rw [fderiv_add (hb.add hr₀) hr₁,fderiv_add hb hr₀]
    simp only [add_apply,fderiv_normalBase_axis C hCs,hAt₀,hAt₁]
    apply Prod.ext
    · rfl
    · change C t w + 0 + 0 = C t w
      simp
  have hInv (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) : (fderiv ℝ F (axis t)).IsInvertible := by
    let N := (C t).toContinuousLinearEquivOfDetNeZero (hCne t)
    have hN : N.toContinuousLinearMap = C t :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    have hNw (v : PipingNormal) : N v = C t v := DFunLike.congr_fun hN v
    let D := fderiv ℝ F (axis t)
    have hInjective : Injective D := by
      rintro ⟨s,w⟩ ⟨s',w'⟩ h
      change fderiv ℝ F (axis t) (s,w) = fderiv ℝ F (axis t) (s',w') at h
      rw [hD,hD] at h
      have hw : w = w' := N.injective ((hNw w).trans ((congrArg Prod.snd h).trans (hNw w').symm))
      subst w'
      exact Prod.ext (add_right_cancel (add_right_cancel (congrArg Prod.fst h))) rfl
    let A := (D.toLinearMap.linearEquivOfInjective hInjective rfl).toContinuousLinearEquiv
    exact ⟨A,rfl⟩
  have hdisj := endpoint_windows_disjoint hδsmall
  have hFE₀ : EqOn F U₀ (ball 0 ε₀ ×ˢ ball (0 : PipingNormal) ε₀) := by
    intro z hz
    have ht := ball_subset_ball hε₀δ.le hz.1
    have hOther : R₁ z = 0 := image_eq_zero_of_notMem_tsupport fun hR =>
      Set.disjoint_left.mp hdisj ht (hR₁supp hR).1
    have hSame : pipingEndpointNormalBase C z = pipingEndpointNormalBase B₀ z := by
      unfold pipingEndpointNormalBase
      rw [hC₀ z.1 ht]
    change pipingEndpointNormalBase C z + R₀ z + R₁ z = U₀ z
    rw [hSame,hOther,add_zero]
    exact (hR₀eq z hz).2.2
  have hFE₁ : EqOn F U₁ (ball 1 ε₁ ×ˢ ball (0 : PipingNormal) ε₁) := by
    intro z hz
    have ht := ball_subset_ball hε₁δ.le hz.1
    have hOther : R₀ z = 0 := image_eq_zero_of_notMem_tsupport fun hR =>
      Set.disjoint_left.mp hdisj (hR₀supp hR).1 ht
    have hSame : pipingEndpointNormalBase C z = pipingEndpointNormalBase B₁ z := by
      unfold pipingEndpointNormalBase
      rw [hC₁ z.1 ht]
    change pipingEndpointNormalBase C z + R₀ z + R₁ z = U₁ z
    rw [hSame,hOther,add_zero]
    exact (hR₁eq z hz).2.2
  obtain ⟨G,r,hr,hGF,hGW,hTube,hEmbedding⟩ := choose_axis_chart F hF hFaxis hInv W hW hWA
  have hG0 : axis 0 ∈ G.source := hTube ⟨⟨0,by norm_num⟩,⟨0,by simpa using hr.le⟩⟩
  have hG1 : axis 1 ∈ G.source := hTube ⟨⟨1,by norm_num⟩,⟨0,by simpa using hr.le⟩⟩
  obtain ⟨η₀,hη₀,hη₀G⟩ := Metric.isOpen_iff.mp G.open_source _ hG0
  obtain ⟨η₁,hη₁,hη₁G⟩ := Metric.isOpen_iff.mp G.open_source _ hG1
  let ε := min r (min (min η₀ η₁) (min ε₀ ε₁))
  have hε : 0 < ε := lt_min hr (lt_min (lt_min hη₀ hη₁) (lt_min hε₀ hε₁))
  have hεr : ε ≤ r := min_le_left ..
  have hεη : ε ≤ min η₀ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hεε : ε ≤ min ε₀ ε₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hε₀le : ε ≤ ε₀ := hεε.trans (min_le_left _ _)
  have hε₁le : ε ≤ ε₁ := hεε.trans (min_le_right _ _)
  have hE₀ (z : ArcParameters) (hz : z ∈ ball 0 ε ×ˢ ball (0 : PipingNormal) ε) :
      z ∈ G.source ∩ U₀.source ∧ G z = U₀ z := by
    have hzG := hη₀G (ball_subset_ball (hεη.trans (min_le_left _ _)) (mem_axis_product_ball hz))
    have hzU := Set.prod_mono (ball_subset_ball hε₀le) (ball_subset_ball hε₀le) hz
    exact ⟨⟨hzG,(hR₀eq z hzU).1⟩,(hGF z).trans (hFE₀ hzU)⟩
  have hE₁ (z : ArcParameters) (hz : z ∈ ball 1 ε ×ˢ ball (0 : PipingNormal) ε) :
      z ∈ G.source ∩ U₁.source ∧ G z = U₁ z := by
    have hzG := hη₁G (ball_subset_ball (hεη.trans (min_le_right _ _)) (mem_axis_product_ball hz))
    have hzU := Set.prod_mono (ball_subset_ball hε₁le) (ball_subset_ball hε₁le) hz
    exact ⟨⟨hzG,(hR₁eq z hzU).1⟩,(hGF z).trans (hFE₁ hzU)⟩
  refine ⟨G,r,ε,hr,hε,hεr,hε₀le.trans_lt (hε₀δ.trans hδlt₀),hε₁le.trans_lt (hε₁δ.trans hδlt₁),hGW,
    fun t => (hGF (axis t)).trans (hFaxis t),hTube,hEmbedding,
    fun z hz => (hE₀ z hz).1,fun z hz => (hE₁ z hz).1,
    fun z hz => (hE₀ z hz).2,fun z hz => (hE₁ z hz).2,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨⟨hzG,hzU⟩,heq⟩ := hE₀ z hz
    calc
      G.symm (U₀ z) = G.symm (G z) := congrArg (fun u => G.symm u) heq.symm
      _ = z := G.left_inv hzG
      _ = U₀.symm (U₀ z) := (U₀.left_inv hzU).symm
  · rintro y ⟨z,hz,rfl⟩
    obtain ⟨⟨hzG,hzU⟩,heq⟩ := hE₁ z hz
    calc
      G.symm (U₁ z) = G.symm (G z) := congrArg (fun u => G.symm u) heq.symm
      _ = z := G.left_inv hzG
      _ = U₁.symm (U₁ z) := (U₁.left_inv hzU).symm

end Poincare4D.ActualPipingCompatibleAxisChart

#print axioms Poincare4D.ActualPipingCompatibleAxisChart.pipingCompatibleAxisChart_of_suppliers
