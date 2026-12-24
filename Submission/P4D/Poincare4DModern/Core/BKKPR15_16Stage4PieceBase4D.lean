import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4PiecePunctures4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18SymContract4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18PushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

private lemma disc_exists_open_bij_fderiv
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ U : Set Euc4, IsOpen U ∧
      {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ U ∧
      ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := by
  have hpt : ∀ p : StandardHandle, ∃ V : Set Euc4, IsOpen V ∧ handleToEuc4 p ∈ V ∧
      ∀ z ∈ V, Function.Bijective (fderiv ℝ (chartAt Euc4 (D.extMap z) ∘ D.extMap) z) := fun p => by
    let z₀ := handleToEuc4 p
    let e := chartAt Euc4 (D.extMap z₀)
    let V₀ : Set Euc4 := D.extMap ⁻¹' e.source
    have hV₀_open : IsOpen V₀ := e.open_source.preimage D.contMDiff_extMap.continuous
    have hcd : ContDiffOn ℝ ∞ (e ∘ D.extMap) V₀ :=
      contMDiffOn_iff_contDiffOn.mp
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).comp
          D.contMDiff_extMap.contMDiffOn (fun _ hx => hx))
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) V₀ := by
      have hfd_cont : ContinuousOn (fderiv ℝ (e ∘ D.extMap)) V₀ :=
        hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp)
      have hmat : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
          Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) := by
        refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
        have heval : Continuous (fun T : Euc4 →L[ℝ] Euc4 =>
            (T ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis j)) i) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp (ContinuousLinearMap.apply ℝ Euc4 _).continuous
        simpa [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr] using heval
      have hEq : (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) =
          (fun T : Euc4 →L[ℝ] Euc4 =>
            Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
              (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis T.toLinearMap)) ∘ (fderiv ℝ (e ∘ D.extMap)) := by
        funext z; exact (LinearMap.det_toMatrix _ _).symm
      rw [hEq]; exact hmat.comp_continuousOn hfd_cont
    refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne, ⟨mem_chart_source Euc4 _, ?_⟩, fun z hz => ?_⟩
    · let eqv := LinearEquiv.ofBijective (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap (hD p)
      have hunit : IsUnit (fderiv ℝ (e ∘ D.extMap) z₀).toLinearMap :=
        ⟨⟨eqv.toLinearMap, eqv.symm.toLinearMap,
          LinearMap.ext fun x => eqv.apply_symm_apply x,
          LinearMap.ext fun x => eqv.symm_apply_apply x⟩, rfl⟩
      exact ((LinearMap.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    · obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz.2)
      have hinj_e : Function.Injective (fderiv ℝ (e ∘ D.extMap) z) := fun a b hab => by
        have h1 := congrArg (fun v => (↑u⁻¹ : Module.End ℝ Euc4) v) hab
        change ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) a =
            ((↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) b at h1
        have hinv : (↑u⁻¹ : Module.End ℝ Euc4) * (fderiv ℝ (e ∘ D.extMap) z).toLinearMap = 1 := by
          rw [← hu]; exact Units.inv_mul u
        simpa [hinv] using h1
      have hbij_e : Function.Bijective (fderiv ℝ (e ∘ D.extMap) z) :=
        ⟨hinj_e, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj_e⟩
      exact (bijective_fderiv_iff_chart_4d D.contMDiff_extMap.contMDiffAt
        (IsManifold.chart_mem_maximalAtlas _) hz.1).mpr hbij_e
  choose V hV_open hV_mem hV_bij using hpt
  refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, fun z hz => ?_, fun z hz => ?_⟩
  · let p : StandardHandle := (⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr hz.1⟩,
      ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2⟩)
    have hpz : handleToEuc4 p = z := by
      dsimp only [p, handleToEuc4]; exact euc2ProdToEuc4_euc4ToEuc2Prod z
    exact mem_iUnion.mpr ⟨p, hpz ▸ hV_mem p⟩
  · rcases mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp

/-- Conjugate the existing central normal thinning by a factor-two dilation
of the base coordinates. It fixes every parameter point in the outer half
of the parameter disc (in particular the entire prescribed inner collar). -/
private theorem preparedThinMap_eq (ρ a : ℝ) (x v : Euc 2) :
    preparedThinMap ρ a (euc2ProdToEuc4 (x,v)) =
      euc2ProdToEuc4 (x,thinNormalScale ρ (2*a) (2 * ‖x‖) • v) := by
  simp only [preparedThinMap, Function.comp_apply, affDisc4D, affDisc4DInv,
    thinNormalMap4D, euc4ToEuc2Prod_euc2ProdToEuc4, zero_add, sub_zero,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    smul_smul, inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_smul]

private theorem preparedThinMap_smooth {ρ a : ℝ} (ha : 0 < a) (ha' : a < 1/2) :
    ContDiff ℝ ∞ (preparedThinMap ρ a) :=
  (contDiff_affDisc4DInv 0 2).comp
    ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))

private theorem preparedThinMap_injective {ρ a : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    Function.Injective (preparedThinMap ρ a) := by
  have h0 : Function.Injective (affDisc4D (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4DInv 0 2) (affDisc4D 0 2) from
      affDisc4D_leftInv _ (by norm_num)).injective
  have h1 : Function.Injective (thinNormalMap4D ρ (2*a)) :=
    (show Function.LeftInverse (thinNormalInv4D ρ (2*a)) (thinNormalMap4D ρ (2*a)) from
      thinNormalMap4D_leftInv hρ hρ').injective
  have h2 : Function.Injective (affDisc4DInv (0 : Euc 2) 2) :=
    (show Function.LeftInverse (affDisc4D 0 2) (affDisc4DInv 0 2) from
      affDisc4D_rightInv _ (by norm_num)).injective
  exact h2.comp (h1.comp h0)

private theorem preparedThinMap_bijective_fderiv {ρ a : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (ha : 0 < a) (ha' : a < 1/2) (z : Euc4) :
    Function.Bijective (fderiv ℝ (preparedThinMap ρ a) z) := by
  have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
  have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2*a)
    (by linarith) (by linarith)).differentiable (by simp)
  have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
  unfold preparedThinMap
  rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
  exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2:ℝ) ≠ 0) _).comp
    ((thinNormalMap4D_bijective_fderiv hρ hρ' (by linarith) (by linarith) _).comp
      (affDisc4D_bijective_fderiv 0 (by norm_num : (2:ℝ) ≠ 0) _))

private theorem preparedThinMap_eq_of_ge {ρ a : ℝ}
    (ha' : a < 1/2) {p : StandardHandle} (hp : 1/2 ≤ ‖(p.1 : Euc 2)‖) :
    preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 p := by
  unfold handleToEuc4
  rw [preparedThinMap_eq, thinNormalScale_eq_one (by linarith : 2*a < 1) (by linarith), one_smul]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}

/-- Genuine punctured-base chart from the retained Whitney core and a
protected regular collar band. The band is prepared when constructing the
Whitney framing: there are no off-diagonal coincidences either between
nonzero normals there or between that thick band and the Whitney core.
The theorem produces all the local base-chart fields of Stage1PuncturedTubing,
not the torus gluing. It is valid for every positive choice of sufficiently
central, separated punctures containing all double-point preimages. -/
theorem P1APreparedStage3Output_piece.exists_thinned_base
    (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ)
    {g : ℕ} (u : Fin g → Euc 2) (δ : Fin g → ℝ)
    (hhalf : ∀ j, ‖u j‖ + δ j < 1/2)
    (hret : ∀ (x : ClosedD2) (l : Q.S.κ) (y : ClosedD2),
      (∀ j, δ j ≤ ‖(x:Euc 2)-u j‖) →
      (Q.S.whitney k).core x = (Q.S.whitney l).core y → (k,x) = (l,y))
    {a : ℝ} (ha : 0 < a) (ha' : a < 1/2)
    (hBand : ∀ p q : StandardHandle,
      ((p.2:Euc 2)=0 ∨ a ≤ ‖(p.1:Euc 2)‖) →
      ((q.2:Euc 2)=0 ∨ a ≤ ‖(q.1:Euc 2)‖) →
      ((p.2:Euc 2) ≠ 0 ∨ (q.2:Euc 2) ≠ 0) →
      (Q.S.whitney k).framing p = (Q.S.whitney k).framing q → p = q) :
    ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
      ∃ (F : Euc4 → M) (UF : Set Euc4),
      F = (Q.S.whitney k).extMap ∘ preparedThinMap ρ a ∧
      IsOpen UF ∧ ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F UF ∧
      (∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z)) ∧
      (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1:Euc 2)-u j‖}) ⊆ UF ∧
      Set.InjOn F (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1:Euc 2)-u j‖}) ∧
      Disjoint (F '' (handleToEuc4 '' {p : StandardHandle | ∀ j, δ j ≤ ‖(p.1:Euc 2)-u j‖}))
        (stage3WhitneyObstacle P Q.S.F') ∧
      (∀ p : attachingRegion, F (handleToEuc4 p.1) = (Q.S.b_W k).map p) ∧
      (Q.S.outerCollar k).collarMap '' outerCollarInnerOpen ⊆
        F '' (handleToEuc4 '' (handleInterior ∩
          {p : StandardHandle | ∀ j, δ j < ‖(p.1:Euc 2)-u j‖})) := by
  classical
  let W := Q.S.whitney k
  obtain ⟨U,hUopen,hUcontains,hUbij⟩ := disc_exists_open_bij_fderiv W (Q.S.whitney_bij_fderiv k)
  have hHU : ∀ p : StandardHandle, handleToEuc4 p ∈ U := by
    intro p
    apply hUcontains
    change ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ≤ 1 ∧
      ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ≤ 1
    rw [euc4ToEuc2Prod_handleToEuc4]
    exact ⟨mem_closedBall_zero_iff.mp p.1.2,mem_closedBall_zero_iff.mp p.2.2⟩
  let R : Set StandardHandle := {p | ∀ j, δ j ≤ ‖(p.1:Euc 2)-u j‖}
  let C : Set StandardHandle := R ∩ {p | (p.2:Euc 2)=0 ∨ a ≤ ‖(p.1:Euc 2)‖}
  have hRcl : IsClosed R := by
    have heq : R = ⋂ j : Fin g, {p : StandardHandle | δ j ≤ ‖(p.1:Euc 2)-u j‖} := by
      ext p
      simp [R]
    rw [heq]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
  have hCcl : IsClosed C := hRcl.inter
    ((isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm))
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace StandardHandle := inferInstance
  have hCcpt : IsCompact (handleToEuc4 '' C) :=
    hCcl.isCompact.image isEmbedding_handleToEuc4.continuous
  have hCsub : handleToEuc4 '' C ⊆ U := by
    rintro _ ⟨p,_,rfl⟩
    exact hHU p
  have hCinj : InjOn W.extMap (handleToEuc4 '' C) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ heq
    have hfr : W.framing p = W.framing q :=
      (W.extMap_eq p).symm.trans (heq.trans (W.extMap_eq q))
    apply congrArg handleToEuc4
    by_cases hp0 : (p.2:Euc 2)=0
    · by_cases hq0 : (q.2:Euc 2)=0
      · have heqcore : W.core p.1 = W.core q.1 := by
          have hp' : p.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hp0
          have hq' : q.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hq0
          change W.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) =
            W.framing (q.1, ⟨0, mem_closedBall_self zero_le_one⟩)
          have hpEq : (p.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = p :=
            Prod.ext rfl hp'.symm
          have hqEq : (q.1, (⟨0, mem_closedBall_self zero_le_one⟩ : ClosedD2)) = q :=
            Prod.ext rfl hq'.symm
          rw [hpEq,hqEq]
          exact hfr
        exact Prod.ext (congrArg Prod.snd (hret p.1 k q.1 hp.1 heqcore))
          (Subtype.ext (hp0.trans hq0.symm))
      · exact hBand p q hp.2 hq.2 (Or.inr hq0) hfr
    · exact hBand p q hp.2 hq.2 (Or.inl hp0) hfr
  obtain ⟨ε,hε,hεsub,hεinj⟩ := exists_thickening_injOn_of_compact_injOn_immersion
    hUopen hCcpt hCsub W.contMDiff_extMap.contMDiffOn hUbij hCinj
  let ρmax := min 1 (ε/2)
  have hρmax : 0 < ρmax := lt_min zero_lt_one (by positivity)
  have hρmax' : ρmax ≤ 1 := min_le_left _ _
  refine ⟨ρmax,hρmax,hρmax',?_⟩
  intro ρ hρ hρbound
  have hρ' : ρ ≤ 1 := hρbound.trans hρmax'
  have hρε : ρ < ε := hρbound.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  let T := preparedThinMap ρ a
  let F := W.extMap ∘ T
  let UF := T ⁻¹' U
  have hTcd : ContDiff ℝ ∞ T := preparedThinMap_smooth ha ha'
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2*a) (2*‖(p.1:Euc 2)‖) • (p.2:Euc 2), by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ' _).1)]
      exact mul_le_one₀ (thinNormalScale_bounds hρ' _).2 (norm_nonneg _)
        (mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hMap (p : StandardHandle) : T (handleToEuc4 p) = handleToEuc4 (mapH p) :=
    preparedThinMap_eq ρ a p.1 p.2
  have hTnear : ∀ p ∈ R, T (handleToEuc4 p) ∈ Metric.thickening ε (handleToEuc4 '' C) := by
    intro p hp
    by_cases hge : a ≤ ‖(p.1:Euc 2)‖
    · exact Metric.self_subset_thickening hε _ ⟨mapH p,⟨hp,Or.inr hge⟩,(hMap p).symm⟩
    · let p₀ : StandardHandle := (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
      have hp₀ : handleToEuc4 p₀ ∈ handleToEuc4 '' C :=
        ⟨p₀,⟨hp,Or.inl rfl⟩,rfl⟩
      refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀,hp₀,?_⟩
      rw [hMap, dist_eq_norm]
      change ‖euc2ProdToEuc4 ((p.1:Euc 2),thinNormalScale ρ (2*a) (2*‖(p.1:Euc 2)‖) • (p.2:Euc 2)) -
        euc2ProdToEuc4 ((p.1:Euc 2),0)‖ < ε
      rw [thinNormalScale_eq_rho (by linarith : 2*a < 1) (by linarith [lt_of_not_ge hge])]
      have hnorm : ‖euc2ProdToEuc4 ((p.1:Euc 2),ρ • (p.2:Euc 2)) -
          euc2ProdToEuc4 ((p.1:Euc 2),0)‖ ≤ ρ := by
        have hs := norm_euc2ProdToEuc4_sub_le (p.1:Euc 2) (ρ • (p.2:Euc 2)) (p.1:Euc 2) 0
        rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at hs
        exact hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))
      exact hnorm.trans_lt hρε
  have hUFopen : IsOpen UF := hUopen.preimage hTcd.continuous
  have hFcd : ContMDiff (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ F :=
    W.contMDiff_extMap.comp hTcd.contMDiff
  have hFbij : ∀ z ∈ UF, Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    let e := chartAt Euc4 (W.extMap (T z))
    have hE : DifferentiableAt ℝ (e ∘ W.extMap) (T z) := by
      have hmd : ContMDiffAt (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ (e ∘ W.extMap) (T z) :=
        ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (T z) W.contMDiff_extMap.contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    change Function.Bijective (fderiv ℝ ((e ∘ W.extMap) ∘ T) z)
    rw [fderiv_comp z hE (hTcd.differentiable (by simp) _)]
    exact (hUbij (T z) hz).comp (preparedThinMap_bijective_fderiv hρ hρ' ha ha' z)
  refine ⟨F,UF,rfl,hUFopen,hFcd.contMDiffOn,hFbij,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hεsub (hTnear p hp)
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ heq
    exact preparedThinMap_injective hρ hρ' (hεinj (hTnear p hp) (hTnear q hq) heq)
  · refine W.disjoint_K.mono_left ?_
    rintro _ ⟨z,⟨p,_,rfl⟩,rfl⟩
    refine ⟨mapH p, ?_⟩
    change W.framing (mapH p) = W.extMap (T (handleToEuc4 p))
    rw [hMap, W.extMap_eq]
  · intro p
    change W.extMap (preparedThinMap ρ a (handleToEuc4 p.1)) = (Q.S.b_W k).map p
    rw [preparedThinMap_eq_of_ge ha' (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
    exact (W.extMap_eq p.1).trans (W.agrees_boundary p)
  · rintro z ⟨p,hp,rfl⟩
    have hle : ‖(p.1.1:Euc 2)‖ ≤ 1/2 := hp.2.1.le
    let q := preparedInnerHandle p hle
    have hnorm : ‖(q.1:Euc 2)‖ = 2 * ‖(p.1.1:Euc 2)‖ := by
      change ‖(2:ℝ) • (p.1.1:Euc 2)‖ = _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    refine ⟨handleToEuc4 q,⟨q,⟨⟨?_,?_⟩,?_⟩,rfl⟩,?_⟩
    · rw [mem_ball_zero_iff,hnorm]
      linarith [hp.2.1]
    · exact mem_ball_zero_iff.mpr hp.2.2
    · intro j
      have htri : ‖(q.1:Euc 2)‖ ≤ ‖(q.1:Euc 2)-u j‖ + ‖u j‖ := by
        simpa using norm_add_le ((q.1:Euc 2)-u j) (u j)
      rw [hnorm] at htri
      linarith [hp.1,hhalf j]
    · change W.extMap (preparedThinMap ρ a (handleToEuc4 q)) = (Q.S.outerCollar k).collarMap p
      rw [preparedThinMap_eq_of_ge ha' (by rw [hnorm]; linarith [hp.1])]
      exact (W.extMap_eq q).trans (Q.inner_match k p hle).symm

#print axioms P1APreparedStage3Output_piece.exists_thinned_base


/-- Uniformly thin the central part of the *actual* prepared Whitney
handle without changing the full-width protected band. The central core
misses the closed own half and the locally finite closed foreign collars;
compactness yields a single positive normal threshold. This proves the
collar-clearance condition that was missing from the old fixed-base
surgery. -/
theorem P1APreparedStage3Output_piece.exists_collar_safe_thinning
    (Q : P1APreparedStage3Output_piece η_fill P) (k : Q.S.κ) :
    ∃ ρmax : ℝ, 0 < ρmax ∧ ρmax ≤ 1 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρmax →
      let F := (Q.S.whitney k).extMap ∘ preparedThinMap ρ (Q.bandStart k)
      (∀ p : StandardHandle, ‖(p.1:Euc 2)‖ < 1 →
        F (handleToEuc4 p) ∉ (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
      ∀ l, k ≠ l → ∀ p : StandardHandle,
        F (handleToEuc4 p) ∉ Set.range (Q.S.outerCollar l).collarMap := by
  classical
  let W := Q.S.whitney k
  let a := Q.bandStart k
  let O₀ := (Q.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let O₁ := ⋃ l : {l : Q.S.κ // k ≠ l}, Set.range (Q.S.outerCollar l.1).collarMap
  let O := O₀ ∪ O₁
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  letI : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hO₀ : IsClosed O₀ :=
    (isCompact_outerCollarClosedHalf.image (Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hO₁ : IsClosed O₁ :=
    (Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
      (fun l => (isCompact_range (Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
  have hO : IsClosed O := hO₀.union hO₁
  let C : Set StandardHandle := {p | ‖(p.1:Euc 2)‖ ≤ a ∧ (p.2:Euc 2)=0}
  have hC : IsClosed C := (isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
    (isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const)
  letI : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  letI : CompactSpace StandardHandle := inferInstance
  have hCcpt : IsCompact (handleToEuc4 '' C) :=
    hC.isCompact.image isEmbedding_handleToEuc4.continuous
  let V := W.extMap ⁻¹' Oᶜ
  have hV : IsOpen V := hO.isOpen_compl.preimage W.contMDiff_extMap.continuous
  have hsub : handleToEuc4 '' C ⊆ V := by
    rintro z ⟨p,hp,rfl⟩
    change W.extMap (handleToEuc4 p) ∉ O
    rw [W.extMap_eq]
    have hp0 : p.2 = (⟨0,mem_closedBall_self zero_le_one⟩ : ClosedD2) := Subtype.ext hp.2
    have heq : W.framing p = W.core p.1 := by
      change W.framing p = W.framing (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
      exact congrArg W.framing (Prod.ext rfl hp0)
    rw [heq]
    rintro (h | h)
    · exact Q.central_core_clear k p.1 (hp.1.trans_lt ((Q.bandStart_lt_half k).trans (by norm_num))) h
    · obtain ⟨l,hl⟩ := Set.mem_iUnion.mp h
      exact Set.disjoint_left.mp (Q.foreign_core_clear k l.1 l.2) ⟨p.1,rfl⟩ hl
  obtain ⟨ε,hε,hεV⟩ := hCcpt.exists_thickening_subset_open hV hsub
  let R := min 1 (ε/2)
  refine ⟨R,lt_min zero_lt_one (by positivity),min_le_left _ _,?_⟩
  intro ρ hρ hρR
  have hρ1 : ρ ≤ 1 := hρR.trans (min_le_left _ _)
  have hρε : ρ < ε := hρR.trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hSmall (p : StandardHandle) (hp : ‖(p.1:Euc 2)‖ < a) :
      (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O := by
    let p₀ : StandardHandle := (p.1,⟨0,mem_closedBall_self zero_le_one⟩)
    have h₀ : handleToEuc4 p₀ ∈ handleToEuc4 '' C := ⟨p₀,⟨hp.le,rfl⟩,rfl⟩
    apply hεV
    refine Metric.mem_thickening_iff.mpr ⟨handleToEuc4 p₀,h₀,?_⟩
    rw [dist_eq_norm]
    change ‖preparedThinMap ρ a (euc2ProdToEuc4 ((p.1:Euc 2),(p.2:Euc 2))) -
      euc2ProdToEuc4 ((p.1:Euc 2),0)‖ < ε
    rw [preparedThinMap_eq,thinNormalScale_eq_rho (by linarith [Q.bandStart_lt_half k] : 2*a < 1)
      (by linarith)]
    have hs := norm_euc2ProdToEuc4_sub_le (p.1:Euc 2) (ρ • (p.2:Euc 2)) (p.1:Euc 2) 0
    rw [sub_self,norm_zero,zero_add,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hρ] at hs
    exact (hs.trans (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp p.2.2))).trans_lt hρε
  let mapH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨thinNormalScale ρ (2*a) (2*‖(p.1:Euc 2)‖) • (p.2:Euc 2), by
      rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hρ.le.trans (thinNormalScale_bounds hρ1 _).1)]
      exact mul_le_one₀ (thinNormalScale_bounds hρ1 _).2 (norm_nonneg _)
        (mem_closedBall_zero_iff.mp p.2.2)⟩)
  have hMap (p : StandardHandle) :
      (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) = W.framing (mapH p) := by
    have hm : preparedThinMap ρ a (handleToEuc4 p) = handleToEuc4 (mapH p) :=
      preparedThinMap_eq ρ a p.1 p.2
    exact (congrArg W.extMap hm).trans (W.extMap_eq (mapH p))
  constructor
  · intro p hp
    by_cases hge : a ≤ ‖(p.1:Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ O₀
      rw [hMap]
      exact Q.band_own_clear k (mapH p) hge hp
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inl h)
  · intro l hkl p
    by_cases hge : a ≤ ‖(p.1:Euc 2)‖
    · change (W.extMap ∘ preparedThinMap ρ a) (handleToEuc4 p) ∉ _
      rw [hMap]
      exact Q.band_foreign_clear k l hkl (mapH p) hge
    · exact fun h => hSmall p (lt_of_not_ge hge) (Or.inr (Set.mem_iUnion.mpr ⟨⟨l,hkl⟩,h⟩))

#print axioms P1APreparedStage3Output_piece.exists_collar_safe_thinning
end Poincare4DModern.Core
