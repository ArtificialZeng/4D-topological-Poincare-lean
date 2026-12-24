import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_21_InnerPatchClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FPlus_06C2_PushEmbeddedCapsToR3Patch4D
import Submission.P4D.Poincare4DModern.DiffTop.InvarianceOfDomain4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03A_Stage3ClearEngine4D
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_08_Step1P2CapThin4D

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

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}

omit [SecondCountableTopology M] in
/-- Scaling only the second surface parameter preserves transversality. -/
theorem cdxS2P2_transverse_second_scale
    {f g : Euc2 → M} {x y : Euc2} {a : ℝ} (ha : a ≠ 0)
    (hG : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ g)
    (hTr : IsManifoldTransverseAt 4 f g x (a • y)) :
    IsManifoldTransverseAt 4 f (fun w => g (a • w)) x y := by
  intro he
  let e := chartAt Euc4 (f x)
  have he' : f x = g (a • y) := he
  have hdiff : DifferentiableAt ℝ (e ∘ g) (a • y) :=
    ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds
      (he' ▸ mem_chart_source Euc4 (f x)))).comp _ hG.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hch : fderiv ℝ (e ∘ fun w : Euc2 => g (a • w)) y =
      (fderiv ℝ (e ∘ g) (a • y)).comp (a • ContinuousLinearMap.id ℝ Euc2) :=
    (hdiff.hasFDerivAt.comp y (a • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
  have hsurj : Function.Surjective (a • ContinuousLinearMap.id ℝ Euc2).toLinearMap :=
    fun z => ⟨a⁻¹ • z,by simp [smul_smul,inv_mul_cancel₀ ha]⟩
  dsimp only [IsManifoldTransverseAt] at hTr ⊢
  rw [hch]
  change LinearMap.range (fderiv ℝ (e ∘ f) x).toLinearMap ⊔
    LinearMap.range ((fderiv ℝ (e ∘ g) (a • y)).toLinearMap.comp
      (a • ContinuousLinearMap.id ℝ Euc2).toLinearMap) = ⊤
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]
  exact hTr he'

set_option maxHeartbeats 1200000 in
/-- An inner patch of any radius containing the meridian hit supports a
normal-thinning room for the original exterior dual. This derives the
patch and the dual protection premises of the multi-patch engine from
the supplied rich data, after choosing only a radius. -/
theorem cdxS2P2_rich_inner_patch_with_dual_room
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (hCol : P1BStep3CollarAndLShrunk C1)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hu : ‖P1.u₀ h‖ < a) :
    ∃ (b : FramedDiskBoundary M OG.obstacleWExt) (F : CInfFramedDisc b) (U : Set M),
      Injective F.framing ∧
      (∀ p : StandardHandle, Bijective (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p))) ∧
      range F.framing ⊆ range (P1.F_patch h).framing ∧
      range F.core = (P1.F_patch h).core '' {u : ClosedD2 | ‖u.1‖ ≤ a} ∧
      (∀ u : Euc2, discCoreMap4D F u = discCoreMap4D (P1.F_patch h) (a • u)) ∧
      range F.framing ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range F.core ∧
      IsOpen U ∧ U ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range F.core ∧
      range (P1.D_pos3 h).disc.core ⊆ U ∧
      a⁻¹ • P1.u₀ h ∈ OpenD2 ∧
      (P1.D_pos3 h).disc.core ⟨0,mem_closedBall_self zero_le_one⟩ =
        F.extMap (euc2ProdToEuc4 (a⁻¹ • P1.u₀ h,0)) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (P1.D_pos3 h).disc)
        (fun w => F.extMap (euc2ProdToEuc4 (w,0))) 0 (a⁻¹ • P1.u₀ h) := by
  obtain ⟨b,F,hF_inj,hF_bij,hFsub,hFc,hFm,hFclear⟩ := cdxS2P2_rich_inner_patch_clear P1 hCol h ha ha1
  obtain ⟨U₀,hU₀o,hU₀core,hU₀base,hDU₀⟩ := cdxS2P2_rich_patch_base_room P1 hCol h
  let F₀ := P1.F_patch h
  let Z : Set M := F₀.core '' {u : ClosedD2 | a ≤ ‖u.1‖}
  have hZcpt : IsCompact Z :=
    ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact).image F₀.core.continuous
  let U := U₀ \ Z
  have hFC : range F.core = F₀.core '' {u : ClosedD2 | ‖u.1‖ ≤ a} := by
    apply Subset.antisymm
    · rintro _ ⟨u,rfl⟩
      refine ⟨_,?_,(hFc u).symm⟩
      change ‖a • u.1‖ ≤ a
      rw [norm_smul,Real.norm_of_nonneg ha.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp u.2) ha.le).trans (by simp)
    · rintro _ ⟨u,hu,rfl⟩
      let w : ClosedD2 := ⟨a⁻¹ • u.1,mem_closedBall_zero_iff.mpr (by
        rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_le_iff₀ ha,mul_one]
        exact hu)⟩
      refine ⟨w,?_⟩
      rw [hFc w]
      congr 1
      apply Subtype.ext
      exact (smul_smul a a⁻¹ u.1).trans (by rw [mul_inv_cancel₀ ha.ne',one_smul])
  have hUbase : U ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range F.core := by
    intro x ⟨hx,hB⟩
    obtain ⟨u,hu',he⟩ := hU₀base ⟨hx.1,hB⟩
    rw [hFC]
    have huSmall : ‖u.1‖ < a := lt_of_not_ge (fun hge => hx.2 ⟨u,hge,he⟩)
    exact ⟨u,huSmall.le,he⟩
  have hD_U : range (P1.D_pos3 h).disc.core ⊆ U := by
    rintro _ ⟨x,rfl⟩
    refine ⟨hDU₀ (mem_range_self x),?_⟩
    rintro ⟨u,hu',he⟩
    have hx := P1.hDpos3_uniq0 h x ⟨u,he⟩
    subst x
    let w₀ : ClosedD2 := ⟨P1.u₀ h,ball_subset_closedBall (P1.hu₀_open h)⟩
    have hEq : F₀.core u = F₀.core w₀ :=
      he.trans ((P1.hDpos3_hit0 h).trans (discCoreMap4D_eq_core F₀ w₀))
    have hv : u = w₀ := congrArg Prod.fst (P1.hF_inj h hEq)
    have hh : a ≤ ‖u.1‖ := hu'
    rw [hv] at hh
    exact (not_le_of_gt hu) hh
  have hOpen : a⁻¹ • P1.u₀ h ∈ OpenD2 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ha.le),inv_mul_lt_iff₀ ha,mul_one]
    exact hu
  have hscale : a • (a⁻¹ • P1.u₀ h) = P1.u₀ h := by rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
  have hMap : (fun w => F.extMap (euc2ProdToEuc4 (w,0))) = fun w => discCoreMap4D F₀ (a • w) := funext hFm
  refine ⟨b,F,U,hF_inj,hF_bij,hFsub,hFC,hFm,hFclear,hU₀o.sdiff hZcpt.isClosed,hUbase,hD_U,hOpen,?_,?_⟩
  · change _ = discCoreMap4D F (a⁻¹ • P1.u₀ h)
    rw [hFm,hscale]
    exact P1.hDpos3_hit0 h
  · rw [hMap]
    refine cdxS2P2_transverse_second_scale ha.ne' (F₀.contMDiff_extMap.comp
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff) ?_
    rw [hscale]
    exact P1.hDpos3_tr0 h

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_transverse_second_scale
#print axioms Poincare4DModern.Core.cdxS2P2_rich_inner_patch_with_dual_room
