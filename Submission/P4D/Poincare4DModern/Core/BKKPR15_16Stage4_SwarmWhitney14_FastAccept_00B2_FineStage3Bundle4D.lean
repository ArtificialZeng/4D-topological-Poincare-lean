import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney14_FastAccept_00B1_SubDiscClean4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04H2_CleanCrossWhitney4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# SwarmWhitney14 FastAccept 00B2: CrossGeneric Fine-Scale Stage 3 Bundle (`S3` + `slipChart`)

Assembles the complete unconditional **Fine-Scale Stage 3 Bundle** (`SwarmW14FineStage3Bundle`):
1. Pulls back each cleaned sub-disc `D_clean k` (`00B1`), thins its boundary fiber `τ k ∈ (0, 1]`
   so `b_sub l` avoids all foreign `D_clean k`, and applies `swarmW09B_exists_crossGeneric_v4_discFamily`
   to achieve full `CrossGeneric_v4` (`whitney_transverse`, `whitney_finite_dp`, `whitney_no_triple`).
2. Splices each `D_cross k` back into `B0.D₀ k` via `swarmW14_splice_subDisc`, applies
   `swarmW04H2_thin_disc_interior` strictly inside `{‖p.1‖ < 7 / 16}` to lift the obstacle to
   `stage3WhitneyObstacle P A.F`, and invokes `swarmW04H_thinF_buildStage3` +
   `swarmW04H_thinF_buildStage3_charts_and_pushTubes`.
3. Builds `SwarmW07CliffordPackage` on the shrunk corner chart `B0.cornerChart` and exports the
   complete `SwarmW09Stage3Package η_fill P` together with the `(7/4)`-rescaled `slipChart` normal
   form, fine-scale control diameter `p1aFineStage3Radius`, and all clearances needed by
   `01_SlipSpheres4D`–`04_Clause6AndSeal4D`.
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Metric Set Filter Topology Function Poincare4DModern.DiffTop
open Poincare4DModern.Outer

namespace Poincare4DModern.Core

section FineStage3Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
lemma swarmW14_locallyFinite_of_hasControlDiameter_and_meet
    {κ : Type*} {η : ControlRadius}
    (hr_cont : Continuous r)
    (hr_prop : Tendsto r (cocompact M) (cocompact HalfLine))
    {F S : κ → Set M} (hF_lf : LocallyFinite F)
    (hmeet : ∀ k : κ, (S k ∩ F k).Nonempty)
    (hsmall : ∀ k : κ, HasControlDiameter r η (S k)) :
    LocallyFinite S := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  refine locallyFinite_of_proper_r_proximity hr_cont hr_prop hF_lf ?_
  intro R
  obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic η R
  refine ⟨R + C, fun k x hx hxr => ?_⟩
  obtain ⟨y, hyS, hyF⟩ := hmeet k
  have hd : dist (r x) (r y) ≤ C := (hsmall k x hx y hyS).le.trans (hC _ hxr)
  have hd' : |(r x).1 - (r y).1| ≤ C := by
    simpa [Subtype.dist_eq, Real.dist_eq] using hd
  exact ⟨y, hyF, by linarith [(abs_le.mp hd').1]⟩

private def swarmW14CastTransverseChart {δ : ControlRadius}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    SmoothTransverseChart r δ K A₂ B₂ p₂ :=
  hA ▸ hB ▸ hp ▸ c

omit [SecondCountableTopology M] in
private lemma swarmW14_castTransverseChart_chart {δ : ControlRadius}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M}
    (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    (swarmW14CastTransverseChart hA hB hp c).chart = c.chart := by
  subst hA; subst hB; subst hp; rfl

private def swarmW14CastExcision {κ : Type} {C : κ → Set M} {O₁ O₂ : Set M}
    (hO : O₁ = O₂) (E : P1ARelativeCollarExcision C r η_fill O₁) :
    P1ARelativeCollarExcision C r η_fill O₂ :=
  hO ▸ E

private lemma swarmW14_cast_D_fwd_inj {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂)
    {k₁ k₂ : D₁.κ} (hEq : (hD ▸ k₁ : D₂.κ) = (hD ▸ k₂ : D₂.κ)) : k₁ = k₂ := by
  cases hD; exact hEq

private lemma swarmW14_cast_D_fwd_bwd {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂)
    (k : D₂.κ) : (hD ▸ (hD ▸ k : D₁.κ) : D₂.κ) = k := by
  cases hD; rfl

private lemma swarmW14_cast_D_bwd_fwd {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂)
    (k : D₁.κ) : (hD ▸ (hD ▸ k : D₂.κ) : D₁.κ) = k := by
  cases hD; rfl

private lemma swarmW14_cast_D_pair {D₁ D₂ : Stage3DiscWhitneyArcs_A4 A} (hD : D₁ = D₂) (k : D₁.κ) :
    (D₁.pair k).firstDisc = (D₂.pair (hD ▸ k)).firstDisc ∧
    (D₁.pair k).secondDisc = (D₂.pair (hD ▸ k)).secondDisc ∧
    (D₁.pair k).firstPoint true = (D₂.pair (hD ▸ k)).firstPoint true := by
  cases hD; exact ⟨rfl, rfl, rfl⟩

private lemma swarmW14_close2CollarEmbed_eq_lensLift {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
    {x : Euc4} {p : Euc 2} (hEq : close2CollarEmbed r_e x = swarmW04LensLift p) :
    (euc4ToEuc2Prod x).2 = 0 ∧ p = close2Psi2 r_e (close2RadU (euc4ToEuc2Prod x).1) := by
  have h0 : close2CollarEmbed r_e x 0 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 0) hEq
  have h3 : close2CollarEmbed r_e x 3 = 0 := by
    simpa [swarmW04LensLift] using congrArg (fun z : Euc4 => z 3) hEq
  have hv : (euc4ToEuc2Prod x).2 = 0 :=
    (swarmW04H2_close2CollarEmbed_coords_zero_iff hr hr4 x).mp ⟨h0, h3⟩
  have hv0 : close2RadV close2EtaH (0 : Euc 2) = 0 := by simp [close2RadV]
  have hfix : close2ToStraightW x =
      mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0 := by
    unfold close2ToStraightW
    rw [hv, hv0]
    simpa using close2Straighten_eq_self_of_x0_zero (η := close2EtaH) close2EtaH_pos
      (by linarith [close2EtaH_le_const])
      (y := mkEuc4 0 (close2RadU (euc4ToEuc2Prod x).1 0) (close2RadU (euc4ToEuc2Prod x).1 1) 0) rfl
  have hw2 : (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2] : Euc 2) =
      close2RadU (euc4ToEuc2Prod x).1 := by
    ext i; fin_cases i <;> simp [hfix]
  refine ⟨hv, ?_⟩
  ext i; fin_cases i
  · have h1 := congrArg (fun z : Euc4 => z 1) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 0 = p 0 at h1
    rw [hw2] at h1; exact h1.symm
  · have h2 := congrArg (fun z : Euc4 => z 2) hEq
    change close2Psi2 r_e (WithLp.toLp 2 ![close2ToStraightW x 1, close2ToStraightW x 2]) 1 = p 1 at h2
    rw [hw2] at h2; exact h2.symm

private def swarmW14ScaleCLE {c : ℝ} (hc : c ≠ 0) : Euc4 ≃L[ℝ] Euc4 where
  toFun v := c • v
  map_add' _ _ := smul_add c _ _
  map_smul' _ _ := smul_comm _ _ _
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private def swarmW14Subspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' := fun ⟨h1, h3⟩ ⟨g1, g3⟩ => ⟨by simp [h1, g1], by simp [h3, g3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h1, h3⟩ => ⟨by simp [h1], by simp [h3]⟩

private def swarmW14Subspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' := fun ⟨h0, h2⟩ ⟨g0, g2⟩ => ⟨by simp [h0, g0], by simp [h2, g2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h0, h2⟩ => ⟨by simp [h0], by simp [h2]⟩

private lemma swarmW14_finrank_subspace02 : Module.finrank ℝ swarmW14Subspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW14Subspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    left_inv := fun u => by ext i; fin_cases i <;> rfl
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2])
  }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW14_sup_02_13 : swarmW14Subspace02 ⊔ swarmW14Subspace13 = ⊤ := by
  refine eq_top_iff.mpr fun w _ => Submodule.mem_sup.mpr ?_
  refine ⟨WithLp.toLp 2 ![w 0, 0, w 2, 0], ⟨rfl, rfl⟩,
    WithLp.toLp 2 ![0, w 1, 0, w 3], ⟨rfl, rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp

private lemma swarmW14_fderiv_single {f : Euc 2 → Euc4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) {v : Euc4}
    (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) v 0) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = v := by
  have hg : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hc := (show HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hg
  exact hc.unique hd

omit [SecondCountableTopology M] in
private lemma swarmW14_discCoreMap_inj_fderiv {K' : Set M} {b : FramedDiskBoundary M K'}
    (D : CInfFramedDisc b)
    (hbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x : ClosedD2) :
    Function.Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D D x.1) ∘ discCoreMap4D D) x.1) := by
  let p0 : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  let incl : Euc 2 →L[ℝ] Euc4 := {
    toFun := fun u => euc2ProdToEuc4 (u, 0)
    map_add' := fun u v => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    map_smul' := fun c u => by ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    cont := continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)
  }
  have hincl_inj : Function.Injective incl := fun u v h => by
    simpa [incl] using congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) h
  have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
      (chartAt Euc4 (D.extMap (handleToEuc4 p0))) (D.extMap (handleToEuc4 p0)) :=
    (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap (handleToEuc4 p0))).contMDiffAt
      ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))
  have hdiff_ext : DifferentiableAt ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap)
      (handleToEuc4 p0) :=
    (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ (D.contMDiff_extMap _))).differentiableAt (by simp)
  change Function.Injective
    (fderiv ℝ ((chartAt Euc4 (D.extMap (handleToEuc4 p0)) ∘ D.extMap) ∘ incl) x.1)
  rw [(hdiff_ext.hasFDerivAt.comp x.1 incl.hasFDerivAt).fderiv]
  exact (hbij p0).1.comp hincl_inj

private theorem swarmW14_body_transverse_of_tubNhdNormalForm
    {δ_geom δ_3 : ControlRadius}
    {P' : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P' δ_3) {K' : Set M} (C : SmoothChart4D M K')
    (hR : 4 * C.scale < C.radius) (k : S.κ)
    (hQNF : Set.range (S.whitney k).core ∩ C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
      C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1))
    (hq_not_bdy : C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∉ Set.range (S.b_W k).map) :
    ∃ x : ClosedD2, (S.whitney k).core x = C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
      IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k))
        (fun u : Euc 2 => C.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 := by
  let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hz₀_Q : z₀ ∈ DiffTop.ModelWhitneyQuarter := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [z₀, DiffTop.cliffordParam]
  have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
    simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
  have hz₀_ball4 : z₀ ∈ Metric.ball (0 : Euc4) 4 := close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub
  have hmem : C.scaledEmbed z₀ ∈ Set.range (S.whitney k).core ∩
      C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := by
    rw [hQNF]; exact ⟨z₀, ⟨hz₀_Q, hz₀_tub⟩, rfl⟩
  obtain ⟨x, hx⟩ := hmem.1
  have hx_open : (x : Euc 2) ∈ OpenD2 := by
    by_contra hnot
    exact hq_not_bdy (hx ▸ swarmW03_core_mem_boundary_of_not_open (S.whitney k) x hnot)
  let invC : M → Euc4 := fun m => C.scale⁻¹ • (C.e m - C.center)
  have hB4_sub : Metric.ball (0 : Euc4) 4 ⊆ Metric.ball (0 : Euc4) (C.radius / C.scale) :=
    Metric.ball_subset_ball ((lt_div_iff₀ C.scale_pos).mpr hR).le
  have hinv_left : ∀ z ∈ Metric.ball (0 : Euc4) 4, invC (C.scaledEmbed z) = z := fun z hz => by
    have haff : C.scaledAffine z ∈ C.e.target :=
      C.closedBall_subset_target (Metric.ball_subset_closedBall
        (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz)))
    dsimp only [invC, SmoothChart4D.scaledEmbed]
    rw [C.e.right_inv haff]
    dsimp only [SmoothChart4D.scaledAffine]
    rw [add_sub_cancel_left, inv_smul_smul₀ C.scale_pos.ne']
  have hsrc : C.scaledEmbed z₀ ∈ C.e.source :=
    C.e.map_target (C.closedBall_subset_target (Metric.ball_subset_closedBall
      (C.scaledAffine_mem_ball_of_mem_ball (hB4_sub hz₀_ball4))))
  let γ : Euc 2 → Euc4 := fun u => DiffTop.cliffordParam 1 (u 0, u 1)
  have hγ_cd : ContDiff ℝ ∞ γ := by
    have hEq : γ = fun u : Euc 2 =>
        WithLp.toLp 2 ![Real.cos (u 0), Real.sin (u 0), Real.cos (u 1), Real.sin (u 1)] := by
      funext u; ext i; fin_cases i <;> simp [γ, DiffTop.cliffordParam]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    · exact Real.contDiff_cos.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    · exact Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hγ0 : γ 0 = z₀ := rfl
  have hCγ_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (C.scaledEmbed ∘ γ) 0 :=
    ((OpenChart4D_A4.ofSmoothChart4D C hR).smooth_on.contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hγ0 ▸ hz₀_ball4))).comp 0 hγ_cd.contMDiff.contMDiffAt
  have hW_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (S.whitney k)) x.1 :=
    (swarmW03_contMDiff_discCoreMap4D (S.whitney k)).contMDiffAt
  have hW_eq : discCoreMap4D (S.whitney k) x.1 = C.scaledEmbed z₀ := (discCoreMap4D_eq_core _ x).trans hx
  refine ⟨x, hx, ?_⟩
  change IsManifoldTransverseAt 4 (discCoreMap4D (S.whitney k)) (C.scaledEmbed ∘ γ) x.1 0
  rw [isManifoldTransverseAt_iff_chart hW_sm hCγ_sm C.e_mem_atlas (hW_eq ▸ hsrc) (by simpa [hγ0] using hsrc)]
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW14ScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center))
      (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW14ScaleCLE]
    rw [← h2]; exact ((hasFDerivAt_id w).sub_const C.center).const_smul C.scale⁻¹
  have he_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e (C.scaledEmbed z₀) :=
    (contMDiffOn_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt (C.e.open_source.mem_nhds hsrc)
  have heW_diff : DifferentiableAt ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1 :=
    (contMDiffAt_iff_contDiffAt.mp ((hW_eq ▸ he_sm).comp x.1 hW_sm)).differentiableAt (by simp)
  have heγ_diff : DifferentiableAt ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0 :=
    (contMDiffAt_iff_contDiffAt.mp ((show ContMDiffAt _ _ ∞ C.e ((C.scaledEmbed ∘ γ) 0) by
      simpa [hγ0] using he_sm).comp 0 hCγ_sm)).differentiableAt (by simp)
  have hev_γ : invC ∘ (C.scaledEmbed ∘ γ) =ᶠ[𝓝 (0 : Euc 2)] γ := by
    filter_upwards [(Metric.isOpen_ball.preimage hγ_cd.continuous).mem_nhds (hγ0 ▸ hz₀_ball4)] with u hu
    exact hinv_left (γ u) hu
  have hγ_e0 : fderiv ℝ γ 0 (EuclideanSpace.single 0 1) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
    apply swarmW14_fderiv_single (hγ_cd.differentiable (by simp) 0) 0
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    apply swarmW14_fderiv_single (hγ_cd.differentiable (by simp) 0) 1
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
  have hγ_rng : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap =
      swarmW14Subspace13 := by
    rw [hev_γ.fderiv_eq]; apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv, map_add, map_smul, map_smul]
      change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
        v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ swarmW14Subspace13
      rw [hγ_e0, hγ_e1]; exact ⟨by simp, by simp⟩
    · intro w hw
      refine ⟨WithLp.toLp 2 ![w 1, w 3], ?_⟩
      have hv : (WithLp.toLp 2 ![w 1, w 3] : Euc 2) =
          w 1 • EuclideanSpace.single 0 1 + w 3 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      change fderiv ℝ γ 0 (WithLp.toLp 2 ![w 1, w 3]) = w
      rw [hv, map_add, map_smul, map_smul, hγ_e0, hγ_e1]
      ext i; fin_cases i <;> simp [hw.1, hw.2]
  have hW_inv_inj : Function.Injective (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1) := by
    have hinj_c := swarmW14_discCoreMap_inj_fderiv (S.whitney k) (S.whitney_bij_fderiv k) x
    let c := chartAt Euc4 (discCoreMap4D (S.whitney k) x.1)
    have hc_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
      (discCoreMap4D (S.whitney k) x.1)
    have hc_src : discCoreMap4D (S.whitney k) x.1 ∈ c.source := mem_chart_source Euc4 _
    have he_src : discCoreMap4D (S.whitney k) x.1 ∈ C.e.source := hW_eq ▸ hsrc
    have ht_cd : ContDiffAt ℝ ∞ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1)) := by
      have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1)) :=
        (contMDiffOn_symm_of_mem_maximalAtlas C.e_mem_atlas).contMDiffAt
          (C.e.open_target.mem_nhds (C.e.map_source he_src))
      have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (C.e.symm (C.e (discCoreMap4D (S.whitney k) x.1))) := by
        rw [C.e.left_inv he_src]
        exact (contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt (c.open_source.mem_nhds hc_src)
      exact contMDiffAt_iff_contDiffAt.mp (h2.comp _ h1)
    have hev : c ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
        (c ∘ C.e.symm) ∘ (C.e ∘ discCoreMap4D (S.whitney k)) := by
      filter_upwards [hW_sm.continuousAt.preimage_mem_nhds (C.e.open_source.mem_nhds he_src)] with u hu
      change c (discCoreMap4D (S.whitney k) u) = c (C.e.symm (C.e (discCoreMap4D (S.whitney k) u)))
      rw [C.e.left_inv hu]
    have hfd_c : fderiv ℝ (c ∘ discCoreMap4D (S.whitney k)) x.1 =
        (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))).comp
          (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      rw [hev.fderiv_eq]
      exact ((ht_cd.differentiableAt (by simp)).hasFDerivAt.comp x.1 heW_diff.hasFDerivAt).fderiv
    have hce_inj : Function.Injective (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) := by
      intro u₁ u₂ hu; apply hinj_c; rw [hfd_c]
      exact congrArg (fderiv ℝ (c ∘ C.e.symm) (C.e (discCoreMap4D (S.whitney k) x.1))) hu
    have hfd_inv : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
        (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
    rw [hfd_inv]
    exact L_sc.injective.comp hce_inj
  have hW_rng : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap =
      swarmW14Subspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_tub : IsOpen (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1) :=
      C.scaledEmbed_isOpen_of_subset_ball (DiffTop.isOpen_cliffordTubularNhd 1)
        (close2_cliffordTubularNhd_one_subset_ball4.trans hB4_sub)
    have hW_sub : ∀ᶠ u in 𝓝 x.1, ∃ z ∈ Metric.ball (0 : Euc4) 4,
        discCoreMap4D (S.whitney k) u = C.scaledEmbed z ∧ z - z₀ ∈ swarmW14Subspace02 := by
      have hnhds := hW_sm.continuousAt.preimage_mem_nhds
        (hopen_tub.mem_nhds (hW_eq ▸ ⟨z₀, hz₀_tub, rfl⟩))
      filter_upwards [Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_open) hnhds] with u ⟨hu_open, z, hztub, huz⟩
      have hmemQ : C.scaledEmbed z ∈ Set.range (S.whitney k).core ∩
          C.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        ⟨⟨⟨u, Metric.ball_subset_closedBall hu_open⟩,
          (discCoreMap4D_eq_core _ ⟨u, Metric.ball_subset_closedBall hu_open⟩).symm.trans huz.symm⟩,
          ⟨z, hztub, rfl⟩⟩
      rw [hQNF] at hmemQ
      obtain ⟨w, ⟨hwQ, hwtub⟩, hwz⟩ := hmemQ
      have hzw : z = w := C.scaledEmbed_injOn hR.le
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub))
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hwtub)) hwz.symm
      refine ⟨w, close2_cliffordTubularNhd_one_subset_ball4 hwtub, hzw ▸ huz.symm, ?_⟩
      change (w - z₀) 1 = 0 ∧ (w - z₀) 3 = 0
      simp [hwQ.2.1, hwQ.2.2.2, hz₀_Q.2.1, hz₀_Q.2.2.2]
    have hle : LinearMap.range (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ≤
        swarmW14Subspace02 := by
      rintro _ ⟨v, rfl⟩
      have hV_cl : IsClosed (swarmW14Subspace02 : Set Euc4) :=
        Submodule.closed_of_finiteDimensional swarmW14Subspace02
      have hline : HasDerivAt (fun t : ℝ => invC (discCoreMap4D (S.whitney k) (x.1 + t • v)))
          (fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 v) 0 := by
        have hg : HasDerivAt (fun t : ℝ => x.1 + t • v) v 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x.1
        exact (show HasFDerivAt _ _ (x.1 + (0 : ℝ) • v) by simpa using hinv_diff.hasFDerivAt).comp_hasDerivAt 0 hg
      have hslope := hline.tendsto_slope_zero
      rw [show invC (discCoreMap4D (S.whitney k) (x.1 + (0 : ℝ) • v)) = z₀ by
        simp [hW_eq, hinv_left z₀ hz₀_ball4]] at hslope
      simp only [zero_add] at hslope
      refine hV_cl.mem_of_tendsto hslope ?_
      have hcont_l : ContinuousAt (fun t : ℝ => x.1 + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hmem_l : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
          ∃ z ∈ Metric.ball (0 : Euc4) 4, discCoreMap4D (S.whitney k) (x.1 + t • v) = C.scaledEmbed z ∧
            z - z₀ ∈ swarmW14Subspace02 :=
        hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hW_sub)
      filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hWz, hzV⟩
      rw [hWz, hinv_left z hz4]; exact swarmW14Subspace02.smul_mem t⁻¹ hzV
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hW_inv_inj, finrank_euclideanSpace_fin,
      swarmW14_finrank_subspace02]
  have hfd_W : fderiv ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1) :=
    ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).fderiv
  have hfd_γ : fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0 =
      (L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0) :=
    ((hA_hfd (C.e ((C.scaledEmbed ∘ γ) 0))).comp 0 heγ_diff.hasFDerivAt).fderiv
  intro _
  have hmap_top : Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) = ⊤ := by
    rw [Submodule.map_sup, ← LinearMap.range_comp, ← LinearMap.range_comp]
    change LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1)).toLinearMap ⊔
      LinearMap.range ((L_sc : Euc4 →L[ℝ] Euc4).comp (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0)).toLinearMap = ⊤
    rw [← hfd_W, ← hfd_γ, hW_rng, hγ_rng, swarmW14_sup_02_13]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact L_sc.injective huw ▸ hu

private lemma swarmW14_D0_corner_pullback
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (x : ClosedD2) (z : Euc4) (hz4 : z ∈ Metric.closedBall (0 : Euc4) 4)
    (hEq : (B0.D₀ k).core x = (B0.B11.cornerChart k).chart.scaledEmbed z) :
    swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) x.1) =
      close2CornerEmbedUnit true (B0.B11.ε_c k • z) ∧
    z ∈ DiffTop.ModelWhitneyQuarter := by
  let F := B0.B11.F
  let p := swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) x.1
  have hp_int := swarmW04G_coreParam_mem_intLens (B0.col.hr_e_pos (B0.hcol_D ▸ k))
    (B0.col.hr_e_le (B0.hcol_D ▸ k)) (norm_le_one_of_closedD2 x)
  have hp_lens := parabLensInt2D_subset_parabLens2D hp_int
  have hnot_sub : p ∉ lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2) := by
    intro hmem
    have hcl : p ∈ lensInnerMap (B0.B11.ε_lens k) '' Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 8) :=
      Set.image_mono (Metric.ball_subset_closedBall.trans
        (Metric.closedBall_subset_closedBall (by nlinarith [B0.B11.hε_lens_pos k]))) hmem
    have himg : (B0.B11.cornerChart k).chart.scaledEmbed z ∈ (B0.B11.cornerChart k).chart.imgBall :=
      (B0.B11.cornerChart k).chart.scaledEmbed_subset_imgBall (B0.B11.cornerChart k).scale_four.le ⟨z, hz4, rfl⟩
    exact Set.disjoint_left.mp (B0.B11.corner_disj_own_subLens k) himg
      (hEq ▸ B0.D₀_core_eq k x ▸ ⟨p, hcl, rfl⟩)
  obtain ⟨q, hq, hdist⟩ := lensInnerMap_compl_close_bdry (B0.B11.hε_lens_pos k) (B0.B11.hε_lens_lt k) hp_lens hnot_sub
  have hp_th4 : swarmW04LensLift p ∈ Metric.thickening (B0.B11.δ_in k) parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdeq : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [swarmW04LensLift, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (swarmW04LensLift p - swarmW04LensLift q), norm_nonneg (p - q)]
    rw [hdeq]; exact lt_of_le_of_lt hdist (B0.B11.hε_lens_15 k)
  have hbd := close2CornerEmbedUnit_scaled_bounds true (B0.B11.hε_c_pos k) (B0.B11.hε_c_le k)
    (Metric.closedBall_subset_closedBall (by norm_num) hz4)
  set w := close2CornerEmbedUnit true (B0.B11.ε_c k • z)
  have hw_th4 : w ∈ Metric.thickening (B0.B11.δ_in k) parabLensBdry4D :=
    Metric.thickening_mono (B0.B11.hε_c_lt_δin k).le _ hbd.2.1
  have htw_w : topTwistDiffeo (F.W k).m w = w :=
    topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith only [hbd.2.2])
  have hEq_tw : F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) =
      F.Φ_col k (topTwistDiffeo (F.W k).m w) := by
    rw [htw_w, ← B0.B11.col_W_eq_topTwist k _ hp_th4]
    exact (B0.D₀_core_eq k x).symm.trans (hEq.trans (B0.B11.corner_scaledEmbed_eq k z hz4))
  have hlift_eq : swarmW04LensLift p = w := B0.B11.col_tw_inj k hp_th4 hw_th4 hEq_tw
  have hw_lens : w ∈ parabLens4D := by
    rw [← hlift_eq]; exact ⟨rfl, rfl, hp_lens.1, hp_lens.2.1, hp_lens.2.2⟩
  have hεz_Q : B0.B11.ε_c k • z ∈ DiffTop.ModelWhitneyQuarter :=
    (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mp hw_lens
  have hε0 := B0.B11.hε_c_pos k
  refine ⟨hlift_eq, ?_, ?_, ?_, ?_⟩
  · exact nonneg_of_mul_nonneg_right hεz_Q.1 hε0
  · exact (mul_eq_zero.mp hεz_Q.2.1).resolve_left hε0.ne'
  · exact nonneg_of_mul_nonneg_right hεz_Q.2.2.1 hε0
  · exact (mul_eq_zero.mp hεz_Q.2.2.2).resolve_left hε0.ne'

private lemma swarmW14_D0_core_eq_collar_pullback
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (x : ClosedD2) (z : Euc4) (hz : z ∈ close2CollarDomain)
    (hnot_sub : (B0.D₀ k).core x ∉
      (B0.B11.F.W k).wCore '' (lensInnerMap (B0.B11.ε_lens k) ''
        Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 8)))
    (hEq : (B0.D₀ k).core x = B0.col.collarExt (B0.hcol_D ▸ k) z) :
    (euc4ToEuc2Prod z).2 = 0 ∧ (1 / 2 : ℝ) • (x : Euc 2) = (euc4ToEuc2Prod z).1 := by
  let F := B0.B11.F
  let r_e := B0.col.r_e (B0.hcol_D ▸ k)
  have hr0 : 0 < r_e := B0.col.hr_e_pos _
  have hr4 : r_e ≤ 1 / 4 := B0.col.hr_e_le _
  let p := swarmW04GCoreParam r_e x.1
  have hp_int := swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x)
  have hp_lens := parabLensInt2D_subset_parabLens2D hp_int
  have hp_not_sub : p ∉ lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2) := by
    intro hmem
    exact hnot_sub (B0.D₀_core_eq k x ▸ ⟨p, Set.image_mono (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by nlinarith [B0.B11.hε_lens_pos k]))) hmem, rfl⟩)
  obtain ⟨q, hq, hdist⟩ := lensInnerMap_compl_close_bdry (B0.B11.hε_lens_pos k) (B0.B11.hε_lens_lt k) hp_lens hp_not_sub
  have hp_th4 : swarmW04LensLift p ∈ Metric.thickening (B0.B11.δ_in k) parabLensBdry4D := by
    refine Metric.mem_thickening_iff.mpr ⟨swarmW04LensLift q, ⟨rfl, rfl, hq.1, hq.2⟩, ?_⟩
    have hdeq : dist (swarmW04LensLift p) (swarmW04LensLift q) = dist p q := by
      rw [dist_eq_norm, dist_eq_norm]
      have hsq : ‖swarmW04LensLift p - swarmW04LensLift q‖ ^ 2 = ‖p - q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [swarmW04LensLift, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (swarmW04LensLift p - swarmW04LensLift q), norm_nonneg (p - q)]
    rw [hdeq]; exact lt_of_le_of_lt hdist (B0.B11.hε_lens_15 k)
  have hce_th4 : close2CollarEmbed r_e z ∈ Metric.thickening (B0.B11.δ_in k) parabLensBdry4D :=
    Metric.thickening_mono (by linarith [B0.hcol_r_e_lt_δin k]) _
      (close2CollarEmbed_mem_thickening hr0 hr4 hz)
  have hEq_tw : F.Φ_col k (topTwistDiffeo (F.W k).m (swarmW04LensLift p)) =
      F.Φ_col k (topTwistDiffeo (F.W k).m (close2CollarEmbed r_e z)) := by
    rw [← B0.B11.col_W_eq_topTwist k _ hp_th4, ← B0.B11.col_W_eq_topTwist k _ hce_th4]
    exact (B0.D₀_core_eq k x).symm.trans (hEq.trans (B0.hcol_collarExt_eq_W k z hz))
  have hlift_eq : swarmW04LensLift p = close2CollarEmbed r_e z := B0.B11.col_tw_inj k hp_th4 hce_th4 hEq_tw
  obtain ⟨hv0, hp_eq⟩ := swarmW14_close2CollarEmbed_eq_lensLift hr0 hr4 hlift_eq.symm
  exact ⟨hv0, injective_close2RadU (injective_close2Psi2 hr0 hr4 hp_eq)⟩

/-- Scale the normal fiber of both `S : SwarmW14SubDiscData B0 k` and any `D : CInfFramedDisc S.b_sub`
by a constant factor `τ ∈ (0, 1]`, preserving `.core`, `bij_fderiv`, collar agreement, and shrinking
`Set.range b_sub.map` to `D.framing '' ({‖x‖ = 1} × closedBall 0 τ)`. -/
private lemma swarmW14_subDisc_scale_fiber
    (B0 : SwarmW14PreCleanBundle η_fill P A) (k : B0.B11.F.D.κ)
    (S : SwarmW14SubDiscData B0 k)
    (D : CInfFramedDisc S.b_sub)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_collar : ∀ p : StandardHandle, 1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖(p.1 : Euc 2)‖ →
      D.framing p = S.D_sub.framing p)
    {τ : ℝ} (hτ_pos : 0 < τ) (hτ_le : τ ≤ 1) :
    ∃ (S_τ : SwarmW14SubDiscData B0 k) (D_τ : CInfFramedDisc S_τ.b_sub),
      S_τ.ψ = S.ψ ∧ S_τ.ψ_inv = S.ψ_inv ∧
      D_τ.core = D.core ∧
      Set.range D_τ.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_τ.extMap (handleToEuc4 p)) ∘ D_τ.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, 1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖(p.1 : Euc 2)‖ →
        D_τ.framing p = S_τ.D_sub.framing p) ∧
      (∀ y ∈ Set.range S_τ.b_sub.map, ∃ (x : ClosedD2) (v : ClosedD2),
        ‖x.1‖ = 1 ∧ ‖v.1‖ ≤ τ ∧ y = D.framing (x, v)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let sc4 : Euc4 →L[ℝ] Euc4 :=
    euc4ProdCLE.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (τ • ContinuousLinearMap.id ℝ (Euc 2))).comp
        euc4ProdCLE.toContinuousLinearMap)
  have hsc4_eq : ∀ z : Euc4, sc4 z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, τ • (euc4ToEuc2Prod z).2) := fun z => rfl
  have hsc4_bij : Function.Bijective sc4 := by
    have hsm : Function.Bijective (τ • ContinuousLinearMap.id ℝ (Euc 2)) :=
      ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hτ_pos.ne' h,
       fun v => ⟨τ⁻¹ • v, by change τ • (τ⁻¹ • v) = v; rw [smul_smul, mul_inv_cancel₀ hτ_pos.ne', one_smul]⟩⟩
    exact euc4ProdCLE.symm.bijective.comp ((Prod.map_bijective.mpr ⟨Function.bijective_id, hsm⟩).comp euc4ProdCLE.bijective)
  let scH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨τ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hτ_pos.le]
      nlinarith [norm_le_one_of_closedD2 p.2]⟩)
  have hscH_cont : Continuous scH :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).const_smul τ).subtype_mk _)
  have hscH_inj : Function.Injective scH := fun p₁ p₂ h =>
    Prod.ext (by simpa [scH] using congrArg Prod.fst h) (Subtype.ext (smul_right_injective (Euc 2) hτ_pos.ne'
      (by simpa [scH] using congrArg (fun q : StandardHandle => q.2.1) h)))
  have hsc4_handle : ∀ p : StandardHandle, sc4 (handleToEuc4 p) = handleToEuc4 (scH p) := fun p => by
    dsimp only [scH, handleToEuc4]; rw [hsc4_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  let scBdy : attachingRegion → attachingRegion := fun p => ⟨scH p.1, p.2⟩
  have hscBdy_cont : Continuous scBdy := (hscH_cont.comp continuous_subtype_val).subtype_mk _
  have hscBdy_inj : Function.Injective scBdy := fun p₁ p₂ h =>
    Subtype.ext (hscH_inj (congrArg Subtype.val h))
  let b_τ : FramedDiskBoundary M K := {
    map := S.b_sub.map ∘ scBdy
    isEmbedding := S.b_sub.isEmbedding.comp ((hscBdy_cont.isClosedEmbedding hscBdy_inj).isEmbedding)
    disjoint_obstacle := S.b_sub.disjoint_obstacle.mono_left (Set.range_comp_subset_range _ _)
  }
  let mkDisc : ∀ (E : CInfFramedDisc S.b_sub), CInfFramedDisc b_τ := fun E => {
    framing := E.framing.comp ⟨scH, hscH_cont⟩
    agrees_boundary := fun p => E.agrees_boundary (scBdy p)
    disjoint_K := E.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨scH p, rfl⟩)
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := E.locally_injective (scH p)
      exact ⟨scH ⁻¹' U, hscH_cont.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => hscH_inj (hUinj hp₁ hp₂ hEq)⟩
    extMap := E.extMap ∘ sc4
    contMDiff_extMap := E.contMDiff_extMap.comp sc4.contDiff.contMDiff
    extMap_eq := fun p => by
      change E.extMap (sc4 (handleToEuc4 p)) = E.framing (scH p)
      rw [hsc4_handle, E.extMap_eq]
  }
  have hmk_core : ∀ E : CInfFramedDisc S.b_sub, (mkDisc E).core = E.core := fun E => by
    ext x
    change E.framing (scH (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = E.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    exact congrArg E.framing (Prod.ext rfl (Subtype.ext (smul_zero τ)))
  have hmk_coreMap : ∀ E : CInfFramedDisc S.b_sub, discCoreMap4D (mkDisc E) = discCoreMap4D E := fun E => by
    funext u; change E.extMap (sc4 (euc2ProdToEuc4 (u, 0))) = E.extMap (euc2ProdToEuc4 (u, 0))
    rw [hsc4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hmk_bij : ∀ (E : CInfFramedDisc S.b_sub),
      (∀ p, Function.Bijective (fderiv ℝ (chartAt Euc4 (E.extMap (handleToEuc4 p)) ∘ E.extMap) (handleToEuc4 p))) →
      ∀ p, Function.Bijective (fderiv ℝ (chartAt Euc4 ((mkDisc E).extMap (handleToEuc4 p)) ∘ (mkDisc E).extMap) (handleToEuc4 p)) :=
    fun E hE p =>
      swarmW04D_bij_comp E.contMDiff_extMap.contMDiffAt
        (by rw [hsc4_handle p]; exact hE (scH p))
        sc4.differentiableAt (by rw [sc4.fderiv]; exact hsc4_bij)
  have hmk_rng : ∀ E : CInfFramedDisc S.b_sub, Set.range (mkDisc E).framing ⊆ Set.range E.framing := by
    rintro E _ ⟨p, rfl⟩; exact ⟨scH p, rfl⟩
  let S_τ : SwarmW14SubDiscData B0 k := {
    ψ := S.ψ
    ψ_inv := S.ψ_inv
    σ := S.σ * τ
    hσ_pos := mul_pos S.hσ_pos hτ_pos
    hσ_le := by nlinarith [S.hσ_pos, S.hσ_le, hτ_pos, hτ_le]
    ψ_contDiff := S.ψ_contDiff
    ψ_mem_ball38 := S.ψ_mem_ball38
    ψ_coreParam_eq := S.ψ_coreParam_eq
    ψ_inv_contDiffOn := S.ψ_inv_contDiffOn
    ψ_open_img := S.ψ_open_img
    ψ_inv_left := S.ψ_inv_left
    ψ_inv_right := S.ψ_inv_right
    ψ_bij_fderiv := S.ψ_bij_fderiv
    b_sub := b_τ
    D_sub := mkDisc S.D_sub
    D_sub_ext_eq := fun x v => by
      change S.D_sub.extMap (sc4 (euc2ProdToEuc4 (x, v))) = _
      rw [hsc4_eq, euc4ToEuc2Prod_euc2ProdToEuc4, S.D_sub_ext_eq, smul_smul]
    D_sub_core_eq := fun x => by rw [hmk_core]; exact S.D_sub_core_eq x
    D_sub_core_D0 := fun x => by rw [hmk_core]; exact S.D_sub_core_D0 x
    D_sub_bij := hmk_bij S.D_sub S.D_sub_bij
    D_sub_range_sub_D0 := (hmk_rng S.D_sub).trans S.D_sub_range_sub_D0
    D_sub_range_disj_outerCollar := S.D_sub_range_disj_outerCollar.mono_left (hmk_rng S.D_sub)
    D_sub_range_disj_slipChart := S.D_sub_range_disj_slipChart.mono_left (hmk_rng S.D_sub)
    D_sub_range_disj_outerBand := S.D_sub_range_disj_outerBand.mono_left (hmk_rng S.D_sub)
    D_sub_range_disj_foreign_outerRing := fun l hlk => (S.D_sub_range_disj_foreign_outerRing l hlk).mono_left (hmk_rng S.D_sub)
    D_sub_core_inner_disj_own_outerRing := fun x hx => by rw [hmk_core]; exact S.D_sub_core_inner_disj_own_outerRing x hx
    D_sub_hits_in_ball := fun x h => by rw [hmk_core] at h; exact S.D_sub_hits_in_ball x h
    D_sub_hitF_fin := by simpa [hmk_core] using S.D_sub_hitF_fin
    D_sub_hitF_tr := fun z i w hEq => by
      rw [hmk_coreMap]; rw [hmk_core] at hEq; exact S.D_sub_hitF_tr z i w hEq
    D_sub_avoid_F_dp := fun z a b hab hEq => by rw [hmk_core]; exact S.D_sub_avoid_F_dp z a b hab hEq
    D_sub_avoid_bdy := S.D_sub_avoid_bdy.mono_left (hmk_rng S.D_sub)
  }
  refine ⟨S_τ, mkDisc D, rfl, rfl, hmk_core D, hmk_rng D, hmk_bij D hD_bij, ?_, ?_⟩
  · intro p hp
    change D.framing (scH p) = S.D_sub.framing (scH p)
    exact hD_collar (scH p) hp
  · rintro _ ⟨p, rfl⟩
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    refine ⟨p.1.1, (scH p.1).2, hp1, ?_, ?_⟩
    · change ‖τ • (p.1.2 : Euc 2)‖ ≤ τ
      rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]; nlinarith [norm_le_one_of_closedD2 p.1.2]
    · change S.b_sub.map (scBdy p) = D.framing (scH p.1)
      rw [← S.D_sub.agrees_boundary (scBdy p)]
      exact (hD_collar (scH p.1) (by change 1 - B0.B11.ε_lens k ^ 2 / 2 ≤ ‖(p.1.1 : Euc 2)‖; rw [hp1]; nlinarith [sq_pos_of_pos (B0.B11.hε_lens_pos k)])).symm

end FineStage3Helpers

/-! ## Section 2: `CrossGeneric_v4` Fine-Scale Whitney Disc Family -/

section CrossGenericWhitneyFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

private lemma swarmW14_isClosed_stage3WhitneyObstacle :
    IsClosed (stage3WhitneyObstacle P A.F) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine P.isClosed_K_union_bdy.union ?_
  exact (A.FG_lf.subset fun i => ((A.F i).range_core_subset).trans Set.subset_union_left).isClosed_iUnion
    fun i => (isCompact_range (A.F i).core.continuous).isClosed

set_option maxHeartbeats 1200000 in
/-- **Cross-Generic Fine-Scale Whitney Disc Family (`Wd`)**:
Cleans every sub-disc `S k`, perturbs the entire cleaned family into `CrossGeneric_v4`
(transverse, finite double points, zero triple points), splices back into `B0.D₀ k`, and thins
the interior normal fiber to avoid `stage3WhitneyObstacle P A.F` while fixing `{7/16 ≤ ‖p.1‖}`
verbatim. -/
private theorem swarmW14_exists_crossGeneric_whitney_family
    (B0 : SwarmW14PreCleanBundle η_fill P A) :
    ∃ Wd : ∀ k : B0.col.D.κ, CInfFramedDisc (B0.col.b_W k),
      (∀ k, HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
        (Set.range (Wd k).framing)) ∧
      LocallyFinite (fun k => Set.range (Wd k).framing) ∧
      (∀ k (p : StandardHandle), Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p))) ∧
      (∀ (k : B0.B11.F.D.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        (Wd (B0.hcol_D ▸ k)).framing p = (B0.D₀ k).framing p) ∧
      (∀ (k : B0.B11.F.D.κ) (y : ClosedD2),
        swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
          lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2 / 2) →
        (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y) ∧
      (∀ (k m : B0.B11.F.D.κ) (y : ClosedD2),
        (Wd (B0.hcol_D ▸ k)).core y ∈ (B0.slipChart m).chart.imgBall →
        m = k ∧ (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y) ∧
      (∀ (k m : B0.B11.F.D.κ) (y : ClosedD2),
        (Wd (B0.hcol_D ▸ k)).core y ∈ Set.range (B0.col.outerCollar (B0.hcol_D ▸ m)).collarMap →
        m = k ∧ (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y) ∧
      (∀ (k : B0.B11.F.D.κ) (y : ClosedD2),
        (Wd (B0.hcol_D ▸ k)).core y ∈ swarmW14OuterBand B0 k →
        (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y) ∧
      (∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2) ∧
      (∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) ∧
      (∀ (k l : B0.col.D.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
        IsManifoldTransverseAt 4 (discCoreMap4D (Wd k)) (discCoreMap4D (Wd l)) x.1 y.1) ∧
      (∀ (k l m : B0.col.D.κ) (x y z : ClosedD2),
        (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
        (Wd k).core x = (Wd l).core y → (Wd k).core x ≠ (Wd m).core z) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F := B0.B11.F
  let R : F.D.κ → ℝ := fun k => 1 - B0.B11.ε_lens k ^ 2 / 2
  have hR_pos : ∀ k, 0 < R k := fun k => by
    dsimp only [R]; nlinarith [B0.B11.hε_lens_pos k, B0.B11.hε_lens_lt k]
  have hR_le : ∀ k, R k ≤ 1 := fun k => by
    dsimp only [R]; linarith [sq_nonneg (B0.B11.ε_lens k)]
  -- 1. Build sub-disc data `S₀ k` and cleaned sub-disc `D_clean k` for every `k`:
  let S₀ : ∀ k : F.D.κ, SwarmW14SubDiscData B0 k := fun k => Classical.choice (swarmW14_exists_subDiscData B0 k)
  choose D_clean hDc_col hDc_bij hDc_obs hDc_dCol hDc_dSlip hDc_dBand hDc_dRing hDc_ownRing hDc_self hDc_CD using
    fun k => swarmW14_clean_single_subDisc B0 k (S₀ k)
  -- Local finiteness of `D_clean`:
  have hDc_lf : LocallyFinite (fun k => Set.range (D_clean k).framing) := by
    refine (swarmW14_locallyFinite_of_hasControlDiameter_and_meet P.continuous_r P.proper_r
      F.W_lf (S := fun k => Set.range (B0.D₀ k).framing ∪ Set.range (D_clean k).framing) ?_ hDc_CD).subset
      (fun _ => Set.subset_union_right)
    intro k
    let x1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp⟩
    exact ⟨(B0.D₀ k).core x1, Or.inl ((B0.D₀ k).range_core_subset ⟨x1, rfl⟩),
      B0.D₀_range_sub_W k ((B0.D₀ k).range_core_subset ⟨x1, rfl⟩)⟩
  -- Helper: boundary points `‖x.1‖ = 1` of `D_clean l` lie in `swarmW14OuterRing B0 l`:
  have hOuter_mem_ring : ∀ (l : F.D.κ) (x : ClosedD2), R l ≤ ‖x.1‖ →
      (S₀ l).D_sub.core x ∈ swarmW14OuterRing B0 l := fun l x hx => by
    rw [(S₀ l).D_sub_core_D0 x]
    refine ⟨⟨(S₀ l).ψ x.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) ((S₀ l).ψ_mem_ball38 x.1))⟩, ?_, rfl⟩
    intro hmem
    change swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ l)) ((S₀ l).ψ x.1) ∈ _ at hmem
    rw [(S₀ l).ψ_coreParam_eq x.1 (by linarith [norm_le_one_of_closedD2 x, sq_pos_of_pos (B0.B11.hε_lens_pos l)])] at hmem
    obtain ⟨w, hw, hwEq⟩ := hmem
    have hε0 := B0.B11.hε_lens_pos l
    have hε_lt := B0.B11.hε_lens_lt l
    have hx0 : x.1 0 ^ 2 < 1 + B0.B11.ε_lens l ^ 2 := by
      have h0 : |x.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 0).trans (norm_le_one_of_closedD2 x)
      rw [← sq_abs (x.1 0)]; nlinarith [abs_nonneg (x.1 0), sq_pos_of_pos hε0]
    have hw0 : w 0 ^ 2 < 1 + B0.B11.ε_lens l ^ 2 := by
      have h0 : |w 0| < 1 := lt_of_le_of_lt (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0)
        (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by linarith [sq_pos_of_pos hε0]))
      rw [← sq_abs (w 0)]; nlinarith [abs_nonneg (w 0), sq_pos_of_pos hε0]
    have hpx : ((1 - B0.B11.ε_lens l) * x.1 0) ^ 2 < 1 := by
      have h0 : |x.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x.1 0).trans (norm_le_one_of_closedD2 x)
      have h1 : (1 - B0.B11.ε_lens l) * |x.1 0| < 1 := by nlinarith [abs_nonneg (x.1 0)]
      have h2 : 0 ≤ (1 - B0.B11.ε_lens l) * |x.1 0| := mul_nonneg (by linarith) (abs_nonneg _)
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 - B0.B11.ε_lens l)]; nlinarith
    have hpw : ((1 - B0.B11.ε_lens l) * w 0) ^ 2 < 1 := by
      have h0 : |w 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans
        (le_of_lt (lt_of_lt_of_le (mem_ball_zero_iff.mp hw) (by linarith [sq_pos_of_pos hε0])))
      have h1 : (1 - B0.B11.ε_lens l) * |w 0| < 1 := by nlinarith [abs_nonneg (w 0)]
      have h2 : 0 ≤ (1 - B0.B11.ε_lens l) * |w 0| := mul_nonneg (by linarith) (abs_nonneg _)
      rw [← sq_abs, abs_mul, abs_of_pos (by linarith : 0 < 1 - B0.B11.ε_lens l)]; nlinarith
    have h1 := congrArg (lensInnerMapInv (B0.B11.ε_lens l)) hwEq
    rw [lensInnerMapInv_lensInnerMap hε0 (by linarith) hw0 hpw,
      lensInnerMapInv_lensInnerMap hε0 (by linarith) hx0 hpx] at h1
    have hlt : ‖x.1‖ < R l := h1 ▸ mem_ball_zero_iff.mp hw
    linarith
  -- 2. Thin boundary fiber of each `D_clean l` by `τ l ∈ (0, 1]` so `S_thin l.b_sub` avoids all foreign `D_clean k`:
  have hThin_ex : ∀ l : F.D.κ, ∃ (S_l : SwarmW14SubDiscData B0 l) (D_l : CInfFramedDisc S_l.b_sub),
      S_l.ψ = (S₀ l).ψ ∧ S_l.ψ_inv = (S₀ l).ψ_inv ∧
      D_l.core = (D_clean l).core ∧
      Set.range D_l.framing ⊆ Set.range (D_clean l).framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_l.extMap (handleToEuc4 p)) ∘ D_l.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, R l ≤ ‖(p.1 : Euc 2)‖ → D_l.framing p = S_l.D_sub.framing p) ∧
      (∀ k : F.D.κ, k ≠ l → Disjoint (Set.range (D_clean k).framing) (Set.range S_l.b_sub.map)) := by
    intro l
    let Z_oth : Set M := ⋃ k : {k : F.D.κ // k ≠ l}, Set.range (D_clean k.1).framing
    have hZ_cl : IsClosed Z_oth :=
      (hDc_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun k => (isCompact_range (D_clean k.1).framing.continuous).isClosed
    let C_bdy : Set ClosedD2 := {x : ClosedD2 | ‖x.1‖ = 1}
    have hC_cpt : IsCompact C_bdy := (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact
    have hC_disj : ∀ x ∈ C_bdy, (D_clean l).core x ∉ Z_oth := fun x hx hmem => by
      obtain ⟨⟨k, hkl⟩, hk⟩ := mem_iUnion.mp hmem
      have hxR : R l ≤ ‖x.1‖ := by rw [hx]; exact hR_le l
      have hcore_eq : (D_clean l).core x = (S₀ l).D_sub.core x :=
        hDc_col l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hxR
      exact Set.disjoint_left.mp (hDc_dRing k l hkl.symm) hk (hcore_eq ▸ hOuter_mem_ring l x hxR)
    obtain ⟨τ, hτ_pos, hτ_le, hτ_av⟩ := swarmW10_disc_exists_thin_avoid (D_clean l) hC_cpt hZ_cl hC_disj
    obtain ⟨S_l, D_l, hψ, hψi, hcore, hrng, hbij, hcol, hbdy⟩ :=
      swarmW14_subDisc_scale_fiber B0 l (S₀ l) (D_clean l) (hDc_bij l) (hDc_col l) hτ_pos hτ_le
    refine ⟨S_l, D_l, hψ, hψi, hcore, hrng, hbij, hcol, fun k hkl => ?_⟩
    rw [Set.disjoint_left]
    intro y hyk hyb
    obtain ⟨x, v, hx1, hvτ, rfl⟩ := hbdy y hyb
    exact hτ_av x hx1 v hvτ (mem_iUnion.mpr ⟨⟨k, hkl⟩, hyk⟩)
  choose S_thin D_thin hSt_ψ hSt_ψi hDt_core hDt_rng hDt_bij hDt_col hDt_bdy using hThin_ex
  -- 3. Apply `swarmW09B_exists_crossGeneric_v4_discFamily` to `D_thin`:
  let ClosedAvoid : F.D.κ → Set M := fun k => stage3WhitneyObstacle P A.F ∪ swarmW14OuterRing B0 k
  have hObs_cl : IsClosed (stage3WhitneyObstacle P A.F) := swarmW14_isClosed_stage3WhitneyObstacle
  obtain ⟨D_cross, hDcr_rng, _, _, hDcr_col, _, hDcr_bij, hDcr_cent, hDcr_clAv, _, hDcr_tr, hDcr_fin, hDcr_no3, _, _⟩ :=
    swarmW09B_exists_crossGeneric_v4_discFamily P.orient D_thin R hR_pos hR_le hDt_bij
      (hDc_lf.subset hDt_rng)
      (fun k l hkl => (hDt_bdy l k hkl).mono_left (hDt_rng k))
      (fun k l hkl => by
        rw [Set.disjoint_left]
        rintro _ ⟨x, hx, rfl⟩ hmem
        have hcore_eq : (D_thin k).core x = (S₀ k).D_sub.core x := by
          rw [hDt_core k]; exact hDc_col k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx
        exact Set.disjoint_left.mp (hDc_dRing l k hkl) (hDt_rng l hmem) (hcore_eq ▸ hOuter_mem_ring k x hx))
      (fun k x y hne hEq => hDc_self k x y hne (by rwa [hDt_core k] at hEq))
      ClosedAvoid (fun k => hObs_cl.union (swarmW14_isCompact_outerRing B0 k).isClosed)
      (fun k x hx hmem => by
        rw [hDt_core k] at hmem
        rcases hmem with hobs | hring
        · exact Set.disjoint_left.mp (hDc_obs k) ⟨x, rfl⟩ hobs
        · exact hDc_ownRing k x hx hring)
      (fun _ => ∅) (fun _ => Set.finite_empty) (fun _ _ h => absurd h (notMem_empty _))
      (ιS := Empty) (K_S := K) Empty.elim (fun _ => ⟨Set.univ, univ_mem, Set.toFinite _⟩)
      (fun _ i => Empty.elim i) (fun _ i => Empty.elim i)
      (fun _ => 1) (fun _ => zero_lt_one)
  -- 4. Splice each `D_cross k` into `B0.D₀ k` and thin interior fiber away from `stage3WhitneyObstacle`:
  have hWdK_ex : ∀ k : F.D.κ, ∃ Wd_th : CInfFramedDisc (B0.b₀ k),
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → Wd_th.framing p = (B0.D₀ k).framing p) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (Wd_th.extMap (handleToEuc4 p)) ∘ Wd_th.extMap) (handleToEuc4 p))) ∧
      (∀ x : ClosedD2, Wd_th.core ⟨(S_thin k).ψ x.1, Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num) ((S_thin k).ψ_mem_ball38 x.1))⟩ = (D_cross k).core x) ∧
      (∀ y : ClosedD2,
        swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
          lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (R k) →
        Wd_th.core y = (B0.D₀ k).core y) ∧
      Set.range Wd_th.framing ⊆ Set.range (B0.D₀ k).framing ∪ Set.range (D_cross k).framing ∧
      Disjoint (Set.range Wd_th.framing) (stage3WhitneyObstacle P A.F) := by
    intro k
    obtain ⟨Wd_K, hK_band, _, hK_bij, hK_in, hK_out, hK_rng⟩ :=
      swarmW14_splice_subDisc B0 k (S_thin k) (D_cross k) (hDcr_bij k)
        (fun p hp => (hDcr_col k p hp).trans (hDt_col k p hp))
    have hK_core_av : ∀ y : ClosedD2, ‖(y : Euc 2)‖ ≤ 7 / 16 → Wd_K.core y ∉ stage3WhitneyObstacle P A.F := fun y _ => by
      by_cases hin : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∈
          lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (R k)
      · obtain ⟨x, hx, hxEq⟩ := hin
        have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (hR_le k) hx)
        have hy_eq : (S_thin k).ψ x = y.1 := swarmW04G_injective_coreParam (B0.col.hr_e_pos _) (B0.col.hr_e_le _)
          (((S_thin k).ψ_coreParam_eq x (by linarith [mem_ball_zero_iff.mp hx, hR_le k, sq_pos_of_pos (B0.B11.hε_lens_pos k)])).trans hxEq)
        have hcore_eq : Wd_K.core y = (D_cross k).core ⟨x, hx_cl⟩ := by
          have hy_sub : y = ⟨(S_thin k).ψ x, Metric.ball_subset_closedBall
              (Metric.ball_subset_ball (by norm_num) ((S_thin k).ψ_mem_ball38 x))⟩ := Subtype.ext hy_eq.symm
          rw [hy_sub]; exact hK_in ⟨x, hx_cl⟩
        rw [hcore_eq]
        exact fun hobs => hDcr_clAv k ⟨x, hx_cl⟩ (mem_ball_zero_iff.mp hx) (Or.inl hobs)
      · rw [hK_out y hin]
        rintro ((hK | hBdy) | hF)
        · exact Set.disjoint_left.mp (B0.D₀ k).disjoint_K ((B0.D₀ k).range_core_subset ⟨y, rfl⟩) hK
        · exact Set.disjoint_left.mp ((F.W k).disj_K.mono_right Set.subset_union_right)
            (B0.D₀_range_sub_W k ((B0.D₀ k).range_core_subset ⟨y, rfl⟩)) hBdy
        · exact hin (Set.image_mono (Metric.ball_subset_ball (by dsimp only [R]; nlinarith [B0.B11.hε_lens_pos k]))
            (B0.D₀_hits_in_subLens k y (Or.inr (Or.inl hF))))
    have hK_band_av : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd_K.framing p ∉ stage3WhitneyObstacle P A.F := fun p hp => by
      rw [hK_band p hp]
      exact Set.disjoint_left.mp (swarmW14_outerBand_disj_obs B0 k) ⟨p, hp, rfl⟩
    obtain ⟨Wd_th, hth_core, hth_band, hth_rng, hth_bij, hth_disj⟩ :=
      swarmW04H2_thin_disc_interior Wd_K hK_bij (R := 7 / 16) (by norm_num) (by norm_num)
        hObs_cl hK_core_av hK_band_av
    exact ⟨Wd_th,
      fun p hp => (hth_band p hp).trans (hK_band p hp),
      hth_bij,
      fun x => by rw [hth_core]; exact hK_in x,
      fun y hy => by rw [hth_core]; exact hK_out y hy,
      hth_rng.trans hK_rng,
      hth_disj⟩
  choose Wd_th hth_band hth_bij hth_in hth_out hth_rng hth_disj using hWdK_ex
  -- Re-index and lift obstacle `K → stage3WhitneyObstacle P A.F` onto `B0.col.b_W k`:
  let idx : B0.col.D.κ → F.D.κ := fun k => B0.hcol_D ▸ k
  have hidx_cast : ∀ k : F.D.κ, idx (B0.hcol_D ▸ k) = k :=
    fun k => swarmW14_cast_D_fwd_bwd B0.hcol_D k
  have hidx_inv : ∀ k : B0.col.D.κ, (B0.hcol_D ▸ idx k : B0.col.D.κ) = k :=
    fun k => swarmW14_cast_D_bwd_fwd B0.hcol_D k
  let Wd : ∀ k : B0.col.D.κ, CInfFramedDisc (B0.col.b_W k) := fun k =>
    swarmW04CReobstacle (Wd_th (idx k)) (B0.col.b_W k)
      (fun p => by
        have hb := B0.b₀_map_eq (idx k)
        have h1 : (B0.col.b_W (B0.hcol_D ▸ idx k)).map p = (B0.b₀ (idx k)).map p :=
          congrFun hb.symm p
        have h2 : (B0.col.b_W (B0.hcol_D ▸ idx k)).map p = (B0.col.b_W k).map p := by
          rw [hidx_inv k]
        exact h2.symm.trans h1)
      (hth_disj (idx k))
  have hWd_fram_eq : ∀ k : F.D.κ, (Wd (B0.hcol_D ▸ k)).framing = (Wd_th k).framing := fun k => by
    dsimp only [Wd]; rw [swarmW04CReobstacle_framing, hidx_cast k]
  have hWd_core_eq : ∀ k : F.D.κ, (Wd (B0.hcol_D ▸ k)).core = (Wd_th k).core := fun k => by
    ext x; exact congrArg (fun f : C(StandardHandle, M) => f (x, ⟨0, mem_closedBall_self zero_le_one⟩)) (hWd_fram_eq k)
  have hWd_ext_eq : ∀ k : F.D.κ, (Wd (B0.hcol_D ▸ k)).extMap = (Wd_th k).extMap := fun k => by
    dsimp only [Wd]; rw [swarmW04CReobstacle_extMap, hidx_cast k]
  -- Dichotomy for `(Wd_th k).core y`: either inner (`(D_cross k).core x`, `‖x‖ < R k`) or outer (`(B0.D₀ k).core y ∈ OuterRing k`):
  have hDich : ∀ (k : F.D.κ) (y : ClosedD2),
      (∃ x : ClosedD2, ‖x.1‖ < R k ∧ (S_thin k).ψ x.1 = y.1 ∧ (Wd_th k).core y = (D_cross k).core x) ∨
      (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
        lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (R k) ∧
        (Wd_th k).core y = (B0.D₀ k).core y ∧ (Wd_th k).core y ∈ swarmW14OuterRing B0 k) := fun k y => by
    by_cases hin : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∈
        lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (R k)
    · left
      obtain ⟨x, hx, hxEq⟩ := hin
      have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (hR_le k) hx)
      have hy_eq : (S_thin k).ψ x = y.1 := swarmW04G_injective_coreParam (B0.col.hr_e_pos _) (B0.col.hr_e_le _)
        (((S_thin k).ψ_coreParam_eq x (by linarith [mem_ball_zero_iff.mp hx, hR_le k, sq_pos_of_pos (B0.B11.hε_lens_pos k)])).trans hxEq)
      refine ⟨⟨x, hx_cl⟩, mem_ball_zero_iff.mp hx, hy_eq, ?_⟩
      have hy_sub : y = ⟨(S_thin k).ψ x, Metric.ball_subset_closedBall
          (Metric.ball_subset_ball (by norm_num) ((S_thin k).ψ_mem_ball38 x))⟩ := Subtype.ext hy_eq.symm
      rw [hy_sub]; exact hth_in k ⟨x, hx_cl⟩
    · right
      refine ⟨hin, hth_out k y hin, ?_⟩
      rw [hth_out k y hin]; exact ⟨y, hin, rfl⟩
  -- Key intersection pullback: any `(k, y₁) ≠ (l, y₂)` with `(Wd_th k).core y₁ = (Wd_th l).core y₂` forces BOTH inner!
  have hHit_both_inner : ∀ (k l : F.D.κ) (y₁ y₂ : ClosedD2), (k, y₁) ≠ (l, y₂) →
      (Wd_th k).core y₁ = (Wd_th l).core y₂ →
      ∃ (x₁ x₂ : ClosedD2), ‖x₁.1‖ < R k ∧ ‖x₂.1‖ < R l ∧
        (S_thin k).ψ x₁.1 = y₁.1 ∧ (S_thin l).ψ x₂.1 = y₂.1 ∧
        (k, x₁) ≠ (l, x₂) ∧ (D_cross k).core x₁ = (D_cross l).core x₂ := by
    intro k l y₁ y₂ hne hEq
    rcases hDich k y₁ with ⟨x₁, hx1, hψ1, hEq1⟩ | ⟨hnot1, hEq1, hring1⟩
    · rcases hDich l y₂ with ⟨x₂, hx2, hψ2, hEq2⟩ | ⟨_, _, hring2⟩
      · refine ⟨x₁, x₂, hx1, hx2, hψ1, hψ2, fun h => hne ?_, hEq1.symm.trans (hEq.trans hEq2)⟩
        obtain ⟨rfl, hxEq⟩ := Prod.mk.inj h
        exact Prod.ext rfl (Subtype.ext (hψ1.symm.trans ((congrArg (fun u : ClosedD2 => (S_thin k).ψ u.1) hxEq).trans hψ2)))
      · exfalso
        by_cases hkl : k = l
        · subst hkl; exact hDcr_clAv k x₁ hx1 (Or.inr (hEq1 ▸ hEq.symm ▸ hring2))
        · exact Set.disjoint_left.mp (hDc_dRing k l (Ne.symm hkl))
            (hDt_rng k (hDcr_rng k ((D_cross k).range_core_subset ⟨x₁, rfl⟩))) (hEq1 ▸ hEq ▸ hring2)
    · rcases hDich l y₂ with ⟨x₂, hx2, _, hEq2⟩ | ⟨_, hEq2, _⟩
      · exfalso
        by_cases hkl : k = l
        · subst hkl; exact hDcr_clAv k x₂ hx2 (Or.inr (hEq2 ▸ hEq ▸ hring1))
        · exact Set.disjoint_left.mp (hDc_dRing l k hkl)
            (hDt_rng l (hDcr_rng l ((D_cross l).range_core_subset ⟨x₂, rfl⟩))) (hEq2 ▸ hEq.symm ▸ hring1)
      · exfalso
        have hD0_eq : (B0.D₀ k).core y₁ = (B0.D₀ l).core y₂ := hEq1.symm.trans (hEq.trans hEq2)
        have hin : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y₁.1 ∈
            lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2) := by
          by_cases hkl : k = l
          · subst hkl
            exact B0.D₀_hits_in_subLens k y₁ (Or.inl ⟨y₂, fun h => hne (Prod.ext rfl h.symm), hD0_eq⟩)
          · refine B0.D₀_hits_in_subLens k y₁ (Or.inr (Or.inr (Or.inr ⟨l, Ne.symm hkl, ?_⟩)))
            rw [hD0_eq, B0.D₀_core_eq l y₂]
            exact ⟨_, parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens (B0.col.hr_e_pos _)
              (B0.col.hr_e_le _) (norm_le_one_of_closedD2 y₂)), rfl⟩
        exact hnot1 (Set.image_mono (Metric.ball_subset_ball (by dsimp only [R]; nlinarith [B0.B11.hε_lens_pos k])) hin)
  -- Local core coincidence `discCoreMap4D (Wd_th k) =ᶠ[𝓝 y.1] discCoreMap4D (D_cross k) ∘ (S_thin k).ψ_inv`:
  have hCore_ev_inner : ∀ (k : F.D.κ) (y x : ClosedD2), ‖x.1‖ < R k → (S_thin k).ψ x.1 = y.1 →
      discCoreMap4D (Wd_th k) =ᶠ[𝓝 y.1] discCoreMap4D (D_cross k) ∘ (S_thin k).ψ_inv := fun k y x hx hψx => by
    let U : Set (Euc 2) := (S_thin k).ψ '' Metric.ball (0 : Euc 2) (R k)
    have hU_sub : U ⊆ (S_thin k).ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 16) :=
      Set.image_mono (Metric.ball_subset_ball (by dsimp only [R]; linarith [sq_pos_of_pos (B0.B11.hε_lens_pos k)]))
    have hU_eq : U = ((S_thin k).ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens k ^ 2 / 16)) ∩
        (S_thin k).ψ_inv ⁻¹' Metric.ball (0 : Euc 2) (R k) := by
      ext u; constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨v, Metric.ball_subset_ball (by dsimp only [R]; linarith [sq_pos_of_pos (B0.B11.hε_lens_pos k)]) hv, rfl⟩,
          by change (S_thin k).ψ_inv ((S_thin k).ψ v) ∈ Metric.ball (0 : Euc 2) (R k)
             rw [(S_thin k).ψ_inv_left v (by linarith [mem_ball_zero_iff.mp hv, hR_le k, sq_pos_of_pos (B0.B11.hε_lens_pos k)])]
             exact hv⟩
      · rintro ⟨hu, hinv⟩
        exact ⟨(S_thin k).ψ_inv u, hinv, (S_thin k).ψ_inv_right u hu⟩
    have hU_open : IsOpen U := by
      rw [hU_eq]
      exact (S_thin k).ψ_inv_contDiffOn.continuousOn.isOpen_inter_preimage (S_thin k).ψ_open_img Metric.isOpen_ball
    have hyU : y.1 ∈ U := ⟨x.1, mem_ball_zero_iff.mpr hx, hψx⟩
    filter_upwards [hU_open.mem_nhds hyU] with u hu
    obtain ⟨v, hv, rfl⟩ := hu
    have hv_cl : v ∈ ClosedD2 := Metric.ball_subset_closedBall (Metric.ball_subset_ball (hR_le k) hv)
    have hu_cl : (S_thin k).ψ v ∈ ClosedD2 :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) ((S_thin k).ψ_mem_ball38 v))
    rw [discCoreMap4D_eq_core (Wd_th k) ⟨(S_thin k).ψ v, hu_cl⟩, hth_in k ⟨v, hv_cl⟩]
    change (D_cross k).core ⟨v, hv_cl⟩ = discCoreMap4D (D_cross k) ((S_thin k).ψ_inv ((S_thin k).ψ v))
    rw [(S_thin k).ψ_inv_left v (by linarith [mem_ball_zero_iff.mp hv, hR_le k, sq_pos_of_pos (B0.B11.hε_lens_pos k)]),
      discCoreMap4D_eq_core (D_cross k) ⟨v, hv_cl⟩]
  -- Assemble all 12 outputs of `swarmW14_exists_crossGeneric_whitney_family`:
  have hWd_rng_sub : ∀ k : B0.col.D.κ, Set.range (Wd k).framing ⊆
      Set.range (B0.D₀ (idx k)).framing ∪ Set.range (D_clean (idx k)).framing := fun k =>
    (hth_rng (idx k)).trans (Set.union_subset_union_right _ ((hDcr_rng (idx k)).trans (hDt_rng (idx k))))
  have hWd_small : ∀ k : B0.col.D.κ,
      HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill)) (Set.range (Wd k).framing) :=
    fun k => (hDc_CD (idx k)).mono (hWd_rng_sub k)
  have hWd_lf : LocallyFinite (fun k : B0.col.D.κ => Set.range (Wd k).framing) := by
    have hlf_F : LocallyFinite (fun k : F.D.κ => Set.range (B0.D₀ k).framing ∪ Set.range (D_clean k).framing) := fun x => by
      obtain ⟨U₁, hU₁, hf₁⟩ := (F.W_lf.subset B0.D₀_range_sub_W) x
      obtain ⟨U₂, hU₂, hf₂⟩ := hDc_lf x
      refine ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, (hf₁.union hf₂).subset fun k ⟨y, hyU, hy1, hy2⟩ => ?_⟩
      rcases hyU with h1 | h2
      · exact Or.inl ⟨y, h1, hy1⟩
      · exact Or.inr ⟨y, h2, hy2⟩
    exact (hlf_F.comp_injective (fun a b h => swarmW14_cast_D_fwd_inj B0.hcol_D h)).subset hWd_rng_sub
  refine ⟨Wd, hWd_small, hWd_lf, fun k p => hth_bij (idx k) p,
    fun k p hp => by rw [hWd_fram_eq k]; exact hth_band k p hp,
    fun k y hy => by rw [hWd_core_eq k]; exact hth_out k y hy, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `core y ∈ slipChart m.imgBall → m = k ∧ core y = D₀ k.core y`
    intro k m y hy
    rw [hWd_core_eq k] at hy ⊢
    rcases hDich k y with ⟨x, _, _, hEqx⟩ | ⟨_, hEqO, _⟩
    · exfalso
      exact Set.disjoint_left.mp (hDc_dSlip k)
        (hDt_rng k (hDcr_rng k ((D_cross k).range_core_subset ⟨x, rfl⟩)))
        (hEqx ▸ mem_iUnion.mpr ⟨m, hy⟩)
    · rw [hEqO] at hy ⊢
      by_cases hmk : m = k
      · exact ⟨hmk, rfl⟩
      · exfalso
        have hpar : (B0.D₀ k).core y ∈ (F.W k).wCore '' parabLens2D := by
          rw [B0.D₀_core_eq k y]
          exact ⟨_, parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (B0.col.hr_e_pos _) (B0.col.hr_e_le _) (norm_le_one_of_closedD2 y)), rfl⟩
        exact Set.disjoint_left.mp (B0.B11.corner_disj_foreign_W m k hmk)
          (B0.slip_imgBall_sub_B11_img m hy) hpar
  · -- `core y ∈ outerCollar m → m = k ∧ core y = D₀ k.core y`
    intro k m y hy
    rw [hWd_core_eq k] at hy ⊢
    rcases hDich k y with ⟨x, _, _, hEqx⟩ | ⟨_, hEqO, _⟩
    · exfalso
      exact Set.disjoint_left.mp (hDc_dCol k)
        (hDt_rng k (hDcr_rng k ((D_cross k).range_core_subset ⟨x, rfl⟩)))
        (hEqx ▸ mem_iUnion.mpr ⟨m, hy⟩)
    · rw [hEqO] at hy ⊢
      by_cases hmk : m = k
      · exact ⟨hmk, rfl⟩
      · exfalso
        have hpar : (B0.D₀ k).core y ∈ (F.W k).wCore '' parabLens2D := by
          rw [B0.D₀_core_eq k y]
          exact ⟨_, parabLensInt2D_subset_parabLens2D
            (swarmW04G_coreParam_mem_intLens (B0.col.hr_e_pos _) (B0.col.hr_e_le _) (norm_le_one_of_closedD2 y)), rfl⟩
        exact Set.disjoint_left.mp (B0.hcol_disj_foreign_W m k hmk) hy hpar
  · -- `core y ∈ OuterBand k → core y = D₀ k.core y`
    intro k y hy
    rw [hWd_core_eq k] at hy ⊢
    rcases hDich k y with ⟨x, _, _, hEqx⟩ | ⟨_, hEqO, _⟩
    · exfalso
      exact Set.disjoint_left.mp (hDc_dBand k)
        (hDt_rng k (hDcr_rng k ((D_cross k).range_core_subset ⟨x, rfl⟩)))
        (hEqx ▸ mem_iUnion.mpr ⟨k, hy⟩)
    · exact hEqO
  · -- `whitney_dp_open`
    intro k x y hne hEq
    have hEq' : (Wd_th (idx k)).core x = (Wd_th (idx k)).core y := hEq
    obtain ⟨x₁, x₂, _, _, hψ1, hψ2, _, _⟩ :=
      hHit_both_inner (idx k) (idx k) x y (fun h => hne (Prod.mk.inj h).2) hEq'
    exact ⟨Metric.ball_subset_ball (by norm_num) (hψ1 ▸ (S_thin (idx k)).ψ_mem_ball38 x₁.1),
      Metric.ball_subset_ball (by norm_num) (hψ2 ▸ (S_thin (idx k)).ψ_mem_ball38 x₂.1)⟩
  · -- `whitney_finite_dp`
    intro k
    let kF := idx k
    let mapP : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun p =>
      (⟨(S_thin kF).ψ p.1.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) ((S_thin kF).ψ_mem_ball38 p.1.1))⟩,
       ⟨(S_thin kF).ψ p.2.1, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) ((S_thin kF).ψ_mem_ball38 p.2.1))⟩)
    refine ((hDcr_fin kF kF).image mapP).subset ?_
    rintro ⟨y₁, y₂⟩ ⟨hne, hEq⟩
    have hEq' : (Wd_th kF).core y₁ = (Wd_th kF).core y₂ := hEq
    obtain ⟨x₁, x₂, _, _, hψ1, hψ2, hne_x, hEq_x⟩ :=
      hHit_both_inner kF kF y₁ y₂ (fun h => hne (Prod.mk.inj h).2) hEq'
    exact ⟨(x₁, x₂), ⟨hne_x, hEq_x⟩, Prod.ext (Subtype.ext hψ1) (Subtype.ext hψ2)⟩
  · -- `whitney_transverse`
    intro k l y₁ y₂ hne
    by_cases hEq : (Wd k).core y₁ = (Wd l).core y₂
    · have hneF : (idx k, y₁) ≠ (idx l, y₂) := fun h => hne (by
        obtain ⟨hk, hy⟩ := Prod.mk.inj h
        exact Prod.ext (swarmW14_cast_D_fwd_inj B0.hcol_D hk) hy)
      have hEq' : (Wd_th (idx k)).core y₁ = (Wd_th (idx l)).core y₂ := hEq
      obtain ⟨x₁, x₂, hx1, hx2, hψ1, hψ2, hne_x, hEq_x⟩ := hHit_both_inner (idx k) (idx l) y₁ y₂ hneF hEq'
      have hev1 : discCoreMap4D (Wd k) =ᶠ[𝓝 y₁.1] discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv :=
        hCore_ev_inner (idx k) y₁ x₁ hx1 hψ1
      have hev2 : discCoreMap4D (Wd l) =ᶠ[𝓝 y₂.1] discCoreMap4D (D_cross (idx l)) ∘ (S_thin (idx l)).ψ_inv :=
        hCore_ev_inner (idx l) y₂ x₂ hx2 hψ2
      have htr_Dcr := hDcr_tr (idx k) (idx l) x₁ x₂ hne_x
      have hsgn_Dcr : manifoldTransverseSign4D P.orient
          (discCoreMap4D (D_cross (idx k))) (discCoreMap4D (D_cross (idx l))) x₁.1 x₂.1 ≠ 0 :=
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq_x)).mpr htr_Dcr
      have hψinv_diff_bij : ∀ (m : F.D.κ) (y x : ClosedD2), ‖x.1‖ < R m → (S_thin m).ψ x.1 = y.1 →
          DifferentiableAt ℝ (S_thin m).ψ_inv y.1 ∧
            Function.Bijective (fderiv ℝ (S_thin m).ψ_inv y.1) ∧
            (S_thin m).ψ_inv y.1 = x.1 := fun m y x hx hψx => by
        have hx_a : ‖x.1‖ < 1 + B0.B11.ε_lens m ^ 2 / 16 := by
          dsimp only [R] at hx; linarith [sq_pos_of_pos (B0.B11.hε_lens_pos m)]
        have hy_img : y.1 ∈ (S_thin m).ψ '' Metric.ball (0 : Euc 2) (1 + B0.B11.ε_lens m ^ 2 / 16) :=
          ⟨x.1, mem_ball_zero_iff.mpr hx_a, hψx⟩
        have hd_inv : DifferentiableAt ℝ (S_thin m).ψ_inv y.1 :=
          ((S_thin m).ψ_inv_contDiffOn.contDiffAt ((S_thin m).ψ_open_img.mem_nhds hy_img)).differentiableAt (by simp)
        have hinv_eq : (S_thin m).ψ_inv y.1 = x.1 := hψx ▸ (S_thin m).ψ_inv_left x.1 hx_a
        have hev_id : (S_thin m).ψ_inv ∘ (S_thin m).ψ =ᶠ[𝓝 x.1] id := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx_a)] with u hu
          exact (S_thin m).ψ_inv_left u (mem_ball_zero_iff.mp hu)
        have hcomp := ((hψx.symm ▸ hd_inv).hasFDerivAt.comp x.1 ((S_thin m).ψ_contDiff.differentiable (by simp) x.1).hasFDerivAt).fderiv
        rw [hev_id.fderiv_eq, fderiv_id, hψx] at hcomp
        have hsurj : Function.Surjective (fderiv ℝ (S_thin m).ψ_inv y.1) := fun v =>
          ⟨fderiv ℝ (S_thin m).ψ x.1 v, by
            have := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v) hcomp
            simpa [ContinuousLinearMap.comp_apply] using this.symm⟩
        exact ⟨hd_inv, ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hsurj, hsurj⟩, hinv_eq⟩
      obtain ⟨hd1, hb1, hi1⟩ := hψinv_diff_bij (idx k) y₁ x₁ hx1 hψ1
      obtain ⟨hd2, hb2, hi2⟩ := hψinv_diff_bij (idx l) y₂ x₂ hx2 hψ2
      have hdiff_c : ∀ (m : F.D.κ) (z : ClosedD2) (p_m : M),
          (D_cross m).core z = p_m →
          DifferentiableAt ℝ (chartAt Euc4 p_m ∘ discCoreMap4D (D_cross m)) z.1 := fun m z p_m hp => by
        have hsm := (swarmW03_contMDiff_discCoreMap4D (D_cross m)).contMDiffAt (x := z.1)
        have hch : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 p_m) (discCoreMap4D (D_cross m) z.1) :=
          (contMDiffOn_of_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞)
            (IsManifold.chart_mem_maximalAtlas p_m)).contMDiffAt
            ((chartAt Euc4 p_m).open_source.mem_nhds (by rw [discCoreMap4D_eq_core, hp]; exact mem_chart_source Euc4 p_m))
        exact (contMDiffAt_iff_contDiffAt.mp (hch.comp z.1 hsm)).differentiableAt (by simp)
      have hsgn1 : manifoldTransverseSign4D P.orient
          (discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv)
          (discCoreMap4D (D_cross (idx l))) y₁.1 x₂.1 ≠ 0 := by
        rw [manifoldTransverseSign4D_comp_diffeo_left P.orient
          (by rw [hi1]; exact hdiff_c (idx k) x₁ _ (discCoreMap4D_eq_core (D_cross (idx k)) x₁).symm)
          hd1 (det_ne_zero_of_bijective_euc2 hb1), hi1]
        exact mul_ne_zero (by split_ifs <;> norm_num) hsgn_Dcr
      have hEq_comp : (discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv) y₁.1 =
          (discCoreMap4D (D_cross (idx l)) ∘ (S_thin (idx l)).ψ_inv) y₂.1 := by
        simp only [Function.comp_apply, hi1, hi2, discCoreMap4D_eq_core]; exact hEq_x
      have hsgn2 : manifoldTransverseSign4D P.orient
          (discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv)
          (discCoreMap4D (D_cross (idx l)) ∘ (S_thin (idx l)).ψ_inv) y₁.1 y₂.1 ≠ 0 := by
        rw [← manifoldTransverseSign4D_swap P.orient hEq_comp,
          manifoldTransverseSign4D_comp_diffeo_left P.orient
            (by rw [hi2]; exact hdiff_c (idx l) x₂ _ (discCoreMap4D_eq_core (D_cross (idx l)) x₂).symm)
            hd2 (det_ne_zero_of_bijective_euc2 hb2), hi2]
        refine mul_ne_zero (by split_ifs <;> norm_num) ?_
        rw [manifoldTransverseSign4D_swap P.orient
          (by simp only [Function.comp_apply, hi1, discCoreMap4D_eq_core]; exact hEq_x)]
        exact hsgn1
      have htr_comp := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_comp).mp hsgn2
      intro hhit
      have hf1 : chartAt Euc4 (discCoreMap4D (Wd k) y₁.1) ∘ discCoreMap4D (Wd k) =ᶠ[𝓝 y₁.1]
          chartAt Euc4 ((discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv) y₁.1) ∘
            (discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv) := by
        rw [hev1.eq_of_nhds]; exact hev1.fun_comp _
      have hf2 : chartAt Euc4 (discCoreMap4D (Wd k) y₁.1) ∘ discCoreMap4D (Wd l) =ᶠ[𝓝 y₂.1]
          chartAt Euc4 ((discCoreMap4D (D_cross (idx k)) ∘ (S_thin (idx k)).ψ_inv) y₁.1) ∘
            (discCoreMap4D (D_cross (idx l)) ∘ (S_thin (idx l)).ψ_inv) := by
        rw [hev1.eq_of_nhds]; exact hev2.fun_comp _
      simpa [IsManifoldTransverseAt, hf1.fderiv_eq, hf2.fderiv_eq] using htr_comp hEq_comp
    · intro hhit; exfalso
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hhit; exact hEq hhit
  · -- `whitney_no_triple`
    intro k l m y₁ y₂ y₃ hkl hkm hlm hEq12 hEq13
    have hneF : ∀ {a b : B0.col.D.κ} {u v : ClosedD2}, (a, u) ≠ (b, v) → (idx a, u) ≠ (idx b, v) :=
      fun hne h => hne (by obtain ⟨hab, huv⟩ := Prod.mk.inj h; exact Prod.ext (swarmW14_cast_D_fwd_inj B0.hcol_D hab) huv)
    obtain ⟨x₁, x₂, hx1, hx2, hψ1, hψ2, hne12, hEq12'⟩ :=
      hHit_both_inner (idx k) (idx l) y₁ y₂ (hneF hkl) hEq12
    obtain ⟨x₁', x₃, hx1', hx3, hψ1', hψ3, hne13', hEq13'⟩ :=
      hHit_both_inner (idx k) (idx m) y₁ y₃ (hneF hkm) hEq13
    have hx1_eq : x₁ = x₁' := Subtype.ext (by
      have h := congrArg (S_thin (idx k)).ψ_inv (hψ1.trans hψ1'.symm)
      rwa [(S_thin (idx k)).ψ_inv_left x₁.1 (by dsimp only [R] at hx1; linarith [sq_pos_of_pos (B0.B11.hε_lens_pos (idx k))]),
        (S_thin (idx k)).ψ_inv_left x₁'.1 (by dsimp only [R] at hx1'; linarith [sq_pos_of_pos (B0.B11.hε_lens_pos (idx k))])] at h)
    subst hx1_eq
    have hne23 : (idx l, x₂) ≠ (idx m, x₃) := fun h => hlm (by
      obtain ⟨hlm', hx23⟩ := Prod.mk.inj h
      have hlm0 : l = m := swarmW14_cast_D_fwd_inj B0.hcol_D hlm'
      subst hlm0
      exact Prod.ext rfl (Subtype.ext (hψ2.symm.trans ((congrArg (fun u : ClosedD2 => (S_thin (idx l)).ψ u.1) hx23).trans hψ3))))
    exact hDcr_no3 (idx k) (idx l) (idx m) x₁ x₂ x₃ hne12 hne13' hne23 hEq12' hEq13'

end CrossGenericWhitneyFamily

/-! ## Section 3: Master Fine-Scale Stage 3 Bundle (`SwarmW14FineStage3Bundle`) -/

section FineStage3BundleAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
  {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}

/-- **Fine-Scale Stage 3 Bundle (`SwarmW14FineStage3Bundle`)**:
Supplies `S3 : SwarmW09Stage3Package η_fill P` with fine-scale `p1aFineStage3Radius` Whitney discs,
`(7/4)`-rescaled `slipChart` normal form, `B0.B11.CF` canonical `G`-fillings avoiding
`bodyObstacle_v4`, and all clearances needed by `01_SlipSpheres4D`–`04_Clause6AndSeal4D`. -/
structure SwarmW14FineStage3Bundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  B0 : SwarmW14PreCleanBundle η_fill P A
  S3 : SwarmW09Stage3Package η_fill P
  hκ_eq : S3.S.κ = B0.col.D.κ
  hF'_core_eq : ∀ i : ι, (S3.S.F' i).core = (A.F i).core
  hF'_coreMap_eq : ∀ i : ι, discCoreMap4D (S3.S.F' i) = discCoreMap4D (A.F i)
  hG'_eq : ∀ i : ι, S3.S.G' i = A.G i
  hObs_eq : stage3WhitneyObstacle P S3.S.F' = stage3WhitneyObstacle P A.F
  hcol_eq : ∀ k : S3.S.κ, (S3.S.outerCollar k).collarMap = (B0.col.outerCollar (hκ_eq ▸ k)).collarMap
  hpair_fst : ∀ k : S3.S.κ,
    (S3.S.whitneyPair k).firstDisc = (B0.B11.F.D.pair (B0.hcol_D ▸ (hκ_eq ▸ k))).firstDisc
  hpair_snd : ∀ k : S3.S.κ,
    (S3.S.whitneyPair k).secondDisc = (B0.B11.F.D.pair (B0.hcol_D ▸ (hκ_eq ▸ k))).secondDisc
  hW_band_eq : ∀ (k : S3.S.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (S3.S.whitney k).framing p = (B0.D₀ (B0.hcol_D ▸ (hκ_eq ▸ k))).framing p
  hW_fine_small : ∀ k : S3.S.κ,
    HasControlDiameter r (p1aFineStage3Radius (stage4PieceRadius_A3 η_fill))
      (Set.range (S3.S.whitney k).framing)
  hZfill_disj_bodyObs : Disjoint B0.B11.CF.Z_fill S3.pkg.bodyObstacle_v4
  hmerA_disj_W : ∀ k l : S3.S.κ,
    Disjoint (Set.range (S3.pkg.lift k).meridianA.framing) (Set.range (S3.S.whitney l).core)
  hmerB_disj_W : ∀ k l : S3.S.κ,
    Disjoint (Set.range (S3.pkg.lift k).meridianB.framing) (Set.range (S3.S.whitney l).core)
  hmerA_disj_col : ∀ k l : S3.S.κ,
    Disjoint (Set.range (S3.pkg.lift k).meridianA.framing) (Set.range (S3.S.outerCollar l).collarMap)
  hmerB_disj_col : ∀ k l : S3.S.κ,
    Disjoint (Set.range (S3.pkg.lift k).meridianB.framing) (Set.range (S3.S.outerCollar l).collarMap)
  -- Slip-sphere chart (`(7/4) * s_c` rescaled corner chart) on `S3.S`:
  slipChart : ∀ k : S3.S.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
    (Set.range (S3.S.F' (S3.S.whitneyPair k).firstDisc).core)
    (Set.range (S3.S.F' (S3.S.whitneyPair k).secondDisc).core)
    ((S3.S.F' (S3.S.whitneyPair k).firstDisc).core ((S3.S.whitneyPair k).firstPoint true))
  hslip_chart_eq : ∀ k : S3.S.κ,
    (slipChart k).chart = (B0.slipChart (B0.hcol_D ▸ (hκ_eq ▸ k))).chart
  hcorner_chart_eq : ∀ k : S3.S.κ,
    (S3.pkg.CC.chart k).chart = (B0.cornerChart (B0.hcol_D ▸ (hκ_eq ▸ k))).chart
  hcor_in_slip_small : ∀ k : S3.S.κ, ∀ z : Euc4,
    (S3.pkg.CC.chart k).chart.scaledEmbed z = (slipChart k).chart.scaledEmbed ((1 / 14 : ℝ) • z)
  hslip_clean : ∀ k : S3.S.κ, ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
    (slipChart k).chart.scaledEmbed z ∈ stage3WhitneyObstacle P S3.S.F' → z ∈ PlaneA ∪ PlaneB
  hslip_planeA : ∀ k : S3.S.κ, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
    (slipChart k).chart.scaledEmbed z ∈ Set.range (S3.S.F' (S3.S.whitneyPair k).firstDisc).core
  hslip_planeB : ∀ k : S3.S.κ, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
    (slipChart k).chart.scaledEmbed z ∈ Set.range (S3.S.F' (S3.S.whitneyPair k).secondDisc).core
  hslip_no_other_dp : ∀ k : S3.S.κ, ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 →
    ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
      (S3.S.F' i).core x = (slipChart k).chart.scaledEmbed z →
      (S3.S.F' j).core y ≠ (slipChart k).chart.scaledEmbed z
  hslip_avoids_K_bdy : ∀ k : S3.S.κ,
    Disjoint (slipChart k).chart.imgBall (K ∪ ⋃ j, Set.range (P.boundary j).map)
  hslip_avoids_G : ∀ k : S3.S.κ, ∀ i : ι,
    Disjoint (slipChart k).chart.imgBall (Set.range (S3.S.G' i).core)
  hslip_avoids_Zfill : ∀ k : S3.S.κ,
    Disjoint (slipChart k).chart.imgBall B0.B11.CF.Z_fill
  hslip_pw : Pairwise (Disjoint on fun k : S3.S.κ => (slipChart k).chart.imgBall)
  hslip_lf : LocallyFinite (fun k : S3.S.κ => (slipChart k).chart.imgBall)
  hslip_small : ∀ k : S3.S.κ,
    HasControlDiameter r (p1aPreparedDiscWhitneyRadius (stage4PieceRadius_A3 η_fill))
      (slipChart k).chart.imgBall
  hslip_QNF_tub : ∀ k : S3.S.κ,
    Set.range (S3.S.whitney k).core ∩ (slipChart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
      (slipChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1)
  hslip_for_W_disj : ∀ k l : S3.S.κ, k ≠ l →
    Disjoint (slipChart k).chart.imgBall (Set.range (S3.S.whitney l).core)
  hslip_own_W_ball4 : ∀ k : S3.S.κ,
    Set.range (S3.S.whitney k).core ∩ (slipChart k).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 ⊆
      (slipChart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)
  hslip_models_disj_col : ∀ k l : S3.S.κ,
    Disjoint ((slipChart k).chart.scaledEmbed ''
        (DiffTop.cliffordTubularNhd 1 ∪ Set.range swarmModelMeridianA.framing ∪
          Set.range swarmModelMeridianB.framing))
      (Set.range (S3.S.outerCollar l).collarMap)
  hslip_symShield_disj_col : ∀ k l : S3.S.κ,
    Disjoint ((slipChart k).chart.scaledEmbed '' swarmW14SymShieldSet)
      (Set.range (S3.S.outerCollar l).collarMap)
  hslip_q_transverse : ∀ k : S3.S.κ, ∃ x : ClosedD2,
    (S3.S.whitney k).core x = (slipChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) ∧
    0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
    IsManifoldTransverseAt 4 (discCoreMap4D (S3.S.whitney k))
      (fun u : Euc 2 => (slipChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (u 0, u 1))) x.1 0 ∧
    ∀ l y, (S3.S.whitney l).core y = (slipChart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)) →
      (l, y) = (k, x)

private lemma swarmW14_scaledChart_props
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B0 : SwarmW14PreCleanBundle η_fill P A)
    (Wd : ∀ k : B0.col.D.κ, CInfFramedDisc (B0.col.b_W k))
    (hWd_out : ∀ (k : B0.B11.F.D.κ) (y : ClosedD2),
      swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
        lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2 / 2) →
      (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y)
    (hWd_slip_out : ∀ (k m : B0.B11.F.D.κ) (y : ClosedD2),
      (Wd (B0.hcol_D ▸ k)).core y ∈ (B0.slipChart m).chart.imgBall →
        m = k ∧ (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y)
    (kF : B0.B11.F.D.κ)
    (C0 : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (B0.B11.F.D.pair kF).firstDisc).core)
      (Set.range (A.F (B0.B11.F.D.pair kF).secondDisc).core)
      ((A.F (B0.B11.F.D.pair kF).firstDisc).core ((B0.B11.F.D.pair kF).firstPoint true)))
    (s_fac : ℝ) (hs_pos : 0 < s_fac) (hs_le : s_fac ≤ 1 / 4)
    (hs_ge_sc : (1 / 8 : ℝ) * B0.s_c kF ≤ s_fac)
    (hEmbed : ∀ z : Euc4, C0.chart.scaledEmbed z = (B0.B11.cornerChart kF).chart.scaledEmbed (s_fac • z))
    (hImg_sub_slip : C0.chart.imgBall ⊆ (B0.slipChart kF).chart.imgBall) :
    (∀ z ∈ Metric.closedBall (0 : Euc4) 4, C0.chart.scaledEmbed z ∈ stage3WhitneyObstacle P A.F → z ∈ PlaneA ∪ PlaneB) ∧
    (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA → C0.chart.scaledEmbed z ∈ Set.range (A.F (B0.B11.F.D.pair kF).firstDisc).core) ∧
    (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB → C0.chart.scaledEmbed z ∈ Set.range (A.F (B0.B11.F.D.pair kF).secondDisc).core) ∧
    (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ≠ 0 → ∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
      (A.F i).core x = C0.chart.scaledEmbed z → (A.F j).core y ≠ C0.chart.scaledEmbed z) ∧
    (∀ (x : ClosedD2) (z : Euc4), z ∈ Metric.closedBall (0 : Euc4) 4 →
      (Wd (B0.hcol_D ▸ kF)).core x = C0.chart.scaledEmbed z →
      swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) x.1) =
        close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z) ∧
      z ∈ DiffTop.ModelWhitneyQuarter) ∧
    (Set.range (Wd (B0.hcol_D ▸ kF)).core ∩ C0.chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
      C0.chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1)) := by
  have hz_sm4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, s_fac • z ∈ Metric.closedBall (0 : Euc4) 4 := fun z hz => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hsm_A : ∀ {z : Euc4}, s_fac • z ∈ PlaneA ↔ z ∈ PlaneA := fun {z} => by
    simp [PlaneA, PiLp.smul_apply, smul_eq_mul, hs_pos.ne']
  have hsm_B : ∀ {z : Euc4}, s_fac • z ∈ PlaneB ↔ z ∈ PlaneB := fun {z} => by
    simp [PlaneB, PiLp.smul_apply, smul_eq_mul, hs_pos.ne']
  have hPb : ∀ (x : ClosedD2) (z : Euc4), z ∈ Metric.closedBall (0 : Euc4) 4 →
      (Wd (B0.hcol_D ▸ kF)).core x = C0.chart.scaledEmbed z →
      swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) x.1) =
        close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z) ∧
      z ∈ DiffTop.ModelWhitneyQuarter := by
    intro x z hz4 hx
    have himg : (Wd (B0.hcol_D ▸ kF)).core x ∈ (B0.slipChart kF).chart.imgBall := by
      rw [hx]
      exact hImg_sub_slip (C0.chart.scaledEmbed_subset_imgBall C0.scale_four.le ⟨z, hz4, rfl⟩)
    have hx_D0 : (Wd (B0.hcol_D ▸ kF)).core x = (B0.D₀ kF).core x :=
      (hWd_slip_out kF kF x himg).2
    have hx_B11 : (B0.D₀ kF).core x = (B0.B11.cornerChart kF).chart.scaledEmbed (s_fac • z) :=
      hx_D0.symm.trans (hx.trans (hEmbed z))
    obtain ⟨hlift, hQ⟩ := swarmW14_D0_corner_pullback B0 kF x (s_fac • z) (hz_sm4 z hz4) hx_B11
    rw [smul_smul, mul_comm] at hlift
    refine ⟨hlift, nonneg_of_mul_nonneg_right hQ.1 hs_pos, (mul_eq_zero.mp hQ.2.1).resolve_left hs_pos.ne',
      nonneg_of_mul_nonneg_right hQ.2.2.1 hs_pos, (mul_eq_zero.mp hQ.2.2.2).resolve_left hs_pos.ne'⟩
  refine ⟨fun z hz4 hobs => ?_, fun z hz4 hA => ?_, fun z hz4 hB => ?_, fun z hz4 hzne i j x y hne hx => ?_, hPb, ?_⟩
  · rw [hEmbed z] at hobs
    rcases (B0.B11.corner_obs_iff kF _ (hz_sm4 z hz4)).mp hobs with hA | hB
    · exact Or.inl (hsm_A.mp hA)
    · exact Or.inr (hsm_B.mp hB)
  · rw [hEmbed z]
    exact B0.B11.corner_planeA_ball4 kF _ (hz_sm4 z hz4) (hsm_A.mpr hA)
  · rw [hEmbed z]
    exact B0.B11.corner_planeB_ball4 kF _ (hz_sm4 z hz4) (hsm_B.mpr hB)
  · rw [hEmbed z] at hx ⊢
    exact B0.B11.corner_no_other_dp kF _ (hz_sm4 z hz4) (smul_ne_zero hs_pos.ne' hzne) i j x y hne hx
  · ext y; constructor
    · rintro ⟨⟨x, hx⟩, ⟨z, hztub, rfl⟩⟩
      exact ⟨z, ⟨(hPb x z (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)) hx).2,
        hztub⟩, rfl⟩
    · rintro ⟨z, ⟨hzQ, hztub⟩, rfl⟩
      refine ⟨?_, ⟨z, hztub, rfl⟩⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      let ε_eff : ℝ := s_fac * B0.B11.ε_c kF
      have hε_pos : 0 < ε_eff := mul_pos hs_pos (B0.B11.hε_c_pos kF)
      have hε_le : ε_eff ≤ 1 / 64 := by dsimp only [ε_eff]; nlinarith [B0.B11.hε_c_pos kF, B0.B11.hε_c_le kF]
      have hbd := close2CornerEmbedUnit_scaled_bounds true hε_pos hε_le
        (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have hεz_Q : ε_eff • z ∈ DiffTop.ModelWhitneyQuarter :=
        ⟨mul_nonneg hε_pos.le hzQ.1, by change ε_eff * z 1 = 0; rw [hzQ.2.1, mul_zero],
         mul_nonneg hε_pos.le hzQ.2.2.1, by change ε_eff * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
      set w := close2CornerEmbedUnit true (ε_eff • z)
      have hw_lens : w ∈ parabLens4D := (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mpr hεz_Q
      have hr_lt_ε : B0.col.r_e (B0.hcol_D ▸ kF) < ε_eff / 16 := by
        have h1 := B0.hcol_r_e_lt_cor kF
        rw [B0.hε_c_eq kF] at h1
        dsimp only [ε_eff]; nlinarith [B0.B11.hε_c_pos kF]
      have hw_not_th : w ∉ Metric.thickening (B0.col.r_e (B0.hcol_D ▸ kF)) parabLensBdry4D :=
        Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true hε_pos (by linarith) (by linarith : B0.col.r_e (B0.hcol_D ▸ kF) < ε_eff / 8))
          ⟨ε_eff • z, ⟨z, hztub, rfl⟩, rfl⟩
      let p : Euc 2 := WithLp.toLp 2 ![w 1, w 2]
      have hw_lift : swarmW04LensLift p = w := by
        ext j; fin_cases j <;> simp [p, swarmW04LensLift, hw_lens.1, hw_lens.2.1]
      have hp_not_th : p ∉ Metric.thickening (B0.col.r_e (B0.hcol_D ▸ kF)) parabLensBdry2D := fun h =>
        hw_not_th (hw_lift ▸ (swarmW04H2_lensLift_mem_thickening_bdry_iff p).mpr h)
      have hp_int : p ∈ parabLensInt2D := by
        by_contra hni
        have hpB : p ∈ parabLensBdry2D := by
          refine ⟨hw_lens.2.2.1, ?_⟩
          by_contra hnot; push Not at hnot
          have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hw_lens.2.2.2.1 (Ne.symm hnot.1)
          have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hw_lens.2.2.2.2 hnot.2
          have h0 : |p 0| < 1 := by
            have : p 0 ^ 2 < 1 := by linarith
            rw [← sq_abs] at this; nlinarith [abs_nonneg (p 0)]
          exact hni ⟨h0, h1, h2⟩
        exact hp_not_th (Metric.self_subset_thickening (B0.col.hr_e_pos _) parabLensBdry2D hpB)
      obtain ⟨u, hu_open, hu_eq⟩ := swarmW04H2_coreParam_surj_away_from_bdry
        (B0.col.hr_e_pos _) (B0.col.hr_e_le _) hp_int hp_not_th
      let uC : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu_open⟩
      have hD0_u : (B0.D₀ kF).core uC = C0.chart.scaledEmbed z := by
        rw [B0.D₀_core_eq kF uC, hu_eq]
        change (B0.B11.F.W kF).Ψ_W (swarmW04LensLift p) = C0.chart.scaledEmbed z
        rw [hw_lift, hEmbed z]
        have hsz_Q : s_fac • z ∈ DiffTop.ModelWhitneyQuarter :=
          ⟨mul_nonneg hs_pos.le hzQ.1, by change s_fac * z 1 = 0; rw [hzQ.2.1, mul_zero],
           mul_nonneg hs_pos.le hzQ.2.2.1, by change s_fac * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
        have h1 := B0.B11.corner_whitneyQuarter_eq kF (s_fac • z) (hz_sm4 z hz4) hsz_Q
        rw [smul_smul, mul_comm (B0.B11.ε_c kF) s_fac] at h1
        exact h1.symm
      have hp_not_sub : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) uC.1 ∉
          lensInnerMap (B0.B11.ε_lens kF) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens kF ^ 2 / 2) := by
        intro hmem
        have hcl : p ∈ lensInnerMap (B0.B11.ε_lens kF) '' Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens kF ^ 2 / 8) :=
          hu_eq ▸ Set.image_mono (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by nlinarith [B0.B11.hε_lens_pos kF]))) hmem
        have himg : C0.chart.scaledEmbed z ∈ (B0.B11.cornerChart kF).chart.imgBall :=
          B0.slip_imgBall_sub_B11_img kF (hImg_sub_slip (C0.chart.scaledEmbed_subset_imgBall C0.scale_four.le ⟨z, hz4, rfl⟩))
        exact Set.disjoint_left.mp (B0.B11.corner_disj_own_subLens kF) himg
          (hD0_u ▸ B0.D₀_core_eq kF uC ▸ hu_eq ▸ ⟨p, hcl, rfl⟩)
      exact ⟨uC, (hWd_out kF uC hp_not_sub).trans hD0_u⟩

private lemma swarmW14_private_hit_room_aux
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B0 : SwarmW14PreCleanBundle η_fill P A)
    (Wd : ∀ k : B0.col.D.κ, CInfFramedDisc (B0.col.b_W k))
    (hWd_band : ∀ (k : B0.B11.F.D.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (Wd (B0.hcol_D ▸ k)).framing p = (B0.D₀ k).framing p)
    (hWd_slip_out : ∀ (k m : B0.B11.F.D.κ) (y : ClosedD2),
      (Wd (B0.hcol_D ▸ k)).core y ∈ (B0.slipChart m).chart.imgBall →
        m = k ∧ (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y)
    (kF : B0.B11.F.D.κ)
    (C0 : SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (B0.B11.F.D.pair kF).firstDisc).core)
      (Set.range (A.F (B0.B11.F.D.pair kF).secondDisc).core)
      ((A.F (B0.B11.F.D.pair kF).firstDisc).core ((B0.B11.F.D.pair kF).firstPoint true)))
    (s_fac : ℝ) (hs_pos : 0 < s_fac) (hs_le : s_fac ≤ 1 / 4)
    (hs_ge_cor : (1 / 8 : ℝ) * B0.s_c kF ≤ s_fac)
    (hImg_sub_slip : C0.chart.imgBall ⊆ (B0.slipChart kF).chart.imgBall)
    (x : ClosedD2)
    (hx' : (Wd (B0.hcol_D ▸ kF)).core x = C0.chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0)))
    (hpb_x : swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) x.1) =
      close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • DiffTop.cliffordParam 1 (0, 0))) :
    0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 := by
  let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
  have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
    simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
  have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
  have hbd := close2CornerEmbedUnit_scaled_bounds true
    (mul_pos hs_pos (B0.B11.hε_c_pos kF))
    (by nlinarith [hs_pos, hs_le, B0.B11.hε_c_pos kF, B0.B11.hε_c_le kF])
    (Metric.closedBall_subset_closedBall (by norm_num) hz₀4)
  refine ⟨?_, ?_⟩
  · refine norm_pos_iff.mpr fun h0 => ?_
    have hc0 : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) 0 = 0 :=
      swarmW04H2_coreParam_zero (B0.col.hr_e_pos _) (B0.col.hr_e_le _)
    rw [h0, hc0] at hpb_x
    have h1 := congrArg (fun v : Euc4 => |v 1|) hpb_x
    change |(0 : ℝ)| = |close2CornerEmbedUnit true ((s_fac * B0.B11.ε_c kF) • z₀) 1| at h1
    rw [abs_zero] at h1; linarith [hbd.2.2]
  · by_contra hge; push Not at hge
    have hdom_x : euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, (0 : Euc 2)) ∈ close2CollarDomain := by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 x]
      · simp
    have hband : (Wd (B0.hcol_D ▸ kF)).core x = B0.col.collarExt (B0.hcol_D ▸ kF)
        (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
      (hWd_band kF (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans
        (B0.D₀_band_eq_collarExt kF (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge)
    have hx_D0 : (B0.D₀ kF).core x = (Wd (B0.hcol_D ▸ kF)).core x :=
      (hWd_slip_out kF kF x (by
        rw [hx']
        exact hImg_sub_slip (C0.chart.scaledEmbed_subset_imgBall C0.scale_four.le ⟨z₀, hz₀4, rfl⟩))).2.symm
    have hce_th : close2CollarEmbed (B0.col.r_e (B0.hcol_D ▸ kF))
        (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) ∈
        Metric.thickening (B0.col.r_e (B0.hcol_D ▸ kF)) parabLensBdry4D :=
      close2CollarEmbed_mem_thickening (B0.col.hr_e_pos _) (B0.col.hr_e_le _) hdom_x
    have hp_th4 : swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) x.1) ∈
        Metric.thickening (B0.B11.δ_in kF) parabLensBdry4D := by
      rw [hpb_x]
      exact Metric.thickening_mono (by
        have h1 := B0.B11.hε_c_lt_δin kF
        nlinarith [hs_pos, hs_le, B0.B11.hε_c_pos kF]) _ hbd.2.1
    have hce_th4 : close2CollarEmbed (B0.col.r_e (B0.hcol_D ▸ kF))
        (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) ∈
        Metric.thickening (B0.B11.δ_in kF) parabLensBdry4D :=
      Metric.thickening_mono (by linarith [B0.hcol_r_e_lt_δin kF, B0.col.hr_e_pos (B0.hcol_D ▸ kF)]) _ hce_th
    have hce_eq : swarmW04LensLift (swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ kF)) x.1) =
        close2CollarEmbed (B0.col.r_e (B0.hcol_D ▸ kF)) (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
      B0.B11.col_tw_inj kF hp_th4 hce_th4 (by
        dsimp only
        rw [← B0.B11.col_W_eq_topTwist kF _ hp_th4, ← B0.B11.col_W_eq_topTwist kF _ hce_th4]
        exact (B0.D₀_core_eq kF x).symm.trans (hx_D0.trans (hband.trans
          (B0.hcol_collarExt_eq_W kF _ hdom_x))))
    have hlt_c := B0.hcol_r_e_lt_cor kF
    rw [B0.hε_c_eq kF] at hlt_c
    have hdisj := close2CornerEmbedUnit_tubNhd_disjoint_thickening true
      (mul_pos hs_pos (B0.B11.hε_c_pos kF))
      (by nlinarith [hs_pos, hs_le, B0.B11.hε_c_pos kF, B0.B11.hε_c_le kF])
      (by nlinarith [B0.col.hr_e_pos (B0.hcol_D ▸ kF), B0.B11.hε_c_pos kF] :
        B0.col.r_e (B0.hcol_D ▸ kF) < (s_fac * B0.B11.ε_c kF) / 8)
    exact Set.disjoint_left.mp hdisj ⟨_, ⟨z₀, hz₀_tub, rfl⟩, rfl⟩ (hpb_x ▸ hce_eq.symm ▸ hce_th)

private lemma swarmW14_exists_cliffordPkg_of_thinF
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (B0 : SwarmW14PreCleanBundle η_fill P A)
    (Wd : ∀ k : B0.col.D.κ, CInfFramedDisc (B0.col.b_W k))
    (hWd_small : ∀ k : B0.col.D.κ, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing))
    (hWd_lf : LocallyFinite fun k => Set.range (Wd k).framing)
    (hWd_bij : ∀ (k : B0.col.D.κ) (p : StandardHandle),
      Function.Bijective (fderiv ℝ (chartAt Euc4 ((Wd k).extMap (handleToEuc4 p)) ∘ (Wd k).extMap) (handleToEuc4 p)))
    (hWd_out : ∀ (k : B0.B11.F.D.κ) (y : ClosedD2),
      swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ k)) y.1 ∉
        lensInnerMap (B0.B11.ε_lens k) '' Metric.ball (0 : Euc 2) (1 - B0.B11.ε_lens k ^ 2 / 2) →
      (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y)
    (hWd_slip_out : ∀ (k m : B0.B11.F.D.κ) (y : ClosedD2),
      (Wd (B0.hcol_D ▸ k)).core y ∈ (B0.slipChart m).chart.imgBall →
        m = k ∧ (Wd (B0.hcol_D ▸ k)).core y = (B0.D₀ k).core y)
    (hWd_dp_open : ∀ (k : B0.col.D.κ) (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      x.1 ∈ OpenD2 ∧ y.1 ∈ OpenD2)
    (hWd_dp_fin : ∀ k : B0.col.D.κ, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite) :
    let S := swarmW04H_thinF_buildStage3 B0.col B0.R Wd hWd_small hWd_lf hWd_bij hWd_dp_open hWd_dp_fin
    let toF : S.κ → B0.B11.F.D.κ := fun k => B0.hcol_D ▸ k
    ∃ (pkg : SwarmW07CliffordPackage S (fun _ => true))
      (slipCh : ∀ k : S.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
        (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
        (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
        ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint true))),
      (∀ k, (pkg.CC.chart k).chart = (B0.cornerChart (toF k)).chart) ∧
      (∀ k, (slipCh k).chart = (B0.slipChart (toF k)).chart) ∧
      (∀ k, Set.range (S.whitney k).core ∩ (slipCh k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (slipCh k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1)) ∧
      (∀ k l, k ≠ l → Disjoint (slipCh k).chart.imgBall (Set.range (S.whitney l).core)) ∧
      (∀ k, (pkg.lift k).model.toThickened.thickening ⊆ (pkg.CC.chart k).chart.imgBall) ∧
      (∀ k, Set.range (pkg.lift k).punctureCap.disc.framing ⊆ (pkg.CC.chart k).chart.imgBall) := by
  classical
  intro S toF
  let F := B0.B11.F
  have hF'_core : ∀ i : ι, (S.F' i).core = (A.F i).core := B0.R.core_eq
  have hObs_eq : stage3WhitneyObstacle P S.F' = stage3WhitneyObstacle P A.F := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp only [mem_iUnion, mem_range, hF'_core]
  have hG'_eq : ∀ i : ι, S.G' i = A.G i := fun i => congrFun B0.R.G_eq i
  have hS_col_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (B0.col.outerCollar k).collarMap := fun _ => rfl
  have htoF_inj : Function.Injective toF := fun a b h => swarmW14_cast_D_fwd_inj B0.hcol_D h
  have htoF_inv : ∀ k : S.κ, (B0.hcol_D ▸ toF k : B0.col.D.κ) = k := fun k => swarmW14_cast_D_bwd_fwd B0.hcol_D k
  have hpair_fst : ∀ k : S.κ, (S.whitneyPair k).firstDisc = (F.D.pair (toF k)).firstDisc :=
    fun k => (swarmW14_cast_D_pair B0.hcol_D k).1
  have hpair_snd : ∀ k : S.κ, (S.whitneyPair k).secondDisc = (F.D.pair (toF k)).secondDisc :=
    fun k => (swarmW14_cast_D_pair B0.hcol_D k).2.1
  have hpair_pt : ∀ k : S.κ, (S.whitneyPair k).firstPoint true = (F.D.pair (toF k)).firstPoint true :=
    fun k => (swarmW14_cast_D_pair B0.hcol_D k).2.2
  have hCor := fun k : S.κ => swarmW14_scaledChart_props B0 Wd hWd_out hWd_slip_out (toF k)
    (B0.cornerChart (toF k)) ((1 / 8 : ℝ) * B0.s_c (toF k))
    (mul_pos (by norm_num) (B0.hs_c_pos (toF k))) (by linarith [B0.hs_c_le (toF k)]) le_rfl
    (B0.corner_scaledEmbed_eq (toF k)) (B0.corner_imgBall_sub_slip (toF k))
  have hSlip := fun k : S.κ => swarmW14_scaledChart_props B0 Wd hWd_out hWd_slip_out (toF k)
    (B0.slipChart (toF k)) ((7 / 4 : ℝ) * B0.s_c (toF k)) (by linarith [B0.hs_c_pos (toF k)])
    (by linarith [B0.hs_c_le (toF k)]) (by linarith [B0.hs_c_pos (toF k)])
    (B0.slip_scaledEmbed_eq (toF k)) subset_rfl
  let mkChart : ∀ (k : S.κ), SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (A.F (F.D.pair (toF k)).firstDisc).core)
      (Set.range (A.F (F.D.pair (toF k)).secondDisc).core)
      ((A.F (F.D.pair (toF k)).firstDisc).core ((F.D.pair (toF k)).firstPoint true)) →
      SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
        (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
        (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
        ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint true)) := fun k C0 =>
    swarmW14CastTransverseChart
      (by rw [hpair_fst k, hF'_core])
      (by rw [hpair_snd k, hF'_core])
      (by rw [hpair_fst k, hpair_pt k, hF'_core]) C0
  let CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) (fun _ => true) := {
    chart := fun k => mkChart k (B0.cornerChart (toF k))
    clean := fun k z hz hobs => by
      rw [swarmW14_castTransverseChart_chart, hObs_eq] at hobs; exact (hCor k).1 z hz hobs
    planeA := fun k z hz hA => by
      rw [swarmW14_castTransverseChart_chart, hF'_core, hpair_fst k]; exact (hCor k).2.1 z hz hA
    planeB := fun k z hz hB => by
      rw [swarmW14_castTransverseChart_chart, hF'_core, hpair_snd k]; exact (hCor k).2.2.1 z hz hB
    avoids_K_bdy := fun k => by
      rw [swarmW14_castTransverseChart_chart]
      exact (F.N_avoid (toF k)).mono
        ((B0.corner_imgBall_sub_slip (toF k)).trans ((B0.slip_imgBall_sub_B11_img (toF k)).trans
          ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset)))
        Set.subset_union_left
    no_other_dp := fun k z hz hzne i j x y hne hx => by
      rw [swarmW14_castTransverseChart_chart, hF'_core] at hx ⊢; exact (hCor k).2.2.2.1 z hz hzne i j x y hne hx
    avoids_G := fun k i => by
      rw [swarmW14_castTransverseChart_chart, hG'_eq i]
      exact (F.N_avoid (toF k)).mono
        ((B0.corner_imgBall_sub_slip (toF k)).trans ((B0.slip_imgBall_sub_B11_img (toF k)).trans
          ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset)))
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    pairwise_disjoint := fun k l hkl => by
      dsimp only [Function.onFun]; rw [swarmW14_castTransverseChart_chart, swarmW14_castTransverseChart_chart]
      exact (F.N_pw (fun h => hkl (htoF_inj h))).mono
        ((B0.corner_imgBall_sub_slip (toF k)).trans ((B0.slip_imgBall_sub_B11_img (toF k)).trans
          ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset)))
        ((B0.corner_imgBall_sub_slip (toF l)).trans ((B0.slip_imgBall_sub_B11_img (toF l)).trans
          ((B0.B11.corner_imgBall_sub_N (toF l)).trans interior_subset)))
    locally_finite := (F.N_lf.comp_injective htoF_inj).subset fun k => by
      rw [swarmW14_castTransverseChart_chart]
      exact (B0.corner_imgBall_sub_slip (toF k)).trans ((B0.slip_imgBall_sub_B11_img (toF k)).trans
        ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset))
  }
  have hCC_chart : ∀ k, (CC.chart k).chart = (B0.cornerChart (toF k)).chart := fun k =>
    swarmW14_castTransverseChart_chart _ _ _ _
  let slipCh : ∀ k : S.κ, SmoothTransverseChart r (stage4PieceRadius_A3 η_fill) K
      (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
      (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
      ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint true)) :=
    fun k => mkChart k (B0.slipChart (toF k))
  have hSlip_chart : ∀ k, (slipCh k).chart = (B0.slipChart (toF k)).chart := fun k =>
    swarmW14_castTransverseChart_chart _ _ _ _
  have hQNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
    fun k => by rw [hCC_chart k]; have h1 := (hCor k).2.2.2.2.2; rwa [htoF_inv k] at h1
  have hSlip_QNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (slipCh k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (slipCh k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
    fun k => by rw [hSlip_chart k]; have h1 := (hSlip k).2.2.2.2.2; rwa [htoF_inv k] at h1
  have hFor_slip_disj : ∀ k l : S.κ, k ≠ l →
      Disjoint (slipCh k).chart.imgBall (Set.range (S.whitney l).core) := fun k l hkl => by
    rw [hSlip_chart k, Set.disjoint_left]
    rintro _ himg ⟨y, rfl⟩
    have h1 := (hWd_slip_out (toF l) (toF k) y (by rw [htoF_inv l]; exact himg)).1
    exact hkl (htoF_inj h1)
  have hball2_cl4 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hQNF_for2 : ∀ k l : S.κ, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2) (Set.range (S.whitney l).core) :=
    fun k l hkl => (hFor_slip_disj k l hkl).mono_left (by
      rw [hCC_chart k, hSlip_chart k]
      exact (Set.image_mono hball2_cl4).trans
        (((B0.cornerChart (toF k)).chart.scaledEmbed_subset_imgBall (B0.cornerChart (toF k)).scale_four.le).trans
          (B0.corner_imgBall_sub_slip (toF k))))
  have hTub_disj_col : ∀ k l : S.κ,
      Disjoint ((CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (S.outerCollar l).collarMap) := fun k l => by
    rw [hCC_chart k, hS_col_eq l]
    have h1 := (B0.hcol_disj_corner_models (toF k) (toF l)).mono_left
      (Set.image_mono (Set.subset_union_left.trans Set.subset_union_left))
    rwa [htoF_inv l] at h1
  let L : ∀ k : S.κ, SwarmLiftedCliffordModel (CC.chart k).chart (swarmW05_K_subset_obstacle S) :=
    fun k => CC.cliffordModel k
  let q : S.κ → M := fun k => (CC.chart k).chart.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))
  have hbody_hit : ∀ k : S.κ,
      (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core = {q k} := by
    intro k
    have hcore_tub : (L k).model.toThickened.coreSurface ⊆
        (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
      (L k).model.toThickened.coreSurface_subset.trans (L k).body_in_tubNhd
    have htub_cl4 : DiffTop.cliffordTubularNhd 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
      close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall
    rw [← (L k).body_core_inter_whitney]; ext y; constructor
    · rintro ⟨hyC, hyW⟩
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hcore_tub hyC⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨hyC, ⟨z, ⟨hzQ, htub_cl4 hztub⟩, rfl⟩⟩
    · rintro ⟨hyC, ⟨z, ⟨hzQ, hz4⟩, rfl⟩⟩
      obtain ⟨z', hz'tub, hz'eq⟩ := hcore_tub hyC
      have hzz' : z = z' := (CC.chart k).chart.scaledEmbed_injOn (CC.chart k).scale_four.le
        hz4 (htub_cl4 hz'tub) hz'eq.symm
      have hmem : (CC.chart k).chart.scaledEmbed z ∈
          (CC.chart k).chart.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
        ⟨z, ⟨hzQ, hzz' ▸ hz'tub⟩, rfl⟩
      rw [← hQNF_tub k] at hmem; exact ⟨hyC, hmem.1⟩
  have hq_mem (k : S.κ) : q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hq_not_bdy (k : S.κ) : q k ∉ Set.range (S.b_W k).map := by
    rintro ⟨p, hp⟩
    exact Set.disjoint_left.mp (hTub_disj_col k k)
      ((L k).body_in_tubNhd ((L k).model.toThickened.coreSurface_subset (hq_mem k).1))
      ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  refine ⟨{
    CC := CC
    clifford := fun k => swarmW07CliffordData (CC.chart k).chart (CC.chart k).scale_four
    clifford_torus := fun _ => rfl
    clifford_tubNhd := fun _ => rfl
    clifford_capA := fun _ => rfl
    clifford_capB := fun _ => rfl
    lift := L
    lift_eq_canonical := fun _ => rfl
    q := q
    q_eq := fun _ => rfl
    q_core := fun k => (hq_mem k).2
    q_clean := fun k l hkl => Set.disjoint_left.mp
      ((hQNF_for2 k l hkl).mono_left (L k).body_in_ball2)
      ((L k).model.toThickened.coreSurface_subset (hq_mem k).1)
    body_hit := hbody_hit
    body_off_diag := fun k l hkl =>
      (hQNF_for2 k l hkl).mono_left ((L k).model.toThickened.coreSurface_subset.trans (L k).body_in_ball2)
    body_foreign_whitney_clear := fun k l hkl => (hQNF_for2 k l hkl).mono_left (L k).body_in_ball2
    body_own_whitney_model := fun k => by
      rintro y ⟨hyW, hyBP⟩
      have hytub : y ∈ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
        hyBP.elim (fun h => (L k).body_in_tubNhd h) (fun h => (L k).puncture_in_tubNhd h)
      have hmem : y ∈ Set.range (S.whitney k).core ∩
          (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 := ⟨hyW, hytub⟩
      rw [hQNF_tub k] at hmem
      obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
      exact ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
    body_transverse := fun k => by
      obtain ⟨x, hx, htr⟩ := swarmW14_body_transverse_of_tubNhdNormalForm S
        (CC.chart k).chart (CC.chart k).scale_four k (hQNF_tub k) (hq_not_bdy k)
      exact ⟨x, hx, rfl, htr⟩
    body_pw := fun k l hkl => (CC.pairwise_disjoint hkl).mono (hbody_sub_img k) (hbody_sub_img l)
    puncture_avoids_whitney := fun k => by
      rw [Set.disjoint_iUnion_right]; intro l
      by_cases hlk : l = k
      · subst hlk; rw [Set.disjoint_left]; intro y hyP hyW
        have hmem : y ∈ Set.range (S.whitney l).core ∩
            (CC.chart l).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 :=
          ⟨hyW, (L l).puncture_in_tubNhd hyP⟩
        rw [hQNF_tub l] at hmem
        obtain ⟨z, ⟨hzQ, hztub⟩, rfl⟩ := hmem
        exact Set.disjoint_left.mp (L l).puncture_disjoint_whitney hyP
          ⟨z, ⟨hzQ, Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)⟩, rfl⟩
      · exact (hQNF_for2 k l (Ne.symm hlk)).mono_left (L k).puncture_in_ball2
    puncture_foreign_clear := fun k l hkl =>
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k) (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).body_in_tubNhd
    puncture_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).puncture_in_tubNhd
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k
  }, slipCh, hCC_chart, hSlip_chart, hSlip_QNF_tub, hFor_slip_disj, hbody_sub_img, hpunc_sub_img⟩

set_option maxHeartbeats 800000 in
/-- **Unconditional Existence of `SwarmW14FineStage3Bundle η_fill P A`**. -/
theorem swarmW14_exists_fineStage3Bundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW14FineStage3Bundle η_fill P A) := by
  classical
  obtain ⟨B0⟩ := swarmW14_exists_preCleanBundle η_fill P A
  let F := B0.B11.F
  obtain ⟨Wd, hWd_fine, hWd_lf, hWd_bij, hWd_band, hWd_out, hWd_slip_out, hWd_col_out,
      hWd_band_out, hWd_dp_open, hWd_dp_fin, hWd_tr, hWd_no3⟩ :=
    swarmW14_exists_crossGeneric_whitney_family B0
  have hWd_small : ∀ k : B0.col.D.κ,
      HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing) :=
    fun k x hx y hy => lt_of_lt_of_le (hWd_fine k x hx y hy) (swarmW14_fine_le_self (stage4PieceRadius_A3 η_fill) (r x))
  let S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    swarmW04H_thinF_buildStage3 B0.col B0.R Wd hWd_small hWd_lf hWd_bij hWd_dp_open hWd_dp_fin
  obtain ⟨⟨pushTubes⟩, charts⟩ :=
    swarmW04H_thinF_buildStage3_charts_and_pushTubes B0.col B0.R Wd hWd_small hWd_lf hWd_bij hWd_dp_open hWd_dp_fin
  obtain ⟨pkg, slipCh, hCC_chart, hSlip_chart, hSlip_QNF_tub, hFor_slip_disj, hbody_sub_img, hpunc_sub_img⟩ :=
    swarmW14_exists_cliffordPkg_of_thinF B0 Wd hWd_small hWd_lf hWd_bij hWd_out hWd_slip_out hWd_dp_open hWd_dp_fin
  have hF'_core : ∀ i : ι, (S.F' i).core = (A.F i).core := B0.R.core_eq
  have hObs_eq : stage3WhitneyObstacle P S.F' = stage3WhitneyObstacle P A.F := by
    unfold stage3WhitneyObstacle; congr 1; ext y; simp only [mem_iUnion, mem_range, hF'_core]
  have hF'_coreMap : ∀ i : ι, discCoreMap4D (S.F' i) = discCoreMap4D (A.F i) := B0.R.coreMap_eq
  have hG'_eq : ∀ i : ι, S.G' i = A.G i := fun i => congrFun B0.R.G_eq i
  have hS_col_eq : ∀ k : S.κ, (S.outerCollar k).collarMap = (B0.col.outerCollar k).collarMap := fun _ => rfl
  let toF : S.κ → F.D.κ := fun k => B0.hcol_D ▸ k
  have htoF_inj : Function.Injective toF := fun a b h => swarmW14_cast_D_fwd_inj B0.hcol_D h
  have htoF_inv : ∀ k : S.κ, (B0.hcol_D ▸ toF k : B0.col.D.κ) = k := fun k => swarmW14_cast_D_bwd_fwd B0.hcol_D k
  have hpair_fst : ∀ k : S.κ, (S.whitneyPair k).firstDisc = (F.D.pair (toF k)).firstDisc :=
    fun k => (swarmW14_cast_D_pair B0.hcol_D k).1
  have hpair_snd : ∀ k : S.κ, (S.whitneyPair k).secondDisc = (F.D.pair (toF k)).secondDisc :=
    fun k => (swarmW14_cast_D_pair B0.hcol_D k).2.1
  have hCor := fun k : S.κ => swarmW14_scaledChart_props B0 Wd hWd_out hWd_slip_out (toF k)
    (B0.cornerChart (toF k)) ((1 / 8 : ℝ) * B0.s_c (toF k))
    (mul_pos (by norm_num) (B0.hs_c_pos (toF k))) (by linarith [B0.hs_c_le (toF k)]) le_rfl
    (B0.corner_scaledEmbed_eq (toF k)) (B0.corner_imgBall_sub_slip (toF k))
  have hSlip := fun k : S.κ => swarmW14_scaledChart_props B0 Wd hWd_out hWd_slip_out (toF k)
    (B0.slipChart (toF k)) ((7 / 4 : ℝ) * B0.s_c (toF k)) (by linarith [B0.hs_c_pos (toF k)])
    (by linarith [B0.hs_c_le (toF k)]) (by linarith [B0.hs_c_pos (toF k)])
    (B0.slip_scaledEmbed_eq (toF k)) subset_rfl
  have hball2_cl4 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hQNF_for2 : ∀ k l : S.κ, k ≠ l →
      Disjoint ((pkg.CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2) (Set.range (S.whitney l).core) :=
    fun k l hkl => (hFor_slip_disj k l hkl).mono_left (by
      rw [hCC_chart k, hSlip_chart k]
      exact (Set.image_mono hball2_cl4).trans
        (((B0.cornerChart (toF k)).chart.scaledEmbed_subset_imgBall (B0.cornerChart (toF k)).scale_four.le).trans
          (B0.corner_imgBall_sub_slip (toF k))))
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  have hS_band : ∀ (k : S.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (S.whitney k).framing p = (B0.D₀ (toF k)).framing p := fun k p hp => by
    have h1 := hWd_band (toF k) p hp; rw [htoF_inv k] at h1; exact h1
  -- Verify `Z_fill`, `meridianA/B`, and `slipChart` clearances directly on `S` and `pkg`:
  have hZfill_disj : Disjoint B0.B11.CF.Z_fill pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]
    intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [hObs_eq] at hStage
      exact Set.disjoint_left.mp B0.B11.CF.disjoint_Z_fill_obs hyZ hStage
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      have hk_col : y ∈ Set.range (B0.col.outerCollar (B0.hcol_D ▸ toF k)).collarMap := by
        rw [htoF_inv k]; exact Set.image_subset_range _ _ hk
      exact Set.disjoint_left.mp (B0.hcol_disj_Z_fill (toF k)) hk_col hyZ
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk_img : y ∈ (B0.B11.cornerChart (toF k)).chart.imgBall := by
        have h1 : y ∈ (pkg.CC.chart k).chart.imgBall := hk.elim (fun h => hbody_sub_img k h) (fun h => hpunc_sub_img k h)
        rw [hCC_chart k] at h1
        exact B0.slip_imgBall_sub_B11_img (toF k) (B0.corner_imgBall_sub_slip (toF k) h1)
      exact Set.disjoint_left.mp (B0.B11.corner_disj_Z_fill (toF k)) hk_img hyZ
  have hmerA_rng : ∀ k : S.κ,
      Set.range (pkg.lift k).meridianA.framing =
        (B0.cornerChart (toF k)).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing := fun k => by
    have hL : ∀ p : StandardHandle,
        (pkg.lift k).meridianA.framing p = (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianA.framing p) := fun p => by
      rw [pkg.lift_eq_canonical k]; rfl
    ext y; rw [← hCC_chart k]; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (hL p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hL p⟩
  have hmerB_rng : ∀ k : S.κ,
      Set.range (pkg.lift k).meridianB.framing =
        (B0.cornerChart (toF k)).chart.scaledEmbed '' Set.range swarmModelMeridianB.framing := fun k => by
    have hL : ∀ p : StandardHandle,
        (pkg.lift k).meridianB.framing p = (pkg.CC.chart k).chart.scaledEmbed (swarmModelMeridianB.framing p) := fun p => by
      rw [pkg.lift_eq_canonical k]; rfl
    ext y; rw [← hCC_chart k]; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (hL p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, hL p⟩
  have hmerA_disj_W : ∀ k l : S.κ,
      Disjoint (Set.range (pkg.lift k).meridianA.framing) (Set.range (S.whitney l).core) := by
    intro k l; rw [hmerA_rng k]
    by_cases hkl : k = l
    · subst hkl; rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
      have hQ := ((hCor k).2.2.2.2.1 x _ (hball2_cl4 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩))
        (by rw [htoF_inv k]; exact hx)).2
      linarith [(swarmModelMeridianA_framing_pos p).2, hQ.2.2.2]
    · exact (hQNF_for2 k l hkl).mono_left (by
        rw [hCC_chart k]; exact Set.image_mono swarmModelMeridianA_framing_subset_ball2)
  have hmerB_disj_W : ∀ k l : S.κ,
      Disjoint (Set.range (pkg.lift k).meridianB.framing) (Set.range (S.whitney l).core) := by
    intro k l; rw [hmerB_rng k]
    by_cases hkl : k = l
    · subst hkl; rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
      have hQ := ((hCor k).2.2.2.2.1 x _ (hball2_cl4 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))
        (by rw [htoF_inv k]; exact hx)).2
      linarith [(swarmModelMeridianB_framing_pos p).2, hQ.2.1]
    · exact (hQNF_for2 k l hkl).mono_left (by
        rw [hCC_chart k]; exact Set.image_mono swarmModelMeridianB_framing_subset_ball2)
  let S3 : SwarmW09Stage3Package η_fill P := {
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := swarmW14CastExcision hObs_eq.symm B0.excision
    collarDomain := fun _ => close2CollarDomain
    collarExt := B0.col.collarExt
    collarDomain_open := fun _ => isOpen_close2CollarDomain
    collarDomain_contains := fun _ p => outerCollarAnnulus_mem_close2CollarDomain p
    collarExt_smooth := B0.col.collarExt_smooth
    collarExt_regular := B0.col.collarExt_regular
    collarExt_eq := fun k p => by rw [hS_col_eq k]; exact B0.col.collarExt_eq k p
    inner_match := fun k p hp => by
      rw [hS_col_eq k, hS_band k (preparedInnerHandle p hp) (by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp' : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith)]
      have h1 := B0.D₀_inner_match (toF k) p hp
      rwa [htoF_inv k] at h1
    central_core_clear := fun k x hx hmem => by
      obtain ⟨p, hp, hEq⟩ := hmem
      have hcol_mem : (Wd (B0.hcol_D ▸ toF k)).core x ∈ Set.range (B0.col.outerCollar (B0.hcol_D ▸ toF k)).collarMap := by
        rw [htoF_inv k]; exact ⟨p, hEq⟩
      have hD0_eq : (B0.D₀ (toF k)).core x = B0.col.collarExt (B0.hcol_D ▸ toF k) (handleToEuc4 p.1) := by
        rw [← (hWd_col_out (toF k) (toF k) x hcol_mem).2, htoF_inv k, B0.col.collarExt_eq k p]
        exact hEq.symm
      have hnot_sub : (B0.D₀ (toF k)).core x ∉ (F.W (toF k)).wCore ''
          (lensInnerMap (B0.B11.ε_lens (toF k)) '' Metric.closedBall (0 : Euc 2) (1 + B0.B11.ε_lens (toF k) ^ 2 / 8)) := by
        rw [hD0_eq, B0.col.collarExt_eq]
        exact Set.disjoint_left.mp (B0.hcol_disj_own_subLens (toF k)) ⟨p, rfl⟩
      have hsm := (swarmW14_D0_core_eq_collar_pullback B0 (toF k) x _ (outerCollarAnnulus_mem_close2CollarDomain p)
        hnot_sub hD0_eq).2
      rw [euc4ToEuc2Prod_handleToEuc4] at hsm
      have hn := congrArg norm hsm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
      have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp
      linarith
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ hmem
      have h1 := (hWd_col_out (toF k) (toF l) x (by rw [htoF_inv k, htoF_inv l]; exact hmem)).1
      exact hkl (htoF_inj h1).symm
    bandStart := fun _ => 7 / 16
    bandStart_pos := fun _ => by norm_num
    bandStart_lt_half := fun _ => by norm_num
    band_regular_injective := fun k p q hp hq hne0 hEq => by
      rcases hp with hp0 | hpb <;> rcases hq with hq0 | hqb
      · exfalso; exact hne0.elim (fun h => h hp0) (fun h => h hq0)
      · rw [hS_band k q hqb] at hEq
        have hp_core : (S.whitney k).framing p = (S.whitney k).core p.1 :=
          congrArg (S.whitney k).framing (Prod.ext rfl (Subtype.ext hp0))
        rw [hp_core] at hEq
        have hp_D0 : (B0.D₀ (toF k)).core p.1 = (B0.D₀ (toF k)).framing q := by
          have h1 := hWd_band_out (toF k) p.1 (by rw [htoF_inv k]; exact hEq.symm ▸ ⟨q, hqb, rfl⟩)
          rw [htoF_inv k] at h1; exact h1.symm.trans hEq
        have hcol_q : (B0.D₀ (toF k)).core p.1 =
            B0.col.collarExt (B0.hcol_D ▸ toF k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • q.1.1, q.2.1)) :=
          hp_D0.trans (B0.D₀_band_eq_collarExt (toF k) q hqb)
        obtain ⟨hv0, hsm⟩ := swarmW14_D0_core_eq_collar_pullback B0 (toF k) p.1 _
          (hband_dom_of q hqb) (hp_D0 ▸ B0.D₀_band_disj_own_subLens (toF k) q hqb) hcol_q
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm))
          (Subtype.ext (hp0.trans hv0.symm))
      · rw [hS_band k p hpb] at hEq
        have hq_core : (S.whitney k).framing q = (S.whitney k).core q.1 :=
          congrArg (S.whitney k).framing (Prod.ext rfl (Subtype.ext hq0))
        rw [hq_core] at hEq
        have hq_D0 : (B0.D₀ (toF k)).core q.1 = (B0.D₀ (toF k)).framing p := by
          have h1 := hWd_band_out (toF k) q.1 (by rw [htoF_inv k]; exact hEq ▸ ⟨p, hpb, rfl⟩)
          rw [htoF_inv k] at h1; exact h1.symm.trans hEq.symm
        have hcol_p : (B0.D₀ (toF k)).core q.1 =
            B0.col.collarExt (B0.hcol_D ▸ toF k) (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) :=
          hq_D0.trans (B0.D₀_band_eq_collarExt (toF k) p hpb)
        obtain ⟨hv0, hsm⟩ := swarmW14_D0_core_eq_collar_pullback B0 (toF k) q.1 _
          (hband_dom_of p hpb) (hq_D0 ▸ B0.D₀_band_disj_own_subLens (toF k) p hpb) hcol_p
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm).symm)
          (Subtype.ext (hv0.trans hq0.symm))
      · rw [hS_band k p hpb, hS_band k q hqb] at hEq
        exact B0.D₀_band_inj (toF k) p q hpb hqb hEq
    band_own_clear := fun k p hpb hp1 hmem => by
      rw [hS_band k p hpb, hS_col_eq k] at hmem
      have h1 := B0.D₀_band_own_clear (toF k) p hpb hp1
      rw [htoF_inv k] at h1; exact h1 hmem
    band_foreign_clear := fun k l hkl p hpb hmem => by
      rw [hS_band k p hpb, hS_col_eq l] at hmem
      have h1 := B0.D₀_band_foreign_clear (toF k) (toF l) (fun h => hkl (htoF_inj h)) p hpb
      rw [htoF_inv l] at h1; exact h1 hmem
    whitney_transverse := hWd_tr
    whitney_no_triple := hWd_no3
    cornerSide := fun _ => true
    pkg := pkg
    private_hit_room := fun k => by
      obtain ⟨x, hx⟩ := pkg.q_core k
      let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
      have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4
          (by simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]))
      have hx' : (Wd (B0.hcol_D ▸ toF k)).core x = (B0.cornerChart (toF k)).chart.scaledEmbed z₀ := by
        rw [htoF_inv k]; exact hx.trans ((pkg.q_eq k).trans (by rw [hCC_chart k]))
      have hpb_x := ((hCor k).2.2.2.2.1 x z₀ hz₀4 hx').1
      obtain ⟨hx_pos, hx_lt⟩ := swarmW14_private_hit_room_aux B0 Wd hWd_band hWd_slip_out (toF k)
        (B0.cornerChart (toF k)) ((1 / 8 : ℝ) * B0.s_c (toF k))
        (mul_pos (by norm_num) (B0.hs_c_pos (toF k))) (by linarith [B0.hs_c_le (toF k)]) le_rfl
        (B0.corner_imgBall_sub_slip (toF k)) x hx' hpb_x
      refine ⟨x, hx, hx_pos, hx_lt, fun l y hy => ?_⟩
      by_cases hlk : l = k
      · subst hlk
        have hy' : (Wd (B0.hcol_D ▸ toF l)).core y = (B0.cornerChart (toF l)).chart.scaledEmbed z₀ := by
          rw [htoF_inv l]; exact hy.trans ((pkg.q_eq l).trans (by rw [hCC_chart l]))
        have hpb_y := ((hCor l).2.2.2.2.1 y z₀ hz₀4 hy').1
        have hcp_eq : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ toF l)) y.1 =
            swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ toF l)) x.1 := by
          have h := hpb_y.trans hpb_x.symm
          ext j; fin_cases j
          · exact congrArg (fun v : Euc4 => v 1) h
          · exact congrArg (fun v : Euc4 => v 2) h
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam (B0.col.hr_e_pos _) (B0.col.hr_e_le _) hcp_eq))
      · exfalso; exact pkg.q_clean k l (Ne.symm hlk) ⟨y, hy⟩
  }
  refine ⟨{
    B0 := B0
    S3 := S3
    hκ_eq := rfl
    hF'_core_eq := hF'_core
    hF'_coreMap_eq := hF'_coreMap
    hG'_eq := hG'_eq
    hObs_eq := hObs_eq
    hcol_eq := hS_col_eq
    hpair_fst := hpair_fst
    hpair_snd := hpair_snd
    hW_band_eq := hS_band
    hW_fine_small := hWd_fine
    hZfill_disj_bodyObs := hZfill_disj
    hmerA_disj_W := hmerA_disj_W
    hmerB_disj_W := hmerB_disj_W
    hmerA_disj_col := fun k l => by
      rw [hmerA_rng k, hS_col_eq l]
      have h1 := (B0.hcol_disj_corner_models (toF k) (toF l)).mono_left
        (Set.image_mono (Set.subset_union_right.trans Set.subset_union_left))
      rwa [htoF_inv l] at h1
    hmerB_disj_col := fun k l => by
      rw [hmerB_rng k, hS_col_eq l]
      have h1 := (B0.hcol_disj_corner_models (toF k) (toF l)).mono_left
        (Set.image_mono Set.subset_union_right)
      rwa [htoF_inv l] at h1
    slipChart := slipCh
    hslip_chart_eq := hSlip_chart
    hcorner_chart_eq := hCC_chart
    hcor_in_slip_small := fun k z => by
      rw [hCC_chart k, hSlip_chart k, B0.corner_scaledEmbed_eq (toF k) z,
        B0.slip_scaledEmbed_eq (toF k) ((1 / 14 : ℝ) • z), smul_smul]
      congr 1; ring_nf
    hslip_clean := fun k z hz hobs => by rw [hSlip_chart k, hObs_eq] at hobs; exact (hSlip k).1 z hz hobs
    hslip_planeA := fun k z hz hA => by rw [hSlip_chart k, hF'_core, hpair_fst k]; exact (hSlip k).2.1 z hz hA
    hslip_planeB := fun k z hz hB => by rw [hSlip_chart k, hF'_core, hpair_snd k]; exact (hSlip k).2.2.1 z hz hB
    hslip_no_other_dp := fun k z hz hzne i j x y hne hx => by
      rw [hSlip_chart k, hF'_core] at hx ⊢; exact (hSlip k).2.2.2.1 z hz hzne i j x y hne hx
    hslip_avoids_K_bdy := fun k => by
      rw [hSlip_chart k]
      exact (F.N_avoid (toF k)).mono
        ((B0.slip_imgBall_sub_B11_img (toF k)).trans ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset))
        Set.subset_union_left
    hslip_avoids_G := fun k i => by
      rw [hSlip_chart k, hG'_eq i]
      exact (F.N_avoid (toF k)).mono
        ((B0.slip_imgBall_sub_B11_img (toF k)).trans ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset))
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    hslip_avoids_Zfill := fun k => by
      rw [hSlip_chart k]
      exact (B0.B11.corner_disj_Z_fill (toF k)).mono_left (B0.slip_imgBall_sub_B11_img (toF k))
    hslip_pw := fun k l hkl => by
      dsimp only [Function.onFun]; rw [hSlip_chart k, hSlip_chart l]
      exact (F.N_pw (fun h => hkl (htoF_inj h))).mono
        ((B0.slip_imgBall_sub_B11_img (toF k)).trans ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset))
        ((B0.slip_imgBall_sub_B11_img (toF l)).trans ((B0.B11.corner_imgBall_sub_N (toF l)).trans interior_subset))
    hslip_lf := (F.N_lf.comp_injective htoF_inj).subset fun k => by
      rw [hSlip_chart k]
      exact (B0.slip_imgBall_sub_B11_img (toF k)).trans ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset)
    hslip_small := fun k => by
      have hsub : (slipCh k).chart.imgBall ⊆ F.N (toF k) := by
        rw [hSlip_chart k]
        exact (B0.slip_imgBall_sub_B11_img (toF k)).trans ((B0.B11.corner_imgBall_sub_N (toF k)).trans interior_subset)
      exact fun x hx y hy => lt_of_lt_of_le (F.N_small (toF k) x (hsub hx) y (hsub hy))
        (stage3WhitneyLoopRadius_le_self _ _)
    hslip_QNF_tub := hSlip_QNF_tub
    hslip_for_W_disj := hFor_slip_disj
    hslip_own_W_ball4 := fun k => by
      rintro _ ⟨⟨x, hx⟩, ⟨z, hz4, rfl⟩⟩
      rw [hSlip_chart k] at hx ⊢
      exact ⟨z, ⟨((hSlip k).2.2.2.2.1 x z hz4 (by rw [htoF_inv k]; exact hx)).2, hz4⟩, rfl⟩
    hslip_models_disj_col := fun k l => by
      rw [hSlip_chart k, hS_col_eq l]
      have h1 := B0.hcol_disj_slip_models (toF k) (toF l)
      rwa [htoF_inv l] at h1
    hslip_symShield_disj_col := fun k l => by
      rw [hSlip_chart k, hS_col_eq l]
      have h1 := B0.hcol_disj_slip_symShield (toF k) (toF l)
      rwa [htoF_inv l] at h1
    hslip_q_transverse := fun k => by
      let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
      have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
        simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
      have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
      have hq_not_bdy_s : (slipCh k).chart.scaledEmbed z₀ ∉ Set.range (S.b_W k).map := by
        rintro ⟨p, hp⟩
        rw [hSlip_chart k] at hp
        have h1 := (B0.hcol_disj_slip_models (toF k) (toF k)).mono_left
          (Set.image_mono (Set.subset_union_left.trans Set.subset_union_left))
        rw [htoF_inv k] at h1
        exact Set.disjoint_left.mp h1 ⟨z₀, hz₀_tub, rfl⟩
          ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
      obtain ⟨x, hx, htr⟩ := swarmW14_body_transverse_of_tubNhdNormalForm S
        (slipCh k).chart (slipCh k).scale_four k (hSlip_QNF_tub k) hq_not_bdy_s
      have hx' : (Wd (B0.hcol_D ▸ toF k)).core x = (B0.slipChart (toF k)).chart.scaledEmbed z₀ := by
        rw [htoF_inv k, ← hSlip_chart k]; exact hx
      have hpb_x := ((hSlip k).2.2.2.2.1 x z₀ hz₀4 hx').1
      obtain ⟨hx_pos, hx_lt⟩ := swarmW14_private_hit_room_aux B0 Wd hWd_band hWd_slip_out (toF k)
        (B0.slipChart (toF k)) ((7 / 4 : ℝ) * B0.s_c (toF k))
        (mul_pos (by norm_num) (B0.hs_c_pos (toF k))) (by linarith [B0.hs_c_le (toF k)])
        (by linarith [B0.hs_c_pos (toF k)]) subset_rfl x hx' hpb_x
      refine ⟨x, hx, hx_pos, hx_lt, htr, fun l y hy => ?_⟩
      by_cases hlk : l = k
      · subst hlk
        have hpb_x := ((hSlip l).2.2.2.2.1 x z₀ hz₀4 (by rw [htoF_inv l, ← hSlip_chart l]; exact hx)).1
        have hpb_y := ((hSlip l).2.2.2.2.1 y z₀ hz₀4 (by rw [htoF_inv l, ← hSlip_chart l]; exact hy)).1
        have hcp_eq : swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ toF l)) y.1 =
            swarmW04GCoreParam (B0.col.r_e (B0.hcol_D ▸ toF l)) x.1 := by
          have h := hpb_y.trans hpb_x.symm
          ext j; fin_cases j
          · exact congrArg (fun v : Euc4 => v 1) h
          · exact congrArg (fun v : Euc4 => v 2) h
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam (B0.col.hr_e_pos _) (B0.col.hr_e_le _) hcp_eq))
      · exfalso
        exact Set.disjoint_left.mp (hFor_slip_disj k l (Ne.symm hlk))
          ((slipCh k).chart.scaledEmbed_subset_imgBall (slipCh k).scale_four.le ⟨z₀, hz₀4, rfl⟩)
          ⟨y, hy⟩
  }⟩

end FineStage3BundleAssembly

end Poincare4DModern.Core
