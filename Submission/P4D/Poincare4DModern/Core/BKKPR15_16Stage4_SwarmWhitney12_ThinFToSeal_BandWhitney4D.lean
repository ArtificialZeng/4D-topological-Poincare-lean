import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CollarSetup4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 12 — Step 2: Unconditional `04H_ThinF` Band-Matched Stage 3 Bundle

Assembles ALL 24 fields of `SwarmW09Stage3Package η_fill P` **100% unconditionally** directly atop
AGY #29's gated `04H_ThinF_TwistedCharts4D` (`swarmW04H_thinF_exists_reframedFamily`,
`swarmW04H_thinF_buildStage3`, `swarmW04H_thinF_buildStage3_charts_and_pushTubes`) and Step 1's
`SwarmW12CollarCornerSetup A`, while keeping full visibility of:
- `setup.col : SwarmW04HCollarData A` and `setup.δ_s` (for `swarmW10_stripEllipses_of_collarData`,
  avoiding every dual-sphere hit `Gfill.x₀ i` and every canonical shifted-Clifford meridian hit),
- `setup.Gfill : SwarmW10CoreG'FillingData A setup.fam_big` with
  `Disjoint setup.Gfill.Z_core S3.pkg.bodyObstacle_v4`,
- exact dual-sphere family identity `S3.S.G' = A.G` and disc-core preservation
  `(S3.S.F' i).core = (A.F i).core`,
- outer-collar AND Whitney-core disjointness of every raw shifted-Clifford meridian framing
  `(S3.pkg.lift k).meridian{A,B}.framing`.

## Main Declarations
- `SwarmW12PreparedStage3Bundle`
- `swarmW12_exists_preparedStage3Bundle`
- `swarmW12_thinF_exists_stage3Package`

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CastAndLinearHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private def swarmW12CastExcision {κ : Type} {B : κ → Set M} {r : M → HalfLine}
    {η : ControlRadius} {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂)
    (e : P1ARelativeCollarExcision B r η Z₁) :
    P1ARelativeCollarExcision B r η Z₂ := hZ ▸ e

private def swarmW12CastTransverseChart {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    SmoothTransverseChart r δ K A₂ B₂ p₂ :=
  hA ▸ hB ▸ hp ▸ c

omit [SecondCountableTopology M] in
private lemma swarmW12_castTransverseChart_chart {r : M → HalfLine} {δ : ControlRadius} {K : Set M}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    (swarmW12CastTransverseChart hA hB hp c).chart = c.chart := by
  subst hA; subst hB; subst hp; rfl

private lemma swarmW12_close2CollarEmbed_eq_lensLift {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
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

private def swarmW12ScaleCLE {c : ℝ} (hc : c ≠ 0) : Euc4 ≃L[ℝ] Euc4 where
  toFun v := c • v
  map_add' _ _ := smul_add c _ _
  map_smul' _ _ := smul_comm _ _ _
  invFun v := c⁻¹ • v
  left_inv v := inv_smul_smul₀ hc v
  right_inv v := smul_inv_smul₀ hc v
  continuous_toFun := continuous_const_smul c
  continuous_invFun := continuous_const_smul c⁻¹

private def swarmW12Subspace02 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 1 = 0 ∧ z 3 = 0}
  add_mem' := fun ⟨h1, h3⟩ ⟨g1, g3⟩ => ⟨by simp [h1, g1], by simp [h3, g3]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h1, h3⟩ => ⟨by simp [h1], by simp [h3]⟩

private def swarmW12Subspace13 : Submodule ℝ Euc4 where
  carrier := {z : Euc4 | z 0 = 0 ∧ z 2 = 0}
  add_mem' := fun ⟨h0, h2⟩ ⟨g0, g2⟩ => ⟨by simp [h0, g0], by simp [h2, g2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun _ _ ⟨h0, h2⟩ => ⟨by simp [h0], by simp [h2]⟩

private lemma swarmW12_finrank_subspace02 : Module.finrank ℝ swarmW12Subspace02 = 2 := by
  let e : Euc 2 ≃ₗ[ℝ] swarmW12Subspace02 := {
    toFun := fun u => ⟨WithLp.toLp 2 ![u 0, 0, u 1, 0], ⟨rfl, rfl⟩⟩
    map_add' := fun u v => Subtype.ext (by ext i; fin_cases i <;> simp)
    map_smul' := fun c u => Subtype.ext (by ext i; fin_cases i <;> simp)
    invFun := fun z => WithLp.toLp 2 ![z.1 0, z.1 2]
    left_inv := fun u => by ext i; fin_cases i <;> rfl
    right_inv := fun z => Subtype.ext (by ext i; fin_cases i <;> simp [z.2.1, z.2.2])
  }
  rw [← e.finrank_eq, finrank_euclideanSpace_fin]

private lemma swarmW12_sup_02_13 : swarmW12Subspace02 ⊔ swarmW12Subspace13 = ⊤ := by
  refine eq_top_iff.mpr fun w _ => Submodule.mem_sup.mpr ?_
  refine ⟨WithLp.toLp 2 ![w 0, 0, w 2, 0], ⟨rfl, rfl⟩,
    WithLp.toLp 2 ![0, w 1, 0, w 3], ⟨rfl, rfl⟩, ?_⟩
  ext i; fin_cases i <;> simp

private lemma swarmW12_fderiv_single {f : Euc 2 → Euc4} {x : Euc 2}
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
private lemma swarmW12_discCoreMap_inj_fderiv {K : Set M} {b : FramedDiskBoundary M K}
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

private theorem swarmW12_body_transverse_of_tubNhdNormalForm
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) {K' : Set M} (C : SmoothChart4D M K')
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
  let L_sc : Euc4 ≃L[ℝ] Euc4 := swarmW12ScaleCLE (inv_ne_zero C.scale_pos.ne')
  have hA_hfd (w : Euc4) : HasFDerivAt (fun t : Euc4 => C.scale⁻¹ • (t - C.center))
      (L_sc : Euc4 →L[ℝ] Euc4) w := by
    have h2 : (C.scale⁻¹ • ContinuousLinearMap.id ℝ Euc4) = (L_sc : Euc4 →L[ℝ] Euc4) :=
      ContinuousLinearMap.ext fun _ => by simp [L_sc, swarmW12ScaleCLE]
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
    apply swarmW12_fderiv_single (hγ_cd.differentiable (by simp) 0) 0
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hγ_e1 : fderiv ℝ γ 0 (EuclideanSpace.single 1 1) = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] := by
    apply swarmW12_fderiv_single (hγ_cd.differentiable (by simp) 0) 1
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => ?_)
    fin_cases i
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (1 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_cos 0
    · simpa [γ, DiffTop.cliffordParam, EuclideanSpace.single] using Real.hasDerivAt_sin 0
  have hγ_rng : LinearMap.range (fderiv ℝ (invC ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap =
      swarmW12Subspace13 := by
    rw [hev_γ.fderiv_eq]; apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [EuclideanSpace.single]
      rw [hv, map_add, map_smul, map_smul]
      change (v 0 • fderiv ℝ γ 0 (EuclideanSpace.single 0 1) +
        v 1 • fderiv ℝ γ 0 (EuclideanSpace.single 1 1)) ∈ swarmW12Subspace13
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
    have hinj_c := swarmW12_discCoreMap_inj_fderiv (S.whitney k) (S.whitney_bij_fderiv k) x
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
      swarmW12Subspace02 := by
    have hinv_diff : DifferentiableAt ℝ (invC ∘ discCoreMap4D (S.whitney k)) x.1 :=
      ((hA_hfd (C.e (discCoreMap4D (S.whitney k) x.1))).comp x.1 heW_diff.hasFDerivAt).differentiableAt
    have hopen_tub : IsOpen (C.scaledEmbed '' DiffTop.cliffordTubularNhd 1) :=
      C.scaledEmbed_isOpen_of_subset_ball (DiffTop.isOpen_cliffordTubularNhd 1)
        (close2_cliffordTubularNhd_one_subset_ball4.trans hB4_sub)
    have hW_sub : ∀ᶠ u in 𝓝 x.1, ∃ z ∈ Metric.ball (0 : Euc4) 4,
        discCoreMap4D (S.whitney k) u = C.scaledEmbed z ∧ z - z₀ ∈ swarmW12Subspace02 := by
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
        swarmW12Subspace02 := by
      rintro _ ⟨v, rfl⟩
      have hV_cl : IsClosed (swarmW12Subspace02 : Set Euc4) :=
        Submodule.closed_of_finiteDimensional swarmW12Subspace02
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
            z - z₀ ∈ swarmW12Subspace02 :=
        hcont_l.eventually (by dsimp only; rw [zero_smul, add_zero]; exact hW_sub)
      filter_upwards [nhdsWithin_le_nhds hmem_l] with t ⟨z, hz4, hWz, hzV⟩
      rw [hWz, hinv_left z hz4]; exact swarmW12Subspace02.smul_mem t⁻¹ hzV
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearMap.finrank_range_of_inj hW_inv_inj, finrank_euclideanSpace_fin,
      swarmW12_finrank_subspace02]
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
    rw [← hfd_W, ← hfd_γ, hW_rng, hγ_rng, swarmW12_sup_02_13]
  refine eq_top_iff.mpr fun w _ => ?_
  have hw : (L_sc : Euc4 →ₗ[ℝ] Euc4) w ∈ Submodule.map (L_sc : Euc4 →ₗ[ℝ] Euc4)
      (LinearMap.range (fderiv ℝ (C.e ∘ discCoreMap4D (S.whitney k)) x.1).toLinearMap ⊔
        LinearMap.range (fderiv ℝ (C.e ∘ (C.scaledEmbed ∘ γ)) 0).toLinearMap) := by
    rw [hmap_top]; trivial
  obtain ⟨u, hu, huw⟩ := hw
  exact (L_sc.injective huw) ▸ hu

end CastAndLinearHelpers

section PreparedBundle

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Complete **100% unconditional** Stage 3 bundle built directly on AGY #29's
`04H_ThinF_TwistedCharts4D`, preserving `setup.col` (for strip-ellipse covers), `setup.Gfill`
(disjoint from `S3.pkg.bodyObstacle_v4`), exact dual-sphere family `S3.S.G' = A.G`, disc cores
`(S3.S.F' i).core = (A.F i).core`, and raw meridian clearances from all outer collars and all
Whitney disc cores. -/
structure SwarmW12PreparedStage3Bundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) where
  setup : SwarmW12CollarCornerSetup A
  S3 : SwarmW09Stage3Package η_fill P
  eκ : S3.S.κ ≃ setup.col.D.κ
  hcoreF : ∀ i : ι, (S3.S.F' i).core = (A.F i).core
  hcoreMapF : ∀ i : ι, discCoreMap4D (S3.S.F' i) = discCoreMap4D (A.F i)
  hG_eq : S3.S.G' = A.G
  hpair_fst : ∀ k, (S3.S.whitneyPair k).firstDisc = (setup.col.D.pair (eκ k)).firstDisc
  hpair_snd : ∀ k, (S3.S.whitneyPair k).secondDisc = (setup.col.D.pair (eκ k)).secondDisc
  houterCollar_eq : ∀ k, (S3.S.outerCollar k).collarMap =
    (setup.col.outerCollar (eκ k)).collarMap
  hchart_eq : ∀ k, (S3.pkg.CC.chart k).chart = (setup.itemC (eκ k)).cornerChart.chart
  hZcore_disj_bodyObs : Disjoint setup.Gfill.Z_core S3.pkg.bodyObstacle_v4
  hZfine_disj_bodyObs : Disjoint setup.Z_fine S3.pkg.bodyObstacle_v4
  hmerA_raw_disj_collar : ∀ k l,
    Disjoint (Set.range (S3.pkg.lift k).meridianA.framing)
      (Set.range (S3.S.outerCollar l).collarMap)
  hmerB_raw_disj_collar : ∀ k l,
    Disjoint (Set.range (S3.pkg.lift k).meridianB.framing)
      (Set.range (S3.S.outerCollar l).collarMap)
  hmerA_raw_disj_whitney : ∀ k l,
    Disjoint (Set.range (S3.pkg.lift k).meridianA.framing) (Set.range (S3.S.whitney l).core)
  hmerB_raw_disj_whitney : ∀ k l,
    Disjoint (Set.range (S3.pkg.lift k).meridianB.framing) (Set.range (S3.S.whitney l).core)
  hF_small : ∀ i : ι, HasControlDiameter r
    (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill)) (Set.range (S3.S.F' i).framing)
  hF_lf : LocallyFinite (fun i : ι => Set.range (S3.S.F' i).framing)
  hF_bij : ∀ (i : ι) (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((S3.S.F' i).extMap (handleToEuc4 p)) ∘ (S3.S.F' i).extMap)
      (handleToEuc4 p))
  hG_bij : ∀ (i : ι) (y : SphereS2) (v : ClosedD2), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((S3.S.G' i).framing (y, v)) ∘ sphereLocalFramedMap4D (S3.S.G' i) y)
      (euc2ProdToEuc4 (sphereLocalCoord4D y, v.1)))

set_option maxHeartbeats 1600000 in
/-- **Unconditional `SwarmW12PreparedStage3Bundle` Producer** via AGY #29's
`04H_ThinF_TwistedCharts4D` + `04H2`'s `SwarmW04H2CleanCrossFamily`. -/
theorem swarmW12_exists_preparedStage3Bundle
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    Nonempty (SwarmW12PreparedStage3Bundle η_fill P A) := by
  classical
  obtain ⟨setup⟩ := swarmW12_exists_collarCornerSetup A
  let C := setup.C
  let F := C.F
  let col := setup.col
  have hr_e_le_rW : ∀ k : F.D.κ, (setup.itemR k).r_e ≤ C.r_W k := fun k =>
    (setup.hr_e_le_rtop k).trans (C.hrtop_le k)
  have hCol_eq_Ψ : ∀ k : F.D.κ, ∀ z ∈ close2CollarDomain,
      (setup.itemR k).collarExt z = C.Ψ k (close2CollarEmbed (setup.itemR k).r_e z) := fun k z hz => by
    rw [(setup.itemR k).collarExt_eq_W z hz]
    exact (C.eq_orig_near_bdry k (close2CollarEmbed (setup.itemR k).r_e z)
      (Metric.thickening_mono (setup.hr_e_le_rtop k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz))).symm
  -- Step 1: Band-matched clean Whitney discs `Wd k` (`bandStart = 7 / 16`)
  have hObs_closed : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hWd_ex : ∀ k : col.D.κ, ∃ Wd : CInfFramedDisc (col.b_W k),
      (∀ x : ClosedD2, Wd.core x =
        C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∧
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd.framing p = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      Set.range Wd.framing ⊆ C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D ∧
      SwarmW04EDiscBij Wd := by
    intro k
    let r_e := (setup.itemR k).r_e
    have hr0 := (setup.itemR k).hr_e_pos
    have hr4 := (setup.itemR k).hr_e_le
    let ext_pre : Euc4 → M := C.Ψ k ∘ swarmW04GHandleMap r_e
    have hmem_W : ∀ z : Euc4, swarmW04GHandleMap r_e z ∈ Metric.thickening (C.r_W k) parabLens4D :=
      fun z => Metric.thickening_mono (hr_e_le_rW k) parabLens4D
        (swarmW04G_handleMap_mem_thickening hr0 hr4 z)
    have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_pre := fun z =>
      ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z))).comp z
        (swarmW04G_contDiff_handleMap hr0 hr4).contMDiff.contMDiffAt
    have hext_bij : ∀ z ∈ swarmW04GHandleOmega,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (ext_pre z) ∘ ext_pre) z) := fun z hz => by
      obtain ⟨hd, hb⟩ := swarmW04G_handleMap_bij hr0 hr4 hz
      exact swarmW04D_bij_comp
        ((C.contMDiffOn_Ψ k).contMDiffAt (Metric.isOpen_thickening.mem_nhds (hmem_W z)))
        (C.bij_fderiv_Ψ k _ (hmem_W z)) hd hb
    have hband_dom : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 p.1]
      · linarith [norm_le_one_of_closedD2 p.2]
    have hband_eq : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        ext_pre (handleToEuc4 p) =
          (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) := fun p hp => by
      change C.Ψ k (swarmW04GHandleMap r_e (handleToEuc4 p)) = _
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
      unfold swarmW04GHandleMapLin
      rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hCol_eq_Ψ k _ (hband_dom p hp)).symm
    let b_K : FramedDiskBoundary M K := {
      map := (col.b_W k).map
      isEmbedding := (col.b_W k).isEmbedding
      disjoint_obstacle := (col.b_W k).disjoint_obstacle.mono_right
        (Set.subset_union_left.trans Set.subset_union_left)
    }
    have hrange_pre : Set.range (fun p : StandardHandle => ext_pre (handleToEuc4 p)) ⊆
        C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D := by
      rintro _ ⟨p, rfl⟩; exact ⟨swarmW04GHandleMap r_e (handleToEuc4 p), hmem_W _, rfl⟩
    let D_pre : CInfFramedDisc b_K := {
      framing := ⟨fun p => ext_pre (handleToEuc4 p),
        hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      agrees_boundary := fun p => by
        change ext_pre (handleToEuc4 p.1) = (setup.itemR k).b_W.map p
        rw [hband_eq p.1 (by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num)]
        have hseam := (setup.itemR k).outerCollar.seam_eq p
        rwa [← (setup.itemR k).collarExt_eq] at hseam
      disjoint_K := (C.disj_K k).mono_left hrange_pre
      locally_injective := fun p => by
        obtain ⟨V, hVo, hpV, -, hVinj, -⟩ := exists_open_injOn_of_contMDiffOn_bijective_fderiv
          swarmW04G_isOpen_handleOmega hext_sm.contMDiffOn hext_bij
          swarmW04G_isOpen_handleOmega subset_rfl (swarmW04G_handleToEuc4_mem_omega p)
        exact ⟨handleToEuc4 ⁻¹' V,
          isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds (hVo.mem_nhds hpV),
          fun q₁ h₁ q₂ h₂ h => isEmbedding_handleToEuc4.injective (hVinj h₁ h₂ h)⟩
      extMap := ext_pre
      contMDiff_extMap := hext_sm
      extMap_eq := fun _ => rfl
    }
    have hDpre_core : ∀ x : ClosedD2,
        D_pre.core x = C.Ψ k (swarmW04LensLift (swarmW04GCoreParam r_e x.1)) := fun x => by
      change C.Ψ k (swarmW04GHandleMap r_e (euc2ProdToEuc4 ((x : Euc 2), 0))) = _
      rw [swarmW04G_handleMap_core (norm_le_one_of_closedD2 x)]
    obtain ⟨D_th, hDth_core, hDth_band, hDth_rng, hDth_bij, hDth_disj⟩ :=
      swarmW04H2_thin_disc_interior D_pre (fun p => hext_bij _ (swarmW04G_handleToEuc4_mem_omega p))
        (R := 7 / 16) (by norm_num) (by norm_num) hObs_closed
        (fun x _ => by
          rw [hDpre_core x]
          exact C.clean_int k _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x)))
        (fun p hp => by
          change ext_pre (handleToEuc4 p) ∉ stage3WhitneyObstacle P A.F
          rw [hband_eq p hp, (setup.itemR k).collarExt_obstacle_iff _ (hband_dom p hp)]
          refine close2CollarEmbed_inner_disj_sheets hr0 hr4 ?_
          rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 p.1])
    let Wd : CInfFramedDisc (col.b_W k) := {
      framing := D_th.framing
      agrees_boundary := D_th.agrees_boundary
      disjoint_K := hDth_disj
      locally_injective := D_th.locally_injective
      extMap := D_th.extMap
      contMDiff_extMap := D_th.contMDiff_extMap
      extMap_eq := D_th.extMap_eq
    }
    exact ⟨Wd,
      fun x => by change D_th.core x = _; rw [hDth_core]; exact hDpre_core x,
      fun p hp => by change D_th.framing p = _; rw [hDth_band p hp]; exact hband_eq p hp,
      hDth_rng.trans hrange_pre, hDth_bij⟩
  choose Wd hWd_core hWd_band hWd_rng hWd_bij using hWd_ex
  -- Core-vs-collar key pullback helper
  have hCore_eq_collar : ∀ k : F.D.κ, ∀ (x : ClosedD2) (z : Euc4), z ∈ close2CollarDomain →
      (Wd k).core x = (setup.itemR k).collarExt z →
      (euc4ToEuc2Prod z).2 = 0 ∧ (1 / 2 : ℝ) • (x : Euc 2) = (euc4ToEuc2Prod z).1 := by
    intro k x z hz hEq
    rw [hWd_core k x, (setup.itemR k).collarExt_def z] at hEq
    have hce_tw : close2CollarEmbed (setup.itemR k).r_e z ∈
        Metric.thickening (setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (setup.hr_e_le_tw k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz)
    have hxp_l : swarmW04GCoreParam (setup.itemR k).r_e x.1 ∈ parabLens2D :=
      parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
          (norm_le_one_of_closedD2 x))
    obtain ⟨hxp_th, htw_eq⟩ :=
      setup.hOwn_pullback k _ hxp_l _ (setup.htw_safe_own k hce_tw) hEq
    have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CollarEmbed (setup.itemR k).r_e z :=
      setup.htw_inj_big k
        ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
        (Metric.thickening_mono (setup.hρ_tw_le_inj k) parabLensBdry4D hce_tw) htw_eq
    obtain ⟨hv0, hp_eq⟩ := swarmW12_close2CollarEmbed_eq_lensLift
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hlift_eq.symm
    exact ⟨hv0, injective_close2RadU (injective_close2Psi2
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp_eq)⟩
  have hsmall : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (Wd k).framing) :=
    fun k => (C.small k).mono (hWd_rng k)
  have hlf : LocallyFinite (fun k => Set.range (Wd k).framing) := C.lf.subset hWd_rng
  have hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
    have hside : ∀ k (x y : ClosedD2), (Wd k).core x = (Wd k).core y →
        (x : Euc 2) ∉ OpenD2 → x = y := by
      intro k x y hEq hx_not
      have hx_ge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := by
        have hx1 : 1 ≤ ‖(x : Euc 2)‖ := by
          by_contra hlt; push Not at hlt; exact hx_not (mem_ball_zero_iff.mpr hlt)
        linarith
      have hdom : euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0) ∈ close2CollarDomain := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          linarith [norm_le_one_of_closedD2 x]
        · norm_num
      have hx_col : (Wd k).core x =
          (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
        hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
      have hsm := (hCore_eq_collar k y _ hdom (hEq.symm.trans hx_col)).2
      rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsm
      exact (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm)).symm
    intro k x y hne hEq
    exact ⟨by by_contra h; exact hne (hside k x y hEq h),
      by by_contra h; exact hne (hside k y x hEq.symm h).symm⟩
  have hdf : ∀ k, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite := by
    intro k
    let f : ClosedD2 × ClosedD2 → Euc 2 × Euc 2 := fun p =>
      (swarmW04GCoreParam (setup.itemR k).r_e p.1.1, swarmW04GCoreParam (setup.itemR k).r_e p.2.1)
    have hfinj : Function.Injective f := fun p q h => Prod.ext
      (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (congrArg Prod.fst h)))
      (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (congrArg Prod.snd h)))
    refine (C.cross_finite_dp k k).preimage hfinj.injOn |>.subset ?_
    rintro ⟨x, y⟩ ⟨hne, hEq⟩
    refine ⟨swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (norm_le_one_of_closedD2 x),
      swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        (norm_le_one_of_closedD2 y),
      fun h => hne (Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos
        (setup.itemR k).hr_e_le (Prod.mk.inj h).2)), ?_⟩
    rwa [hWd_core k x, hWd_core k y] at hEq
  -- Step 2: AGY #29's `04H_ThinF` polar reframing + radial thinning → `S`, `pushTubes`, `charts`!
  obtain ⟨R⟩ := swarmW04H_thinF_exists_reframedFamily col
  let S : Stage3CleanDualOutput P (stage4PieceRadius_A3 η_fill) :=
    swarmW04H_thinF_buildStage3 col R Wd hsmall hlf hWd_bij hdo hdf
  obtain ⟨⟨pushTubes⟩, charts⟩ :=
    swarmW04H_thinF_buildStage3_charts_and_pushTubes col R Wd hsmall hlf hWd_bij hdo hdf
  have hObs_eq : stage3WhitneyObstacle P A.F = stage3WhitneyObstacle P S.F' := by
    unfold stage3WhitneyObstacle; congr 1; ext y
    simp only [mem_iUnion]
    change (∃ i, y ∈ Set.range (A.F i).core) ↔ ∃ i, y ∈ Set.range (R.A_final.F i).core
    simp [R.core_eq]
  have hS_core_eq : ∀ (k : S.κ) (x : ClosedD2), (S.whitney k).core x = (Wd k).core x :=
    fun _ _ => rfl
  have hS_fram_eq : ∀ (k : S.κ) (p : StandardHandle), (S.whitney k).framing p = (Wd k).framing p :=
    fun _ _ => rfl
  have hS_col_eq : ∀ (k : S.κ), (S.outerCollar k).collarMap = (setup.itemR k).outerCollar.collarMap :=
    fun _ => rfl
  -- Step 3: Own & foreign corner normal form (`closedBall 0 4` pullback!)
  have hOwn_corner_pullback : ∀ (k : S.κ) (x : ClosedD2) (z : Euc4),
      z ∈ Metric.closedBall (0 : Euc4) 4 →
      (S.whitney k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z →
      swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∧
        z ∈ DiffTop.ModelWhitneyQuarter := by
    intro k x z hz4 hx
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hS_core_eq, hWd_core k x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
    have hxp_l : swarmW04GCoreParam (setup.itemR k).r_e x.1 ∈ parabLens2D :=
      parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
          (norm_le_one_of_closedD2 x))
    obtain ⟨hxp_th, htw_eq⟩ := setup.hOwn_pullback k _ hxp_l _
      (Metric.thickening_mono (setup.h16ε_le_own k) parabLensBdry4D hbd.2.1) hx
    have hfix : topTwistDiffeo (F.W k).m (close2CornerEmbedUnit true ((setup.itemC k).ε_c • z)) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) :=
      topTwistDiffeo_eq_self_of_abs_ge (F.W k).m (by linarith only [hbd.2.2])
    have hlift_eq : swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) :=
      setup.htw_inj_big k ((swarmW04H2_lensLift_mem_thickening_bdry_iff _).mpr hxp_th)
        (Metric.thickening_mono (setup.h16ε_le_ρinj k) parabLensBdry4D hbd.2.1)
        (htw_eq.trans hfix.symm)
    have hw_lens : close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∈ parabLens4D := by
      rw [← hlift_eq]; exact ⟨rfl, rfl, hxp_l.1, hxp_l.2.1, hxp_l.2.2⟩
    obtain ⟨h0q, h1q, h2q, h3q⟩ :=
      (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mp hw_lens
    have hε0 := (setup.itemC k).hε_c_pos
    exact ⟨hlift_eq, nonneg_of_mul_nonneg_right h0q hε0,
      (mul_eq_zero.mp h1q).resolve_left hε0.ne',
      nonneg_of_mul_nonneg_right h2q hε0,
      (mul_eq_zero.mp h3q).resolve_left hε0.ne'⟩
  have hFor_corner_disj : ∀ k l : S.κ, k ≠ l →
      Disjoint ((setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
        (Set.range (S.whitney l).core) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz4, rfl⟩ ⟨x, hx⟩
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hS_core_eq, hWd_core l x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
    exact Set.disjoint_left.mp (setup.hFor_disj k l (Ne.symm hkl))
      ⟨_, Metric.thickening_mono (setup.h16ε_le_for k) parabLensBdry4D hbd.2.1, rfl⟩
      ⟨_, parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
          (norm_le_one_of_closedD2 x)), hx⟩
  -- Step 4: `SwarmW07CleanCornerChart` & `SwarmW07CliffordPackage`
  let CC : SwarmW07CleanCornerChart S (stage4PieceRadius_A3 η_fill) (fun _ => true) := {
    chart := fun k => swarmW12CastTransverseChart
      (show Set.range (A.F (F.D.pair k).firstDisc).core =
        Set.range (S.F' (S.whitneyPair k).firstDisc).core from
        congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).firstDisc).symm)
      (show Set.range (A.F (F.D.pair k).secondDisc).core =
        Set.range (S.F' (S.whitneyPair k).secondDisc).core from
        congrArg (fun f : C(ClosedD2, M) => Set.range f) (R.core_eq (F.D.pair k).secondDisc).symm)
      (show (A.F (F.D.pair k).firstDisc).core ((F.D.pair k).firstPoint true) =
        (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint true) by
        exact congrFun (congrArg DFunLike.coe (R.core_eq (F.D.pair k).firstDisc).symm) _)
      (setup.itemC k).cornerChart
    clean := fun k z hz hobs => by
      rw [swarmW12_castTransverseChart_chart] at hobs
      rw [← hObs_eq] at hobs
      exact ((setup.itemC k).corner_obstacle_iff z hz).mp hobs
    planeA := fun k z hz ⟨hz2, hz3⟩ => by
      rw [swarmW12_castTransverseChart_chart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).firstDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc0 : |z 0| ≤ 4 :=
        (show |z 0| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (0 : Fin 4)).trans hz'
      have hc1 : |z 1| ≤ 4 :=
        (show |z 1| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (1 : Fin 4)).trans hz'
      set s := Real.sqrt (1 - ε_c * z 0)
      set t := ε_c * z 1
      have hrad : 0 ≤ 1 - ε_c * z 0 := by have := (abs_le.mp hc0).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetF (WithLp.toLp 2 ![s, t]) := by
        ext i; fin_cases i
        · change ε_c * z 3 = 0; rw [hz3, mul_zero]
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz2, mul_zero, add_zero, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = s ^ 2 - 1
          rw [hz2, mul_zero, zero_sub, Real.sq_sqrt hrad]; ring
        · rfl
      rw [hpt]
      refine F.model_F_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc0).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc1, hε0, hεc, F.c_pos k]
    planeB := fun k z hz ⟨hz0, hz1⟩ => by
      rw [swarmW12_castTransverseChart_chart]
      change (setup.itemC k).cornerChart.chart.scaledEmbed z ∈
        Set.range (R.A_final.F (F.D.pair k).secondDisc).core
      rw [R.core_eq, (setup.itemC k).corner_scaledEmbed_eq z hz]
      let ε_c := (setup.itemC k).ε_c
      have hε0 := (setup.itemC k).hε_c_pos
      have hε64 := (setup.itemC k).hε_c_le
      have hεc := setup.h16ε_le_c k
      have hz' : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
      have hc2 : |z 2| ≤ 4 :=
        (show |z 2| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (2 : Fin 4)).trans hz'
      have hc3 : |z 3| ≤ 4 :=
        (show |z 3| ≤ ‖z‖ by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z (3 : Fin 4)).trans hz'
      set s := Real.sqrt (1 - ε_c * z 2)
      set t := ε_c * z 3
      have hrad : 0 ≤ 1 - ε_c * z 2 := by have := (abs_le.mp hc2).2; nlinarith only [this, hε0, hε64]
      have hpt : close2CornerEmbedUnit true (ε_c • z) = parabSheetG (WithLp.toLp 2 ![t, s]) := by
        ext i; fin_cases i
        · rfl
        · change (1 : ℝ) * Real.sqrt (1 - (ε_c * z 0 + ε_c * z 2)) = s
          rw [hz0, mul_zero, zero_add, one_mul]
        · change ε_c * z 2 - ε_c * z 0 = 1 - s ^ 2
          rw [hz0, mul_zero, sub_zero, Real.sq_sqrt hrad]; ring
        · change ε_c * z 1 = 0; rw [hz1, mul_zero]
      rw [hpt]
      refine F.model_G_core k s t ?_ ?_
      · rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_lt' (by linarith [F.c_pos k])).mpr ?_
        have := (abs_le.mp hc2).1; nlinarith only [this, hε0, hεc, F.c_pos k]
      · dsimp only [t]; rw [abs_mul, abs_of_pos hε0]; nlinarith only [hc3, hε0, hεc, F.c_pos k]
    avoids_K_bdy := fun k => by
      rw [swarmW12_castTransverseChart_chart]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        Set.subset_union_left
    no_other_dp := fun k z hz hzne i j x y hne hx => by
      rw [swarmW12_castTransverseChart_chart] at hx ⊢
      change (R.A_final.F i).core x = _ at hx
      change (R.A_final.F j).core y ≠ _
      rw [R.core_eq] at hx ⊢
      exact setup.corner_no_other_dp k hz hzne hne hx
    avoids_G := fun k i => by
      rw [swarmW12_castTransverseChart_chart]
      change Disjoint _ (Set.range (R.A_final.G i).core)
      rw [R.G_eq]
      exact (F.N_avoid k).mono ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((Set.subset_iUnion (fun j => Set.range (A.G j).core) i).trans Set.subset_union_right)
    pairwise_disjoint := fun k l hkl => by
      dsimp only [Function.onFun]
      rw [swarmW12_castTransverseChart_chart, swarmW12_castTransverseChart_chart]
      exact (F.N_pw hkl).mono
        ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset)
        ((setup.itemC l).corner_imgBall_sub_N.trans interior_subset)
    locally_finite := F.N_lf.subset fun k => by
      rw [swarmW12_castTransverseChart_chart]
      exact (setup.itemC k).corner_imgBall_sub_N.trans interior_subset
  }
  have hCC_chart : ∀ k, (CC.chart k).chart = (setup.itemC k).cornerChart.chart := fun k =>
    swarmW12_castTransverseChart_chart _ _ _ _
  have hQNF_tub : ∀ k : S.κ,
      Set.range (S.whitney k).core ∩ (CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1 =
        (CC.chart k).chart.scaledEmbed ''
          (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) := by
    intro k; rw [hCC_chart k]; ext y; constructor
    · rintro ⟨⟨x, hx⟩, ⟨z, hztub, rfl⟩⟩
      exact ⟨z, ⟨(hOwn_corner_pullback k x z
        (Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)) hx).2,
        hztub⟩, rfl⟩
    · rintro ⟨z, ⟨hzQ, hztub⟩, rfl⟩
      refine ⟨?_, ⟨z, hztub, rfl⟩⟩
      have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hztub)
      have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
        (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
      have hε0 := (setup.itemC k).hε_c_pos
      have hεz_Q : (setup.itemC k).ε_c • z ∈ DiffTop.ModelWhitneyQuarter :=
        ⟨mul_nonneg hε0.le hzQ.1,
         by change (setup.itemC k).ε_c * z 1 = 0; rw [hzQ.2.1, mul_zero],
         mul_nonneg hε0.le hzQ.2.2.1,
         by change (setup.itemC k).ε_c * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
      set w := close2CornerEmbedUnit true ((setup.itemC k).ε_c • z)
      have hw_lens : w ∈ parabLens4D :=
        (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mpr hεz_Q
      have hw_not_th : w ∉ Metric.thickening (setup.itemR k).r_e parabLensBdry4D :=
        Set.disjoint_left.mp
          (close2CornerEmbedUnit_tubNhd_disjoint_thickening true hε0
            (by linarith [(setup.itemC k).hε_c_le]) (setup.hr_e_lt_corner k))
          ⟨(setup.itemC k).ε_c • z, ⟨z, hztub, rfl⟩, rfl⟩
      let p : Euc 2 := WithLp.toLp 2 ![w 1, w 2]
      have hw_lift : swarmW04LensLift p = w := by
        ext i; fin_cases i <;> simp [p, swarmW04LensLift, hw_lens.1, hw_lens.2.1]
      have hp_not_th : p ∉ Metric.thickening (setup.itemR k).r_e parabLensBdry2D := fun h =>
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
        exact hp_not_th (Metric.self_subset_thickening (setup.itemR k).hr_e_pos parabLensBdry2D hpB)
      obtain ⟨u, hu_open, hu_eq⟩ := swarmW04H2_coreParam_surj_away_from_bdry
        (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp_int hp_not_th
      refine ⟨⟨u, Metric.ball_subset_closedBall hu_open⟩, ?_⟩
      rw [hS_core_eq, hWd_core k, hu_eq, hw_lift,
        C.eq_orig_near_bdry k w (Metric.thickening_mono (setup.h16ε_le_rtop k) parabLensBdry4D hbd.2.1)]
      exact ((setup.itemC k).corner_whitneyQuarter_eq z hz4 hzQ).symm
  have hcol_range_sub : ∀ (l : S.κ),
      Set.range (S.outerCollar l).collarMap ⊆ (setup.itemR l).collarExt '' close2CollarDomain := by
    rintro l _ ⟨p, rfl⟩
    rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p]
    exact ⟨handleToEuc4 p.1, outerCollarAnnulus_mem_close2CollarDomain p, rfl⟩
  have hcol_sub_N : ∀ (l : S.κ), Set.range (S.outerCollar l).collarMap ⊆ F.N l := fun l =>
    (hcol_range_sub l).trans ((setup.itemR l).collarExt_sub_N.trans interior_subset)
  have hmod_disj_col : ∀ (k l : S.κ) (S_mod : Set Euc4),
      S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
        ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod) →
      Disjoint ((CC.chart k).chart.scaledEmbed '' S_mod) (Set.range (S.outerCollar l).collarMap) := by
    intro k l S_mod hS4 hself
    rw [hCC_chart k]
    by_cases hkl : k = l
    · subst hkl; exact hself.symm.mono_right (hcol_range_sub k)
    · exact (F.N_pw hkl).mono
        (((Set.image_mono hS4).trans ((setup.itemC k).cornerChart.chart.scaledEmbed_subset_imgBall
          (setup.itemC k).cornerChart.scale_four.le)).trans
          ((setup.itemC k).corner_imgBall_sub_N.trans interior_subset))
        (hcol_sub_N l)
  have hTub_disj_col : ∀ k l : S.κ,
      Disjoint ((CC.chart k).chart.scaledEmbed '' DiffTop.cliffordTubularNhd 1)
        (Set.range (S.outerCollar l).collarMap) := fun k l =>
    hmod_disj_col k l _
      (close2_cliffordTubularNhd_one_subset_ball4.trans Metric.ball_subset_closedBall)
      (setup.hcollar_disj_tubNhd k)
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
          (CC.chart k).chart.scaledEmbed ''
            (DiffTop.ModelWhitneyQuarter ∩ DiffTop.cliffordTubularNhd 1) :=
        ⟨z, ⟨hzQ, hzz' ▸ hz'tub⟩, rfl⟩
      rw [← hQNF_tub k] at hmem; exact ⟨hyC, hmem.1⟩
  have hq_mem (k : S.κ) :
      q k ∈ (L k).model.toThickened.coreSurface ∩ Set.range (S.whitney k).core := by
    rw [hbody_hit k]; exact Set.mem_singleton _
  have hq_not_bdy (k : S.κ) : q k ∉ Set.range (S.b_W k).map := by
    rintro ⟨p, hp⟩
    exact Set.disjoint_left.mp (hTub_disj_col k k)
      ((L k).body_in_tubNhd ((L k).model.toThickened.coreSurface_subset (hq_mem k).1))
      ⟨_, ((S.outerCollar k).seam_eq p).trans hp⟩
  have hball2_cl4 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hQNF_for2 : ∀ k l : S.κ, k ≠ l →
      Disjoint ((CC.chart k).chart.scaledEmbed '' Metric.ball (0 : Euc4) 2)
        (Set.range (S.whitney l).core) := fun k l hkl => by
    rw [hCC_chart k]; exact (hFor_corner_disj k l hkl).mono_left (Set.image_mono hball2_cl4)
  have hbody_sub_img (k : S.κ) : (L k).model.toThickened.thickening ⊆ (CC.chart k).chart.imgBall :=
    (L k).body_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  have hpunc_sub_img (k : S.κ) : Set.range (L k).punctureCap.disc.framing ⊆ (CC.chart k).chart.imgBall :=
    (L k).puncture_in_ball2.trans ((Set.image_mono hball2_cl4).trans
      ((CC.chart k).chart.scaledEmbed_subset_imgBall (CC.chart k).scale_four.le))
  let pkg : SwarmW07CliffordPackage S (fun _ => true) := {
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
      obtain ⟨x, hx, htr⟩ := swarmW12_body_transverse_of_tubNhdNormalForm S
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
      (CC.pairwise_disjoint hkl).mono (hpunc_sub_img k)
        (Set.union_subset (hbody_sub_img l) (hpunc_sub_img l))
    body_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).body_in_tubNhd
    puncture_collar_clear := fun k l => (hTub_disj_col k l).mono_left (L k).puncture_in_tubNhd
    meridianA_unique_hit := fun k => swarmW07_meridianA_unique_sheet_hit CC k
    meridianB_unique_hit := fun k => swarmW07_meridianB_unique_sheet_hit CC k
  }
  -- Step 5: `SwarmW09Stage3Package η_fill P`
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  let S3 : SwarmW09Stage3Package η_fill P := {
    S := S
    pushTubes := pushTubes
    charts := charts
    excision := swarmW12CastExcision hObs_eq setup.excision
    collarDomain := fun _ => close2CollarDomain
    collarExt := fun k => (setup.itemR k).collarExt
    collarDomain_open := fun _ => isOpen_close2CollarDomain
    collarDomain_contains := fun _ p => outerCollarAnnulus_mem_close2CollarDomain p
    collarExt_smooth := fun k => (setup.itemR k).collarExt_smooth
    collarExt_regular := fun k z hz => (setup.itemR k).collarExt_regular z hz
    collarExt_eq := fun k p => (setup.itemR k).collarExt_eq p
    inner_match := fun k p hp => by
      rw [hS_fram_eq, hWd_band k (preparedInnerHandle p hp) (by
        change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • (p.1.1 : Euc 2)‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp' : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2; linarith)]
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p]
      congr 1; apply euc4_ext <;> simp [preparedInnerHandle, handleToEuc4, euc2ProdToEuc4, smul_smul]
    central_core_clear := fun k x hx hmem => by
      obtain ⟨p, hp, hEq⟩ := hmem
      rw [hS_col_eq, ← (setup.itemR k).collarExt_eq p] at hEq
      have hsm := (hCore_eq_collar k x _ (outerCollarAnnulus_mem_close2CollarDomain p) hEq.symm).2
      rw [euc4ToEuc2Prod_handleToEuc4] at hsm
      have hn := congrArg norm hsm
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hn
      have hp' : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := hp
      linarith
    foreign_core_clear := fun k l hkl => by
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
      rw [hS_col_eq l, ← (setup.itemR l).collarExt_eq p, (setup.itemR l).collarExt_def,
          hS_core_eq, hWd_core k x] at hp
      exact Set.disjoint_left.mp (setup.hFor_disj l k hkl)
        ⟨_, setup.htw_safe_for l (Metric.thickening_mono (setup.hr_e_le_tw l) parabLensBdry4D
          (close2CollarEmbed_mem_thickening (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
            (outerCollarAnnulus_mem_close2CollarDomain p))), rfl⟩
        ⟨_, parabLensInt2D_subset_parabLens2D
          (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
            (norm_le_one_of_closedD2 x)), hp.symm⟩
    bandStart := fun _ => 7 / 16
    bandStart_pos := fun _ => by norm_num
    bandStart_lt_half := fun _ => by norm_num
    band_regular_injective := fun k p q hp hq hne0 hEq => by
      rw [hS_fram_eq, hS_fram_eq] at hEq
      rcases hp with hp0 | hpb <;> rcases hq with hq0 | hqb
      · exfalso; exact hne0.elim (fun h => h hp0) (fun h => h hq0)
      · rw [hWd_band k q hqb] at hEq
        have hp_core : (Wd k).framing p = (Wd k).core p.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hp0))
        rw [hp_core] at hEq
        obtain ⟨hv0, hsm⟩ := hCore_eq_collar k p.1 _ (hband_dom_of q hqb) hEq
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm))
          (Subtype.ext (hp0.trans hv0.symm))
      · rw [hWd_band k p hpb] at hEq
        have hq_core : (Wd k).framing q = (Wd k).core q.1 :=
          congrArg (Wd k).framing (Prod.ext rfl (Subtype.ext hq0))
        rw [hq_core] at hEq
        obtain ⟨hv0, hsm⟩ := hCore_eq_collar k q.1 _ (hband_dom_of p hpb) hEq.symm
        rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hv0 hsm
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm).symm)
          (Subtype.ext (hv0.trans hq0.symm))
      · rw [hWd_band k p hpb, hWd_band k q hqb] at hEq
        have hinj := (setup.itemR k).collarExt_injOn (hband_dom_of p hpb) (hband_dom_of q hqb) hEq
        have h1 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).1) hinj
        have h2 := congrArg (fun z : Euc4 => (euc4ToEuc2Prod z).2) hinj
        rw [euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at h1 h2
        exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) h1))
          (Subtype.ext h2)
    band_own_clear := fun k p hpb hp1 ⟨q, hq, hEq⟩ => by
      rw [hS_fram_eq, hWd_band k p hpb, hS_col_eq, ← (setup.itemR k).collarExt_eq q] at hEq
      have hinj := (setup.itemR k).collarExt_injOn (outerCollarAnnulus_mem_close2CollarDomain q)
        (hband_dom_of p hpb) hEq
      have h1 := congrArg (fun z : Euc4 => norm (euc4ToEuc2Prod z).1) hinj
      rw [euc4ToEuc2Prod_handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4,
          norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h1
      have hq' : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := hq
      linarith
    band_foreign_clear := fun k l hkl p hpb hmem => by
      rw [hS_fram_eq, hWd_band k p hpb] at hmem
      exact Set.disjoint_left.mp (F.N_pw hkl)
        (interior_subset ((setup.itemR k).collarExt_sub_N ⟨_, hband_dom_of p hpb, rfl⟩))
        (hcol_sub_N l hmem)
    whitney_transverse := fun k l x y hne => by
      by_cases hEq_core : (S.whitney k).core x = (S.whitney l).core y
      · have hEq_Ψ : C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1)) =
            C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e y.1)) := by
          rwa [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core l y] at hEq_core
        have hne_p : (k, swarmW04GCoreParam (setup.itemR k).r_e x.1) ≠
            (l, swarmW04GCoreParam (setup.itemR l).r_e y.1) := fun h => hne (by
          obtain ⟨rfl, hp⟩ := Prod.mk.inj h
          exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
            (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp)))
        have hx_int := swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos
          (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x)
        have hy_int := swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos
          (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y)
        have hsign1 := swarmW04H2_tr_transport P.orient (C.hrW_pos k)
          (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (C.contMDiffOn_Ψ k)
          (norm_le_one_of_closedD2 x) hEq_Ψ (C.cross_transverse k l _ hx_int _ hy_int hne_p)
        have htr1 : IsManifoldTransverseAt 4
            (fun p => C.Ψ l (swarmW04LensLift p))
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (swarmW04GCoreParam (setup.itemR l).r_e y.1) x.1 := by
          refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
            (α := fun p => C.Ψ l (swarmW04LensLift p))
            (β := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            hEq_Ψ.symm).mp ?_
          rw [manifoldTransverseSign4D_swap P.orient
            (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun p => C.Ψ l (swarmW04LensLift p)) hEq_Ψ]
          exact hsign1
        have hsign2 := swarmW04H2_tr_transport P.orient (C.hrW_pos l)
          (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (C.contMDiffOn_Ψ l)
          (norm_le_one_of_closedD2 y) hEq_Ψ.symm htr1
        have hsign3 : manifoldTransverseSign4D P.orient
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
            x.1 y.1 ≠ 0 := by
          rw [← manifoldTransverseSign4D_swap P.orient
            (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
            (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) hEq_Ψ]
          exact hsign2
        have hopen_of : ∀ (a b : S.κ) (u v : ClosedD2), a ≠ b →
            (Wd a).core u = (Wd b).core v → (u : Euc 2) ∈ OpenD2 := by
          intro a b u v hab huv; by_contra hnot
          have huge : (7 / 16 : ℝ) ≤ ‖(u : Euc 2)‖ := by
            have : 1 ≤ ‖(u : Euc 2)‖ := by
              by_contra hlt; push Not at hlt; exact hnot (mem_ball_zero_iff.mpr hlt)
            linarith
          have hucol : (Wd a).core u =
              (setup.itemR a).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • u.1, 0)) :=
            hWd_band a (u, ⟨0, mem_closedBall_self zero_le_one⟩) huge
          rw [hucol, (setup.itemR a).collarExt_def, hWd_core b v] at huv
          exact Set.disjoint_left.mp (setup.hFor_disj a b (Ne.symm hab))
            ⟨_, setup.htw_safe_for a (Metric.thickening_mono (setup.hr_e_le_tw a) parabLensBdry4D
              (close2CollarEmbed_mem_thickening (setup.itemR a).hr_e_pos (setup.itemR a).hr_e_le
                (hband_dom_of (u, ⟨0, mem_closedBall_self zero_le_one⟩) huge))), rfl⟩
            ⟨_, parabLensInt2D_subset_parabLens2D (swarmW04G_coreParam_mem_intLens
              (setup.itemR b).hr_e_pos (setup.itemR b).hr_e_le (norm_le_one_of_closedD2 v)),
              huv.symm⟩
        have hxy_open : (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := by
          by_cases hkl : k = l
          · subst hkl; exact hdo k x y (fun h => hne (Prod.ext rfl h)) hEq_core
          · exact ⟨hopen_of k l x y hkl hEq_core, hopen_of l k y x (Ne.symm hkl) hEq_core.symm⟩
        have hgk : discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.1] with v hv
          rw [discCoreMap4D_eq_core (S.whitney k) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, hWd_core k]
        have hgl : discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds hxy_open.2] with v hv
          rw [discCoreMap4D_eq_core (S.whitney l) ⟨v, Metric.ball_subset_closedBall hv⟩,
              hS_core_eq, hWd_core l]
        have htr3 := (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (α := fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v)))
          (β := fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v)))
          hEq_Ψ).mp hsign3
        intro hhit
        have hf1 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney k) =ᶠ[𝓝 x.1]
            chartAt Euc4 (C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgk.fun_comp _
        have hf2 : chartAt Euc4 (discCoreMap4D (S.whitney k) x.1) ∘ discCoreMap4D (S.whitney l) =ᶠ[𝓝 y.1]
            chartAt Euc4 (C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∘
              (fun v => C.Ψ l (swarmW04LensLift (swarmW04GCoreParam (setup.itemR l).r_e v))) := by
          rw [hgk.eq_of_nhds]; exact hgl.fun_comp _
        simpa [IsManifoldTransverseAt, hf1.fderiv_eq, hf2.fderiv_eq] using htr3 hEq_Ψ
      · intro hhit; exfalso
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at hhit
        exact hEq_core hhit
    whitney_no_triple := fun k l m x y z hkl hkm hlm hxy => by
      have hinj_pair : ∀ {a b : S.κ} {u v : ClosedD2}, (a, u) ≠ (b, v) →
          (a, swarmW04GCoreParam (setup.itemR a).r_e u.1) ≠
            (b, swarmW04GCoreParam (setup.itemR b).r_e v.1) := fun hne h => hne (by
        obtain ⟨hab, hp⟩ := Prod.mk.inj h
        rcases hab with rfl
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
          (setup.itemR _).hr_e_pos (setup.itemR _).hr_e_le hp)))
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core l y] at hxy
      rw [hS_core_eq, hS_core_eq, hWd_core k x, hWd_core m z]
      exact C.cross_no_triple k l m
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le (norm_le_one_of_closedD2 x))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le (norm_le_one_of_closedD2 y))
        _ (swarmW04G_coreParam_mem_intLens (setup.itemR m).hr_e_pos (setup.itemR m).hr_e_le (norm_le_one_of_closedD2 z))
        (hinj_pair hkl) (hinj_pair hkm) (hinj_pair hlm) hxy
    cornerSide := fun _ => true
    pkg := pkg
    private_hit_room := fun k => by
      obtain ⟨x, hx⟩ := pkg.q_core k
      let z₀ : Euc4 := DiffTop.cliffordParam 1 (0, 0)
      have hz₀_tub : z₀ ∈ DiffTop.cliffordTubularNhd 1 := by
        simp [z₀, DiffTop.cliffordTubularNhd, DiffTop.cliffordParam]
      have hz₀4 : z₀ ∈ Metric.closedBall (0 : Euc4) 4 :=
        Metric.ball_subset_closedBall (close2_cliffordTubularNhd_one_subset_ball4 hz₀_tub)
      have hx' : (S.whitney k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z₀ := by
        simpa [pkg, q, hCC_chart k, z₀] using hx
      have hpb_x := (hOwn_corner_pullback k x z₀ hz₀4 hx').1
      have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
        (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz₀4)
      have hx_pos : 0 < ‖(x : Euc 2)‖ := by
        refine norm_pos_iff.mpr fun h0 => ?_
        have hc0 : swarmW04GCoreParam (setup.itemR k).r_e 0 = 0 :=
          swarmW04H2_coreParam_zero (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
        rw [h0, hc0] at hpb_x
        have h1 := congrArg (fun v : Euc4 => |v 1|) hpb_x
        change |(0 : ℝ)| = |close2CornerEmbedUnit true ((setup.itemC k).ε_c • z₀) 1| at h1
        rw [abs_zero] at h1; linarith [hbd.2.2]
      have hx_lt : ‖(x : Euc 2)‖ < 7 / 16 := by
        by_contra hge; push Not at hge
        have hband := hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
        change (S.whitney k).core x = _ at hband
        rw [hx'] at hband
        exact Set.disjoint_left.mp (setup.hcollar_disj_tubNhd k)
          ⟨_, hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge, rfl⟩
          ⟨z₀, hz₀_tub, hband⟩
      refine ⟨x, hx, hx_pos, hx_lt, fun l y hy => ?_⟩
      by_cases hlk : l = k
      · subst hlk
        have hy' : (S.whitney l).core y = (setup.itemC l).cornerChart.chart.scaledEmbed z₀ := by
          simpa [pkg, q, hCC_chart l, z₀] using hy
        have hpb_y := (hOwn_corner_pullback l y z₀ hz₀4 hy').1
        have hcp_eq : swarmW04GCoreParam (setup.itemR l).r_e y.1 =
            swarmW04GCoreParam (setup.itemR l).r_e x.1 := by
          have h := hpb_y.trans hpb_x.symm
          ext i; fin_cases i
          · exact congrArg (fun v : Euc4 => v 1) h
          · exact congrArg (fun v : Euc4 => v 2) h
        exact Prod.ext rfl (Subtype.ext (swarmW04G_injective_coreParam
          (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le hcp_eq))
      · exfalso; exact pkg.q_clean k l (Ne.symm hlk) ⟨y, hy⟩
  }
  -- Step 6: Raw meridian & `Gfill.Z_core` clearances
  have hZcore_disj : Disjoint setup.Gfill.Z_core S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]
    intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Gfill.Z_core_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zcore k) hk4 hyZ
  have hZfine_disj : Disjoint setup.Z_fine S3.pkg.bodyObstacle_v4 := by
    rw [Set.disjoint_left]
    intro y hyZ hyObs
    rcases hyObs with (hStage | hCol) | hBody
    · rw [← hObs_eq] at hStage
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ
        (by rw [setup.Gfill.O_big_def]; exact Or.inl hStage)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hCol
      exact Set.disjoint_left.mp setup.Z_fine_avoid_O_big hyZ (setup.hcol_sub_big k hk)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp hBody
      have hk4 : y ∈ (setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
        rw [← hCC_chart k]
        exact Set.image_mono hball2_cl4
          (hk.elim (fun h => (L k).body_in_ball2 h) (fun h => (L k).puncture_in_ball2 h))
      exact Set.disjoint_left.mp (setup.hcorner_avoid_Zfine k) hk4 hyZ
  have hmerA_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianA.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianA.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hmerB_rng : ∀ k : S3.S.κ,
      Set.range (S3.pkg.lift k).meridianB.framing =
        (CC.chart k).chart.scaledEmbed '' Set.range swarmModelMeridianB.framing := fun k => by
    ext y; constructor
    · rintro ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, (pkg.rawMeridianB_framing_eq_model k p).symm⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, pkg.rawMeridianB_framing_eq_model k p⟩
  have hmerA_disj_W : ∀ k l : S3.S.κ,
      Disjoint (Set.range (S3.pkg.lift k).meridianA.framing) (Set.range (S3.S.whitney l).core) := by
    intro k l; rw [hmerA_rng k, hCC_chart k]
    by_cases hkl : k = l
    · subst hkl; rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
      have hQ := (hOwn_corner_pullback k x _
        (hball2_cl4 (swarmModelMeridianA_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
      linarith [(swarmModelMeridianA_framing_pos p).2, hQ.2.2.2]
    · exact (hFor_corner_disj k l hkl).mono_left
        (Set.image_mono (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4))
  have hmerB_disj_W : ∀ k l : S3.S.κ,
      Disjoint (Set.range (S3.pkg.lift k).meridianB.framing) (Set.range (S3.S.whitney l).core) := by
    intro k l; rw [hmerB_rng k, hCC_chart k]
    by_cases hkl : k = l
    · subst hkl; rw [Set.disjoint_left]
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩ ⟨x, hx⟩
      have hQ := (hOwn_corner_pullback k x _
        (hball2_cl4 (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩)) hx).2
      linarith [(swarmModelMeridianB_framing_pos p).2, hQ.2.1]
    · exact (hFor_corner_disj k l hkl).mono_left
        (Set.image_mono (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4))
  exact ⟨{
    setup := setup
    S3 := S3
    eκ := Equiv.refl _
    hcoreF := R.core_eq
    hcoreMapF := R.coreMap_eq
    hG_eq := R.G_eq
    hpair_fst := fun _ => rfl
    hpair_snd := fun _ => rfl
    houterCollar_eq := fun _ => rfl
    hchart_eq := hCC_chart
    hZcore_disj_bodyObs := hZcore_disj
    hZfine_disj_bodyObs := hZfine_disj
    hmerA_raw_disj_collar := fun k l => by
      rw [hmerA_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianA_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merA k)
    hmerB_raw_disj_collar := fun k l => by
      rw [hmerB_rng k]
      exact hmod_disj_col k l _ (swarmModelMeridianB_framing_subset_ball2.trans hball2_cl4)
        (setup.hcollar_disj_merB k)
    hmerA_raw_disj_whitney := hmerA_disj_W
    hmerB_raw_disj_whitney := hmerB_disj_W
    hF_small := R.A_final.F_small
    hF_lf := R.A_final.FG_lf.subset fun _ => Set.subset_union_left
    hF_bij := R.A_final.F_bij
    hG_bij := R.A_final.G_bij
  }⟩

/-- Direct unconditional `04H_ThinF` `SwarmW09Stage3Package` existence theorem. -/
theorem swarmW12_thinF_exists_stage3Package
    (η_fill : ControlRadius)
    (P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι)
    (A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))) :
    ∃ S3 : SwarmW09Stage3Package η_fill P,
      (∀ i : ι, (S3.S.F' i).core = (A.F i).core) ∧
      (∀ i : ι, (S3.S.G' i).core = (A.G i).core) := by
  obtain ⟨B⟩ := swarmW12_exists_preparedStage3Bundle η_fill P A
  exact ⟨B.S3, B.hcoreF, fun i => by rw [B.hG_eq]⟩

end PreparedBundle

end Poincare4DModern.Core
