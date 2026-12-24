import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2FillTransfer4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3NormalizationWitness4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4V3GeneralDual4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Fresh-dual geometry on the actual punctured Whitney base

This module identifies the actual normalized base chart and constructs
the germ at the private hit of the canonical contraction sphere. The
off-patch annulus and global body/cap avoidance remain requirements of
the final geometric closure; existence of a product germ alone does
not establish them.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Normalization

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M] {K : Set M} {b : FramedDiskBoundary M K}

/-- The normalization is the one actually selected by the tubing
constructor. This exposes its pointwise base formula, including outside
the core, for use with the product-meridian germ. -/
theorem Stage1PuncturedTubing.swarm_normalization
    {S : Set M} (T : Stage1PuncturedTubing b S) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ x : Euc2, 1 ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ j : Fin T.g, ∀ w : Euc2, ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter T.g j + punctureRadius T.g • w) =
          T.u j + T.δ j • w) ∧
      ∀ u v : Euc2,
        T.stage.baseMap (euc2ProdToEuc4 (u,v)) =
          T.F (euc2ProdToEuc4 (ψ.toEquiv u,v)) := by
  obtain ⟨ψ,hfix,hmap,heq⟩ :=
    SmoothModelSurfaceStage4D.ofMultiPuncturedBase_exists_normalization_v3
      T.hg T.u T.δ T.hδ0 T.hu_in T.hu_disj T.F T.UF T.hUF_open T.hF_cd T.hF_bij
      T.hF_dom T.hF_inj T.hF_K T.hF_b T.torusMap T.torusOpenDom
      T.htor_open T.htor_cd T.htor_bij T.htor_dom T.htor_inj T.htor_pw T.htor_K
      T.seamParam T.hseam_glue T.hbase_inter_torus T.hseam_open
  refine ⟨ψ,hfix,hmap,fun u v => ?_⟩
  rw [show T.stage.baseMap = _ from heq]
  simp only [euc4ToEuc2Prod_euc2ProdToEuc4]

omit [IsManifold (𝓘(ℝ,Euc4)) ∞ M] in
/-- A strict pre-normalization puncture clearance gives a strictly positive
bound for the fresh meridian patch radius in the actual normalized chart.
The bound also keeps the original base coordinates in any specified open
neighborhood of the private hit. -/
theorem Stage1PuncturedTubing.swarm_normalized_patch_room
    {S : Set M} (T : Stage1PuncturedTubing b S)
    (ψ : SmoothEucDiffeo 2)
    (hfix : ∀ x : Euc2, 1 ≤ ‖x‖ → ψ.toEquiv x = x)
    (hmap : ∀ j : Fin T.g, ∀ w : Euc2, ‖w‖ ≤ 1 →
        ψ.toEquiv (punctureCenter T.g j + punctureRadius T.g • w) =
          T.u j + T.δ j • w)
    {x : Euc2} (hx : ‖x‖ < 1)
    (hgap : ∀ j, T.δ j < ‖x - T.u j‖)
    {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
      ‖ψ.toEquiv.symm x‖ + ρ < 1 ∧
      (∀ j : Fin T.g, punctureRadius T.g + ρ <
        ‖ψ.toEquiv.symm x - punctureCenter T.g j‖) ∧
      ∀ v : ClosedD2, ψ.toEquiv (ψ.toEquiv.symm x + ρ • v.1) ∈ ball x a := by
  classical
  let c := ψ.toEquiv.symm x
  have hc : ‖c‖ < 1 := by
    by_contra! h
    have he := hfix c h
    rw [show ψ.toEquiv c = x from ψ.toEquiv.apply_symm_apply x] at he
    rw [← he] at h
    linarith
  have hgap' (j : Fin T.g) : punctureRadius T.g < ‖c - punctureCenter T.g j‖ := by
    by_contra! h
    have hp := punctureRadius_pos T.hg
    let w := (punctureRadius T.g)⁻¹ • (c - punctureCenter T.g j)
    have hw : ‖w‖ ≤ 1 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div, div_le_one hp]
      exact h
    have he : punctureCenter T.g j + punctureRadius T.g • w = c := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, add_sub_cancel]
    have h' := hmap j w hw
    rw [he, show ψ.toEquiv c = x from ψ.toEquiv.apply_symm_apply x] at h'
    have hn : ‖x - T.u j‖ ≤ T.δ j := by
      rw [h', add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (T.hδ0 j).le]
      exact mul_le_of_le_one_right (T.hδ0 j).le hw
    exact (not_le_of_gt (hgap j)) hn
  let gaps : Finset ℝ := insert (1 - ‖c‖)
    (Finset.univ.image (fun j : Fin T.g => ‖c - punctureCenter T.g j‖ - punctureRadius T.g))
  have hne : gaps.Nonempty := Finset.insert_nonempty _ _
  let g := gaps.min' hne
  have hg : 0 < g := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · linarith
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      linarith [hgap' j]
  have hopen : IsOpen (ψ.toEquiv ⁻¹' ball x a) :=
    isOpen_ball.preimage ψ.contDiff_toFun.continuous
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp hopen c (by
    change ψ.toEquiv c ∈ ball x a
    rw [show ψ.toEquiv c = x from ψ.toEquiv.apply_symm_apply x]
    exact mem_ball_self ha)
  refine ⟨min g e,lt_min hg he,?_⟩
  intro ρ hρ hr
  have hρg := hr.trans_le (min_le_left g e)
  have hge := Finset.min'_le gaps _ (Finset.mem_insert_self _ _)
  refine ⟨by change ‖c‖ + ρ < 1; linarith, ?_, ?_⟩
  · intro j
    have h := Finset.min'_le gaps _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    change punctureRadius T.g + ρ < ‖c - punctureCenter T.g j‖
    linarith
  · intro v
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le (mem_closedBall_zero_iff.mp v.2)).trans_lt
      (hr.trans_le (min_le_right g e))

end Normalization

section SphereGerm

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
  [IsManifold (𝓘(ℝ,Euc4)) ∞ M]

/-- Transversality in the reflected north-pole chart implies transversality
in the actual local hemisphere chart used by the regularity certificate.
Only the chain-rule inclusion of tangent ranges is needed. -/
theorem swarm_reflected_hit_transverse_local
    {K : Set M} (D : CInfFramedSphere M K) (q : SphereS2)
    {α : Euc2 → M} {x : Euc2}
    (h : IsManifoldTransverseAt 4 α
      (fun u : Euc2 => D.extMap (sphereReflectTo q (sphereS2HemispherePlus u),0)) x 0) :
    IsManifoldTransverseAt 4 α (sphereLocalCoreMap4D D q) x
      (sphereLocalCoord4D q) := by
  let τ : Euc2 → Euc 3 := fun u => sphereReflectTo q (sphereS2HemispherePlus u)
  have hτcd : ContDiff ℝ ∞ τ := (contDiff_sphereReflectTo q).comp contDiff_sphereS2HemispherePlus
  have hτ0 : τ 0 = q.1 := by
    have h0 : sphereS2HemispherePlus 0 = northPoleS2.1 := by
      ext i; fin_cases i <;> simp [sphereS2HemispherePlus,stereoDenom,northPoleS2]
    exact (congrArg (sphereReflectTo q) h0).trans (sphereReflectTo_northPole q)
  let ψ := sphereLocalInv4D q ∘ τ
  have hψ0 : ψ 0 = sphereLocalCoord4D q := by
    simp only [ψ,Function.comp_apply,hτ0,sphereLocalInv4D_self]
  have hψcd : ContDiffAt ℝ ∞ ψ 0 :=
    ((contDiffOn_sphereLocalInv4D q).contDiffAt
      ((isOpen_sphereLocalInvDom q).mem_nhds (hτ0.symm ▸ mem_sphereLocalInvDom_self q))).comp
        0 hτcd.contDiffAt
  have hg : (fun u : Euc2 => D.extMap (τ u,0)) =ᶠ[𝓝 (0:Euc2)]
      (sphereLocalCoreMap4D D q ∘ ψ) := by
    filter_upwards [hτcd.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_sphereLocalInvDom q).mem_nhds (hτ0.symm ▸ mem_sphereLocalInvDom_self q))] with u hu
    change D.extMap (τ u,0) = D.extMap (sphereLocalParam4D q (sphereLocalInv4D q (τ u)),0)
    rw [sphereLocalParam4D_sphereLocalInv4D q
      (sphereReflectTo_mem_sphere q (sphereS2HemispherePlus_mem_sphere u)) hu]
  intro heq
  let e := chartAt Euc4 (α x)
  have hEq0 : α x = D.extMap (τ 0, 0) := by
    rw [hτ0]
    simpa [sphereLocalCoreMap4D, sphereLocalParam4D_sphereLocalCoord4D] using heq
  have hspan := h hEq0
  change LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ fun u => D.extMap (τ u,0)) 0).toLinearMap = ⊤ at hspan
  have hβcd : ContMDiff (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞ (sphereLocalCoreMap4D D q) :=
    D.contMDiff_extMap.comp ((contDiff_sphereLocalParam4D q).prodMk contDiff_const).contMDiff
  have hβ : DifferentiableAt ℝ (e ∘ sphereLocalCoreMap4D D q) (ψ 0) := by
    rw [hψ0]
    have hm : sphereLocalCoreMap4D D q (sphereLocalCoord4D q) ∈ e.source := by
      rw [← heq]
      exact mem_chart_source Euc4 _
    have hmd : ContMDiffAt (𝓘(ℝ,Euc2)) (𝓘(ℝ,Euc4)) ∞
        (e ∘ sphereLocalCoreMap4D D q) (sphereLocalCoord4D q) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (e.open_source.mem_nhds hm)).comp _ hβcd.contMDiffAt
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hderiv : fderiv ℝ (e ∘ fun u => D.extMap (τ u,0)) 0 =
      (fderiv ℝ (e ∘ sphereLocalCoreMap4D D q) (ψ 0)).comp (fderiv ℝ ψ 0) := by
    rw [(hg.fun_comp e).fderiv_eq]
    exact fderiv_comp 0 hβ (hψcd.differentiableAt (by simp))
  rw [hderiv,hψ0] at hspan
  change LinearMap.range (fderiv ℝ (e ∘ α) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D q) (sphereLocalCoord4D q)).toLinearMap = ⊤
  apply top_unique
  rw [← hspan]
  apply sup_le_sup le_rfl
  rintro z ⟨v,rfl⟩
  exact ⟨(fderiv ℝ ψ 0) v,rfl⟩

end SphereGerm

section V4
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Q : P1APreparedStage3Output_piece η P}
  {C : ∀ k : Q.S.κ, P1APunctureChoice_piece Q k}
  {δ : ∀ k : Q.S.κ, (C k).Sizes}

/-- On the central band the actual thinning is constant in the base
coordinate. In particular the exact product-thinning hypothesis of the
germ meridian constructor is available at every private hit. -/
theorem P1ASeparatedBaseFamilies_piece.swarm_private_hit_thin_germ
    (B : P1ASeparatedBaseFamilies_piece Q C δ) (ρ : ∀ k, (B.base k).Thinning)
    (k : Q.S.κ) :
    ∃ (x : ClosedD2) (a : ℝ), (Q.S.whitney k).core x = Q.q k ∧
      0 < ‖(x : Euc2)‖ ∧ ‖(x : Euc2)‖ < Q.bandStart k ∧
      (∀ j, (δ k).1 j < ‖(x : Euc2) - (C k).u j‖) ∧
      0 < a ∧ ∀ y ∈ ball (x : Euc2) a, ∀ w : Euc2,
        (B.base k).F (ρ k) (euc2ProdToEuc4 (y,w)) =
          (Q.S.whitney k).extMap (euc2ProdToEuc4 (y,(ρ k).1 • w)) := by
  obtain ⟨x,hx,hpos,hroom,hgap,_⟩ := B.swarm_private_hit_retained ρ k
  refine ⟨x,Q.bandStart k - ‖(x : Euc2)‖,hx,hpos,hroom,hgap,sub_pos.mpr hroom,?_⟩
  intro y hy w
  have hy' : ‖y‖ < Q.bandStart k := by
    rw [mem_ball, dist_eq_norm] at hy
    have htri := norm_add_le (y - (x : Euc2)) (x : Euc2)
    rw [sub_add_cancel] at htri
    linarith
  unfold P1ABaseFamily_piece.F
  rw [Function.comp_apply, preparedThinMap_product_eq_v3,
    thinNormalScale_eq_rho (by linarith [(B.a_room k).2]) (by linarith [(B.a_room k).1])]

/-- The actual canonical contraction sphere has a regular product
straightening germ on the unique retained Whitney preimage. No
global embeddedness of the original Whitney handle is asserted. -/
theorem swarm_v4_exists_private_hit_germ
    (Qv : P1APreparedStage3Output_v4 η P) (hLift : SwarmCliffordModelLiftEq Qv)
    (k : Qv.Q.S.κ) {U : Set M} (hU : IsOpen U) (hqU : Qv.Q.q k ∈ U) :
    ∃ (D : SwarmV4ContractionSphere Qv k) (x : ClosedD2),
      (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
      0 < ‖(x : Euc2)‖ ∧ ‖(x : Euc2)‖ < Qv.Q.bandStart k ∧
      Nonempty (SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 U
        swarmContractionHitPole 1 1 D.sphere.extMap) := by
  obtain ⟨D⟩ := exists_swarm_contraction_on_v4 Qv hLift k
  obtain ⟨x,hx,hxpos,hxroom,hprivate⟩ := Qv.Q.private_hit_room k
  obtain ⟨y,hy,htr⟩ := D.hit_transverse
  have hyx : y = x := congrArg Prod.snd (hprivate k y hy)
  subst y
  have htr' := swarm_reflected_hit_transverse_local D.sphere swarmContractionHitPole htr
  let F := (Qv.Q.S.whitney k).extMap
  let p : StandardHandle := (x,⟨0,mem_closedBall_self zero_le_one⟩)
  have hF : F (euc2ProdToEuc4 (x.1,0)) = Qv.Q.q k :=
    ((Qv.Q.S.whitney k).extMap_eq p).trans hx
  have hγ : D.sphere.extMap (swarmContractionHitPole.1,0) = Qv.Q.q k :=
    (D.sphere.extMap_eq swarmContractionHitPole p.2).trans D.hit_eq
  let e := chartAt Euc4 (F (euc2ProdToEuc4 (x.1,0)))
  have hshift : IsManifoldTransverseAt 4
      (fun u : Euc2 => F (euc2ProdToEuc4 (x.1+u,0)))
      (sphereLocalCoreMap4D D.sphere swarmContractionHitPole) 0
      (sphereLocalCoord4D swarmContractionHitPole) := by
    intro heq
    have heq' : discCoreMap4D (Qv.Q.S.whitney k) x.1 =
        sphereLocalCoreMap4D D.sphere swarmContractionHitPole
          (sphereLocalCoord4D swarmContractionHitPole) := by
      simpa [discCoreMap4D,F] using heq
    have hh := htr' heq'
    change LinearMap.range (fderiv ℝ (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) x.1).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e ∘ sphereLocalCoreMap4D D.sphere swarmContractionHitPole)
        (sphereLocalCoord4D swarmContractionHitPole)).toLinearMap = ⊤ at hh
    simp only [add_zero] at heq
    change LinearMap.range (fderiv ℝ ((chartAt Euc4
      (F (euc2ProdToEuc4 (x.1 + 0,0)))) ∘
      fun u : Euc2 => F (euc2ProdToEuc4 (x.1+u,0))) 0).toLinearMap ⊔ _ = ⊤
    simp only [add_zero]
    change LinearMap.range (fderiv ℝ (fun u : Euc2 =>
      (e ∘ discCoreMap4D (Qv.Q.S.whitney k)) (x.1+u)) 0).toLinearMap ⊔ _ = ⊤
    rw [fderiv_comp_add_left,add_zero]
    exact hh
  refine ⟨D,x,hx,hxpos,hxroom,?_⟩
  let V : Set Euc4 := F ⁻¹' e.source
  have hV : IsOpen V := e.open_source.preimage (Qv.Q.S.whitney k).contMDiff_extMap.continuous
  have hzV : euc2ProdToEuc4 (x.1,0) ∈ V := mem_chart_source Euc4 _
  have hcd : ContDiffOn ℝ ∞ (e ∘ F) V :=
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas _)).comp
      (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn (fun _ hz => hz))
  let V' := V ∩ {z | Function.Bijective (fderiv ℝ (e ∘ F) z)}
  have hV' : IsOpen V' :=
    (hcd.continuousOn_fderiv_of_isOpen hV (by simp)).isOpen_inter_preimage hV
      isOpen_bijective_clm_euc4
  have hzV' : euc2ProdToEuc4 (x.1,0) ∈ V' :=
    ⟨hzV,Qv.Q.S.whitney_bij_fderiv k p⟩
  have hreg : ∀ z ∈ V', Function.Bijective (fderiv ℝ (chartAt Euc4 (F z) ∘ F) z) := by
    intro z hz
    exact (bijective_fderiv_chart_change
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
      (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffAt hz.1 (mem_chart_source Euc4 _)).mp hz.2
  have hmem : F (euc2ProdToEuc4 (x.1,0)) ∈ U := by rw [hF]; exact hqU
  have hr := D.regular swarmContractionHitPole p.2
  rw [← D.sphere.extMap_eq] at hr
  refine exists_core_and_blend_germ_in_chart (UF_W := V')
    hV' hzV' (Qv.Q.S.whitney k).contMDiff_extMap.contMDiffOn hreg hU hmem swarmContractionHitPole
    (by norm_num) (by norm_num) D.sphere.contMDiff_extMap.contMDiffOn (hγ.trans hF.symm) ?_ hshift
  exact hr

end V4

section FinalObstacles

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {δ_geom δ_out η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  (OG : TwoScaleProp16_1Output P δ_out η_fill)
  (T : ∀ k : OG.κ, Stage1PuncturedTubing (OG.b_W k)
    ((OG.outerCollar k).collarMap '' outerCollarInnerOpen))
  (A : ∀ k, Stage2BasisAttachments (T k).stage)

/-- The actual final grope of a selected family is anchored on its
original locally finite Whitney disc family. The piece-control
diameter proves local finiteness even for infinitely many Whitney
indices. -/
theorem swarm_final_gropes_lf (hPieces : Prop16_2GropePieceControl OG T A) :
    LocallyFinite (fun k =>
      ((A k).grope.toSmoothModelHeight2Grope4D
        (A k).finiteTopCapDoublePoints).toEmbeddedCappedGrope4D.carrier) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  let ε := chainControlRadius (gropeHeightRaisingRadius δ_out) 3 (by omega)
  have hsmall (k : OG.κ) : HasControlDiameter r ε (G k).toEmbeddedCappedGrope4D.carrier := by
    rw [SmoothModelGrope4D.toSmoothModelHeight2Grope4D_carrier]
    exact (hPieces.small k).mono (stage4_grope_carrier_subset_body_union_openCaps _)
  refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r OG.whitney_lf ?_
  intro R
  obtain ⟨L,_,hL⟩ := exists_bound_controlRadius_on_Iic ε R
  refine ⟨R+L,?_⟩
  intro k x hx hrx
  let p : attachingRegion := ⟨(boundaryS1ToD2 basePointS1,⟨0,mem_closedBall_self zero_le_one⟩),basePointS1.2⟩
  let y := (OG.b_W k).map p
  have hy : y ∈ (G k).toEmbeddedCappedGrope4D.carrier :=
    (G k).toEmbeddedCappedGrope4D.bdry_subset_carrier ⟨p,rfl⟩
  have hyW : y ∈ range (OG.whitney k).framing := ⟨p.1,(OG.whitney k).agrees_boundary p⟩
  have hh := (hsmall k x hx y hy).le.trans (hL _ hrx)
  have hdist : |(r x).1-(r y).1| ≤ L := by
    simpa [Subtype.dist_eq,Real.dist_eq] using hh
  exact ⟨y,hyW,by linarith [(abs_le.mp hdist).1]⟩

/-- The common exterior constraint for a fresh dual includes all
top-cap thickenings, all foreign bodies, all old collars (not just
their exterior halves), and the original obstacle. -/
def swarmFreshExterior (G : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k))
    (k : OG.κ) : Set M :=
  OG.obstacleW ∪ (⋃ l, range (OG.outerCollar l).collarMap) ∪
    (⋃ l, (G l).toEmbeddedCappedGrope4D.capsCarrier) ∪
    (⋃ l : {l : OG.κ // k ≠ l}, (G l.1).toEmbeddedCappedGrope4D.bodyCarrier)

/-- The exterior constraint on the actual grope family is a closed
set, not merely a finite union of pointwise conditions. This is the
closed obstacle suitable for shrinking sphere normal framings. -/
theorem swarm_final_grope_closed_obstacles (hPieces : Prop16_2GropePieceControl OG T A) :
    let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
    ∀ k, IsClosed (G k).toEmbeddedCappedGrope4D.bodyCarrier ∧
      IsClosed (swarmFreshExterior OG G k) := by
  let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hb (k : OG.κ) : IsCompact (G k).toEmbeddedCappedGrope4D.bodyCarrier := by
    simp only [G,SmoothModelGrope4D.toSmoothModelHeight2Grope4D_bodyCarrier]
    exact (A k).grope.isCompact_bodyCarrier
  have hc (k : OG.κ) : IsCompact (G k).toEmbeddedCappedGrope4D.capsCarrier := by
    simp only [G,SmoothModelGrope4D.toSmoothModelHeight2Grope4D_capsCarrier]
    exact (A k).grope.isCompact_capsCarrier
  have hlf := swarm_final_gropes_lf OG T A hPieces
  have hblf := hlf.subset fun k => (G k).toEmbeddedCappedGrope4D.bodyCarrier_subset_carrier
  have hclf := hlf.subset fun k => (G k).toEmbeddedCappedGrope4D.capsCarrier_subset_carrier
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hAnnulus : IsCompact (outerCollarAnnulus : Set StandardHandle) :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp hAnnulus
  have hcol := OG.outerCollar_lf.isClosed_iUnion fun l =>
    (isCompact_range (OG.outerCollar l).isEmbedding.continuous).isClosed
  dsimp only
  intro k
  exact ⟨(hb k).isClosed, ((OG.isClosed_obstacleW.union hcol).union
    (hclf.isClosed_iUnion fun l => (hc l).isClosed)).union
      ((hblf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun l : {l : OG.κ // k ≠ l} => (hb l.1).isClosed)⟩

/-- The full exterior constraint contains the exact V3 exterior
obstacle, including its closed collar halves. -/
theorem swarmFreshExterior_contains_obstacleWExt
    (G : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) (k : OG.κ) :
    OG.obstacleWExt ⊆ swarmFreshExterior OG G k := by
  refine union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left)) ?_
  refine (iUnion_subset fun l => (Set.image_subset_range _ _).trans
    (subset_iUnion (fun l => range (OG.outerCollar l).collarMap) l)).trans ?_
  exact subset_union_right.trans (subset_union_left.trans subset_union_left)

/-- Promote a regular meridian which avoids the single combined exterior
constraint to the exact V3 sphere type. The framing and the smooth
extension are literally unchanged. -/
def swarmFreshSphereWeaken
    (G : ∀ k : OG.κ, SmoothModelHeight2Grope4D (OG.b_W k)) (k : OG.κ)
    {K₀ : Set M} (D : CInfFramedSphere M K₀)
    (hD : Disjoint (range D.framing) (swarmFreshExterior OG G k)) :
    CInfFramedSphere M OG.obstacleWExt where
  framing := D.framing
  disjoint_K := hD.mono_right (swarmFreshExterior_contains_obstacleWExt OG G k)
  locally_injective := D.locally_injective
  extMap := D.extMap
  contMDiff_extMap := D.contMDiff_extMap
  extMap_eq := D.extMap_eq

end FinalObstacles

section CanonicalAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r
    (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  (Qv : P1APreparedStage3Output_v4 (stage4TwoRoundEta_v4 η_fill) P)
  {C : ∀ k : Qv.Q.S.κ, P1APunctureChoice_piece Qv.Q k}
  {δ : ∀ k : Qv.Q.S.κ, (C k).Sizes}
  (B : P1ASeparatedBaseFamilies_piece Qv.Q C δ) (ρ : ∀ k, (B.base k).Thinning)
  (t : ∀ k, P1ATorusChartPieces_piece (C k) (δ k) ((B.base k).F (ρ k)))
  (A : ∀ k, Stage2BasisAttachments (P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)).stage)

/-- The exact final fresh-dual certificate on the selected actual gropes
follows from their contraction germs and explicit closing-region
clearances. All patch normalization, positive patch-radius selection,
higher-stage clearance, unique hit, tangent transversality and sign
are derived, not included in the residual hypotheses.

The remaining geometric hypotheses are intentional: they assert
clearance of the straightened contraction core and normal annulus
from the actual already-attached grope, and joint control diameter.
Neither the existence of selected tori and Stage 2 attachments nor
these closing clearances is asserted by this conditional assembly.
-/
theorem swarm_v4_freshDual_of_selected_germs
    (hPieces : Prop16_2GropePieceControl Qv.Q.toOG_twoRound
      (fun k => P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)) A)
    (hGeom :
      let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
      ∀ k : Qv.Q.S.κ,
        ∃ (D : SwarmV4ContractionSphere Qv k) (x : ClosedD2) (U : Set M)
          (L : SwarmGermStraighteningData (Qv.Q.S.whitney k).extMap x.1 U
            swarmContractionHitPole 1 1 D.sphere.extMap)
          (a : ℝ) (O : Set M),
          (Qv.Q.S.whitney k).core x = Qv.Q.q k ∧
          0 < a ∧ (ρ k).1 ≤ L.r_patch ∧
          Disjoint (L.Φ '' L.W_Φ) (stage3WhitneyObstacle P Qv.Q.S.F') ∧
          (∀ u : Euc2, (ρ k).1 < ‖u‖ → ‖u‖ ≤ L.r_patch →
            ∀ v : Euc2, ‖v‖ < a →
              (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (x.1+v,u)) ∉
                (G k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
          (∀ q : SphereS2, q.1 ∉ L.patch₀ '' ball (0:Euc2) L.r_patch →
            L.Ψ (D.sphere.core q) ∉ (G k).toEmbeddedCappedGrope4D.bodyCarrier) ∧
          (∀ q : SphereS2, L.Ψ (D.sphere.core q) ∉ swarmFreshExterior Qv.Q.toOG_twoRound G k) ∧
          IsOpen O ∧ (∀ q : SphereS2, L.Ψ (D.sphere.core q) ∈ O) ∧
          HasControlDiameter r
            (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
            ((G k).toEmbeddedCappedGrope4D.carrier ∪ O)) :
    Nonempty (P1AStage4FreshDualData Qv.Q.toOG_twoRound
      (fun k => (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints)) := by
  classical
  let OG := Qv.Q.toOG_twoRound
  let T k := P1ATorusChartPieces_piece.tubing (B.base k) (ρ k) (t k)
  let G k := (A k).grope.toSmoothModelHeight2Grope4D (A k).finiteTopCapDoublePoints
  have hClosed := swarm_final_grope_closed_obstacles OG T A hPieces
  have hlocal (k : OG.κ) :
      ∃ (D : CInfFramedSphere M OG.obstacleWExt) (p : C(ClosedD2,SphereS2))
        (c : Euc2) (s : ℝ),
        (∀ q : SphereS2, ∀ v : ClosedD2, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D.framing (q,v)) ∘ sphereLocalFramedMap4D D q)
            (euc2ProdToEuc4 (sphereLocalCoord4D q,v.1)))) ∧
        IsEmbedding p ∧ p ⟨0,mem_closedBall_self zero_le_one⟩ = swarmContractionHitPole ∧
        0 < s ∧ ‖c‖ + s < 1 ∧
        (∀ j : Fin (G k).stage1.toThickened.genus,
          punctureRadius (G k).stage1.toThickened.genus + s <
            ‖c-punctureCenter (G k).stage1.toThickened.genus j‖) ∧
        (∀ u v : ClosedD2, D.framing (p u,v) =
          (G k).stage1.baseMap (euc2ProdToEuc4 (c+s•v.1,u.1))) ∧
        Disjoint (D.framing '' {q : SphereS2 × ClosedD2 | q.1 ∉ range p})
          (G k).toEmbeddedCappedGrope4D.bodyCarrier ∧
        Disjoint (range D.framing) (swarmFreshExterior OG G k) ∧
        HasControlDiameter r
          (chainControlRadius (gropeHeightRaisingRadius (p1aRebasedOuterRadius η_fill)) 3 (by omega))
          ((G k).toEmbeddedCappedGrope4D.carrier ∪ range D.framing) := by
    obtain ⟨D,x,U,L,a,O,hx,ha,hle,hK,hAnn,hOut,hExt,hO,hOC,hSmall⟩ := hGeom k
    obtain ⟨y,hy,_,hyroom,hprivate⟩ := Qv.Q.private_hit_room k
    have hxy : x = y := congrArg Prod.snd (hprivate k x hx)
    have hxroom : ‖(x : Euc2)‖ < Qv.Q.bandStart k := hxy.symm ▸ hyroom
    have hxgap (j : Fin (C k).g) : (δ k).1 j < ‖(x : Euc2) - (C k).u j‖ :=
      ((δ k).2 j).2.trans_lt ((C k).private_hit_clear x hx j)
    let a' := min a (Qv.Q.bandStart k - ‖(x : Euc2)‖)
    have ha' : 0 < a' := lt_min ha (sub_pos.mpr hxroom)
    have hThin : ∀ z ∈ ball (x : Euc2) a', ∀ v ∈ ClosedD2,
        (B.base k).F (ρ k) (euc2ProdToEuc4 (z,v)) =
        (Qv.Q.S.whitney k).extMap (euc2ProdToEuc4 (z,(ρ k).1 • v)) := by
      intro z hz v _
      have hz' : ‖z‖ < Qv.Q.bandStart k := by
        have hdist := (mem_ball.mp hz).trans_le (min_le_right _ _)
        rw [dist_eq_norm] at hdist
        have htri := norm_add_le (z - (x : Euc2)) (x : Euc2)
        rw [sub_add_cancel] at htri
        linarith
      unfold P1ABaseFamily_piece.F
      rw [Function.comp_apply,preparedThinMap_product_eq_v3,
        thinNormalScale_eq_rho (by linarith [(B.a_room k).2]) (by linarith [(B.a_room k).1])]
    obtain ⟨ψ,hfix,hmap,hbase⟩ := (T k).swarm_normalization
    obtain ⟨R,hR,hRoom⟩ := (T k).swarm_normalized_patch_room ψ hfix hmap
      (hxroom.trans ((Qv.Q.bandStart_lt_half k).trans (by norm_num))) hxgap ha'
    obtain ⟨F,p,s,hs,hsR,hp,hpc,hreg,hMer,hClose,hAvoid,hSub⟩ :=
      exists_product_meridian_from_germ L (ρ k).2.1 hle ha' hThin ψ D.sphere D.regular
        (c_η := 1) (δ_w := 1) (by norm_num) (by norm_num)
        (fun q _ v _ => by simp) hK hR (hClosed k).1
        (fun u hu hu' v hv => hAnn u hu hu' v (hv.trans_le (min_le_left _ _)))
        hOut (hClosed k).2 hExt hO hOC
    obtain ⟨hroom,hgap,_⟩ := hRoom s hs hsR
    let F' := swarmFreshSphereWeaken OG G k F hAvoid
    refine ⟨F',p,ψ.toEquiv.symm x.1,s,hreg,hp,hpc,hs,hroom,hgap,?_,hClose,hAvoid,?_⟩
    · intro u v
      change F.framing (p u,v) = (T k).stage.baseMap _
      rw [hbase]
      exact hMer u v
    · exact hSmall.mono (union_subset_union (Subset.rfl) hSub)
  choose D patch c s hReg hEmb hCenter hPos hRoom hGap hMer hClose hAvoid hSmall using hlocal
  have hForeign (k l : OG.κ) (hne : k ≠ l) :
      Disjoint (range (D k).framing) (G l).toEmbeddedCappedGrope4D.bodyCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l : {l : OG.κ // k ≠ l} =>
      (G l.1).toEmbeddedCappedGrope4D.bodyCarrier) ⟨l,hne⟩).trans subset_union_right)
  have hCaps (k l : OG.κ) : Disjoint (range (D k).framing) (G l).toEmbeddedCappedGrope4D.capsCarrier :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => (G l).toEmbeddedCappedGrope4D.capsCarrier) l).trans
      (subset_union_right.trans subset_union_left))
  have hCol (k l : OG.κ) : Disjoint (range (D k).framing) (range (OG.outerCollar l).collarMap) :=
    (hAvoid k).mono_right ((subset_iUnion (fun l => range (OG.outerCollar l).collarMap) l).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  exact ⟨P1AStage4FreshDualData.ofGeneralProductMeridians OG G D hReg patch (fun _ => swarmContractionHitPole)
    hEmb hCenter c s hPos hRoom hGap hMer hClose hForeign hCaps (fun k => hCol k k) hSmall
    (fun k l _ => hCol k l)⟩

end CanonicalAssembly

#print axioms swarm_v4_freshDual_of_selected_germs
#print axioms swarm_final_gropes_lf
#print axioms swarm_final_grope_closed_obstacles
#print axioms swarm_reflected_hit_transverse_local
#print axioms swarm_v4_exists_private_hit_germ
#print axioms Stage1PuncturedTubing.swarm_normalization
#print axioms Stage1PuncturedTubing.swarm_normalized_patch_room
#print axioms P1ASeparatedBaseFamilies_piece.swarm_private_hit_thin_germ

end Poincare4DModern.Core
