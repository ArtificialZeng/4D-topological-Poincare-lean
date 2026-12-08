import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03A2_GlobalDpBoxes4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03B1: Open Regularity & Per-Label Polar Boxes
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B1_PolarBoxSetup4D`)

Pre-Stage-1 regularity and polar-box builder (strictly `< 600` lines, generic `ControlRadius`):
1. `sub24Neck_disc_open_bij_fderiv`: open neighborhood of `ClosedD2 ×ˢ ClosedD2` on which `D.extMap`
   has bijective chart differential everywhere.
2. `sub24Neck_exists_polarBox_one`: constructs `(δ_box, θ_box) > 0` for each label `l` so that
   `P_big l := C_l '' sub24NeckPolarBox (cliffR0² + 2 * δ_box) (2 * θ_box)` avoids `Z_base`,
   all double-point boxes `dpBox p (3 * r_p p)`, all outer collars, all foreign Whitney cores,
   and all foreign `exactNeckAndSlab`, while `s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∩ P_big l ⊆
   C_l '' sub24NeckNarrowModelShell`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

/-! ## Section 1: Open Regularity Neighborhood of `CInfFramedDisc.extMap` -/

section OpenBijFderiv

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

lemma sub24Neck_disc_open_bij_fderiv
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (D : CInfFramedDisc b)
    (hD : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ U : Set Euc4, IsOpen U ∧
      euc2ProdToEuc4 '' (ClosedD2 ×ˢ ClosedD2) ⊆ U ∧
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
    have hdet_cont : ContinuousOn (fun z => LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap) V₀ :=
      sub24Neck_continuous_det_clm4.comp_continuousOn (hcd.continuousOn_fderiv_of_isOpen hV₀_open (by simp))
    refine ⟨V₀ ∩ {z | LinearMap.det (fderiv ℝ (e ∘ D.extMap) z).toLinearMap ≠ 0},
      hdet_cont.isOpen_inter_preimage hV₀_open isOpen_ne,
      ⟨mem_chart_source Euc4 _, (sub24Neck_bijective_iff_det_ne_zero _).mp (hD p)⟩, fun z hz => ?_⟩
    have hbij_e : Function.Bijective (fderiv ℝ (e ∘ D.extMap) z) :=
      (sub24Neck_bijective_iff_det_ne_zero _).mpr hz.2
    let e' := chartAt Euc4 (D.extMap z)
    let φ : Euc4 → Euc4 := e' ∘ e.symm
    let ψ : Euc4 → Euc4 := e ∘ e'.symm
    have htr_cd : ContDiffAt ℝ ∞ φ (e (D.extMap z)) := by
      have hsym_pt : e.symm (e (D.extMap z)) = D.extMap z := e.left_inv hz.1
      have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e' (e.symm (e (D.extMap z))) :=
        hsym_pt.symm ▸ (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap z)).contMDiffAt
          (e'.open_source.mem_nhds (mem_chart_source Euc4 (D.extMap z)))
      have hmd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e (D.extMap z)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := D.extMap z₀)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source hz.1))
      exact contMDiffAt_iff_contDiffAt.mp (hmd1.comp (e (D.extMap z)) hmd2)
    have htr_inv_cd : ContDiffAt ℝ ∞ ψ (e' (D.extMap z)) := by
      have hsym_pt : e'.symm (e' (D.extMap z)) = D.extMap z := e'.left_inv (mem_chart_source Euc4 _)
      have hmd1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (e'.symm (e' (D.extMap z))) :=
        hsym_pt.symm ▸ (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := D.extMap z₀)).contMDiffAt
          (e.open_source.mem_nhds hz.1)
      have hmd2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e'.symm (e' (D.extMap z)) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℝ, Euc4)) (x := D.extMap z)).contMDiffAt
          (e'.open_target.mem_nhds (mem_chart_target Euc4 (D.extMap z)))
      exact contMDiffAt_iff_contDiffAt.mp (hmd1.comp (e' (D.extMap z)) hmd2)
    have hL_ev : (ψ ∘ φ) =ᶠ[𝓝 (e (D.extMap z))] id := by
      filter_upwards [(e.symm.isOpen_inter_preimage e'.open_source).mem_nhds
        ⟨e.map_source hz.1, by
          change e.symm (e (D.extMap z)) ∈ e'.source
          rw [e.left_inv hz.1]; exact mem_chart_source Euc4 _⟩] with w hw
      simp only [ψ, φ, Function.comp_apply, id_eq]; rw [e'.left_inv hw.2, e.right_inv hw.1]
    have hR_ev : (φ ∘ ψ) =ᶠ[𝓝 (e' (D.extMap z))] id := by
      filter_upwards [(e'.symm.isOpen_inter_preimage e.open_source).mem_nhds
        ⟨mem_chart_target Euc4 (D.extMap z), by
          change e'.symm (e' (D.extMap z)) ∈ e.source
          rw [e'.left_inv (mem_chart_source Euc4 _)]; exact hz.1⟩] with w hw
      simp only [ψ, φ, Function.comp_apply, id_eq]; rw [e.left_inv hw.2, e'.right_inv hw.1]
    have hφ_eq : φ (e (D.extMap z)) = e' (D.extMap z) := by
      change e' (e.symm (e (D.extMap z))) = _; rw [e.left_inv hz.1]
    have hψ_eq : ψ (e' (D.extMap z)) = e (D.extMap z) := by
      change e (e'.symm (e' (D.extMap z))) = _; rw [e'.left_inv (mem_chart_source Euc4 _)]
    have h1d := htr_cd.differentiableAt (by simp)
    have h2d := htr_inv_cd.differentiableAt (by simp)
    have hcompL : (fderiv ℝ ψ (e' (D.extMap z))).comp (fderiv ℝ φ (e (D.extMap z))) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := fderiv_comp (e (D.extMap z)) (hφ_eq.symm ▸ h2d) h1d
      rw [hφ_eq, hL_ev.fderiv_eq, fderiv_id] at hc; exact hc.symm
    have hcompR : (fderiv ℝ φ (e (D.extMap z))).comp (fderiv ℝ ψ (e' (D.extMap z))) =
        ContinuousLinearMap.id ℝ Euc4 := by
      have hc := fderiv_comp (e' (D.extMap z)) (hψ_eq.symm ▸ h1d) h2d
      rw [hψ_eq, hR_ev.fderiv_eq, fderiv_id] at hc; exact hc.symm
    have htr_bij : Function.Bijective (fderiv ℝ φ (e (D.extMap z))) := by
      refine ⟨fun a b hab => ?_, fun b => ⟨fderiv ℝ ψ (e' (D.extMap z)) b, ?_⟩⟩
      · have := congrArg (fderiv ℝ ψ (e' (D.extMap z))) hab
        simpa [ContinuousLinearMap.comp_apply] using
          (congrFun (congrArg DFunLike.coe hcompL) a).symm.trans
            (this.trans (congrFun (congrArg DFunLike.coe hcompL) b))
      · exact congrFun (congrArg DFunLike.coe hcompR) b
    have hev_comp : (e' ∘ D.extMap) =ᶠ[𝓝 z] (φ ∘ (e ∘ D.extMap)) := by
      filter_upwards [hV₀_open.mem_nhds hz.1] with w hw
      simp only [φ, Function.comp_apply]; rw [e.left_inv hw]
    rw [hev_comp.fderiv_eq, fderiv_comp z h1d ((hcd.contDiffAt (hV₀_open.mem_nhds hz.1)).differentiableAt (by simp))]
    exact htr_bij.comp hbij_e
  choose V hV_open hV_mem hV_bij using hpt
  refine ⟨⋃ p : StandardHandle, V p, isOpen_iUnion hV_open, ?_, fun z hz => ?_⟩
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    exact Set.mem_iUnion.mpr ⟨(⟨u, hu⟩, ⟨v, hv⟩), hV_mem _⟩
  · rcases Set.mem_iUnion.mp hz with ⟨p, hzp⟩; exact hV_bij p z hzp

end OpenBijFderiv

/-! ## Section 2: Per-Label Polar Boxes `P_box l ⊂ P_mid l ⊂ P_big l` -/

section PolarBoxSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Neck_isCompact_v0ModelNeckAndSlab : IsCompact v0ModelNeckAndSlab := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hN_cpt : IsCompact v0ModelExactNeck := by
    have hcl : IsClosed swarmContractionNeck :=
      isClosed_le (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val).abs) continuous_const
    have hcont : Continuous (fun u : SphereS2 => swarmBlendNeckShifted (1 / 16) (u.1, 0)) :=
      (contDiff_swarmBlendNeckShifted (1 / 16)).continuous.comp (continuous_subtype_val.prodMk continuous_const)
    exact hcl.isCompact.image hcont
  have hS_cpt : IsCompact v0ModelOuterSlab := by
    have hcl : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
        (isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
    exact hcl.isCompact.image swarmModelMeridianB.framing.continuous
  exact hN_cpt.union hS_cpt

set_option maxHeartbeats 1200000 in
/-- Constructs `(δ_box, θ_box) > 0` at label `l` so that `P_big l` avoids `Z_base`, all `dpBox`,
all outer collars, all foreign Whitney cores, and all foreign `exactNeckAndSlab`, while
`s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∩ P_big l ⊆ C_l '' sub24NeckNarrowModelShell`. -/
theorem sub24Neck_exists_polarBox_one
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D}
    (hrgt : ∀ l, cliffR0 < r_ext l) (hrle : ∀ l, r_ext l ≤ 9 / 64)
    (hD_sub : ∀ l, (D_ext l).disc ⊆ Metric.ball (0 : Euc 2) (7 / 16))
    (hParam : ∀ l, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney l) ((D_ext l).φ u) =
        (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l) u))
    (hFor : ∀ l m : Qv.Q.S.κ, m ≠ l → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext l ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart l).chart.scaledEmbed z)
    {Z_base : Set M} (hZb_cl : IsClosed Z_base)
    (hZb_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_base)
    (hCr_sub_Zb : extra05E_crescentUnion Qv ⊆ Z_base)
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (l : Qv.Q.S.κ) :
    ∃ (δ_box θ_box : ℝ),
      0 < δ_box ∧ 0 < θ_box ∧
      cliffR0 ^ 2 + 2 * δ_box ≤ r_ext l ^ 2 ∧
      2 * θ_box < Real.pi / 4 ∧
      (let P_big := (Qv.Q.cornerChart l).chart.scaledEmbed ''
          sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box) (2 * θ_box)
       P_big ⊆ (Qv.Q.cornerChart l).chart.imgBall ∧
       Disjoint P_big Z_base ∧
       (∀ p, Disjoint P_big (dp.dpBox p (3 * dp.r_p p))) ∧
       (∀ k, Disjoint P_big (Set.range (Qv.Q.S.outerCollar k).collarMap)) ∧
       (∀ k, k ≠ l → Disjoint P_big (Set.range (Qv.Q.S.whitney k).core)) ∧
       (∀ k, k ≠ l → Disjoint P_big (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) ∧
       s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∩ P_big ⊆
         (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let C := (Qv.Q.cornerChart l).chart
  have hR4 : 4 * C.scale < C.radius := (Qv.Q.cornerChart l).scale_four
  have hC_inj4 : Set.InjOn C.scaledEmbed (Metric.closedBall (0 : Euc4) 4) := C.scaledEmbed_injOn hR4.le
  obtain ⟨θ_ns, hθns0, hθns_lt, hGap_ns, hGap_bdy, _, _⟩ := sub24Neck_exists_polar_gap_theta
  have hθns_pi4 : θ_ns < Real.pi / 4 := hθns_lt.trans (by linarith [Real.pi_gt_three])
  have hr0_l : 0 < r_ext l := cliffR0_pos.trans (hrgt l)
  have hrext_14 : r_ext l ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith [hrle l]
  have hρgap_pos : 0 < r_ext l ^ 2 - cliffR0 ^ 2 := by nlinarith [cliffR0_pos, hrgt l]
  have hColU_cl : IsClosed (⋃ k : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar k).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun k =>
      (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hForW_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) := by
    refine (Qv.Q.S.whitney_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact (Qv.Q.S.whitney k).range_core_subset hy'
    · exact isClosed_iUnion_of_finite fun _ => (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed
  have hForNS_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    refine (hFull.cornerChart_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩
      rcases hy' with ⟨w, hw, rfl⟩ | ⟨z, hz, rfl⟩
      · exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨w, hw, rfl⟩))), rfl⟩
      · exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
          ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
            (v0ModelNeckAndSlab_subset_ball2 (Or.inr hz))), rfl⟩
    · exact isClosed_iUnion_of_finite fun _ => by
        have hEq : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k =
            (Qv.Q.cornerChart k).chart.scaledEmbed '' v0ModelNeckAndSlab := by
          ext x; constructor
          · rintro (⟨q, hq, rfl⟩ | ⟨z, hz, rfl⟩)
            · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, rfl⟩
            · exact ⟨_, Or.inr hz, rfl⟩
          · rintro ⟨_, (⟨q, hq, rfl⟩ | hz), rfl⟩
            · exact Or.inl ⟨q, hq, rfl⟩
            · exact Or.inr ⟨_, hz, rfl⟩
        rw [hEq]
        exact (sub24Neck_isCompact_v0ModelNeckAndSlab.image_of_continuousOn
          (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
            (v0ModelNeckAndSlab_subset_ball2.trans
              ((Metric.ball_subset_ball (by norm_num)).trans Metric.ball_subset_closedBall)))).isClosed
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hForBdy_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l),
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := by
    refine (Qv.Q.transverse_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hA | hB⟩
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ hA))
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ hB))
    · exact isClosed_iUnion_of_finite fun _ =>
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).isEmbedding.continuous).isClosed.union
          (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed
  let Z_forb : Set M :=
    Z_base ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ k, Set.range (Qv.Q.S.outerCollar k).collarMap) ∪
      (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) ∪
      (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪
      (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l),
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
        Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)
  have hZforb_cl : IsClosed Z_forb :=
    ((((hZb_cl.union Qv.Q.S.isClosed_obstacleW).union hColU_cl).union hForW_cl).union hForNS_cl).union hForBdy_cl
  have hKq_avoid : ∀ z ∈ DiffTop.ModelWhitneyQuarter, cliffRhoSq z ≤ cliffR0 ^ 2 → C.scaledEmbed z ∉ Z_forb := by
    intro z hzQ hrho hzF
    obtain ⟨x, hxD, hxEq⟩ := sub24Neck_extDisc_covers_quarter l hr0_l (hD_sub l) (hParam l) hzQ
      (hrho.trans (by nlinarith [cliffR0_pos, hrgt l]))
    rw [← hxEq] at hzF
    have hx_half : ‖(x : Euc 2)‖ < 1 / 2 := by
      have : ‖(x : Euc 2)‖ < 7 / 16 := mem_ball_zero_iff.mp (hD_sub l hxD)
      linarith
    rcases hzF with (((((hZ | hObs) | hCol) | hForW) | hForNS) | hForBdy)
    · exact Set.disjoint_left.mp (hZb_whit l) ⟨x, rfl⟩ hZ
    · exact Set.disjoint_left.mp (Qv.Q.S.whitney l).disjoint_K ((Qv.Q.S.whitney l).range_core_subset ⟨x, rfl⟩) hObs
    · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqEq⟩
      by_cases hkl : k = l
      · subst hkl
        by_cases hq : (1 / 2 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖
        · exact Qv.Q.central_core_clear k x (by linarith) ⟨q, hq, hqEq⟩
        · push Not at hq
          rw [Qv.Q.inner_match k q hq.le] at hqEq
          have hq14 : (1 / 4 : ℝ) ≤ ‖(q.1.1 : Euc 2)‖ := q.2
          have h12 : (1 / 2 : ℝ) ≤ ‖((preparedInnerHandle q hq.le).1 : Euc 2)‖ := by
            change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • (q.1.1 : Euc 2)‖
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
          by_cases hq2 : (q.1.2 : Euc 2) = 0
          · have hEq_core : (Qv.Q.S.whitney k).core (preparedInnerHandle q hq.le).1 = (Qv.Q.S.whitney k).core x := by
              have : preparedInnerHandle q hq.le = ((preparedInnerHandle q hq.le).1, ⟨0, mem_closedBall_self zero_le_one⟩) :=
                Prod.ext rfl (Subtype.ext hq2)
              rw [← hqEq]; exact congrArg (Qv.Q.S.whitney k).framing this.symm
            have hne_u : (preparedInnerHandle q hq.le).1 ≠ x := fun h => by rw [h] at h12; linarith
            linarith [Qv.badCentral k _ ⟨k, x, fun h => hne_u (congrArg Prod.snd h), hEq_core⟩]
          · have hpeq := Qv.Q.band_regular_injective k (preparedInnerHandle q hq.le)
              (x, ⟨0, mem_closedBall_self zero_le_one⟩)
              (Or.inr ((Qv.Q.bandStart_lt_half k).le.trans h12)) (Or.inl rfl) (Or.inl hq2) hqEq
            exact hq2 (congrArg (fun a : StandardHandle => (a.2 : Euc 2)) hpeq)
      · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨x, rfl⟩ ⟨q, hqEq⟩
    · rcases Set.mem_iUnion.mp hForW with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hkl, y, hyEq⟩
      have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 :=
        Metric.ball_subset_closedBall (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2
      exact hFor l k hkl y z hz2 (hrho.trans (by nlinarith [cliffR0_pos, hrgt l])) (hyEq.trans hxEq)
    · rcases Set.mem_iUnion.mp hForNS with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨hkl, hNS⟩
      have hSub_img : SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ (Qv.Q.cornerChart k).chart.imgBall := by
        rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
        · exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
            ⟨_, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (v0ModelNeckAndSlab_subset_ball2 (Or.inl ⟨w, hw, rfl⟩))), rfl⟩
        · exact (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
            ⟨w, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (v0ModelNeckAndSlab_subset_ball2 (Or.inr hw))), rfl⟩
      have hMem_l : C.scaledEmbed z ∈ C.imgBall :=
        C.scaledEmbed_subset_imgBall hR4.le ⟨z, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (cliffRhoSq_lt_bounds cliffR0_pos.le (by linarith [cliffR0_lt_16]) hrho).2.2.2.2), rfl⟩
      exact Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hkl) (hSub_img hNS) (hxEq ▸ hMem_l)
    · rcases Set.mem_iUnion.mp hForBdy with ⟨k, hk⟩
      rcases Set.mem_iUnion.mp hk with ⟨_, hA | hB⟩
      · rcases hA with ⟨a, haEq⟩
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k))
          ⟨a.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary a]; exact haEq⟩
          (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
      · rcases hB with ⟨b, hbEq⟩
        exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k))
          ⟨b.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary b]; exact hbEq⟩
          (Set.mem_iUnion.mpr ⟨l, x, rfl⟩)
  let B_max := sub24NeckPolarBox (r_ext l ^ 2) θ_ns
  have hBmax_cpt : IsCompact B_max := isCompact_sub24NeckPolarBox (sq_nonneg _) hrext_14 hθns_pi4
  have hBmax_sub2 : B_max ⊆ Metric.ball (0 : Euc4) 2 := sub24NeckPolarBox_sub_ball2 (sq_nonneg _) hrext_14
  have hC_contB : ContinuousOn C.scaledEmbed B_max :=
    (C.scaledEmbed_continuousOn hR4.le).mono (hBmax_sub2.trans (Metric.ball_subset_ball (by norm_num)) |>.trans Metric.ball_subset_closedBall)
  let K_bad : Set Euc4 := B_max ∩ C.scaledEmbed ⁻¹' Z_forb
  have hKbad_cpt : IsCompact K_bad :=
    hBmax_cpt.of_isClosed_subset (hC_contB.preimage_isClosed_of_isClosed hBmax_cpt.isClosed hZforb_cl) Set.inter_subset_left
  let gapFn : Euc4 → ℝ := fun z => max (cliffRhoSq z - cliffR0 ^ 2) (sub24NeckThetaNorm z)
  have hgap_cont : ContinuousOn gapFn K_bad :=
    (continuous_cliffRhoSq.sub continuous_const).continuousOn.sup
      (continuousOn_sub24NeckThetaNorm.mono fun _ hz => hz.1.1)
  have hgap_pos : ∀ z ∈ K_bad, 0 < gapFn z := fun z ⟨hzB, hzZ⟩ => by
    by_contra hle; push Not at hle
    have hrho : cliffRhoSq z ≤ cliffR0 ^ 2 := by linarith [le_max_left (cliffRhoSq z - cliffR0 ^ 2) (sub24NeckThetaNorm z)]
    have hth0 : sub24NeckThetaNorm z = 0 :=
      le_antisymm (le_trans (le_max_right _ _) hle) (sub24NeckThetaNorm_nonneg z)
    exact hKq_avoid z ((sub24NeckThetaNorm_eq_zero_iff hzB.1).mp hth0) hrho hzZ
  obtain ⟨m, hm0, hm_le⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K_bad, m ≤ gapFn z := by
    by_cases hne : K_bad.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hKbad_cpt.exists_isMinOn hne hgap_cont
      exact ⟨gapFn z₀, hgap_pos z₀ hz₀, hmin⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, one_pos, fun z hz => by rw [hne] at hz; exact hz.elim⟩
  let δ_box : ℝ := min ((r_ext l ^ 2 - cliffR0 ^ 2) / 4) (m / 4)
  let θ_box : ℝ := min (θ_ns / 4) (m / 4)
  have hδ0 : 0 < δ_box := lt_min (by linarith) (by linarith)
  have hθ0 : 0 < θ_box := lt_min (by linarith) (by linarith)
  have h2δ_le : cliffR0 ^ 2 + 2 * δ_box ≤ r_ext l ^ 2 := by
    have : δ_box ≤ (r_ext l ^ 2 - cliffR0 ^ 2) / 4 := min_le_left _ _; linarith
  have h2δ_lt_m : 2 * δ_box < m := by have : δ_box ≤ m / 4 := min_le_right _ _; linarith
  have h2θ_le_ns : 2 * θ_box ≤ θ_ns := by have : θ_box ≤ θ_ns / 4 := min_le_left _ _; linarith
  have h2θ_lt_m : 2 * θ_box < m := by have : θ_box ≤ m / 4 := min_le_right _ _; linarith
  have hPbig_sub_Bmax : sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box) (2 * θ_box) ⊆ B_max :=
    fun z hz => ⟨hz.1, hz.2.1.trans h2δ_le, hz.2.2.trans h2θ_le_ns⟩
  have hPbig_disj_Zforb : Disjoint (C.scaledEmbed '' sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box) (2 * θ_box)) Z_forb := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hzF
    have hge := hm_le z ⟨hPbig_sub_Bmax hz, hzF⟩
    have hlt : gapFn z < m := max_lt (by linarith [hz.2.1]) (hz.2.2.trans_lt h2θ_lt_m)
    linarith
  have hPbig_sub_img : C.scaledEmbed '' sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box) (2 * θ_box) ⊆ C.imgBall := by
    rintro _ ⟨z, hz, rfl⟩
    exact C.scaledEmbed_subset_imgBall hR4.le ⟨z, Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by norm_num) (hBmax_sub2 (hPbig_sub_Bmax hz))), rfl⟩
  refine ⟨δ_box, θ_box, hδ0, hθ0, h2δ_le, h2θ_le_ns.trans_lt hθns_pi4, hPbig_sub_img,
    hPbig_disj_Zforb.mono_right (Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))), ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine (dp.hBox_disj_extBody p l).symm.mono_left ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, ⟨Metric.ball_subset_closedBall (hBmax_sub2 (hPbig_sub_Bmax hz)), hz.2.1.trans h2δ_le⟩, rfl⟩
  · intro k
    exact hPbig_disj_Zforb.mono_right (fun _ hy =>
      Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hy⟩)))))
  · intro k hkl
    exact hPbig_disj_Zforb.mono_right (fun _ hy =>
      Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hy⟩))))
  · intro k hkl
    exact hPbig_disj_Zforb.mono_right (fun _ hy =>
      Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hy⟩)))
  · rintro _ ⟨(((((hObs | hCol) | hBdy) | hNS) | hCr) | hNar), ⟨z, hz, rfl⟩⟩
    · exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hObs))))))
    · rcases Set.mem_iUnion.mp hCol with ⟨k, q, _, hqEq⟩
      exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, q, hqEq⟩))))))
    · rcases Set.mem_iUnion.mp hBdy with ⟨k, hA | hB⟩
      · by_cases hkl : k = l
        · subst hkl
          rcases hA with ⟨p, hpEq⟩
          rw [hLift.basisA_map_eq k p] at hpEq
          have hw2 : (swarmModelStage.toThickened.basisA swarmModelIdx0).map p ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (swarmModelStage_thickening_subset_ball2 (swarmModelStage.toThickened.basisA_subset swarmModelIdx0 ⟨p, rfl⟩)))
          have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hBmax_sub2 (hPbig_sub_Bmax hz)))
          have hzw := hC_inj4 hw2 hz4 hpEq
          have hgt := hGap_bdy _ (Or.inl ⟨p, rfl⟩) (hzw.symm ▸ hz.1)
          linarith [hzw ▸ hz.2.2]
        · exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
            (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inl hA⟩)))
      · by_cases hkl : k = l
        · subst hkl
          rcases hB with ⟨p, hpEq⟩
          rw [hLift.basisB_map_eq k p] at hpEq
          have hw2 : (swarmModelStage.toThickened.basisB swarmModelIdx0).map p ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (swarmModelStage_thickening_subset_ball2 (swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨p, rfl⟩)))
          have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
            Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hBmax_sub2 (hPbig_sub_Bmax hz)))
          have hzw := hC_inj4 hw2 hz4 hpEq
          have hgt := hGap_bdy _ (Or.inr ⟨p, rfl⟩) (hzw.symm ▸ hz.1)
          linarith [hzw ▸ hz.2.2]
        · exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
            (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, Or.inr hB⟩)))
    · rcases Set.mem_iUnion.mp hNS with ⟨k, hNSk⟩
      by_cases hkl : k = l
      · subst hkl
        have hmem_v0 : ∃ w ∈ v0ModelNeckAndSlab, C.scaledEmbed w = C.scaledEmbed z := by
          rcases hNSk with ⟨q, hq, hqEq⟩ | ⟨w, hw, hwEq⟩
          · exact ⟨_, Or.inl ⟨q, hq, rfl⟩, hqEq⟩
          · exact ⟨w, Or.inr hw, hwEq⟩
        rcases hmem_v0 with ⟨w, hw, hwEq⟩
        have hw4 : w ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (v0ModelNeckAndSlab_subset_ball2 hw))
        have hz4 : z ∈ Metric.closedBall (0 : Euc4) 4 :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hBmax_sub2 (hPbig_sub_Bmax hz)))
        have hzw := hC_inj4 hw4 hz4 hwEq
        exact ⟨z, hGap_ns z (hzw ▸ hw) hz.1 (hz.2.2.trans h2θ_le_ns), rfl⟩
      · exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
          (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hNSk⟩))))
    · exact False.elim (Set.disjoint_left.mp hPbig_disj_Zforb ⟨z, hz, rfl⟩
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (hCr_sub_Zb hCr)))))))
    · rcases Set.mem_iUnion.mp hNar with ⟨k, w, hw, hwEq⟩
      by_cases hkl : k = l
      · subst hkl; exact ⟨w, hw, hwEq⟩
      · have hwImg : (Qv.Q.cornerChart k).chart.scaledEmbed w ∈ (Qv.Q.cornerChart k).chart.imgBall :=
          (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart k).scale_four.le
            ⟨w, Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (sub24NeckNarrowModelShell_sub_ball2 hw)), rfl⟩
        exact False.elim (Set.disjoint_left.mp (hFull.cornerChart_imgBall_pairwise_disjoint hkl)
          hwImg (hwEq ▸ hPbig_sub_img ⟨z, hz, rfl⟩))

end PolarBoxSetup

#print axioms sub24Neck_disc_open_bij_fderiv
#print axioms sub24Neck_exists_polarBox_one

end Poincare4DModern.Core
