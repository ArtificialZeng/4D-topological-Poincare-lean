import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_01A_FineCleanCross4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5BaseR3_01B2_CollarSetup4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A1_QNFAndSymScale4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm V5 Base R3 — Module 01C: Parameterized Fine Whitney Disc & QNF Auxiliary Data

Builds the thinned framed Whitney discs `Wd k` atop an arbitrary `setup : SwarmW12CollarCornerSetup A`
with simultaneous thinning against BOTH `stage3WhitneyObstacle P A.F` AND all foreign band cores
(`BandCore k`, `k ≠ l`), yielding:
- `hWd_outer_clear`: every disc's outer band `{7/16 ≤ ‖x‖}` is disjoint from every foreign disc's
  entire framing `Set.range (Wd l).framing`;
- `hself_band_clear`: every self-double point of `(Wd k).core` has `‖x‖ < 7/16 ∧ ‖y‖ < 7/16`;
- `hOwn_corner_pullback`, `hFor_corner_disj`, `hCol_disj_not_th`, `hQNF_surj_aux`.

All results use only standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section BaseR3FineBundleAux

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

def swarmV5BaseR3CastExcision {κ : Type} {B : κ → Set M}
    {η : ControlRadius} {Z₁ Z₂ : Set M} (hZ : Z₁ = Z₂)
    (e : P1ARelativeCollarExcision B r η Z₁) :
    P1ARelativeCollarExcision B r η Z₂ := hZ ▸ e

def swarmV5BaseR3CastTransverseChart {δ : ControlRadius}
    {A₁ A₂ B₁ B₂ : Set M} {p₁ p₂ : M} (hA : A₁ = A₂) (hB : B₁ = B₂) (hp : p₁ = p₂)
    (c : SmoothTransverseChart r δ K A₁ B₁ p₁) :
    SmoothTransverseChart r δ K A₂ B₂ p₂ where
  chart := c.chart
  center_eq := c.center_eq.trans hp
  scale_four := c.scale_four
  imgBall_small := c.imgBall_small
  planeA_subset := hA ▸ c.planeA_subset
  planeB_subset := hB ▸ c.planeB_subset

lemma swarmV5BaseR3_close2CollarEmbed_eq_lensLift {r_e : ℝ} (hr : 0 < r_e) (hr4 : r_e ≤ 1 / 4)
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

lemma swarmV5BaseR3_fderiv_single {f : Euc 2 → Euc4} {x : Euc 2}
    (hf : DifferentiableAt ℝ f x) (i : Fin 2) {v : Euc4}
    (hd : HasDerivAt (fun t : ℝ => f (x + t • EuclideanSpace.single i 1)) v 0) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = v := by
  have hg : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hc := (show HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) by
    simpa using hf.hasFDerivAt).comp_hasDerivAt 0 hg
  exact hc.unique hd

/-- Thinned framed Whitney discs + QNF auxiliary data built atop an arbitrary
`setup : SwarmW12CollarCornerSetup A`, simultaneously thinned against foreign band cores. -/
structure SwarmV5BaseR3FineWdData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (setup : SwarmW12CollarCornerSetup A) where
  Wd : ∀ k : setup.col.D.κ, CInfFramedDisc (setup.col.b_W k)
  hWd_core : ∀ (k : setup.col.D.κ) (x : ClosedD2),
    (Wd k).core x = setup.C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))
  hWd_band : ∀ (k : setup.col.D.κ) (p : StandardHandle), (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
    (Wd k).framing p = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))
  hWd_rng : ∀ k : setup.col.D.κ,
    Set.range (Wd k).framing ⊆ setup.C.Ψ k '' Metric.thickening (setup.C.r_W k) parabLens4D
  hWd_bij : ∀ k : setup.col.D.κ, SwarmW04EDiscBij (Wd k)
  hCore_eq_collar : ∀ (k : setup.col.D.κ) (x : ClosedD2) (z : Euc4), z ∈ close2CollarDomain →
    (Wd k).core x = (setup.itemR k).collarExt z →
    (euc4ToEuc2Prod z).2 = 0 ∧ (1 / 2 : ℝ) • (x : Euc 2) = (euc4ToEuc2Prod z).1
  hself_band_clear : ∀ (k : setup.col.D.κ) (x y : ClosedD2), x ≠ y →
    (Wd k).core x = (Wd k).core y → ‖(x : Euc 2)‖ < 7 / 16 ∧ ‖(y : Euc 2)‖ < 7 / 16
  houter_clear : ∀ k l : setup.col.D.κ, k ≠ l →
    Disjoint ((Wd k).core '' {x : ClosedD2 | (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖})
      (Set.range (Wd l).framing)
  hdo : ∀ (k : setup.col.D.κ) (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
    (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2
  hdf : ∀ k : setup.col.D.κ,
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (Wd k).core p.1 = (Wd k).core p.2}.Finite
  hOwn_corner_pullback : ∀ (k : setup.col.D.κ) (x : ClosedD2) (z : Euc4),
    z ∈ Metric.closedBall (0 : Euc4) 4 →
    (Wd k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z →
    swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
      close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∧
      z ∈ DiffTop.ModelWhitneyQuarter
  hFor_corner_disj : ∀ k l : setup.col.D.κ, k ≠ l →
    Disjoint ((setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
      (Set.range (Wd l).core)
  hCol_disj_not_th : ∀ (k : setup.col.D.κ) (S_mod : Set Euc4),
    S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
    (∀ z ∈ S_mod, close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
      Metric.thickening (setup.itemR k).r_e parabLensBdry4D) →
    Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
      ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod)
  hQNF_surj_aux : ∀ (k : setup.col.D.κ) (z : Euc4),
    z ∈ DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 →
    close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
      Metric.thickening (setup.itemR k).r_e parabLensBdry4D →
    ∃ x : ClosedD2, 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
      (Wd k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z ∧
      (∀ y : ClosedD2, (Wd k).core y = (setup.itemC k).cornerChart.chart.scaledEmbed z → y = x)

set_option maxHeartbeats 1200000 in
/-- Unconditional builder of `SwarmV5BaseR3FineWdData setup` for any `setup`. -/
theorem swarmV5BaseR3_exists_fineWdData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (setup : SwarmW12CollarCornerSetup A) :
    Nonempty (SwarmV5BaseR3FineWdData setup) := by
  classical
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
  have hObs_closed : IsClosed (stage3WhitneyObstacle P A.F) :=
    P.isClosed_K_union_bdy.union (swarmW04E_isClosed_coreUnion A)
  have hband_dom_of : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1) ∈ close2CollarDomain := fun p hp => by
    refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [norm_le_one_of_closedD2 p.1]
    · linarith [norm_le_one_of_closedD2 p.2]
  -- Compact foreign band-core set `BandCore k` depending only on `setup.itemR k`:
  let BandAnn : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (1 / 2) \ Metric.ball (0 : Euc 2) (7 / 32)
  let BandDom : Set Euc4 := euc2ProdToEuc4 '' (BandAnn ×ˢ {(0 : Euc 2)})
  let BandCore : F.D.κ → Set M := fun k => (setup.itemR k).collarExt '' BandDom
  have hBandDom_sub : BandDom ⊆ close2CollarDomain := by
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu_le, hu_not⟩, hv0⟩, rfl⟩
    rw [Set.mem_singleton_iff] at hv0; subst hv0
    have hu1 : ‖u‖ ≤ 1 / 2 := mem_closedBall_zero_iff.mp hu_le
    have hu2 : (7 / 32 : ℝ) ≤ ‖u‖ := by
      by_contra hlt; push Not at hlt; exact hu_not (mem_ball_zero_iff.mpr hlt)
    let x : ClosedD2 := ⟨(2 : ℝ) • u, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)⟩
    have hx_ge : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := by
      change (7 / 16 : ℝ) ≤ ‖(2 : ℝ) • u‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hmem := hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
    simpa [x, smul_smul] using hmem
  have hBandCore_cpt : ∀ k : F.D.κ, IsCompact (BandCore k) := fun k => by
    have hAnn : IsCompact BandAnn := (isCompact_closedBall (0 : Euc 2) (1 / 2)).diff Metric.isOpen_ball
    have hDom : IsCompact BandDom := (hAnn.prod isCompact_singleton).image continuous_euc2ProdToEuc4
    exact hDom.image_of_continuousOn ((setup.itemR k).collarExt_smooth.continuousOn.mono hBandDom_sub)
  have hBandCore_sub_N : ∀ k : F.D.κ, BandCore k ⊆ F.N k := fun k =>
    (Set.image_mono hBandDom_sub).trans ((setup.itemR k).collarExt_sub_N.trans interior_subset)
  let ForBand : F.D.κ → Set M := fun l => ⋃ k : F.D.κ, if k ≠ l then BandCore k else ∅
  have hForBand_closed : ∀ l : F.D.κ, IsClosed (ForBand l) := fun l => by
    have hlf : LocallyFinite (fun k : F.D.κ => if k ≠ l then BandCore k else ∅) :=
      F.N_lf.subset fun k => by split_ifs; exact hBandCore_sub_N k; exact Set.empty_subset _
    exact hlf.isClosed_iUnion fun k => by
      split_ifs; exact (hBandCore_cpt k).isClosed; exact isClosed_empty
  have hWd_ex : ∀ k : col.D.κ, ∃ Wd : CInfFramedDisc (col.b_W k),
      (∀ x : ClosedD2, Wd.core x =
        C.Ψ k (swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1))) ∧
      (∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        Wd.framing p = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1))) ∧
      Set.range Wd.framing ⊆ C.Ψ k '' Metric.thickening (C.r_W k) parabLens4D ∧
      SwarmW04EDiscBij Wd ∧
      Disjoint (Set.range Wd.framing) (ForBand k) := by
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
    have hband_eq : ∀ p : StandardHandle, (7 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
        ext_pre (handleToEuc4 p) =
          (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • p.1.1, p.2.1)) := fun p hp => by
      change C.Ψ k (swarmW04GHandleMap r_e (handleToEuc4 p)) = _
      rw [swarmW04G_handleMap_eq_lin (swarmW04G_handleToEuc4_mem_omega p)]
      unfold swarmW04GHandleMapLin; rw [euc4ToEuc2Prod_handleToEuc4]
      exact (hCol_eq_Ψ k _ (hband_dom_of p hp)).symm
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
        (R := 7 / 16) (by norm_num) (by norm_num) (hObs_closed.union (hForBand_closed k))
        (fun x _ hmem => by
          rcases hmem with hobs | hfb
          · rw [hDpre_core x] at hobs
            exact C.clean_int k _ (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x)) hobs
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hfb
            split_ifs at hj with hjk
            · obtain ⟨z, hzDom, hzEq⟩ := hj
              rw [hDpre_core x, (setup.itemR j).collarExt_def z] at hzEq
              exact Set.disjoint_left.mp (setup.hFor_disj j k (Ne.symm hjk))
                ⟨_, setup.htw_safe_for j (Metric.thickening_mono (setup.hr_e_le_tw j) parabLensBdry4D
                  (close2CollarEmbed_mem_thickening (setup.itemR j).hr_e_pos (setup.itemR j).hr_e_le
                    (hBandDom_sub hzDom))), rfl⟩
                ⟨_, parabLensInt2D_subset_parabLens2D
                  (swarmW04G_coreParam_mem_intLens hr0 hr4 (norm_le_one_of_closedD2 x)), hzEq.symm⟩
            · exact hj)
        (fun p hp hmem => by
          rcases hmem with hobs | hfb
          · change ext_pre (handleToEuc4 p) ∈ stage3WhitneyObstacle P A.F at hobs
            rw [hband_eq p hp, (setup.itemR k).collarExt_obstacle_iff _ (hband_dom_of p hp)] at hobs
            exact close2CollarEmbed_inner_disj_sheets hr0 hr4 (by
              rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_eq_abs,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              linarith [norm_le_one_of_closedD2 p.1]) hobs
          · obtain ⟨j, hj⟩ := mem_iUnion.mp hfb
            split_ifs at hj with hjk
            · have hpNk : D_pre.framing p ∈ F.N k := by
                change ext_pre (handleToEuc4 p) ∈ F.N k
                rw [hband_eq p hp]
                exact interior_subset ((setup.itemR k).collarExt_sub_N ⟨_, hband_dom_of p hp, rfl⟩)
              exact Set.disjoint_left.mp (F.N_pw hjk) (hBandCore_sub_N j hj) hpNk
            · exact hj)
    let Wd : CInfFramedDisc (col.b_W k) := {
      framing := D_th.framing
      agrees_boundary := D_th.agrees_boundary
      disjoint_K := hDth_disj.mono_right Set.subset_union_left
      locally_injective := D_th.locally_injective
      extMap := D_th.extMap
      contMDiff_extMap := D_th.contMDiff_extMap
      extMap_eq := D_th.extMap_eq
    }
    exact ⟨Wd,
      fun x => by change D_th.core x = _; rw [hDth_core]; exact hDpre_core x,
      fun p hp => by change D_th.framing p = _; rw [hDth_band p hp]; exact hband_eq p hp,
      hDth_rng.trans hrange_pre, hDth_bij,
      hDth_disj.mono_right Set.subset_union_right⟩
  choose Wd hWd_core hWd_band hWd_rng hWd_bij hWd_forBand using hWd_ex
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
    obtain ⟨hv0, hp_eq⟩ := swarmV5BaseR3_close2CollarEmbed_eq_lensLift
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hlift_eq.symm
    exact ⟨hv0, injective_close2RadU (injective_close2Psi2
      (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hp_eq)⟩
  have hself_band_side : ∀ k (x y : ClosedD2), (Wd k).core x = (Wd k).core y →
      (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ → x = y := by
    intro k x y hEq hx_ge
    have hdom := hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
    have hx_col : (Wd k).core x = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
      hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
    have hsm := (hCore_eq_collar k y _ hdom (hEq.symm.trans hx_col)).2
    rw [euc4ToEuc2Prod_euc2ProdToEuc4] at hsm
    exact (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (1 / 2 : ℝ) ≠ 0) hsm)).symm
  have hself_band_clear : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      ‖(x : Euc 2)‖ < 7 / 16 ∧ ‖(y : Euc 2)‖ < 7 / 16 := fun k x y hne hEq =>
    ⟨by by_contra h; push Not at h; exact hne (hself_band_side k x y hEq h),
     by by_contra h; push Not at h; exact hne (hself_band_side k y x hEq.symm h).symm⟩
  have hdo : ∀ k (x y : ClosedD2), x ≠ y → (Wd k).core x = (Wd k).core y →
      (x : Euc 2) ∈ OpenD2 ∧ (y : Euc 2) ∈ OpenD2 := fun k x y hne hEq => by
    obtain ⟨hx, hy⟩ := hself_band_clear k x y hne hEq
    exact ⟨mem_ball_zero_iff.mpr (by linarith), mem_ball_zero_iff.mpr (by linarith)⟩
  have houter_clear : ∀ k l : F.D.κ, k ≠ l →
      Disjoint ((Wd k).core '' {x : ClosedD2 | (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖})
        (Set.range (Wd l).framing) := fun k l hkl => by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx_ge, rfl⟩ hmem_l
    have hx_band : (Wd k).core x ∈ BandCore k := by
      have hbc : (Wd k).core x = (setup.itemR k).collarExt (euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0)) :=
        hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hx_ge
      rw [hbc]
      refine ⟨euc2ProdToEuc4 ((1 / 2 : ℝ) • x.1, 0),
        ⟨((1 / 2 : ℝ) • x.1, 0), ⟨⟨?_, ?_⟩, rfl⟩, rfl⟩, rfl⟩
      · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [norm_le_one_of_closedD2 x]
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        have hx_ge' : (7 / 16 : ℝ) ≤ ‖(x : Euc 2)‖ := hx_ge
        linarith
    exact Set.disjoint_left.mp (hWd_forBand l) hmem_l
      (mem_iUnion.mpr ⟨k, by simp only [hkl, ne_eq, not_false_eq_true, ↓reduceIte]; exact hx_band⟩)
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
  have hOwn_corner_pullback : ∀ (k : F.D.κ) (x : ClosedD2) (z : Euc4),
      z ∈ Metric.closedBall (0 : Euc4) 4 →
      (Wd k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z →
      swarmW04LensLift (swarmW04GCoreParam (setup.itemR k).r_e x.1) =
        close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∧
        z ∈ DiffTop.ModelWhitneyQuarter := by
    intro k x z hz4 hx
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hWd_core k x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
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
  have hFor_corner_disj : ∀ k l : F.D.κ, k ≠ l →
      Disjoint ((setup.itemC k).cornerChart.chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4)
        (Set.range (Wd l).core) := by
    intro k l hkl
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz4, rfl⟩ ⟨x, hx⟩
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    rw [hWd_core l x, (setup.itemC k).corner_scaledEmbed_eq z hz4] at hx
    exact Set.disjoint_left.mp (setup.hFor_disj k l (Ne.symm hkl))
      ⟨_, Metric.thickening_mono (setup.h16ε_le_for k) parabLensBdry4D hbd.2.1, rfl⟩
      ⟨_, parabLensInt2D_subset_parabLens2D
        (swarmW04G_coreParam_mem_intLens (setup.itemR l).hr_e_pos (setup.itemR l).hr_e_le
          (norm_le_one_of_closedD2 x)), hx⟩
  have hCol_disj_not_th : ∀ (k : F.D.κ) (S_mod : Set Euc4), S_mod ⊆ Metric.closedBall (0 : Euc4) 4 →
      (∀ z ∈ S_mod, close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D) →
      Disjoint ((setup.itemR k).collarExt '' close2CollarDomain)
        ((setup.itemC k).cornerChart.chart.scaledEmbed '' S_mod) := by
    intro k S_mod hS4 hnot
    rw [Set.disjoint_left]
    rintro _ ⟨z_col, hz_col, rfl⟩ ⟨z, hzS, hEq⟩
    rw [(setup.itemR k).collarExt_def, (setup.itemC k).corner_scaledEmbed_eq z (hS4 hzS)] at hEq
    have hce_tw : close2CollarEmbed (setup.itemR k).r_e z_col ∈
        Metric.thickening (setup.ρ_tw_safe k) parabLensBdry4D :=
      Metric.thickening_mono (setup.hr_e_le_tw k) parabLensBdry4D
        (close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hz_col)
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) (hS4 hzS))
    have hinj := F.Φ_inj k
      (Metric.thickening_mono (F.ρ_cl_le k) parabLensBdry4D (setup.htw_safe_cl k hce_tw))
      (Metric.thickening_mono ((setup.h16ε_le_ρcl k).trans (F.ρ_cl_le k)) parabLensBdry4D hbd.2.1)
      hEq.symm
    have hinv := congrArg (topTwistDiffeo (-(F.W k).m)) hinj
    rw [setup.htw_safe_inv k _ hce_tw,
      topTwistDiffeo_eq_self_of_abs_ge (-(F.W k).m) (by linarith only [hbd.2.2])] at hinv
    exact hnot z hzS (hinv ▸ close2CollarEmbed_mem_thickening (setup.itemR k).hr_e_pos
      (setup.itemR k).hr_e_le hz_col)
  have hQNF_surj_aux : ∀ (k : F.D.κ) (z : Euc4),
      z ∈ DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4 →
      close2CornerEmbedUnit true ((setup.itemC k).ε_c • z) ∉
        Metric.thickening (setup.itemR k).r_e parabLensBdry4D →
      ∃ x : ClosedD2, 0 < ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < 7 / 16 ∧
        (Wd k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z ∧
        (∀ y : ClosedD2, (Wd k).core y = (setup.itemC k).cornerChart.chart.scaledEmbed z → y = x) := by
    intro k z ⟨hzQ, hz4⟩ hw_not_th
    have hbd := close2CornerEmbedUnit_scaled_bounds true (setup.itemC k).hε_c_pos
      (setup.itemC k).hε_c_le (Metric.closedBall_subset_closedBall (by norm_num) hz4)
    have hε0 := (setup.itemC k).hε_c_pos
    have hεz_Q : (setup.itemC k).ε_c • z ∈ DiffTop.ModelWhitneyQuarter :=
      ⟨mul_nonneg hε0.le hzQ.1,
       by change (setup.itemC k).ε_c * z 1 = 0; rw [hzQ.2.1, mul_zero],
       mul_nonneg hε0.le hzQ.2.2.1,
       by change (setup.itemC k).ε_c * z 3 = 0; rw [hzQ.2.2.2, mul_zero]⟩
    set w := close2CornerEmbedUnit true ((setup.itemC k).ε_c • z)
    have hw_lens : w ∈ parabLens4D := (close2CornerEmbedUnit_mem_parabLens4D_iff true hbd.1).mpr hεz_Q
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
    let x : ClosedD2 := ⟨u, Metric.ball_subset_closedBall hu_open⟩
    have hx_eq : (Wd k).core x = (setup.itemC k).cornerChart.chart.scaledEmbed z := by
      rw [hWd_core k, hu_eq, hw_lift,
        C.eq_orig_near_bdry k w (Metric.thickening_mono (setup.h16ε_le_rtop k) parabLensBdry4D hbd.2.1)]
      exact ((setup.itemC k).corner_whitneyQuarter_eq z hz4 hzQ).symm
    have hpb_x := (hOwn_corner_pullback k x z hz4 hx_eq).1
    have hx_pos : 0 < ‖(x : Euc 2)‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      have hc0 : swarmW04GCoreParam (setup.itemR k).r_e 0 = 0 :=
        swarmW04H2_coreParam_zero (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le
      rw [h0, hc0] at hpb_x
      have h1 := congrArg (fun v : Euc4 => |v 1|) hpb_x
      change |(0 : ℝ)| = |w 1| at h1
      rw [abs_zero] at h1; linarith [hbd.2.2]
    have hx_lt : ‖(x : Euc 2)‖ < 7 / 16 := by
      by_contra hge; push Not at hge
      have hband := hWd_band k (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      change (Wd k).core x = _ at hband
      rw [hx_eq] at hband
      exact Set.disjoint_left.mp (hCol_disj_not_th k {z} (Set.singleton_subset_iff.mpr hz4)
        (fun z' hz' => by rw [Set.mem_singleton_iff.mp hz']; exact hw_not_th))
        ⟨_, hband_dom_of (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge, rfl⟩
        ⟨z, Set.mem_singleton z, hband⟩
    refine ⟨x, hx_pos, hx_lt, hx_eq, fun y hy => ?_⟩
    have hpb_y := (hOwn_corner_pullback k y z hz4 hy).1
    have hcp_eq : swarmW04GCoreParam (setup.itemR k).r_e y.1 =
        swarmW04GCoreParam (setup.itemR k).r_e x.1 := by
      have h := hpb_y.trans hpb_x.symm
      ext i; fin_cases i
      · exact congrArg (fun v : Euc4 => v 1) h
      · exact congrArg (fun v : Euc4 => v 2) h
    exact Subtype.ext (swarmW04G_injective_coreParam (setup.itemR k).hr_e_pos (setup.itemR k).hr_e_le hcp_eq)
  exact ⟨{
    Wd := Wd
    hWd_core := hWd_core
    hWd_band := hWd_band
    hWd_rng := hWd_rng
    hWd_bij := hWd_bij
    hCore_eq_collar := hCore_eq_collar
    hself_band_clear := hself_band_clear
    houter_clear := houter_clear
    hdo := hdo
    hdf := hdf
    hOwn_corner_pullback := hOwn_corner_pullback
    hFor_corner_disj := hFor_corner_disj
    hCol_disj_not_th := hCol_disj_not_th
    hQNF_surj_aux := hQNF_surj_aux
  }⟩

end BaseR3FineBundleAux

end Poincare4DModern.Core
