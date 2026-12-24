import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_BandWhitney4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney12_ThinFToSeal_CleanPipe4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney07_PieceCliffordAndMeridians4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #41 — Dual-Sphere Pushoffs, Clean Single-Meridian Tubing, and Inner-Cap Sign Transfer

Provides the four modular building blocks used by `CapsAndClause64D`:
1. `swarmW12ConstPushoffSphere`: constant-offset parallel pushoff sphere with prescribed normal
   fiber radius `ρ > 0` (`‖v‖ + ρ ≤ 1`), literal `core = G.parallelPushoff v`, and full `bij_fderiv`.
2. `swarmW12_disc_sphere_constPushoff_unique_near`: constant-offset stability of a unique
   transverse disc–sphere intersection with arbitrary proximity `dist x_v x₀ < δ_pt` and
   `dist u_v u₀ < δ_pt`.
3. `swarmW12_tube_single_meridian_clean`: upgrades `07`'s meridian tubing engine using
   `swarmW12_exists_clean_pipeData_avoiding_discs` (pre-chosen pushoff `g_push`, strip-ellipse
   avoidance, annular + cap-complement thinning against `stage3WhitneyObstacle`, exact 3-zone core
   formulas, `flip_b` reflection law, and global tube-core cleanliness).
4. `swarmW12_inner_cap_transverseSign_eq` and `swarmW12_inner_cap_param_*`: global constant
   orientation-sign transfer and closed-form stereographic bijection on the inner dual-sphere cap.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ConstPushoffSphere

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Constant-offset parallel pushoff of a regular framed sphere `G` with prescribed normal fiber
radius `ρ > 0` satisfying `‖v.1‖ + ρ ≤ 1`. Has literal `.core = G.parallelPushoff v` and framing
contained inside `G.framing '' (univ ×ˢ closedBall 0 (‖v.1‖ + ρ))`. -/
def swarmW12ConstPushoffSphere
    (G : CInfFramedSphere M K)
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1) :
    CInfFramedSphere M K where
  framing :=
    { toFun := fun p =>
        G.framing (p.1, ⟨(v : Euc 2) + ρ • (p.2 : Euc 2),
          mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
            rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
            nlinarith [norm_le_one_of_closedD2 p.2]⟩)
      continuous_toFun :=
        G.framing.continuous.comp <|
          continuous_fst.prodMk
            ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul ρ)).subtype_mk _) }
  disjoint_K := G.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, rfl⟩)
  locally_injective := fun p => by
    let ψ : SphereS2 × ClosedD2 → SphereS2 × ClosedD2 := fun q =>
      (q.1, ⟨(v : Euc 2) + ρ • (q.2 : Euc 2),
        mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
          rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
          nlinarith [norm_le_one_of_closedD2 q.2]⟩)
    have hψ_cont : Continuous ψ :=
      continuous_fst.prodMk
        ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul ρ)).subtype_mk _)
    have hψ_inj : Function.Injective ψ := fun q₁ q₂ h => by
      have h1 : (ψ q₁).1 = (ψ q₂).1 := congrArg Prod.fst h
      have h2 : (v : Euc 2) + ρ • (q₁.2 : Euc 2) = (v : Euc 2) + ρ • (q₂.2 : Euc 2) :=
        congrArg (fun r : SphereS2 × ClosedD2 => (r.2 : Euc 2)) h
      exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) hρ_pos.ne' (add_left_cancel h2)))
    obtain ⟨U, hU_nhds, hU_inj⟩ := G.locally_injective (ψ p)
    exact ⟨ψ ⁻¹' U, hψ_cont.continuousAt.preimage_mem_nhds hU_nhds,
      fun q₁ hq₁ q₂ hq₂ hEq => hψ_inj (hU_inj hq₁ hq₂ hEq)⟩
  extMap := fun p => G.extMap (p.1, (v : Euc 2) + ρ • p.2)
  contMDiff_extMap :=
    G.contMDiff_extMap.comp
      ((contDiff_fst (𝕜 := ℝ) (E := Euc 3) (F := Euc 2)).prodMk
        (contDiff_const.add (contDiff_snd.const_smul ρ))).contMDiff
  extMap_eq := fun y w => by
    let w' : ClosedD2 := ⟨(v : Euc 2) + ρ • (w : Euc 2),
      mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        nlinarith [norm_le_one_of_closedD2 w]⟩
    exact G.extMap_eq y w'

lemma swarmW12ConstPushoffSphere_core
    (G : CInfFramedSphere M K)
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1)
    (y : SphereS2) :
    (swarmW12ConstPushoffSphere G v hρ_pos hsum).core y = G.parallelPushoff v y := by
  change G.framing (y, _) = G.framing (y, v)
  congr 1; refine Prod.ext rfl (Subtype.ext ?_); simp

lemma swarmW12ConstPushoffSphere_framing_mem
    (G : CInfFramedSphere M K)
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1)
    (y : SphereS2) (w : ClosedD2) :
    ∃ w' : ClosedD2, ‖(w' : Euc 2)‖ ≤ ‖(v : Euc 2)‖ + ρ ∧
      (swarmW12ConstPushoffSphere G v hρ_pos hsum).framing (y, w) = G.framing (y, w') := by
  refine ⟨⟨(v : Euc 2) + ρ • (w : Euc 2),
      mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        nlinarith [norm_le_one_of_closedD2 w]⟩, ?_, rfl⟩
  exact (norm_add_le _ _).trans <| by
    rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
    nlinarith [norm_le_one_of_closedD2 w]

lemma swarmW12ConstPushoffSphere_range_subset
    (G : CInfFramedSphere M K)
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1) :
    Set.range (swarmW12ConstPushoffSphere G v hρ_pos hsum).framing ⊆ Set.range G.framing := by
  rintro _ ⟨⟨y, w⟩, rfl⟩
  obtain ⟨w', _, hw'⟩ := swarmW12ConstPushoffSphere_framing_mem G v hρ_pos hsum y w
  exact ⟨(y, w'), hw'.symm⟩

lemma swarmW12ConstPushoffSphere_localCoreMap
    (G : CInfFramedSphere M K)
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1)
    (y : SphereS2) :
    sphereLocalCoreMap4D (swarmW12ConstPushoffSphere G v hρ_pos hsum) y =
      fun u : Euc 2 => G.extMap (sphereLocalParam4D y u, (v : Euc 2)) := by
  funext u
  change G.extMap (sphereLocalParam4D y u, (v : Euc 2) + ρ • 0) = _
  simp

lemma swarmW12ConstPushoffSphere_bij
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (y, w)) ∘ sphereLocalFramedMap4D G y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    (v : ClosedD2) {ρ : ℝ} (hρ_pos : 0 < ρ) (hsum : ‖(v : Euc 2)‖ + ρ ≤ 1)
    (y : SphereS2) (w : ClosedD2) :
    Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((swarmW12ConstPushoffSphere G v hρ_pos hsum).framing (y, w)) ∘
        sphereLocalFramedMap4D (swarmW12ConstPushoffSphere G v hρ_pos hsum) y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) := by
  let w' : ClosedD2 := ⟨(v : Euc 2) + ρ • (w : Euc 2),
    mem_closedBall_zero_iff.mpr <| (norm_add_le _ _).trans <| by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      nlinarith [norm_le_one_of_closedD2 w]⟩
  let L : Euc4 →L[ℝ] Euc4 :=
    (euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp <|
      ((ContinuousLinearMap.id ℝ (Euc 2)).prodMap (ρ • ContinuousLinearMap.id ℝ (Euc 2))).comp
        (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2))
  let c0 : Euc4 := euc2ProdToEuc4 (0, (v : Euc 2))
  let A : Euc4 → Euc4 := fun z => c0 + L z
  have hA_eq : ∀ z : Euc4,
      A z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (v : Euc 2) + ρ • (euc4ToEuc2Prod z).2) := fun z => by
    change euc4ProdCLE.symm (0, (v : Euc 2)) +
      euc4ProdCLE.symm ((euc4ToEuc2Prod z).1, ρ • (euc4ToEuc2Prod z).2) =
      euc4ProdCLE.symm ((euc4ToEuc2Prod z).1, (v : Euc 2) + ρ • (euc4ToEuc2Prod z).2)
    rw [← map_add]; congr 1; exact Prod.ext (zero_add _) rfl
  have hA_pt : A (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)) =
      euc2ProdToEuc4 (sphereLocalCoord4D y, w'.1) := by
    rw [hA_eq, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hL_bij : Function.Bijective L :=
    euc4ProdCLE.symm.bijective.comp <|
      (Function.bijective_id.prodMap ⟨fun a b h => smul_right_injective (Euc 2) hρ_pos.ne' h,
        fun b => ⟨ρ⁻¹ • b, by simp [smul_smul, mul_inv_cancel₀ hρ_pos.ne']⟩⟩).comp
        euc4ProdCLE.bijective
  have hcomp : sphereLocalFramedMap4D (swarmW12ConstPushoffSphere G v hρ_pos hsum) y =
      sphereLocalFramedMap4D G y ∘ A := by
    funext z; rw [Function.comp_apply, hA_eq]
    change G.extMap (sphereLocalParam4D y (euc4ToEuc2Prod z).1, (v : Euc 2) + ρ • (euc4ToEuc2Prod z).2) =
      G.extMap (sphereLocalParam4D y (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
        (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hsmG : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sphereLocalFramedMap4D G y) :=
    G.contMDiff_extMap.comp
      (((swarmW12_contDiff_sphereLocalParam4D y).comp
        (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
        (contDiff_snd.comp euc4ProdCLE.contDiff)).contMDiff
  have hval : sphereLocalFramedMap4D G y (euc2ProdToEuc4 (sphereLocalCoord4D y, w'.1)) =
      G.framing (y, w') := by
    change G.extMap (sphereLocalParam4D y (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1,
      (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2) = G.framing (y, w')
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, swarmW12_sphereLocalParam4D_coord y]
    exact G.extMap_eq y w'
  have hch_sm : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (G.framing (y, w')))
      (sphereLocalFramedMap4D G y (euc2ProdToEuc4 (sphereLocalCoord4D y, w'.1))) :=
    (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
      ((chartAt Euc4 (G.framing (y, w'))).open_source.mem_nhds (hval ▸ mem_chart_source _ _))
  have hG_diff : DifferentiableAt ℝ (chartAt Euc4 (G.framing (y, w')) ∘ sphereLocalFramedMap4D G y)
      (A (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))) := by
    rw [hA_pt]
    exact (contMDiffAt_iff_contDiffAt.mp (hch_sm.comp _ hsmG.contMDiffAt)).differentiableAt (by simp)
  have hA_hfd : HasFDerivAt A L (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)) := by
    have h := (hasFDerivAt_const c0 (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))).add L.hasFDerivAt
    rwa [zero_add] at h
  have hfr_eq : (swarmW12ConstPushoffSphere G v hρ_pos hsum).framing (y, w) = G.framing (y, w') := rfl
  rw [hfr_eq, hcomp, show chartAt Euc4 (G.framing (y, w')) ∘ (sphereLocalFramedMap4D G y ∘ A) =
      (chartAt Euc4 (G.framing (y, w')) ∘ sphereLocalFramedMap4D G y) ∘ A from rfl,
    (hG_diff.hasFDerivAt.comp _ hA_hfd).fderiv, hA_pt]
  exact (hG_bij y w').comp hL_bij

/-- Constant-offset stability of a unique transverse disc–sphere intersection with arbitrary
proximity `dist x_v x₀ < δ_pt` and `dist u_v u₀ < δ_pt`. -/
theorem swarmW12_disc_sphere_constPushoff_unique_near
    (orient : SmoothOrientation4D M)
    {b : FramedDiskBoundary M K}
    (F : CInfFramedDisc b)
    (G : CInfFramedSphere M K)
    (hG_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (G.framing (y, w)) ∘ sphereLocalFramedMap4D G y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    (hdisj_bdy : Disjoint (Set.range G.framing) (Set.range b.map))
    {x₀ : ClosedD2} {u₀ : SphereS2}
    (hdiag : F.core x₀ = G.core u₀)
    (huniq : ∀ (x : ClosedD2) (u : SphereS2), F.core x = G.core u → x = x₀ ∧ u = u₀)
    (htr : manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D G u₀)
      x₀.1 (sphereLocalCoord4D u₀) ≠ 0)
    {δ_pt : ℝ} (hδ_pos : 0 < δ_pt) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ v : ClosedD2, ‖(v : Euc 2)‖ < ε →
        ∃ (x_v : ClosedD2) (u_v : SphereS2),
          F.core x_v = G.parallelPushoff v u_v ∧
          dist x_v x₀ < δ_pt ∧
          dist u_v u₀ < δ_pt ∧
          manifoldTransverseSign4D orient (discCoreMap4D F)
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D u_v u, (v : Euc 2)))
            x_v.1 (sphereLocalCoord4D u_v) ≠ 0 ∧
          (∀ (x : ClosedD2) (u : SphereS2), F.core x = G.parallelPushoff v u → x = x_v ∧ u = u_v) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have htr_all : ∀ (x : ClosedD2) (u : SphereS2), F.core x = G.core u →
      manifoldTransverseSign4D orient (discCoreMap4D F) (sphereLocalCoreMap4D G u)
        x.1 (sphereLocalCoord4D u) ≠ 0 := fun x u hEq => by
    obtain ⟨rfl, rfl⟩ := huniq x u hEq; exact htr
  obtain ⟨_, ε_stab, hε_stab_pos, hstab⟩ :=
    sphere_pert_transverse_stability_disc orient orient.chartSign_locallyConstant
      F G hG_bij hdisj_bdy htr_all
  -- Compact complement outside `ball (x₀, u₀) δ_pt`
  let K_far : Set (ClosedD2 × SphereS2) := {p | δ_pt ≤ dist p (x₀, u₀)}
  have hKfar_cpt : IsCompact K_far :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).isCompact
  have hpair_cont : Continuous (fun q : (ClosedD2 × SphereS2) × Euc 2 =>
      (F.core q.1.1, G.extMap (q.1.2.1, q.2))) :=
    (F.core.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
      (G.contMDiff_extMap.continuous.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
  have hdiag_open : IsOpen {m : M × M | m.1 ≠ m.2} := isClosed_diagonal.isOpen_compl
  obtain ⟨U, V, _, hVo, hKU, h0V, hUV⟩ := generalized_tube_lemma hKfar_cpt isCompact_singleton
    (hdiag_open.preimage hpair_cont) (by
      rintro ⟨⟨x, u⟩, v⟩ ⟨hfar, rfl⟩
      change F.core x ≠ G.extMap (u.1, 0)
      rw [G.extMap_eq u ⟨0, mem_closedBall_self zero_le_one⟩]
      intro hEq
      obtain ⟨rfl, rfl⟩ := huniq x u hEq
      have hge : δ_pt ≤ dist (x, u) (x, u) := hfar
      rw [dist_self] at hge; linarith)
  obtain ⟨ε_near, hε_near_pos, hε_near_sub⟩ := Metric.mem_nhds_iff.mp (hVo.mem_nhds (h0V rfl))
  let ε : ℝ := min (1 / 4) (min ε_stab ε_near)
  refine ⟨ε, lt_min (by norm_num) (lt_min hε_stab_pos hε_near_pos), min_le_left _ _, fun v hv => ?_⟩
  have hv_14 : ‖(v : Euc 2)‖ ≤ 1 / 4 := (lt_of_lt_of_le hv (min_le_left _ _)).le
  have hv_stab : ‖(v : Euc 2)‖ < ε_stab :=
    lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hv_near : ‖(v : Euc 2)‖ < ε_near :=
    lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_right _ _))
  let φ : Euc 3 → Euc 2 := fun _ => (v : Euc 2)
  have hφ_bd : ∀ y : Euc 3, ‖φ y‖ ≤ 1 / 4 := fun _ => hv_14
  let G' := normalShearSphere G φ contDiff_const hφ_bd hG_bij
  have hG'_core : ∀ y : SphereS2, G'.core y = G.parallelPushoff v y := fun y =>
    (normalShearSphere_core G φ contDiff_const hφ_bd hG_bij y).trans (G.extMap_eq y v)
  obtain ⟨e, he_sign⟩ := hstab φ contDiff_const hφ_bd fun y _ => by
    refine ⟨hv_stab, ?_⟩
    rw [fderiv_const_apply]; simpa using hε_stab_pos
  let p_new := e ⟨(x₀, u₀), hdiag⟩
  have hhit : F.core p_new.1.1 = G.parallelPushoff v p_new.1.2 :=
    p_new.2.trans (hG'_core p_new.1.2)
  have hclose : dist p_new.1 (x₀, u₀) < δ_pt := by
    by_contra hfar; push Not at hfar
    have hne : F.core p_new.1.1 ≠ G.extMap (p_new.1.2.1, (v : Euc 2)) :=
      hUV (Set.mk_mem_prod (hKU hfar) (hε_near_sub (mem_ball_zero_iff.mpr hv_near)))
    exact hne (hhit.trans (G.extMap_eq p_new.1.2 v).symm)
  have hloc_eq : sphereLocalCoreMap4D G' p_new.1.2 =
      fun u : Euc 2 => G.extMap (sphereLocalParam4D p_new.1.2 u, (v : Euc 2)) := by
    funext u
    have hmem : sphereLocalParam4D p_new.1.2 u ∈ SphereS2 := by
      unfold sphereLocalParam4D; split_ifs
      · exact sphereS2HemispherePlus_mem_sphere u
      · exact sphereS2HemisphereMinusOriented_mem_sphere u
    let ys : SphereS2 := ⟨sphereLocalParam4D p_new.1.2 u, hmem⟩
    change G'.extMap (ys.1, 0) = G.extMap (ys.1, (v : Euc 2))
    rw [G'.extMap_eq ys ⟨0, mem_closedBall_self zero_le_one⟩]
    exact normalShearSphere_core G φ contDiff_const hφ_bd hG_bij ys
  refine ⟨p_new.1.1, p_new.1.2, hhit,
    (max_lt_iff.mp (by simpa [Prod.dist_eq] using hclose)).1,
    (max_lt_iff.mp (by simpa [Prod.dist_eq] using hclose)).2, ?_, ?_⟩
  · rw [← hloc_eq, he_sign ⟨(x₀, u₀), hdiag⟩]; exact htr
  · intro x u hEq
    have hEq' : F.core x = G'.core u := hEq.trans (hG'_core u).symm
    have hpre : e.symm ⟨(x, u), hEq'⟩ = ⟨(x₀, u₀), hdiag⟩ := by
      have hU := huniq _ _ (e.symm ⟨(x, u), hEq'⟩).2
      exact Subtype.ext (Prod.ext hU.1 hU.2)
    have happly := congrArg e hpre
    rw [Equiv.apply_symm_apply] at happly
    exact ⟨congrArg (fun q => q.1.1) happly, congrArg (fun q => q.1.2) happly⟩

end ConstPushoffSphere

section CleanSingleMeridian

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swarmW12p_exists_pos_below_of_compact_pos
    {α : Type*} [TopologicalSpace α] {S : Set α} (hS_cpt : IsCompact S)
    {f : α → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ a ∈ S, 0 < f a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ S, δ ≤ f a := by
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀, hmin⟩ := hS_cpt.exists_isMinOn hne hf_cont.continuousOn
    exact ⟨f a₀, hf_pos a₀ ha₀, hmin⟩
  · exact ⟨1, zero_lt_one, fun a ha => False.elim (hne ⟨a, ha⟩)⟩

private lemma swarmW12p_norm_sq_euc2ProdToEuc4 (a b : Euc 2) :
    ‖euc2ProdToEuc4 (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  change a 0 ^ 2 + a 1 ^ 2 + b 0 ^ 2 + b 1 ^ 2 = a 0 ^ 2 + a 1 ^ 2 + (b 0 ^ 2 + b 1 ^ 2)
  ring

private lemma swarmW12p_dual_loc_inj_general
    {K : Set M} (g : CInfFramedSphere M K) (u₀ : SphereS2) {latR : ℝ} (hlat : 0 < latR) :
    ∀ (u v : ClosedD2), ∃ U ∈ 𝓝 (u, v), Set.InjOn
      (fun p : ClosedD2 × ClosedD2 =>
        g.extMap (sphereReflectTo u₀ (sphereS2HemisphereMinus ((2 * latR)⁻¹ • (p.1 : Euc 2))),
          WithLp.toLp 2 ![-(p.2 : Euc 2) 0, (p.2 : Euc 2) 1])) U := by
  let c : ℝ := (2 * latR)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (by positivity)
  let ψ1 : ClosedD2 → SphereS2 := fun a => swarmW10StereoAtInv u₀ (c • (a : Euc 2))
  have hψ1_cont : Continuous ψ1 :=
    (swarmW10_continuous_stereoAtInv u₀).comp ((continuous_const_smul c).comp continuous_subtype_val)
  have hψ1_inj : Function.Injective ψ1 := fun a₁ a₂ h => by
    have h1 := congrArg (swarmW10StereoAt u₀) h
    dsimp only [ψ1] at h1
    rw [swarmW10_stereoAt_left_inv, swarmW10_stereoAt_left_inv] at h1
    exact Subtype.ext (smul_right_injective (Euc 2) hc h1)
  let ψ2 : ClosedD2 → ClosedD2 := fun b =>
    ⟨swarmW04CFlip (b : Euc 2), by
      rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact norm_le_one_of_closedD2 b⟩
  have hψ2_cont : Continuous ψ2 := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)).subtype_mk _
    fin_cases i
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_subtype_val).neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_subtype_val
  have hψ2_inj : Function.Injective ψ2 := fun b₁ b₂ h => by
    apply Subtype.ext; ext i; fin_cases i
    · have h0 := congrArg (fun q : ClosedD2 => (q : Euc 2) 0) h
      change -(b₁ : Euc 2) 0 = -(b₂ : Euc 2) 0 at h0
      change (b₁ : Euc 2) 0 = (b₂ : Euc 2) 0; linarith
    · have h1 := congrArg (fun q : ClosedD2 => (q : Euc 2) 1) h
      exact h1
  intro u v
  obtain ⟨V, hV_nhds, hV_inj⟩ := g.locally_injective (ψ1 u, ψ2 v)
  refine ⟨(fun p : ClosedD2 × ClosedD2 => (ψ1 p.1, ψ2 p.2)) ⁻¹' V,
    (hψ1_cont.prodMap hψ2_cont).continuousAt.preimage_mem_nhds hV_nhds, fun p₁ hp₁ p₂ hp₂ hEq => ?_⟩
  have hEq' : g.framing (ψ1 p₁.1, ψ2 p₁.2) = g.framing (ψ1 p₂.1, ψ2 p₂.2) := by
    rw [← g.extMap_eq (ψ1 p₁.1) (ψ2 p₁.2), ← g.extMap_eq (ψ1 p₂.1) (ψ2 p₂.2)]; exact hEq
  have hpair := hV_inj hp₁ hp₂ hEq'
  exact Prod.ext (hψ1_inj (congrArg Prod.fst hpair)) (hψ2_inj (congrArg Prod.snd hpair))

private lemma swarmW12p_thin_disc_annulus_ext
    {K : Set M} {b : FramedDiskBoundary M K} (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (x₀ : Euc 2) {ρ₀ ρ₁ r_supp ρ₂ ρ_cap ε : ℝ}
    (hρ₀ : 0 < ρ₀) (h01 : ρ₀ < ρ₁) (h1s : ρ₁ < r_supp) (hs2 : r_supp < ρ₂) (h2c : ρ₂ < ρ_cap)
    (hball_open : Metric.ball x₀ ρ_cap ⊆ OpenD2)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1) :
    ∃ D_thin : CInfFramedDisc b,
      D_thin.core = D.core ∧
      Set.range D_thin.framing ⊆ Set.range D.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (D_thin.extMap (handleToEuc4 p)) ∘ D_thin.extMap) (handleToEuc4 p))) ∧
      (∀ x w : Euc 2, ‖x - x₀‖ ≤ ρ₀ →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
      (∀ x w : Euc 2, ρ₂ ≤ ‖x - x₀‖ →
        D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w))) ∧
      (∀ p : StandardHandle, ρ₂ ≤ ‖(p.1 : Euc 2) - x₀‖ → D_thin.framing p = D.framing p) ∧
      (∀ p : StandardHandle, ρ₁ ≤ ‖(p.1 : Euc 2) - x₀‖ → ‖(p.1 : Euc 2) - x₀‖ ≤ r_supp →
        ∃ w' : ClosedD2, ‖(w' : Euc 2)‖ ≤ ε ∧ D_thin.framing p = D.framing (p.1, w')) ∧
      (∀ p : StandardHandle, ∃ w' : ClosedD2, D_thin.framing p = D.framing (p.1, w')) := by
  have hd1 : 0 < ρ₁ ^ 2 - ρ₀ ^ 2 := by nlinarith only [hρ₀, h01]
  have hd2 : 0 < ρ₂ ^ 2 - r_supp ^ 2 := by nlinarith only [hρ₀, h01, h1s, hs2]
  let b_in : Euc 2 → ℝ := fun x => Real.smoothTransition ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
  let b_out : Euc 2 → ℝ := fun x => Real.smoothTransition ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
  let mu : Euc 2 → ℝ := fun x => 1 - (1 - ε) * b_in x * b_out x
  have hnsq_cd : ContDiff ℝ ∞ (fun x : Euc 2 => ‖x - x₀‖ ^ 2) := by
    have hEq : (fun x : Euc 2 => ‖x - x₀‖ ^ 2) = fun x => (x 0 - x₀ 0) ^ 2 + (x 1 - x₀ 1) ^ 2 := by
      funext x; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  have hmu_cd : ContDiff ℝ ∞ mu :=
    contDiff_const.sub ((contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((hnsq_cd.sub contDiff_const).div_const _))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnsq_cd).div_const _)))
  have hmu_bounds : ∀ x : Euc 2, ε ≤ mu x ∧ mu x ≤ 1 := fun x => by
    have h1a := Real.smoothTransition.nonneg ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
    have h1b := Real.smoothTransition.le_one ((‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2))
    have h2a := Real.smoothTransition.nonneg ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
    have h2b := Real.smoothTransition.le_one ((ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2))
    have hprod0 : 0 ≤ b_in x * b_out x := mul_nonneg h1a h2a
    have hprod1 : b_in x * b_out x ≤ 1 := by nlinarith only [h1a, h1b, h2a, h2b]
    dsimp only [mu]; constructor <;> nlinarith only [hε_le, hprod0, hprod1]
  have hmu_pos : ∀ x : Euc 2, 0 < mu x := fun x => lt_of_lt_of_le hε_pos (hmu_bounds x).1
  have hmu_in : ∀ x : Euc 2, ‖x - x₀‖ ≤ ρ₀ → mu x = 1 := fun x hx => by
    have hle : (‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, hρ₀, norm_nonneg (x - x₀)]) hd1.le
    dsimp only [mu, b_in]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_out : ∀ x : Euc 2, ρ₂ ≤ ‖x - x₀‖ → mu x = 1 := fun x hx => by
    have hle : (ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith only [hx, hρ₀, h01, h1s, hs2, norm_nonneg (x - x₀)]) hd2.le
    dsimp only [mu, b_out]; rw [Real.smoothTransition.zero_of_nonpos hle]; ring
  have hmu_mid : ∀ x : Euc 2, ρ₁ ≤ ‖x - x₀‖ → ‖x - x₀‖ ≤ r_supp → mu x = ε := fun x hlo hhi => by
    have h1 : 1 ≤ (‖x - x₀‖ ^ 2 - ρ₀ ^ 2) / (ρ₁ ^ 2 - ρ₀ ^ 2) := by
      rw [le_div_iff₀ hd1]; nlinarith only [hlo, hρ₀, h01, norm_nonneg (x - x₀)]
    have h2 : 1 ≤ (ρ₂ ^ 2 - ‖x - x₀‖ ^ 2) / (ρ₂ ^ 2 - r_supp ^ 2) := by
      rw [le_div_iff₀ hd2]; nlinarith only [hhi, hρ₀, h01, h1s, hs2, norm_nonneg (x - x₀)]
    dsimp only [mu, b_in, b_out]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]; ring
  let Θ : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, mu (euc4ToEuc2Prod z).1 • (euc4ToEuc2Prod z).2)
  let Θ_inv : Euc4 → Euc4 := fun z => euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (mu (euc4ToEuc2Prod z).1)⁻¹ • (euc4ToEuc2Prod z).2)
  have hΘ_cd : ContDiff ℝ ∞ Θ :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      ((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).smul (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘinv_cd : ContDiff ℝ ∞ Θ_inv :=
    euc4ProdCLE.symm.contDiff.comp ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
      (((hmu_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).inv fun z => (hmu_pos _).ne').smul
        (contDiff_snd.comp euc4ProdCLE.contDiff)))
  have hΘ_bij : ∀ z, Function.Bijective (fderiv ℝ Θ z) := fun z => by
    have hcomp : Θ_inv ∘ Θ = id := funext fun q => by
      dsimp only [Function.comp_apply, id_eq, Θ, Θ_inv]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
      rw [smul_smul, inv_mul_cancel₀ (hmu_pos _).ne', one_smul, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
    have hfd := fderiv_comp z (hΘinv_cd.differentiable (by simp) _) (hΘ_cd.differentiable (by simp) z)
    rw [hcomp, fderiv_id] at hfd
    have hinj : Function.Injective (fderiv ℝ Θ z) := fun w₁ w₂ hw => by
      have h1 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₁) hfd
      have h2 := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L w₂) hfd
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2, hw]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  have hw_D2 : ∀ p : StandardHandle, mu (p.1 : Euc 2) • (p.2 : Euc 2) ∈ ClosedD2 := fun p => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hmu_pos _)]
    nlinarith [(hmu_bounds p.1.1).2, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
  let extM : Euc4 → M := D.extMap ∘ Θ
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extM := D.contMDiff_extMap.comp hΘ_cd.contMDiff
  have hΘ_SH : ∀ p : StandardHandle, Θ (handleToEuc4 p) = handleToEuc4 (p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩) := fun p => by
    dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extM (handleToEuc4 p)) ∘ extM) (handleToEuc4 p)) := fun p => by
    let q : StandardHandle := (p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩)
    have hq : Θ (handleToEuc4 p) = handleToEuc4 q := hΘ_SH p
    let c := chartAt Euc4 (D.extMap (handleToEuc4 q))
    have hval : extM (handleToEuc4 p) = D.extMap (handleToEuc4 q) := by change D.extMap (Θ _) = _; rw [hq]
    have hcd : ContDiffAt ℝ ∞ (c ∘ D.extMap) (handleToEuc4 q) := contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 q) D.contMDiff_extMap.contMDiffAt
    rw [hval]
    change Function.Bijective (fderiv ℝ ((c ∘ D.extMap) ∘ Θ) (handleToEuc4 p))
    have hdiff_at : DifferentiableAt ℝ (c ∘ D.extMap) (Θ (handleToEuc4 p)) := by
      rw [hq]; exact hcd.differentiableAt (by simp)
    rw [fderiv_comp (handleToEuc4 p) hdiff_at (hΘ_cd.differentiable (by simp) _), hq]
    exact (hD_bij q).comp (hΘ_bij (handleToEuc4 p))
  have hrng : Set.range (fun p : StandardHandle => extM (handleToEuc4 p)) ⊆ Set.range D.framing := by
    rintro _ ⟨p, rfl⟩
    refine ⟨(p.1, ⟨mu p.1.1 • p.2.1, hw_D2 p⟩), ?_⟩
    change D.framing _ = D.extMap (Θ (handleToEuc4 p)); rw [hΘ_SH p, D.extMap_eq]
  let D_thin : CInfFramedDisc b := {
    framing := ⟨fun p => extM (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have hge : ρ₂ ≤ ‖(p.1.1 : Euc 2) - x₀‖ := by
        by_contra hlt; push Not at hlt
        have h1 : ‖(p.1.1 : Euc 2)‖ < 1 := mem_ball_zero_iff.mp
          (hball_open (by rw [Metric.mem_ball, dist_eq_norm]; linarith only [hlt, h2c]))
        linarith [mem_sphere_zero_iff_norm.mp p.2]
      change D.extMap (Θ (handleToEuc4 p.1)) = b.map p
      rw [hΘ_SH p.1]
      have hw1 : (⟨mu p.1.1.1 • p.1.2.1, hw_D2 p.1⟩ : ClosedD2) = p.1.2 :=
        Subtype.ext (by change mu p.1.1.1 • p.1.2.1 = p.1.2.1; rw [hmu_out _ hge, one_smul])
      rw [hw1, D.extMap_eq p.1, D.agrees_boundary p]
    disjoint_K := D.disjoint_K.mono_left hrng
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := locally_inj_of_bijective_fderiv hext_sm.contMDiffAt (hext_bij p)
      exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hUinj hp₁ hp₂ hEq)⟩
    extMap := extM
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl }
  refine ⟨D_thin, ?_, hrng, hext_bij, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; change D.extMap (Θ (handleToEuc4 (x, ⟨0, _⟩))) = D.core x
    dsimp only [Θ, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
    exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
  · intro x w hx; change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmu_in x hx, one_smul]
  · intro x w hx; change D.extMap (Θ (euc2ProdToEuc4 (x, w))) = _
    dsimp only [Θ]; rw [euc4ToEuc2Prod_euc2ProdToEuc4, hmu_out x hx, one_smul]
  · intro p hp; change D.extMap (Θ (handleToEuc4 p)) = D.framing p
    rw [hΘ_SH p]
    have hw1 : (⟨mu p.1.1 • p.2.1, hw_D2 p⟩ : ClosedD2) = p.2 :=
      Subtype.ext (by change mu p.1.1 • p.2.1 = p.2.1; rw [hmu_out _ hp, one_smul])
    rw [hw1, D.extMap_eq p]
  · intro p hlo hhi
    refine ⟨⟨mu p.1.1 • p.2.1, hw_D2 p⟩, ?_, ?_⟩
    · change ‖mu p.1.1 • p.2.1‖ ≤ ε
      rw [hmu_mid p.1.1 hlo hhi, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
    · change D.extMap (Θ (handleToEuc4 p)) = D.framing _; rw [hΘ_SH p, D.extMap_eq]
  · intro p; refine ⟨⟨mu p.1.1 • p.2.1, hw_D2 p⟩, ?_⟩
    change D.extMap (Θ (handleToEuc4 p)) = D.framing _; rw [hΘ_SH p, D.extMap_eq]

private def swarmW12p_pipeData_rethin
    {K : Set M} {b : FramedDiskBoundary M K}
    {D D_thin : CInfFramedDisc b} {g g_thin : CInfFramedSphere M K}
    (T : SmoothPipeTubingData D g) (hlat : T.latR = T.ρ₀ / 4)
    (hD_eq : ∀ x w : Euc 2, ‖x - T.x₀‖ ≤ T.ρ₀ →
      D_thin.extMap (euc2ProdToEuc4 (x, w)) = D.extMap (euc2ProdToEuc4 (x, w)))
    (hg_eq : ∀ (y : Euc 3) (v : Euc 2),
      (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤ (sphereReflectTo T.u₀ y) 2 →
      g_thin.extMap (y, v) = g.extMap (y, v)) :
    SmoothPipeTubingData D_thin g_thin where
  x₀ := T.x₀
  ρ₀ := T.ρ₀
  ρ₀_pos := T.ρ₀_pos
  ball_in_open := T.ball_in_open
  u₀ := T.u₀
  latR := T.latR
  latR_pos := T.latR_pos
  η := T.η
  η_pos := T.η_pos
  η_small := T.η_small
  pipeChart := T.pipeChart
  pipe_scale := T.pipe_scale
  match_disc := fun x w hlo hhi => (hD_eq x w hhi).trans (T.match_disc x w hlo hhi)
  match_dual := fun x w hlo hhi => by
    let a : Euc 2 := (2 * T.latR)⁻¹ • (T.ρ₀⁻¹ • (x - T.x₀))
    have ha_norm : 1 / T.ρ₀ ≤ ‖a‖ := by
      have hρ := T.ρ₀_pos
      have h2lat : 2 * T.latR = T.ρ₀ / 2 := by rw [hlat]; ring
      have ha_eq : ‖a‖ = (2 / T.ρ₀) * (‖x - T.x₀‖ / T.ρ₀) := by
        dsimp only [a]
        rw [h2lat, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_inv, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < T.ρ₀ / 2), abs_of_pos hρ]
        field_simp [hρ.ne']
      rw [ha_eq]
      have h1 : 1 / 2 ≤ ‖x - T.x₀‖ / T.ρ₀ := by rw [le_div_iff₀ hρ]; linarith only [hlo]
      calc 1 / T.ρ₀ = (2 / T.ρ₀) * (1 / 2) := by field_simp [hρ.ne']
        _ ≤ (2 / T.ρ₀) * (‖x - T.x₀‖ / T.ρ₀) := mul_le_mul_of_nonneg_left h1 (by positivity)
    have hge : (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤
        (sphereReflectTo T.u₀ (sphereReflectTo T.u₀ (sphereS2HemisphereMinus a))) 2 := by
      rw [sphereReflectTo_involutive]
      change (1 - T.ρ₀ ^ 2) / (1 + T.ρ₀ ^ 2) ≤ (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hst : stereoDenom a = ‖a‖ ^ 2 + 1 := by unfold stereoDenom; linarith only [ha_sq]
      rw [ha_sq, hst, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : 1 ≤ ‖a‖ * T.ρ₀ := by
        have := mul_le_mul_of_nonneg_right ha_norm T.ρ₀_pos.le
        rwa [one_div_mul_cancel T.ρ₀_pos.ne'] at this
      have hsq : 1 ≤ ‖a‖ ^ 2 * T.ρ₀ ^ 2 := by nlinarith only [hprod, norm_nonneg a, T.ρ₀_pos]
      nlinarith only [hsq]
    exact (hg_eq _ _ hge).trans (T.match_dual x w hlo hhi)
  dual_loc_inj := swarmW12p_dual_loc_inj_general g_thin T.u₀ T.latR_pos

lemma swarmW12_spherePt_eq_stereoAtInv
    {K : Set M} {b : FramedDiskBoundary M K} {D : CInfFramedDisc b} {g : CInfFramedSphere M K}
    (T : SmoothPipeTubingData D g) (hx₀ : T.x₀ = 0) (hlat : T.latR = T.ρ₀ / 4) (x : Euc 2) :
    (⟨swarmW04CSpherePt T x,
      sphereReflectTo_mem_sphere T.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ : SphereS2) =
      swarmW10StereoAtInv T.u₀ ((2 / T.ρ₀ ^ 2) • x) := by
  apply Subtype.ext
  unfold swarmW04CSpherePt swarmW10StereoAtInv
  dsimp only
  congr 2
  rw [hx₀, sub_zero, hlat, smul_smul]
  congr 1
  field_simp [T.ρ₀_pos.ne']
  ring

set_option maxHeartbeats 1600000 in
/-- **Turnkey Clean Single-Meridian Dual Tubing** along `S.F' i` into a **pre-chosen** parallel
pushoff `g_push` (with `g_push.core = (S.G' i).parallelPushoff v`), avoiding finite `P_extra`,
pairwise-disjoint closed discs `D_obs`, and closed obstacle `E_extra`, while clearing
`stage3WhitneyObstacle P S.F'` on ALL of `Set.range M_tubed.framing` and exposing the exact 3-zone
core formulas, `flip_b` reflection formula, and global tube-core cleanliness! -/
theorem swarmW12_tube_single_meridian_clean
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (i : ι)
    {b_M : FramedDiskBoundary M K} (D_mer : CInfFramedDisc b_M)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_mer.extMap (handleToEuc4 p)) ∘ D_mer.extMap) (handleToEuc4 p)))
    {y_hit : ClosedD2}
    (h_hit_eq : D_mer.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit)
    (h_hit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_mer) (discCoreMap4D (S.F' i)) 0 y_hit.1)
    (h_hit_open : y_hit.1 ∈ OpenD2)
    (h_hit_notDP : y_hit.1 ∉ swarmW07SheetDP S i)
    (h_off_zero_clear : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      D_mer.framing p ∉ stage3WhitneyObstacle P S.F')
    {P_extra : Set (Euc 2)} (hP_fin : P_extra.Finite)
    (hy_notP : y_hit.1 ∉ P_extra)
    {N : ℕ} (D_obs : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r_idx, (D_obs r_idx).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc)
    (hy_notD : ∀ r_idx, y_hit.1 ∉ (D_obs r_idx).disc)
    (v : ClosedD2) (g_push : CInfFramedSphere M K)
    (hgp_core : ∀ y : SphereS2, g_push.core y = (S.G' i).parallelPushoff v y)
    (hgp_rng : Set.range g_push.framing ⊆ Set.range (S.G' i).framing)
    (hgp_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_push.framing (y, w)) ∘ sphereLocalFramedMap4D g_push y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    {x_end : ClosedD2} {u_g : SphereS2}
    (hxend_open : x_end.1 ∈ OpenD2)
    (hxend_ne : y_hit.1 ≠ x_end.1)
    (hxend_notDP : x_end.1 ∉ swarmW07SheetDP S i)
    (hxend_notP : x_end.1 ∉ P_extra)
    (hxend_notD : ∀ r_idx, x_end.1 ∉ (D_obs r_idx).disc)
    (hgp_hit : (S.F' i).core x_end = g_push.core u_g)
    (hgp_tr : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
      (sphereLocalCoreMap4D g_push u_g) x_end.1 (sphereLocalCoord4D u_g) ≠ 0)
    (hgp_uniq : ∀ (x : ClosedD2) (u : SphereS2), (S.F' i).core x = g_push.core u →
      x = x_end ∧ u = u_g)
    (hgp_other : ∀ l : ι, l ≠ i → Disjoint (Set.range g_push.core) (Set.range (S.F' l).core))
    {ρ_cap : ℝ} (hρ_pos : 0 < ρ_cap) (hρ_le_half : ρ_cap ≤ 1 / 2)
    {E_extra : Set M} (hE_cl : IsClosed E_extra)
    (hE_disj_F : Disjoint
      (discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)))
      E_extra) :
    ∃ (M_raw M_tubed : CInfFramedDisc b_M) (g_clear : CInfFramedSphere M K)
      (T_clear : SmoothPipeTubingData M_raw g_clear) (E_arc : EmbeddedDisc2D) (flip_b : Bool),
      T_clear.x₀ = 0 ∧ T_clear.ρ₀ < ρ_cap ∧ T_clear.u₀ = u_g ∧ T_clear.latR = T_clear.ρ₀ / 4 ∧
      T_clear.η ≤ swarmW04CEtaTube ∧
      M_raw.core = D_mer.core ∧
      Set.range M_raw.framing ⊆ Set.range D_mer.framing ∧
      (∀ y : SphereS2, g_clear.core y =
        (S.G' i).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff v) ∧
      Set.range g_clear.framing ⊆ Set.range g_push.framing ∧
      (∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
        (fderiv ℝ (chartAt Euc4 (g_clear.framing (y, w)) ∘ sphereLocalFramedMap4D g_clear y)
          (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1)))) ∧
      PreparedFramedPipeReplacement M_raw M_tubed g_clear ∧
      (∀ p : StandardHandle, T_clear.ρ₀ ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = M_raw.framing p) ∧
      (∀ p : StandardHandle, 1 / 2 * T_clear.ρ₀ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ T_clear.ρ₀ →
        M_tubed.framing p = T_clear.pipeChart.scaledEmbed
          (modelFramedTube4D T_clear.η (euc2ProdToEuc4 (T_clear.ρ₀⁻¹ • (p.1 : Euc 2), p.2.1)))) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ ≤ 1 / 2 * T_clear.ρ₀ →
        M_tubed.framing p = g_clear.extMap (swarmW04CSpherePt T_clear p.1, swarmW04CFlip p.2.1)) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_raw.extMap (handleToEuc4 p)) ∘ M_raw.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_raw.framing p = D_mer.framing p) ∧
      (∀ x w : Euc 2, ρ_cap ≤ ‖x‖ →
        M_raw.extMap (euc2ProdToEuc4 (x, w)) = D_mer.extMap (euc2ProdToEuc4 (x, swarmW07SqWide w))) ∧
      (∀ p : StandardHandle, ρ_cap ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = D_mer.framing p) ∧
      Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') ∧
      Set.range M_tubed.framing ⊆
        Set.range D_mer.framing ∪ T_clear.pipeChart.imgBall ∪ Set.range g_clear.framing ∧
      T_clear.pipeChart.imgBall ⊆ Set.range (S.F' i).framing ∧
      Disjoint T_clear.pipeChart.imgBall E_extra ∧
      E_arc.disc ⊆ OpenD2 ∧
      Disjoint E_arc.disc (swarmW07SheetDP S i) ∧
      Disjoint E_arc.disc P_extra ∧
      (∀ r_idx : Fin N, Disjoint E_arc.disc (D_obs r_idx).disc) ∧
      (∀ x : ClosedD2, T_clear.ρ₀ ≤ ‖(x : Euc 2)‖ → M_tubed.core x = D_mer.core x) ∧
      (∀ x : ClosedD2, 1 / 2 * T_clear.ρ₀ ≤ ‖(x : Euc 2)‖ → ‖(x : Euc 2)‖ < T_clear.ρ₀ →
        M_tubed.core x = T_clear.pipeChart.scaledEmbed
          (modelFramedTube4D T_clear.η (euc2ProdToEuc4 (T_clear.ρ₀⁻¹ • (x : Euc 2), 0)))) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * T_clear.ρ₀ →
        M_tubed.core x = (S.G' i).parallelPushoff v
          (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((2 / T_clear.ρ₀ ^ 2) • (x : Euc 2))))) ∧
      Set.InjOn M_tubed.core
        {x : ClosedD2 | 1 / 2 * T_clear.ρ₀ ≤ ‖(x : Euc 2)‖ ∧ ‖(x : Euc 2)‖ < T_clear.ρ₀} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T_clear.ρ₀ ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < T_clear.ρ₀ →
        T_clear.ρ₀ ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * T_clear.ρ₀ ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < T_clear.ρ₀ →
        ‖(x₂ : Euc 2)‖ < 1 / 2 * T_clear.ρ₀ → M_tubed.core x₁ ≠ M_tubed.core x₂) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  have hObs_cl : IsClosed (stage3WhitneyObstacle P S.F') :=
    P.isClosed_K_union_bdy.union <|
      (S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun l => (isCompact_range (S.F' l).core.continuous).isClosed
  let E_otherF : Set M := ⋃ l : {l : ι // l ≠ i}, Set.range (S.F' l.1).core
  have hEother_cl : IsClosed E_otherF :=
    ((S.FG'_lf.subset fun l => (S.F' l).range_core_subset.trans Set.subset_union_left).comp_injective
      Subtype.val_injective).isClosed_iUnion fun l => (isCompact_range (S.F' l.1).core.continuous).isClosed
  let C_avoid : Set M :=
    ((K ∪ ⋃ j, Set.range (P.boundary j).map) ∪ E_otherF ∪ E_extra) ∩ Set.range (S.F' i).framing
  have hC_cpt : IsCompact C_avoid :=
    (isCompact_range (S.F' i).framing.continuous).inter_left
      ((P.isClosed_K_union_bdy.union hEother_cl).union hE_cl)
  have hC_disj : Disjoint
      (discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)))
      C_avoid := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ ⟨hmem, _⟩
    have hx_notDP : x ∉ swarmW07SheetDP S i := fun h => hx_notU (Or.inl h)
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall hx_open
    have hcore_eq : discCoreMap4D (S.F' i) x = (S.F' i).core ⟨x, hx_cl⟩ :=
      discCoreMap4D_eq_core (S.F' i) ⟨x, hx_cl⟩
    rcases hmem with ((hK | hbdy) | hoth) | hextra
    · exact Set.disjoint_left.mp (S.F' i).disjoint_K
        ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hcore_eq.symm⟩ hK
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbdy
      by_cases hji : j = i
      · subst hji
        exact Set.disjoint_left.mp (S.F'_int_disj_bdy j)
          ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            ⟨hx_open, mem_ball_zero_iff.mpr (by norm_num)⟩, hcore_eq.symm⟩ hj
      · exact Set.disjoint_left.mp (S.F'_disj_bdy_ne i j (Ne.symm hji))
          ⟨(⟨x, hx_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩), hcore_eq.symm⟩ hj
    · obtain ⟨⟨l, hli⟩, ⟨y, hy⟩⟩ := Set.mem_iUnion.mp hoth
      exact hx_notDP ⟨hx_cl, l, y, fun h => hli (congrArg Prod.fst h), hcore_eq.symm.trans hy.symm⟩
    · exact Set.disjoint_left.mp hE_disj_F ⟨x, ⟨hx_open, hx_notU⟩, rfl⟩ hextra
  have hDF_eq : discCoreMap4D D_mer 0 = discCoreMap4D (S.F' i) y_hit.1 := by
    rw [discCoreMap4D_eq_core D_mer ⟨0, mem_closedBall_self zero_le_one⟩,
      discCoreMap4D_eq_core (S.F' i) y_hit]
    exact h_hit_eq
  have hDF_tr : manifoldTransverseSign4D P.orient (discCoreMap4D D_mer) (discCoreMap4D (S.F' i))
      0 y_hit.1 ≠ 0 :=
    (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hDF_eq).mpr h_hit_tr
  have hF_no_dp : ∀ x₁ ∈ OpenD2 \ swarmW07SheetDP S i, ∀ x₂ : ClosedD2,
      (S.F' i).core x₂ = discCoreMap4D (S.F' i) x₁ → x₂.1 = x₁ := by
    intro x₁ hx₁ x₂ hEq; by_contra hne
    have h1 : x₁ ∈ ClosedD2 := Metric.ball_subset_closedBall hx₁.1
    rw [discCoreMap4D_eq_core (S.F' i) ⟨x₁, h1⟩] at hEq
    exact hx₁.2 ⟨h1, i, x₂, fun h => hne (congrArg Subtype.val (congrArg Prod.snd h)), hEq.symm⟩
  have hD_only : ∀ x : ClosedD2,
      D_mer.core x ∈ discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)) →
      x.1 = 0 := by
    rintro x ⟨u, hu, huEq⟩; by_contra hne
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu.1
    rw [discCoreMap4D_eq_core (S.F' i) ⟨u, hu_cl⟩] at huEq
    exact h_off_zero_clear (x, ⟨0, mem_closedBall_self zero_le_one⟩) hne
      (Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨u, hu_cl⟩, huEq⟩))
  have hg_only : ∀ w : SphereS2,
      g_push.core w ∈ discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)) →
      w = u_g := by
    rintro w ⟨u, hu, huEq⟩
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu.1
    rw [discCoreMap4D_eq_core (S.F' i) ⟨u, hu_cl⟩] at huEq
    exact (hgp_uniq ⟨u, hu_cl⟩ w huEq).2
  obtain ⟨M_raw0, g_m0, T0, r_supp, r_out, K_arc, E_arc, flip_b,
      hT0x, hT0ρ, hr_cap, hT0u, hT0lat, hT0η,
      hMr0_core, hMr0_rng, _, hMr0_ext, hMr0_out, hMr0_bij,
      _, hgm0_pole, hgm0_rng, hgm0_bij,
      _, hK_sub_E, hE_open, hE_disj_DP, hE_disj_P, hE_disj_D,
      _, _, _, hro_le, hImg_sub, hC_disj', hPA_F,
      hgm0_flip, htube0_inj, hD0_tube_disj, hg0_tube_disj⟩ :=
    swarmW12_exists_clean_pipeData_avoiding_discs P.orient (S.F' i) (S.F'_bij i)
      D_mer hD_bij g_push hgp_bij
      h_hit_open hxend_open hxend_ne
      (swarmW07_F'_doublePoints_finite S i) hP_fin
      h_hit_notDP hxend_notDP hy_notP hxend_notP
      D_obs hD_sub hD_pw (fun r_idx => ⟨hy_notD r_idx, hxend_notD r_idx⟩)
      (mem_ball_zero_iff.mpr (by norm_num : ‖(0 : Euc 2)‖ < 1)) hDF_eq hDF_tr u_g
      (hgp_hit.symm.trans (discCoreMap4D_eq_core (S.F' i) x_end).symm) hgp_tr
      hF_no_dp hD_only hg_only hC_cpt hC_disj zero_lt_one hρ_pos
  have hImg_sub_F : T0.pipeChart.imgBall ⊆ Set.range (S.F' i).framing := by
    refine hImg_sub.trans ?_
    rintro _ ⟨_, ⟨⟨x, w⟩, ⟨hxK, hw⟩, rfl⟩, rfl⟩
    have hx_cl : x ∈ ClosedD2 := Metric.ball_subset_closedBall (hE_open (hK_sub_E hxK))
    have hw_cl : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr
      ((mem_ball_zero_iff.mp hw).le.trans (hro_le.trans (min_le_left _ _)))
    exact ⟨(⟨x, hx_cl⟩, ⟨w, hw_cl⟩), ((S.F' i).extMap_eq _).symm⟩
  have hImg_disj_C : Disjoint T0.pipeChart.imgBall C_avoid := hC_disj'.mono_left hImg_sub
  have hPA_obs : stage3WhitneyObstacle P S.F' ∩ T0.pipeChart.scaledEmbed '' Metric.closedBall (0 : Euc4) 2 ⊆
      T0.pipeChart.scaledEmbed '' (PlaneA ∩ Metric.closedBall (0 : Euc4) 2) := by
    rintro m ⟨hm_obs, hm_ball⟩
    have hm_img : m ∈ T0.pipeChart.imgBall :=
      T0.pipeChart.scaledEmbed_subset_imgBall T0.pipe_scale.le hm_ball
    have hm_Ffr : m ∈ Set.range (S.F' i).framing := hImg_sub_F hm_img
    have hm_notC : m ∉ C_avoid := Set.disjoint_left.mp hImg_disj_C hm_img
    have hm_Fi : m ∈ Set.range (S.F' i).core := by
      rcases hm_obs with (hK | hbdy) | hFs
      · exact False.elim (hm_notC ⟨Or.inl (Or.inl (Or.inl hK)), hm_Ffr⟩)
      · exact False.elim (hm_notC ⟨Or.inl (Or.inl (Or.inr hbdy)), hm_Ffr⟩)
      · obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hFs
        by_cases hli : l = i
        · rwa [hli] at hl
        · exact False.elim (hm_notC ⟨Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hli⟩, hl⟩)), hm_Ffr⟩)
    exact hPA_F ⟨hm_Fi, hm_ball⟩
  have hball2_not_obs : ∀ z : Euc4, z ∈ Metric.closedBall (0 : Euc4) 2 → z ∉ PlaneA →
      T0.pipeChart.scaledEmbed z ∉ stage3WhitneyObstacle P S.F' := by
    intro z hz2 hzPA hobs
    obtain ⟨w, ⟨hwPA, hw2⟩, hEq⟩ := hPA_obs ⟨hobs, ⟨z, hz2, rfl⟩⟩
    exact hzPA ((T0.pipeChart.scaledEmbed_injOn T0.pipe_scale.le hw2 hz2 hEq) ▸ hwPA)
  -- Annular thinning of `M_raw0`
  have hMr0_bdry_clear : ∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ = T0.ρ₀ →
      M_raw0.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp
    have hnorm : ‖(p.1 : Euc 2) - T0.x₀‖ = T0.ρ₀ := by rw [hT0x, sub_zero]; exact hp
    have hmatch := T0.match_disc p.1.1 p.2.1 (by linarith only [hnorm, T0.ρ₀_pos]) hnorm.le
    rw [← M_raw0.extMap_eq p, handleToEuc4, hmatch]
    let z_pt : Euc4 := euc2ProdToEuc4 (T0.η • p.2.1, T0.ρ₀⁻¹ • (p.1.1 - T0.x₀))
    refine hball2_not_obs z_pt ?_ ?_
    · rw [mem_closedBall_zero_iff]
      have h1 : ‖T0.η • p.2.1‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos T0.η_pos]
        nlinarith only [T0.η_small, T0.η_pos, mem_closedBall_zero_iff.mp p.2.2, norm_nonneg p.2.1]
      have h2 : ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hnorm,
          inv_mul_cancel₀ T0.ρ₀_pos.ne']
      have hsq : ‖z_pt‖ ^ 2 = ‖T0.η • p.2.1‖ ^ 2 + ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ ^ 2 :=
        swarmW12p_norm_sq_euc2ProdToEuc4 _ _
      nlinarith only [h1, h2, hsq, norm_nonneg z_pt, norm_nonneg (T0.η • p.2.1)]
    · intro hPA
      have h2 : ‖T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hnorm,
          inv_mul_cancel₀ T0.ρ₀_pos.ne']
      have hz0 : T0.ρ₀⁻¹ • (p.1.1 - T0.x₀) = 0 := by
        ext j; fin_cases j
        · simpa [z_pt, euc2ProdToEuc4] using hPA.1
        · simpa [z_pt, euc2ProdToEuc4] using hPA.2
      rw [hz0, norm_zero] at h2; norm_num at h2
  let K_badD : Set StandardHandle :=
    {p : StandardHandle | T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_supp ∧
      M_raw0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadD_cpt : IsCompact K_badD :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hObs_cl.preimage M_raw0.framing.continuous))).isCompact
  obtain ⟨δ_D, hδD_pos, hδD_le⟩ := swarmW12p_exists_pos_below_of_compact_pos hKbadD_cpt
    ((continuous_subtype_val.comp continuous_fst).norm.sub continuous_const) fun p hp => by
      change 0 < ‖(p.1 : Euc 2)‖ - T0.ρ₀
      exact sub_pos.mpr (lt_of_le_of_ne hp.1 (fun h => hMr0_bdry_clear p h.symm hp.2.2))
  set ρ₁ : ℝ := min ((T0.ρ₀ + r_supp) / 2) (T0.ρ₀ + δ_D / 2)
  have hρ01 : T0.ρ₀ < ρ₁ := lt_min (by linarith only [hT0ρ]) (by linarith only [hδD_pos])
  have hρ1s : ρ₁ < r_supp := (min_le_left _ _).trans_lt (by linarith only [hT0ρ])
  have hMr0_strip_clear : ∀ p : StandardHandle, T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ ≤ ρ₁ →
      M_raw0.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hlo hhi hobs => by
    have hge : δ_D ≤ ‖(p.1 : Euc 2)‖ - T0.ρ₀ := hδD_le p ⟨hlo, hhi.trans hρ1s.le, hobs⟩
    have hle : ρ₁ ≤ T0.ρ₀ + δ_D / 2 := min_le_right _ _
    linarith only [hge, hhi, hle, hδD_pos]
  let K_badMid : Set StandardHandle :=
    {p : StandardHandle | ρ₁ ≤ ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_supp ∧
      M_raw0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadMid_cpt : IsCompact K_badMid :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).inter
      ((isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const).inter
        (hObs_cl.preimage M_raw0.framing.continuous))).isCompact
  obtain ⟨δ_mid, hδmid_pos, hδmid_le⟩ := swarmW12p_exists_pos_below_of_compact_pos hKbadMid_cpt
    (continuous_subtype_val.comp continuous_snd).norm fun p hp => by
      change 0 < ‖(p.2 : Euc 2)‖
      by_contra hnot; push Not at hnot
      have hw0 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (norm_eq_zero.mp (le_antisymm hnot (norm_nonneg _)))
      have hcore : M_raw0.framing p = D_mer.core p.1 := by
        rw [← Prod.mk.eta (p := p), hw0]
        exact congrArg (fun f : C(ClosedD2, M) => f p.1) hMr0_core
      exact h_off_zero_clear (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)
        (norm_pos_iff.mp (by linarith only [hp.1, hρ01, T0.ρ₀_pos])) (hcore ▸ hp.2.2)
  set ε_mid : ℝ := min 1 (δ_mid / 2)
  set ρ₂ : ℝ := (r_supp + ρ_cap) / 2
  have hs2 : r_supp < ρ₂ := by dsimp only [ρ₂]; linarith only [hr_cap]
  have h2c : ρ₂ < ρ_cap := by dsimp only [ρ₂]; linarith only [hr_cap]
  obtain ⟨M_raw, hMr_core, hMr_rng, hMr_bij, hMr_in, hMr_out_ext, hMr_out2, hMr_mid, hMr_any⟩ :=
    swarmW12p_thin_disc_annulus_ext M_raw0 hMr0_bij 0 T0.ρ₀_pos hρ01 hρ1s hs2 h2c
      (Metric.ball_subset_ball (hρ_le_half.trans (by norm_num)))
      (show 0 < ε_mid from lt_min zero_lt_one (by positivity))
      (show ε_mid ≤ 1 from min_le_left _ _)
  have hMr_outer_clear : ∀ p : StandardHandle, T0.ρ₀ ≤ ‖(p.1 : Euc 2)‖ →
      M_raw.framing p ∉ stage3WhitneyObstacle P S.F' := by
    intro p hp
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ ρ₁
    · obtain ⟨w', hw'⟩ := hMr_any p; rw [hw']; exact hMr0_strip_clear (p.1, w') hp h1
    · push Not at h1
      by_cases h2 : ‖(p.1 : Euc 2)‖ ≤ r_supp
      · obtain ⟨w', hw'le, hw'eq⟩ := hMr_mid p (by simpa using h1.le) (by simpa using h2)
        rw [hw'eq]; intro hobs
        have hge : δ_mid ≤ ‖(w' : Euc 2)‖ := hδmid_le (p.1, w') ⟨h1.le, h2, hobs⟩
        have hle : ε_mid ≤ δ_mid / 2 := min_le_right _ _
        linarith only [hge, hw'le, hle, hδmid_pos]
      · push Not at h2
        obtain ⟨w', hw'⟩ := hMr_any p
        rw [hw', hMr0_out (p.1, w') (by simpa using h2.le)]
        exact h_off_zero_clear (p.1, w') (norm_pos_iff.mp (by linarith only [h2, hT0ρ, T0.ρ₀_pos]))
  -- Cap-complement thinning of `g_m0`
  set c₁ : ℝ := (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2)
  have hρ₀_lt_half : T0.ρ₀ < 1 / 2 := (hT0ρ.trans hr_cap).trans_le hρ_le_half
  have hc1_pos : 0 < c₁ := div_pos (by nlinarith only [hρ₀_lt_half, T0.ρ₀_pos]) (by positivity)
  have hc1_lt1 : c₁ < 1 := (div_lt_one (by positivity)).mpr (by nlinarith only [T0.ρ₀_pos])
  have hgm0_bdry_clear : ∀ (y : SphereS2) (w : ClosedD2), (sphereReflectTo u_g y.1) 2 = c₁ →
      g_m0.framing (y, w) ∉ stage3WhitneyObstacle P S.F' := by
    intro y w hyc
    let s : Euc 3 := sphereReflectTo u_g y.1
    have hs_sq : s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 = 1 := by
      have h1 : ‖s‖ ^ 2 = 1 := by rw [sphereReflectTo_norm, mem_sphere_zero_iff_norm.mp y.2]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    have h1ps : 0 < 1 + s 2 := by change 0 < 1 + (sphereReflectTo u_g y.1) 2; linarith only [hyc, hc1_pos]
    let q : Euc 2 := WithLp.toLp 2 ![s 0 / (1 + s 2), s 1 / (1 + s 2)]
    have hq_sq : ‖q‖ ^ 2 = T0.ρ₀ ^ 2 := by
      have h1 : ‖q‖ ^ 2 = (s 0 ^ 2 + s 1 ^ 2) / (1 + s 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [q, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, div_pow]; ring
      rw [h1, div_eq_iff (sq_pos_of_pos h1ps).ne']
      have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
      have hsum : s 0 ^ 2 + s 1 ^ 2 = 1 - s 2 ^ 2 := by linarith only [hs_sq]
      rw [hsum, hs2]; have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hq_norm : ‖q‖ = T0.ρ₀ := by nlinarith only [hq_sq, T0.ρ₀_pos, norm_nonneg q]
    have hhemi_q : sphereS2HemispherePlus q = s := by
      have hq01 : q 0 ^ 2 + q 1 ^ 2 = ‖q‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hst : stereoDenom q = 2 / (1 + s 2) := by
        unfold stereoDenom; rw [add_assoc, hq01, hq_sq]
        have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
        rw [hs2]; have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hd]; ring
      ext j; fin_cases j
      · change 2 * (s 0 / (1 + s 2)) / stereoDenom q = s 0; rw [hst]; field_simp [h1ps.ne']
      · change 2 * (s 1 / (1 + s 2)) / stereoDenom q = s 1; rw [hst]; field_simp [h1ps.ne']
      · change (1 - q 0 ^ 2 - q 1 ^ 2) / stereoDenom q = s 2
        rw [show 1 - q 0 ^ 2 - q 1 ^ 2 = 1 - T0.ρ₀ ^ 2 by linarith only [hq01, hq_sq], hst]
        have hs2 : s 2 = (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2) := hyc
        rw [hs2]; have hd : (1 + T0.ρ₀ ^ 2 : ℝ) ≠ 0 := by positivity
        field_simp [hd, h1ps.ne']; ring
    let x : Euc 2 := T0.x₀ + (1 / 2 : ℝ) • q
    have hx_norm : ‖x - T0.x₀‖ = 1 / 2 * T0.ρ₀ := by
      dsimp only [x]; rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hq_norm]
    let u : Euc 2 := T0.ρ₀⁻¹ • (x - T0.x₀)
    have hu_norm : ‖u‖ = 1 / 2 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos T0.ρ₀_pos, hx_norm]
      field_simp [T0.ρ₀_pos.ne']
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (by linarith only [hu_norm])
    have hy_eq : sphereReflectTo T0.u₀ (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • u)) = y.1 := by
      have h := sphereS2HemisphereMinus_eq_plus_inv false T0.latR_pos hu_ne
      simp only [flipEuc2, Bool.false_eq_true, ↓reduceIte] at h
      rw [hT0u, h]
      have harg : (4 * T0.latR) • (((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u) = q := by
        rw [hT0lat, hu_norm, smul_smul]; dsimp only [u, x]
        rw [add_sub_cancel_left, smul_smul, smul_smul]
        rw [show 4 * (T0.ρ₀ / 4) * (1 / (2 * (1 / 2 : ℝ) ^ 2)) * T0.ρ₀⁻¹ * (1 / 2) = 1 by
          field_simp [T0.ρ₀_pos.ne'], one_smul]
      rw [harg, hhemi_q]; exact sphereReflectTo_involutive u_g y.1
    let w_fl : Euc 2 := WithLp.toLp 2 ![-w.1 0, w.1 1]
    have hw_fl_back : WithLp.toLp 2 ![-w_fl 0, w_fl 1] = w.1 := by ext j; fin_cases j <;> simp [w_fl]
    have hmatch := T0.match_dual x w_fl hx_norm.ge (by linarith only [hx_norm, T0.ρ₀_pos])
    rw [← g_m0.extMap_eq y w, ← hy_eq, ← hw_fl_back]
    change g_m0.extMap (sphereReflectTo T0.u₀ (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • u)),
      WithLp.toLp 2 ![-w_fl 0, w_fl 1]) ∉ _
    rw [hmatch]
    let z_pt : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![1 - T0.η * w_fl 0, T0.η * w_fl 1],
      ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u)
    have h2u_norm : ‖((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hu_norm]; norm_num
    refine hball2_not_obs z_pt ?_ ?_
    · rw [mem_closedBall_zero_iff]
      have hw0 : |w.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 0).trans (mem_closedBall_zero_iff.mp w.2)
      have hw1 : |w.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w.1 1).trans (mem_closedBall_zero_iff.mp w.2)
      have hsq : ‖z_pt‖ ^ 2 = (1 + T0.η * w.1 0) ^ 2 + (T0.η * w.1 1) ^ 2 +
          ‖((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u‖ ^ 2 := by
        rw [swarmW12p_norm_sq_euc2ProdToEuc4, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [w_fl, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      have hηw0 : |T0.η * w.1 0| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos T0.η_pos]; nlinarith only [T0.η_small, T0.η_pos, hw0]
      have hηw1 : |T0.η * w.1 1| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos T0.η_pos]; nlinarith only [T0.η_small, T0.η_pos, hw1]
      nlinarith only [hsq, h2u_norm, sq_abs (T0.η * w.1 0), sq_abs (T0.η * w.1 1),
        hηw0, hηw1, abs_nonneg (T0.η * w.1 0), abs_nonneg (T0.η * w.1 1),
        (abs_le.mp hηw0).2, norm_nonneg z_pt]
    · intro hPA
      have hz0 : ((1 / (2 * ‖u‖ ^ 2)) : ℝ) • u = 0 := by
        ext j; fin_cases j
        · simpa [z_pt, euc2ProdToEuc4] using hPA.1
        · simpa [z_pt, euc2ProdToEuc4] using hPA.2
      rw [hz0, norm_zero] at h2u_norm; norm_num at h2u_norm
  let K_badS : Set (SphereS2 × ClosedD2) :=
    {p | (sphereReflectTo u_g p.1.1) 2 ≤ c₁ ∧ g_m0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadS_cpt : IsCompact K_badS :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst)))
      continuous_const).inter (hObs_cl.preimage g_m0.framing.continuous)).isCompact
  obtain ⟨δ_S, hδS_pos, hδS_le⟩ := swarmW12p_exists_pos_below_of_compact_pos hKbadS_cpt
    (continuous_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst))))
    fun p hp => by
      change 0 < c₁ - (sphereReflectTo u_g p.1.1) 2
      exact sub_pos.mpr (lt_of_le_of_ne hp.1 (fun h => hgm0_bdry_clear p.1 p.2 h hp.2))
  set c₂ : ℝ := c₁ - δ_S / 2
  have hc21 : c₂ < c₁ := by dsimp only [c₂]; linarith only [hδS_pos]
  have hgm0_strip_clear : ∀ (y : SphereS2) (w : ClosedD2),
      c₂ ≤ (sphereReflectTo u_g y.1) 2 → (sphereReflectTo u_g y.1) 2 ≤ c₁ →
      g_m0.framing (y, w) ∉ stage3WhitneyObstacle P S.F' := fun y w hlo hhi hobs => by
    have hge : δ_S ≤ c₁ - (sphereReflectTo u_g y.1) 2 := hδS_le (y, w) ⟨hhi, hobs⟩
    dsimp only [c₂] at hlo; linarith only [hge, hlo, hδS_pos]
  let K_badFar : Set (SphereS2 × ClosedD2) :=
    {p | (sphereReflectTo u_g p.1.1) 2 ≤ c₂ ∧ g_m0.framing p ∈ stage3WhitneyObstacle P S.F'}
  have hKbadFar_cpt : IsCompact K_badFar :=
    ((isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((contDiff_sphereReflectTo u_g).continuous.comp (continuous_subtype_val.comp continuous_fst)))
      continuous_const).inter (hObs_cl.preimage g_m0.framing.continuous)).isCompact
  obtain ⟨δ_far, hδfar_pos, hδfar_le⟩ := swarmW12p_exists_pos_below_of_compact_pos hKbadFar_cpt
    (continuous_subtype_val.comp continuous_snd).norm fun p hp => by
      change 0 < ‖(p.2 : Euc 2)‖
      by_contra hnot; push Not at hnot
      have hw0 : p.2 = ⟨0, mem_closedBall_self zero_le_one⟩ :=
        Subtype.ext (norm_eq_zero.mp (le_antisymm hnot (norm_nonneg _)))
      have hy_ne : p.1 ≠ u_g := fun h => by
        have h1 : (sphereReflectTo u_g u_g.1) 2 = 1 := by
          have := sphereReflectTo_involutive u_g northPoleS2.1
          rw [sphereReflectTo_northPole u_g] at this; rw [this]; rfl
        have hle := hp.1; rw [h, h1] at hle; linarith only [hle, hc21, hc1_lt1]
      obtain ⟨y', hy', hcore⟩ := hgm0_pole p.1
      have hobs : g_push.core y' ∈ stage3WhitneyObstacle P S.F' := by
        rw [← hcore]; change g_m0.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
        rw [← hw0]; exact hp.2
      have hg_fr : g_push.core y' ∈ Set.range (S.G' i).framing :=
        hgp_rng ⟨(y', ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
      rcases hobs with (hK | hbdy) | hFs
      · exact Set.disjoint_left.mp (S.G' i).disjoint_K hg_fr hK
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hbdy
        exact Set.disjoint_left.mp (S.G'_disj_bdy i j) hg_fr hj
      · obtain ⟨l, ⟨x, hx⟩⟩ := Set.mem_iUnion.mp hFs
        by_cases hli : l = i
        · subst hli; exact (fun h => hy_ne (hy'.mp h)) (hgp_uniq x y' hx).2
        · exact Set.disjoint_left.mp (hgp_other l hli) ⟨y', rfl⟩ ⟨x, hx⟩
  set ε_far : ℝ := min 1 (δ_far / 2)
  obtain ⟨g_clear, hgc_core, hgc_rng, hgc_bij, hgc_ge, hgc_le, hgc_any⟩ :=
    swarmW07_thin_sphere_cap_complement g_m0 hgm0_bij u_g hc21
      (show 0 < ε_far from lt_min zero_lt_one (by positivity))
      (show ε_far ≤ 1 from min_le_left _ _)
  have hgc_cap_clear : ∀ (y : SphereS2) (w : ClosedD2), (sphereReflectTo u_g y.1) 2 ≤ c₁ →
      g_clear.framing (y, w) ∉ stage3WhitneyObstacle P S.F' := by
    intro y w hy
    by_cases h2 : (sphereReflectTo u_g y.1) 2 ≤ c₂
    · obtain ⟨w', hw'le, hw'eq⟩ := hgc_le y w h2
      rw [hw'eq]; intro hobs
      have hge : δ_far ≤ ‖(w' : Euc 2)‖ := hδfar_le (y, w') ⟨h2, hobs⟩
      have hle : ε_far ≤ δ_far / 2 := min_le_right _ _
      linarith only [hge, hw'le, hle, hδfar_pos]
    · push Not at h2
      obtain ⟨w', hw'eq⟩ := hgc_any y w; rw [hw'eq]; exact hgm0_strip_clear y w' h2.le hy
  -- Build rethinned `T_clear` and `M_tubed'` directly via `swarmW04CMultiTube`
  let T_clear : SmoothPipeTubingData M_raw g_clear :=
    swarmW12p_pipeData_rethin T0 hT0lat
      (fun x w hx => hMr_in x w (by rw [hT0x] at hx; exact hx))
      (fun y w hy => hgc_ge y w (by rwa [hT0u] at hy))
  let gU : Unit → CInfFramedSphere M K := fun _ => g_clear
  let TU : ∀ _ : Unit, SmoothPipeTubingData M_raw (gU ()) := fun _ => T_clear
  have hdisjU : SwarmW04CBallsDisjoint TU := fun j l hne => absurd (Subsingleton.elim j l) hne
  have hηU : ∀ j : Unit, (TU j).η ≤ swarmW04CEtaTube := fun _ => hT0η
  let M_tubed' : CInfFramedDisc b_M := swarmW04CMultiTube TU hdisjU hηU
  have hext'_eq : M_tubed'.extMap = swarmW04CSingleExt T_clear := by
    funext z; exact swarmW04C_multi_eq_single TU () fun l hl => absurd (Subsingleton.elim l ()) hl
  have hMt_clear : Disjoint (Set.range M_tubed'.framing) (stage3WhitneyObstacle P S.F') := by
    refine swarmW04CMultiTube_disjoint (T := TU) (hdisj := hdisjU) (hη := hηU)
      (fun p hp => ?_) (fun _ => hPA_obs) (fun _ p hp => ?_)
    · have hp0 : T0.ρ₀ ≤ ‖(p.1 : Euc 2) - T0.x₀‖ := hp ()
      rw [hT0x, sub_zero] at hp0; exact hMr_outer_clear p hp0
    · let y_s : SphereS2 := ⟨swarmW04CSpherePt T_clear p.1,
        sphereReflectTo_mem_sphere T_clear.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
      let w_s : ClosedD2 := ⟨swarmW04CFlip p.2.1,
        by rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact mem_closedBall_zero_iff.mp p.2.2⟩
      rw [g_clear.extMap_eq y_s w_s]
      refine hgc_cap_clear y_s w_s ?_
      change (sphereReflectTo u_g (sphereReflectTo T0.u₀
        (sphereS2HemisphereMinus ((2 * T0.latR)⁻¹ • (T0.ρ₀⁻¹ • (p.1.1 - T0.x₀)))))) 2 ≤ c₁
      rw [hT0u, sphereReflectTo_involutive]
      let a : Euc 2 := (2 * T0.latR)⁻¹ • (T0.ρ₀⁻¹ • (p.1.1 - T0.x₀))
      have ha_le : ‖a‖ ≤ 1 / T0.ρ₀ := by
        have hρ0 := T0.ρ₀_pos
        have hp' : ‖(p.1 : Euc 2) - T0.x₀‖ ≤ 1 / 2 * T0.ρ₀ := hp
        have h2lat : 2 * T0.latR = T0.ρ₀ / 2 := by rw [hT0lat]; ring
        have ha_eq : ‖a‖ = (2 / T0.ρ₀) * (‖p.1.1 - T0.x₀‖ / T0.ρ₀) := by
          dsimp only [a]
          rw [h2lat, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < T0.ρ₀ / 2), abs_of_pos hρ0]
          field_simp [hρ0.ne']
        rw [ha_eq]
        have h1 : ‖p.1.1 - T0.x₀‖ / T0.ρ₀ ≤ 1 / 2 := (div_le_iff₀ hρ0).mpr (by linarith only [hp'])
        calc (2 / T0.ρ₀) * (‖p.1.1 - T0.x₀‖ / T0.ρ₀) ≤ (2 / T0.ρ₀) * (1 / 2) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 1 / T0.ρ₀ := by field_simp [hρ0.ne']
      change (a 0 ^ 2 + a 1 ^ 2 - 1) / stereoDenom a ≤ (1 - T0.ρ₀ ^ 2) / (1 + T0.ρ₀ ^ 2)
      have ha_sq : a 0 ^ 2 + a 1 ^ 2 = ‖a‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hst : stereoDenom a = ‖a‖ ^ 2 + 1 := by unfold stereoDenom; linarith only [ha_sq]
      rw [ha_sq, hst, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : ‖a‖ * T0.ρ₀ ≤ 1 := by
        have := mul_le_mul_of_nonneg_right ha_le T0.ρ₀_pos.le
        rwa [one_div_mul_cancel T0.ρ₀_pos.ne'] at this
      have hsq : ‖a‖ ^ 2 * T0.ρ₀ ^ 2 ≤ 1 := by
        nlinarith only [hprod, mul_nonneg (norm_nonneg a) T0.ρ₀_pos.le]
      nlinarith only [hsq]
  -- Core flip formula & 3-zone core formulas
  have hgc_flip : ∀ y : SphereS2,
      g_clear.core y = (S.G' i).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y) := fun y => by
    rw [congrArg (fun f : C(SphereS2, M) => f y) hgc_core, hgm0_flip y, hgp_core]
  have hgc_rng_core : Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff v) := by
    ext m; constructor
    · rintro ⟨y, rfl⟩; exact ⟨swarmW12SphereFlipHomeo u_g flip_b y, (hgc_flip y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(swarmW12SphereFlipHomeo u_g flip_b).symm y, by rw [hgc_flip, Homeomorph.apply_symm_apply]⟩
  have hMr_core_eq : M_raw.core = D_mer.core := hMr_core.trans hMr0_core
  have hMt'_core_out : ∀ x : ClosedD2, T_clear.ρ₀ ≤ ‖(x : Euc 2)‖ → M_tubed'.core x = D_mer.core x := by
    intro x hx
    change M_tubed'.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = D_mer.core x
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
      change T0.ρ₀ ≤ ‖(x : Euc 2) - T0.x₀‖; rwa [hT0x, sub_zero])]
    exact congrArg (fun f : C(ClosedD2, M) => f x) hMr_core_eq
  have hMt'_core_tube : ∀ x : ClosedD2,
      1 / 2 * T_clear.ρ₀ ≤ ‖(x : Euc 2)‖ → ‖(x : Euc 2)‖ < T_clear.ρ₀ →
      M_tubed'.core x = T_clear.pipeChart.scaledEmbed
        (modelFramedTube4D T_clear.η (euc2ProdToEuc4 (T_clear.ρ₀⁻¹ • (x : Euc 2), 0))) := by
    intro x hlo hhi
    change M_tubed'.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    have h := swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by change 1 / 2 * T0.ρ₀ ≤ ‖(x : Euc 2) - T0.x₀‖; rwa [hT0x, sub_zero])
      (by change ‖(x : Euc 2) - T0.x₀‖ ≤ T0.ρ₀; rw [hT0x, sub_zero]; exact hhi.le)
    rw [h]
    change T0.pipeChart.scaledEmbed (modelFramedTube4D T0.η
      (euc2ProdToEuc4 (T0.ρ₀⁻¹ • ((x : Euc 2) - T0.x₀), 0))) =
      T0.pipeChart.scaledEmbed (modelFramedTube4D T0.η
        (euc2ProdToEuc4 (T0.ρ₀⁻¹ • (x : Euc 2), 0)))
    rw [hT0x, sub_zero]
  have hMt'_core_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * T_clear.ρ₀ →
      M_tubed'.core x = (S.G' i).parallelPushoff v
        (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g ((2 / T_clear.ρ₀ ^ 2) • (x : Euc 2)))) := by
    intro x hle
    change M_tubed'.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    have h := swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by change ‖(x : Euc 2) - T0.x₀‖ ≤ 1 / 2 * T0.ρ₀; rwa [hT0x, sub_zero])
    rw [h]
    let ys : SphereS2 := ⟨swarmW04CSpherePt T_clear x.1,
      sphereReflectTo_mem_sphere T_clear.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
    have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext j; fin_cases j <;> simp [swarmW04CFlip]
    change g_clear.extMap (ys.1, swarmW04CFlip 0) = _
    rw [hfl0, g_clear.extMap_eq ys ⟨0, mem_closedBall_self zero_le_one⟩]
    change g_clear.core ys = _
    rw [hgc_flip ys]
    congr 1; congr 1
    have hsp := swarmW12_spherePt_eq_stereoAtInv T_clear hT0x hT0lat x.1
    change ys = swarmW10StereoAtInv u_g ((2 / T_clear.ρ₀ ^ 2) • (x : Euc 2))
    rw [← hT0u]; exact hsp
  refine ⟨M_raw, M_tubed', g_clear, T_clear, E_arc, flip_b,
    hT0x, hT0ρ.trans hr_cap, hT0u, hT0lat, hT0η,
    hMr_core_eq, hMr_rng.trans hMr0_rng, hgc_flip, hgc_rng_core, hgc_rng.trans hgm0_rng,
    hgc_bij,
    ⟨T_clear,
      fun p hp => swarmW04CMultiTube_framing_outside fun _ => hp,
      fun p h1 h2 => swarmW04CMultiTube_framing_tube (T := TU) () h1.le h2.le,
      fun p hp => swarmW04CMultiTube_framing_dual (T := TU) () hp⟩,
    fun p hp => swarmW04CMultiTube_framing_outside (T := TU) fun _ => by
      change T0.ρ₀ ≤ ‖(p.1 : Euc 2) - T0.x₀‖; rwa [hT0x, sub_zero],
    fun p hlo hhi => by
      have h := swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
        (by change 1 / 2 * T0.ρ₀ ≤ ‖(p.1 : Euc 2) - T0.x₀‖; rwa [hT0x, sub_zero])
        (by change ‖(p.1 : Euc 2) - T0.x₀‖ ≤ T0.ρ₀; rwa [hT0x, sub_zero])
      rw [h]; change T0.pipeChart.scaledEmbed (modelFramedTube4D T0.η
        (euc2ProdToEuc4 (T0.ρ₀⁻¹ • ((p.1 : Euc 2) - T0.x₀), p.2.1))) =
        T0.pipeChart.scaledEmbed (modelFramedTube4D T0.η (euc2ProdToEuc4 (T0.ρ₀⁻¹ • (p.1 : Euc 2), p.2.1)))
      rw [hT0x, sub_zero],
    fun p hle => swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
      (by change ‖(p.1 : Euc 2) - T0.x₀‖ ≤ 1 / 2 * T0.ρ₀; rwa [hT0x, sub_zero]),
    hMr_bij,
    fun p => by rw [hext'_eq]; exact swarmW07_single_bijective_fderiv hMr_bij hgc_bij T_clear hT0η p,
    fun p hp => by
      rw [hMr_out2 p (by simpa using h2c.le.trans hp), hMr0_out p (by simpa using hr_cap.le.trans hp)],
    fun x w hx => by
      rw [hMr_out_ext x w (by simpa using h2c.le.trans hx), hMr0_ext x w (by simpa using hr_cap.le.trans hx)],
    fun p hp => by
      rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
            change T0.ρ₀ ≤ ‖(p.1 : Euc 2) - T0.x₀‖; rw [hT0x, sub_zero]
            exact (hT0ρ.trans hr_cap).le.trans hp),
          hMr_out2 p (by simpa using h2c.le.trans hp),
          hMr0_out p (by simpa using hr_cap.le.trans hp)],
    hMt_clear, ?_, hImg_sub_F, ?_,
    hE_open, hE_disj_DP, hE_disj_P, hE_disj_D,
    hMt'_core_out, hMt'_core_tube, hMt'_core_in, ?_, ?_, ?_⟩
  · -- `range M_tubed'.framing ⊆ range D_mer.framing ∪ imgBall ∪ range g_clear.framing`
    intro y hy
    rcases swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisjU) (hη := hηU) hy with (h | h) | h
    · exact Or.inl (Or.inl (hMr0_rng (hMr_rng h)))
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr hj)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inr hj
  · rw [Set.disjoint_left]; intro m hm_img hm_E
    exact Set.disjoint_left.mp hImg_disj_C hm_img ⟨Or.inr hm_E, hImg_sub_F hm_img⟩
  · -- `htube_inj`
    intro x₁ hx₁ x₂ hx₂ hEq
    rw [hMt'_core_tube x₁ hx₁.1 hx₁.2, hMt'_core_tube x₂ hx₂.1 hx₂.2] at hEq
    exact htube0_inj
      ⟨by change 1 / 2 * T0.ρ₀ ≤ ‖(x₁ : Euc 2) - 0‖; rw [sub_zero]; exact hx₁.1,
       by change ‖(x₁ : Euc 2) - 0‖ < T0.ρ₀; rw [sub_zero]; exact hx₁.2⟩
      ⟨by change 1 / 2 * T0.ρ₀ ≤ ‖(x₂ : Euc 2) - 0‖; rw [sub_zero]; exact hx₂.1,
       by change ‖(x₂ : Euc 2) - 0‖ < T0.ρ₀; rw [sub_zero]; exact hx₂.2⟩
      (by simp only [sub_zero]; exact hEq)
  · -- `hD_tube_disj`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    rw [hMt'_core_tube x₁ hx₁_lo hx₁_hi, hMt'_core_out x₂ hx₂_lo] at hEq
    exact hD0_tube_disj x₁ x₂
      (by change 1 / 2 * T0.ρ₀ ≤ ‖(x₁ : Euc 2) - 0‖; rw [sub_zero]; exact hx₁_lo)
      (by change ‖(x₁ : Euc 2) - 0‖ < T0.ρ₀; rw [sub_zero]; exact hx₁_hi)
      (by change T0.ρ₀ ≤ ‖(x₂ : Euc 2) - 0‖; rw [sub_zero]; exact hx₂_lo)
      (by simp only [sub_zero]; exact hEq)
  · -- `hg_tube_disj`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    rw [hMt'_core_tube x₁ hx₁_lo hx₁_hi, hMt'_core_in x₂ hx₂_lt.le] at hEq
    have hgm_eq : g_m0.core ⟨swarmW04CSpherePt T0 x₂.1,
        sphereReflectTo_mem_sphere T0.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩ =
        (S.G' i).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g ((2 / T0.ρ₀ ^ 2) • (x₂ : Euc 2)))) := by
      rw [hgm0_flip, hgp_core]; congr 1
      have hsp := swarmW12_spherePt_eq_stereoAtInv T0 hT0x hT0lat x₂.1
      rw [← hT0u]; exact congrArg (swarmW12SphereFlipHomeo T0.u₀ flip_b) hsp
    exact hg0_tube_disj x₁ x₂
      (by change 1 / 2 * T0.ρ₀ ≤ ‖(x₁ : Euc 2) - 0‖; rw [sub_zero]; exact hx₁_lo)
      (by change ‖(x₁ : Euc 2) - 0‖ < T0.ρ₀; rw [sub_zero]; exact hx₁_hi)
      (by change ‖(x₂ : Euc 2) - 0‖ < 1 / 2 * T0.ρ₀; rw [sub_zero]; exact hx₂_lt)
      (by rw [hgm_eq]; simp only [sub_zero]; exact hEq)

set_option maxHeartbeats 1600000 in
/-- **Sub-Disc Confined Clean Single-Meridian Dual Tubing** (`{‖x‖ ≤ 3 / 8}` confinement):
Restricts an injective framed meridian `D_mer` to the central sub-disc `{‖x‖ ≤ 3 / 8}`, runs
`swarmW12_tube_single_meridian_clean` with `ρ_cap' ∈ (0, 1 / 2]` avoiding `E_extra ∪ D_mer '' {3/8 ≤ ‖q.1‖}`,
and glues smoothly back into `D_mer`. Guarantees:
- `M_tubed.framing p = D_mer.framing p` for all `3 / 16 ≤ ‖p.1‖` (hence all `1 / 2 ≤ ‖p.1‖`),
- `M_tubed.framing p ∈ D_mer.framing '' {q | ‖q.1‖ ≤ 3 / 8} ∪ imgBall ∪ range g_clear.framing` for
  all `‖p.1‖ < 3 / 16` (strictly disjoint from the outer collar `D_mer '' {1 / 2 ≤ ‖q.1‖}`!),
- exact 3-zone core formulas with `ρ_d = (3 / 8) * ρ_s` (`ρ_s < ρ_cap'`) and global tube-core
  cleanliness over all of `ClosedD2`! -/
theorem swarmW12_tube_single_meridian_confined
    [SecondCountableTopology M]
    {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
    (S : Stage3CleanDualOutput P δ_3) (i : ι)
    {b_M : FramedDiskBoundary M K} (D_mer : CInfFramedDisc b_M)
    (hD_inj : Function.Injective D_mer.framing)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_mer.extMap (handleToEuc4 p)) ∘ D_mer.extMap) (handleToEuc4 p)))
    {y_hit : ClosedD2}
    (h_hit_eq : D_mer.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit)
    (h_hit_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_mer) (discCoreMap4D (S.F' i)) 0 y_hit.1)
    (h_hit_open : y_hit.1 ∈ OpenD2)
    (h_hit_notDP : y_hit.1 ∉ swarmW07SheetDP S i)
    (h_off_zero_clear : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      D_mer.framing p ∉ stage3WhitneyObstacle P S.F')
    {P_extra : Set (Euc 2)} (hP_fin : P_extra.Finite)
    (hy_notP : y_hit.1 ∉ P_extra)
    {N : ℕ} (D_obs : Fin N → EmbeddedDisc2D)
    (hD_sub : ∀ r_idx, (D_obs r_idx).disc ⊆ OpenD2)
    (hD_pw : Pairwise fun r₁ r₂ => Disjoint (D_obs r₁).disc (D_obs r₂).disc)
    (hy_notD : ∀ r_idx, y_hit.1 ∉ (D_obs r_idx).disc)
    (v : ClosedD2) (g_push : CInfFramedSphere M K)
    (hgp_core : ∀ y : SphereS2, g_push.core y = (S.G' i).parallelPushoff v y)
    (hgp_rng : Set.range g_push.framing ⊆ Set.range (S.G' i).framing)
    (hgp_bij : ∀ (y : SphereS2) (w : ClosedD2), Function.Bijective
      (fderiv ℝ (chartAt Euc4 (g_push.framing (y, w)) ∘ sphereLocalFramedMap4D g_push y)
        (euc2ProdToEuc4 (sphereLocalCoord4D y, w.1))))
    {x_end : ClosedD2} {u_g : SphereS2}
    (hxend_open : x_end.1 ∈ OpenD2)
    (hxend_ne : y_hit.1 ≠ x_end.1)
    (hxend_notDP : x_end.1 ∉ swarmW07SheetDP S i)
    (hxend_notP : x_end.1 ∉ P_extra)
    (hxend_notD : ∀ r_idx, x_end.1 ∉ (D_obs r_idx).disc)
    (hgp_hit : (S.F' i).core x_end = g_push.core u_g)
    (hgp_tr : manifoldTransverseSign4D P.orient (discCoreMap4D (S.F' i))
      (sphereLocalCoreMap4D g_push u_g) x_end.1 (sphereLocalCoord4D u_g) ≠ 0)
    (hgp_uniq : ∀ (x : ClosedD2) (u : SphereS2), (S.F' i).core x = g_push.core u →
      x = x_end ∧ u = u_g)
    (hgp_other : ∀ l : ι, l ≠ i → Disjoint (Set.range g_push.core) (Set.range (S.F' l).core))
    {ρ_cap' : ℝ} (hρ_pos : 0 < ρ_cap') (hρ_le_half : ρ_cap' ≤ 1 / 2)
    {E_extra : Set M} (hE_cl : IsClosed E_extra)
    (hE_disj_F : Disjoint
      (discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)))
      E_extra) :
    ∃ (M_raw M_tubed : CInfFramedDisc b_M) (g_clear : CInfFramedSphere M K)
      (ρ_s : ℝ) (imgBall : Set M) (flip_b : Bool),
      0 < ρ_s ∧ ρ_s < ρ_cap' ∧
      M_raw.core = D_mer.core ∧
      (∀ y : SphereS2, g_clear.core y =
        (S.G' i).parallelPushoff v (swarmW12SphereFlipHomeo u_g flip_b y)) ∧
      Set.range g_clear.core = Set.range ((S.G' i).parallelPushoff v) ∧
      Set.range g_clear.framing ⊆ Set.range g_push.framing ∧
      PreparedFramedPipeReplacement M_raw M_tubed g_clear ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (M_tubed.extMap (handleToEuc4 p)) ∘ M_tubed.extMap) (handleToEuc4 p))) ∧
      (∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ → M_tubed.framing p = D_mer.framing p) ∧
      (∀ p : StandardHandle, ‖(p.1 : Euc 2)‖ < 3 / 16 →
        M_tubed.framing p ∈
          D_mer.framing '' {q : StandardHandle | ‖(q.1 : Euc 2)‖ ≤ 3 / 8} ∪
            imgBall ∪ Set.range g_clear.framing) ∧
      Disjoint (Set.range M_tubed.framing) (stage3WhitneyObstacle P S.F') ∧
      Set.range M_tubed.framing ⊆
        Set.range D_mer.framing ∪ imgBall ∪ Set.range g_clear.framing ∧
      imgBall ⊆ Set.range (S.F' i).framing ∧
      Disjoint imgBall E_extra ∧
      (∀ x : ClosedD2, (3 / 8 : ℝ) * ρ_s ≤ ‖(x : Euc 2)‖ → M_tubed.core x = D_mer.core x) ∧
      (∀ x : ClosedD2, 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ →
        ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s → M_tubed.core x ∈ imgBall) ∧
      (∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * ((3 / 8 : ℝ) * ρ_s) →
        M_tubed.core x = (S.G' i).parallelPushoff v
          (swarmW12SphereFlipHomeo u_g flip_b
            (swarmW10StereoAtInv u_g ((16 / (3 * ρ_s ^ 2)) • (x : Euc 2))))) ∧
      Set.InjOn M_tubed.core
        {x : ClosedD2 | 1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x : Euc 2)‖ ∧
          ‖(x : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s} ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
        (3 / 8 : ℝ) * ρ_s ≤ ‖(x₂ : Euc 2)‖ → M_tubed.core x₁ ≠ M_tubed.core x₂) ∧
      (∀ x₁ x₂ : ClosedD2,
        1 / 2 * ((3 / 8 : ℝ) * ρ_s) ≤ ‖(x₁ : Euc 2)‖ → ‖(x₁ : Euc 2)‖ < (3 / 8 : ℝ) * ρ_s →
        ‖(x₂ : Euc 2)‖ < 1 / 2 * ((3 / 8 : ℝ) * ρ_s) → M_tubed.core x₁ ≠ M_tubed.core x₂) := by
  let s : ℝ := 3 / 8
  have hs_pos : 0 < s := by norm_num
  have hs_lt1 : s < 1 := by norm_num
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc 2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  let liftS : StandardHandle → StandardHandle := fun p =>
    (⟨s • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith [norm_le_one_of_closedD2 p.1]⟩, p.2)
  have hliftS_cont : Continuous liftS :=
    (((continuous_subtype_val.comp continuous_fst).const_smul s).subtype_mk _).prodMk continuous_snd
  have hliftS_inj : Function.Injective liftS := fun p₁ p₂ h => by
    have h1 : s • (p₁.1 : Euc 2) = s • (p₂.1 : Euc 2) :=
      congrArg (fun q : StandardHandle => (q.1 : Euc 2)) h
    have h2 : (liftS p₁).2 = (liftS p₂).2 := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (smul_right_injective (Euc 2) hs_pos.ne' h1)) h2
  let b_sub : FramedDiskBoundary M K := {
    map := fun p => D_mer.framing (liftS p.1)
    isEmbedding := ((D_mer.framing.continuous.comp (hliftS_cont.comp continuous_subtype_val)).isClosedEmbedding
      fun p₁ p₂ h => Subtype.ext (hliftS_inj (hD_inj h))).isEmbedding
    disjoint_obstacle := D_mer.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftS p.1, rfl⟩) }
  let L_s2 : Euc 2 ≃L[ℝ] Euc 2 :=
    { toFun := fun u => s • u
      invFun := fun u => s⁻¹ • u
      map_add' := smul_add s
      map_smul' := fun c u => smul_comm s c u
      left_inv := fun u => by simp [smul_smul, inv_mul_cancel₀ hs_pos.ne']
      right_inv := fun u => by simp [smul_smul, mul_inv_cancel₀ hs_pos.ne']
      continuous_toFun := continuous_const_smul s
      continuous_invFun := continuous_const_smul s⁻¹ }
  let L_s : Euc4 ≃L[ℝ] Euc4 :=
    euc4ProdCLE.trans ((L_s2.prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 2))).trans euc4ProdCLE.symm)
  have hLs_apply : ∀ z : Euc4,
      L_s z = euc2ProdToEuc4 (s • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := fun _ => rfl
  have hLsi_apply : ∀ z : Euc4,
      L_s.symm z = euc2ProdToEuc4 (s⁻¹ • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := fun _ => rfl
  have hLs_handle : ∀ p : StandardHandle, L_s (handleToEuc4 p) = handleToEuc4 (liftS p) := fun p => by
    rw [hLs_apply]; dsimp only [handleToEuc4, liftS]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let D_sub : CInfFramedDisc b_sub := {
    framing := D_mer.framing.comp ⟨liftS, hliftS_cont⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := D_mer.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨liftS p, rfl⟩)
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, fun p₁ _ p₂ _ h => hliftS_inj (hD_inj h)⟩
    extMap := D_mer.extMap ∘ L_s
    contMDiff_extMap := D_mer.contMDiff_extMap.comp L_s.contDiff.contMDiff
    extMap_eq := fun p => by
      change D_mer.extMap (L_s (handleToEuc4 p)) = D_mer.framing (liftS p)
      rw [hLs_handle p]; exact D_mer.extMap_eq (liftS p) }
  have hDsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D_sub.extMap (handleToEuc4 p)) ∘ D_sub.extMap) (handleToEuc4 p)) := fun p =>
    swarmW04D_bij_comp D_mer.contMDiff_extMap.contMDiffAt
      (by rw [hLs_handle p]; exact hD_bij (liftS p))
      L_s.differentiableAt (by rw [L_s.hasFDerivAt.fderiv]; exact L_s.bijective)
  have hDsub_core0 : D_sub.core ⟨0, mem_closedBall_self zero_le_one⟩ = (S.F' i).core y_hit := by
    rw [← h_hit_eq]; change D_mer.framing (liftS _) = D_mer.framing _
    congr 1; exact Prod.ext (Subtype.ext (smul_zero s)) rfl
  have hDsub_tr : IsManifoldTransverseAt 4 (discCoreMap4D D_sub) (discCoreMap4D (S.F' i)) 0 y_hit.1 := by
    have hcomp : discCoreMap4D D_sub = discCoreMap4D D_mer ∘ (fun u : Euc 2 => s • u) := by
      funext u; change D_mer.extMap (L_s (euc2ProdToEuc4 (u, 0))) = D_mer.extMap (euc2ProdToEuc4 (s • u, 0))
      rw [hLs_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    have hEq_m : discCoreMap4D D_mer 0 = discCoreMap4D (S.F' i) y_hit.1 := by
      rw [discCoreMap4D_eq_core D_mer ⟨0, mem_closedBall_self zero_le_one⟩,
        discCoreMap4D_eq_core (S.F' i) y_hit]; exact h_hit_eq
    have hEq_s : discCoreMap4D D_sub 0 = discCoreMap4D (S.F' i) y_hit.1 := by
      rw [hcomp, Function.comp_apply, smul_zero]; exact hEq_m
    rw [← manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_s, hcomp]
    have hDm_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D D_mer (s • 0)) ∘ discCoreMap4D D_mer) (s • 0) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          (swarmW03_contMDiff_discCoreMap4D D_mer).contMDiffAt)).differentiableAt (by simp)
    have hLs2_det : LinearMap.det (fderiv ℝ (fun u : Euc 2 => s • u) 0).toLinearMap ≠ 0 := by
      have hfd : fderiv ℝ (fun u : Euc 2 => s • u) 0 = (L_s2 : Euc 2 →L[ℝ] Euc 2) :=
        L_s2.hasFDerivAt.fderiv
      rw [hfd]
      exact det_ne_zero_of_bijective_euc2 L_s2.bijective
    rw [manifoldTransverseSign4D_comp_diffeo_left P.orient hDm_diff L_s2.differentiableAt hLs2_det, smul_zero]
    exact mul_ne_zero (by split_ifs <;> norm_num)
      ((manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_m).mpr h_hit_tr)
  have hDsub_off0 : ∀ p : StandardHandle, (p.1 : Euc 2) ≠ 0 →
      D_sub.framing p ∉ stage3WhitneyObstacle P S.F' := fun p hp =>
    h_off_zero_clear (liftS p) (smul_ne_zero hs_pos.ne' hp)
  -- Extra compact obstacle `D_mer '' {3/8 ≤ ‖q.1‖}`
  let E_outer : Set M := D_mer.framing '' {q : StandardHandle | s ≤ ‖(q.1 : Euc 2)‖}
  have hEout_cl : IsClosed E_outer :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      D_mer.framing.continuous).isClosed
  have hEout_disj_F : Disjoint
      (discCoreMap4D (S.F' i) ''
        (OpenD2 \ (swarmW07SheetDP S i ∪ ⋃ r_idx : Fin N, (D_obs r_idx).disc)))
      E_outer := by
    rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨q, hq, hqEq⟩
    have hq_ne : (q.1 : Euc 2) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hs_pos hq)
    have hu_cl : u ∈ ClosedD2 := Metric.ball_subset_closedBall hu.1
    exact h_off_zero_clear q hq_ne
      (hqEq ▸ Or.inr (Set.mem_iUnion.mpr ⟨i, ⟨u, hu_cl⟩, (discCoreMap4D_eq_core (S.F' i) ⟨u, hu_cl⟩).symm⟩))
  obtain ⟨M_raw_s, M_tubed_s, g_clear, T_s, _, flip_b,
      hTsx, hTsρ, hTsu, hTslat, hTsη,
      hMrs_core, hMrs_rng, hgc_flip, hgc_rng_core, hgc_rng,
      hgc_bij, _, hMts_fr_out, hMts_fr_tube, hMts_fr_dual,
      hMrs_bij, _, _, hMrs_ext, _, hMts_clear, _,
      hImg_sub_F, hImg_disj_both, _, _, _, _,
      _, _, _, hts_inj, hDs_tube, hgs_tube⟩ :=
    swarmW12_tube_single_meridian_clean S i D_sub hDsub_bij
      hDsub_core0 hDsub_tr h_hit_open h_hit_notDP hDsub_off0
      hP_fin hy_notP D_obs hD_sub hD_pw hy_notD
      v g_push hgp_core hgp_rng hgp_bij
      hxend_open hxend_ne hxend_notDP hxend_notP hxend_notD
      hgp_hit hgp_tr hgp_uniq hgp_other
      hρ_pos hρ_le_half (hE_cl.union hEout_cl) (hE_disj_F.union_right hEout_disj_F)
  -- Glue `M_raw_s ∘ L_s.symm` (`‖x‖ < s`) with `D_mer (x, SqWide w)` (`s * ρ_cap' < ‖x‖`)
  let baseExt : Euc4 → M := fun z =>
    D_mer.extMap (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, swarmW07SqWide (euc4ToEuc2Prod z).2))
  have hbase_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ baseExt :=
    D_mer.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
      ((contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
        (swarmW07SqWide_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)))).contMDiff
  let extRaw : Euc4 → M := fun z =>
    if ‖(euc4ToEuc2Prod z).1‖ < s then M_raw_s.extMap (L_s.symm z) else baseExt z
  have hoverlap : ∀ z : Euc4, s * ρ_cap' ≤ ‖(euc4ToEuc2Prod z).1‖ →
      M_raw_s.extMap (L_s.symm z) = baseExt z := fun z hz => by
    rw [hLsi_apply]
    have hnorm : ρ_cap' ≤ ‖s⁻¹ • (euc4ToEuc2Prod z).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
      linarith
    rw [hMrs_ext _ _ hnorm]
    change D_mer.extMap (L_s (euc2ProdToEuc4 (s⁻¹ • (euc4ToEuc2Prod z).1, _))) = baseExt z
    rw [hLs_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; dsimp only
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
  have hextRaw_out : ∀ z : Euc4, s * ρ_cap' ≤ ‖(euc4ToEuc2Prod z).1‖ → extRaw z = baseExt z := by
    intro z hz; dsimp only [extRaw]; split_ifs
    · exact hoverlap z hz
    · rfl
  have hextRaw_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ extRaw := fun z => by
    by_cases hlt : ‖(euc4ToEuc2Prod z).1‖ < s
    · have hU : IsOpen {q : Euc4 | ‖(euc4ToEuc2Prod q).1‖ < s} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      refine (M_raw_s.contMDiff_extMap.comp L_s.symm.contDiff.contMDiff).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hlt] with q hq
      dsimp only [extRaw]; simp only [hq, ↓reduceIte]; rfl
    · have hgt : s * ρ_cap' < ‖(euc4ToEuc2Prod z).1‖ := by nlinarith [not_lt.mp hlt, hρ_le_half, hs_pos]
      have hU : IsOpen {q : Euc4 | s * ρ_cap' < ‖(euc4ToEuc2Prod q).1‖} :=
        isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm
      refine hbase_sm.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU.mem_nhds hgt] with q hq
      exact hextRaw_out q hq.le
  have hbase_SH : ∀ p : StandardHandle, baseExt (handleToEuc4 p) = D_mer.framing p := fun p => by
    dsimp only [baseExt]; rw [euc4ToEuc2Prod_handleToEuc4,
      swarmW07SqWide_eq_self (by have := norm_le_one_of_closedD2 p.2; nlinarith [norm_nonneg (p.2 : Euc 2)])]
    exact D_mer.extMap_eq p
  have hextRaw_in_SH : ∀ p : StandardHandle, (h : ‖(p.1 : Euc 2)‖ < s) →
      extRaw (handleToEuc4 p) = M_raw_s.framing
        (⟨s⁻¹ • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
          exact h.le⟩, p.2) := fun p h => by
    dsimp only [extRaw]; rw [euc4ToEuc2Prod_handleToEuc4]; simp only [h, ↓reduceIte]
    rw [hLsi_apply, euc4ToEuc2Prod_handleToEuc4]; dsimp only
    exact M_raw_s.extMap_eq (⟨s⁻¹ • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact h.le⟩, p.2)
  have hextRaw_out_SH : ∀ p : StandardHandle, s * ρ_cap' ≤ ‖(p.1 : Euc 2)‖ →
      extRaw (handleToEuc4 p) = D_mer.framing p := fun p h => by
    rw [hextRaw_out _ (by simpa [euc4ToEuc2Prod_handleToEuc4] using h), hbase_SH]
  have hextRaw_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (extRaw (handleToEuc4 p)) ∘ extRaw) (handleToEuc4 p)) := fun p => by
    by_cases hlt : ‖(p.1 : Euc 2)‖ < s
    · let q : StandardHandle :=
        (⟨s⁻¹ • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
          exact hlt.le⟩, p.2)
      have hU : IsOpen {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ < s} :=
        isOpen_lt (continuous_fst.comp continuous_euc4ToEuc2Prod).norm continuous_const
      have hev : extRaw =ᶠ[𝓝 (handleToEuc4 p)] M_raw_s.extMap ∘ L_s.symm := by
        filter_upwards [hU.mem_nhds (by simpa [euc4ToEuc2Prod_handleToEuc4] using hlt)] with z hz
        dsimp only [extRaw]; simp only [hz, ↓reduceIte]; rfl
      have hLq : L_s.symm (handleToEuc4 p) = handleToEuc4 q := by
        rw [hLsi_apply, euc4ToEuc2Prod_handleToEuc4]; rfl
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact swarmW04D_bij_comp M_raw_s.contMDiff_extMap.contMDiffAt
        (by rw [hLq]; exact hMrs_bij q)
        L_s.symm.differentiableAt (by rw [L_s.symm.hasFDerivAt.fderiv]; exact L_s.symm.bijective)
    · have hgt : s * ρ_cap' < ‖(p.1 : Euc 2)‖ := by nlinarith [not_lt.mp hlt, hρ_le_half, hs_pos]
      have hU : IsOpen {z : Euc4 | s * ρ_cap' < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} :=
        (isOpen_lt continuous_const (continuous_fst.comp continuous_euc4ToEuc2Prod).norm).inter
          (isOpen_lt ((continuous_snd.comp continuous_euc4ToEuc2Prod).norm.pow 2) continuous_const)
      have hpU : handleToEuc4 p ∈ {z : Euc4 | s * ρ_cap' < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ^ 2 < 3 / 2} := by
        change s * ρ_cap' < ‖(euc4ToEuc2Prod (handleToEuc4 p)).1‖ ∧
          ‖(euc4ToEuc2Prod (handleToEuc4 p)).2‖ ^ 2 < 3 / 2
        rw [euc4ToEuc2Prod_handleToEuc4]
        have := norm_le_one_of_closedD2 p.2
        exact ⟨hgt, by nlinarith [norm_nonneg (p.2 : Euc 2)]⟩
      have hev : extRaw =ᶠ[𝓝 (handleToEuc4 p)] D_mer.extMap := by
        filter_upwards [hU.mem_nhds hpU] with z hz
        rw [hextRaw_out z hz.1.le]; dsimp only [baseExt]
        rw [swarmW07SqWide_eq_self hz.2.le, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hev.self_of_nhds, (hev.fun_comp _).fderiv_eq]
      exact hD_bij p
  have hrng_raw : Set.range (fun p : StandardHandle => extRaw (handleToEuc4 p)) ⊆ Set.range D_mer.framing := by
    rintro _ ⟨p, rfl⟩; dsimp only
    by_cases hlt : ‖(p.1 : Euc 2)‖ < s
    · rw [hextRaw_in_SH p hlt]
      obtain ⟨q, hq⟩ := hMrs_rng ⟨_, rfl⟩
      exact ⟨liftS q, hq⟩
    · rw [hextRaw_out_SH p (by nlinarith [not_lt.mp hlt, hρ_le_half, hs_pos])]; exact ⟨p, rfl⟩
  let M_raw : CInfFramedDisc b_M := {
    framing := ⟨fun p => extRaw (handleToEuc4 p), hextRaw_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun p => by
      have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
      change extRaw (handleToEuc4 p.1) = b_M.map p
      rw [hextRaw_out_SH p.1 (by nlinarith [h1, hρ_le_half, hs_pos]), D_mer.agrees_boundary p]
    disjoint_K := D_mer.disjoint_K.mono_left hrng_raw
    locally_injective := fun p => by
      obtain ⟨U, hU, hUinj⟩ := locally_inj_of_bijective_fderiv hextRaw_sm.contMDiffAt (hextRaw_bij p)
      exact ⟨handleToEuc4 ⁻¹' U, isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU,
        fun p₁ hp₁ p₂ hp₂ hEq => isEmbedding_handleToEuc4.injective (hUinj hp₁ hp₂ hEq)⟩
    extMap := extRaw
    contMDiff_extMap := hextRaw_sm
    extMap_eq := fun _ => rfl }
  have hMr_core : M_raw.core = D_mer.core := by
    ext x; change extRaw (handleToEuc4 (x, ⟨0, _⟩)) = D_mer.core x
    by_cases hlt : ‖(x : Euc 2)‖ < s
    · rw [hextRaw_in_SH (x, ⟨0, mem_closedBall_self zero_le_one⟩) hlt]
      let qx : ClosedD2 := ⟨s⁻¹ • (x : Euc 2), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
        exact hlt.le⟩
      have h0 : M_raw_s.core qx = D_sub.core qx := congrArg (fun f : C(ClosedD2, M) => f qx) hMrs_core
      change M_raw_s.core qx = D_mer.core x
      rw [h0]; change D_mer.framing (liftS (qx, ⟨0, mem_closedBall_self zero_le_one⟩)) = D_mer.framing _
      congr 1; refine Prod.ext (Subtype.ext ?_) rfl
      change s • (s⁻¹ • (x : Euc 2)) = (x : Euc 2)
      rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    · exact hextRaw_out_SH (x, ⟨0, mem_closedBall_self zero_le_one⟩)
        (by nlinarith [not_lt.mp hlt, hρ_le_half, hs_pos])
  -- Scale `T_s` to `T_sc : SmoothPipeTubingData M_raw g_clear`
  have hρ_sc_lt_s : s * T_s.ρ₀ < s := by nlinarith [hTsρ, hρ_le_half, hs_pos]
  let T_sc : SmoothPipeTubingData M_raw g_clear := {
    x₀ := 0
    ρ₀ := s * T_s.ρ₀
    ρ₀_pos := mul_pos hs_pos T_s.ρ₀_pos
    ball_in_open := fun x hx => by
      rw [OpenD2, mem_ball_zero_iff]
      have hx' : ‖x‖ ≤ s * T_s.ρ₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      linarith [hρ_sc_lt_s, hs_lt1]
    u₀ := T_s.u₀
    latR := T_s.latR
    latR_pos := T_s.latR_pos
    η := T_s.η
    η_pos := T_s.η_pos
    η_small := T_s.η_small
    pipeChart := T_s.pipeChart
    pipe_scale := T_s.pipe_scale
    match_disc := fun x w hlo hhi => by
      rw [sub_zero] at hlo hhi ⊢
      have hx_s : ‖x‖ < s := lt_of_le_of_lt hhi hρ_sc_lt_s
      change extRaw (euc2ProdToEuc4 (x, w)) = _
      dsimp only [extRaw]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; simp only [hx_s, ↓reduceIte]
      rw [hLsi_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      have hlo' : 15 / 16 * T_s.ρ₀ < ‖s⁻¹ • x - T_s.x₀‖ := by
        rw [hTsx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_eq_div, lt_div_iff₀ hs_pos]; linarith
      have hhi' : ‖s⁻¹ • x - T_s.x₀‖ ≤ T_s.ρ₀ := by
        rw [hTsx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_eq_div, div_le_iff₀ hs_pos]; linarith
      rw [T_s.match_disc (s⁻¹ • x) w hlo' hhi', hTsx, sub_zero, smul_smul, mul_inv, mul_comm]
    match_dual := fun x w hlo hhi => by
      rw [sub_zero] at hlo hhi ⊢
      have hlo' : 1 / 2 * T_s.ρ₀ ≤ ‖s⁻¹ • x - T_s.x₀‖ := by
        rw [hTsx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_eq_div, le_div_iff₀ hs_pos]; linarith
      have hhi' : ‖s⁻¹ • x - T_s.x₀‖ < 9 / 16 * T_s.ρ₀ := by
        rw [hTsx, sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_mul_eq_div, div_lt_iff₀ hs_pos]; linarith
      have hsc_eq : (s * T_s.ρ₀)⁻¹ • x = T_s.ρ₀⁻¹ • (s⁻¹ • x - T_s.x₀) := by
        rw [hTsx, sub_zero, smul_smul, mul_inv, mul_comm]
      rw [hsc_eq]; exact T_s.match_dual (s⁻¹ • x) w hlo' hhi'
    dual_loc_inj := T_s.dual_loc_inj }
  let gU : Unit → CInfFramedSphere M K := fun _ => g_clear
  let TU : ∀ _ : Unit, SmoothPipeTubingData M_raw (gU ()) := fun _ => T_sc
  have hdisjU : SwarmW04CBallsDisjoint TU := fun j l hne => absurd (Subsingleton.elim j l) hne
  have hηU : ∀ j : Unit, (TU j).η ≤ swarmW04CEtaTube := fun _ => hTsη
  let M_tubed : CInfFramedDisc b_M := swarmW04CMultiTube TU hdisjU hηU
  have hext_eq : M_tubed.extMap = swarmW04CSingleExt T_sc := by
    funext z; exact swarmW04C_multi_eq_single TU () fun l hl => absurd (Subsingleton.elim l ()) hl
  have hMt_eq_s : ∀ (p : StandardHandle) (hp : ‖(p.1 : Euc 2)‖ < s),
      M_tubed.framing p = M_tubed_s.framing
        (⟨s⁻¹ • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
          exact hp.le⟩, p.2) := by
    intro p hp
    let q : StandardHandle :=
      (⟨s⁻¹ • (p.1 : Euc 2), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
        exact hp.le⟩, p.2)
    have hqn : ‖(q.1 : Euc 2)‖ = s⁻¹ * ‖(p.1 : Euc 2)‖ := by
      change ‖s⁻¹ • (p.1 : Euc 2)‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    by_cases h1 : s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2)‖
    · have h1q : T_s.ρ₀ ≤ ‖(q.1 : Euc 2)‖ := by
        rw [hqn, inv_mul_eq_div, le_div_iff₀ hs_pos]; linarith
      rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
            change s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2) - 0‖; rwa [sub_zero]),
          hMts_fr_out q h1q]
      exact hextRaw_in_SH p hp
    · push Not at h1
      by_cases h2 : 1 / 2 * (s * T_s.ρ₀) ≤ ‖(p.1 : Euc 2)‖
      · have h2lo : 1 / 2 * T_s.ρ₀ ≤ ‖(q.1 : Euc 2)‖ := by
          rw [hqn, inv_mul_eq_div, le_div_iff₀ hs_pos]; linarith
        have h2hi : ‖(q.1 : Euc 2)‖ ≤ T_s.ρ₀ := by
          rw [hqn, inv_mul_eq_div, div_le_iff₀ hs_pos]; linarith
        rw [swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
              (by change 1 / 2 * (s * T_s.ρ₀) ≤ ‖(p.1 : Euc 2) - 0‖; rwa [sub_zero])
              (by change ‖(p.1 : Euc 2) - 0‖ ≤ s * T_s.ρ₀; rw [sub_zero]; exact h1.le),
            hMts_fr_tube q h2lo h2hi]
        change T_s.pipeChart.scaledEmbed (modelFramedTube4D T_s.η
          (euc2ProdToEuc4 ((s * T_s.ρ₀)⁻¹ • ((p.1 : Euc 2) - 0), p.2.1))) =
          T_s.pipeChart.scaledEmbed (modelFramedTube4D T_s.η
            (euc2ProdToEuc4 (T_s.ρ₀⁻¹ • (s⁻¹ • (p.1 : Euc 2)), p.2.1)))
        rw [sub_zero, smul_smul, mul_inv, mul_comm]
      · push Not at h2
        have h2q : ‖(q.1 : Euc 2)‖ ≤ 1 / 2 * T_s.ρ₀ := by
          rw [hqn, inv_mul_eq_div, div_le_iff₀ hs_pos]; linarith
        rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
              (by change ‖(p.1 : Euc 2) - 0‖ ≤ 1 / 2 * (s * T_s.ρ₀); rw [sub_zero]; exact h2.le),
            hMts_fr_dual q h2q]
        congr 1; refine Prod.ext ?_ rfl
        change sphereReflectTo T_s.u₀ (sphereS2HemisphereMinus ((2 * T_s.latR)⁻¹ • ((s * T_s.ρ₀)⁻¹ • ((p.1 : Euc 2) - 0)))) =
          sphereReflectTo T_s.u₀ (sphereS2HemisphereMinus ((2 * T_s.latR)⁻¹ • (T_s.ρ₀⁻¹ • (s⁻¹ • (p.1 : Euc 2) - T_s.x₀))))
        rw [sub_zero, hTsx, sub_zero, smul_smul, smul_smul, smul_smul]; congr 3; rw [mul_inv]; ring
  have hMt_out_316 : ∀ p : StandardHandle, (3 / 16 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      M_tubed.framing p = D_mer.framing p := fun p hp => by
    have hge : s * ρ_cap' ≤ ‖(p.1 : Euc 2)‖ := by dsimp only [s]; nlinarith [hρ_le_half]
    have hgeρ : s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2)‖ := by nlinarith [hTsρ, hs_pos]
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
      change s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2) - 0‖; rwa [sub_zero])]
    exact hextRaw_out_SH p hge
  have hMt_core_out : ∀ x : ClosedD2, s * T_s.ρ₀ ≤ ‖(x : Euc 2)‖ → M_tubed.core x = D_mer.core x := fun x hx => by
    change M_tubed.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = D_mer.core x
    rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
      change s * T_s.ρ₀ ≤ ‖(x : Euc 2) - 0‖; rwa [sub_zero])]
    exact congrArg (fun f : C(ClosedD2, M) => f x) hMr_core
  have hMt_core_tube_mem : ∀ x : ClosedD2,
      1 / 2 * (s * T_s.ρ₀) ≤ ‖(x : Euc 2)‖ → ‖(x : Euc 2)‖ < s * T_s.ρ₀ →
      M_tubed.core x ∈ T_s.pipeChart.imgBall := fun x hlo hhi => by
    change M_tubed.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ _
    rw [swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by change 1 / 2 * (s * T_s.ρ₀) ≤ ‖(x : Euc 2) - 0‖; rwa [sub_zero])
      (by change ‖(x : Euc 2) - 0‖ ≤ s * T_s.ρ₀; rw [sub_zero]; exact hhi.le)]
    refine T_s.pipeChart.scaledEmbed_subset_imgBall T_s.pipe_scale.le ?_
    have hu_norm : ‖(s * T_s.ρ₀)⁻¹ • ((x : Euc 2) - 0)‖ = (s * T_s.ρ₀)⁻¹ * ‖(x : Euc 2)‖ := by
      rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hs_pos T_s.ρ₀_pos).le)]
    have hu1 : 1 / 2 ≤ ‖(s * T_s.ρ₀)⁻¹ • ((x : Euc 2) - 0)‖ := by
      rw [hu_norm, inv_mul_eq_div, le_div_iff₀ (mul_pos hs_pos T_s.ρ₀_pos)]; linarith
    have hu2 : ‖(s * T_s.ρ₀)⁻¹ • ((x : Euc 2) - 0)‖ ≤ 1 := by
      rw [hu_norm, inv_mul_eq_div, div_le_one (mul_pos hs_pos T_s.ρ₀_pos)]; exact hhi.le
    exact ⟨_, (swarmW04C_tube_bounds T_sc.η_pos T_sc.η_small hu1 hu2 (by simp : ‖(0 : Euc 2)‖ ^ 2 ≤ 2)).1, rfl⟩
  have hMt_core_in : ∀ x : ClosedD2, ‖(x : Euc 2)‖ ≤ 1 / 2 * (s * T_s.ρ₀) →
      M_tubed.core x = (S.G' i).parallelPushoff v
        (swarmW12SphereFlipHomeo u_g flip_b
          (swarmW10StereoAtInv u_g ((16 / (3 * T_s.ρ₀ ^ 2)) • (x : Euc 2)))) := fun x hle => by
    change M_tubed.framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) = _
    rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) ()
      (p := (x, ⟨0, mem_closedBall_self zero_le_one⟩))
      (by change ‖(x : Euc 2) - 0‖ ≤ 1 / 2 * (s * T_s.ρ₀); rwa [sub_zero])]
    have hfl0 : swarmW04CFlip (0 : Euc 2) = 0 := by ext j; fin_cases j <;> simp [swarmW04CFlip]
    let ys : SphereS2 := ⟨swarmW04CSpherePt T_sc x.1,
      sphereReflectTo_mem_sphere T_sc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
    change g_clear.extMap (ys.1, swarmW04CFlip 0) = _
    rw [hfl0, g_clear.extMap_eq ys ⟨0, mem_closedBall_self zero_le_one⟩]
    change g_clear.core ys = _
    rw [hgc_flip ys]; congr 1; congr 1
    apply Subtype.ext
    change sphereReflectTo T_s.u₀ (sphereS2HemisphereMinus ((2 * T_s.latR)⁻¹ • ((s * T_s.ρ₀)⁻¹ • ((x : Euc 2) - 0)))) =
      sphereReflectTo u_g (sphereS2HemisphereMinus ((16 / (3 * T_s.ρ₀ ^ 2)) • (x : Euc 2)))
    rw [hTsu, hTslat, sub_zero, smul_smul]
    congr 3; dsimp only [s]; field_simp [T_s.ρ₀_pos.ne']; ring
  have hImg_disj_E : Disjoint T_s.pipeChart.imgBall E_extra := hImg_disj_both.mono_right Set.subset_union_left
  have hImg_disj_out : Disjoint T_s.pipeChart.imgBall E_outer := hImg_disj_both.mono_right Set.subset_union_right
  refine ⟨M_raw, M_tubed, g_clear, T_s.ρ₀, T_s.pipeChart.imgBall, flip_b,
    T_s.ρ₀_pos, hTsρ, hMr_core, hgc_flip, hgc_rng_core, hgc_rng,
    ⟨T_sc,
      fun p hp => swarmW04CMultiTube_framing_outside fun _ => hp,
      fun p h1 h2 => swarmW04CMultiTube_framing_tube (T := TU) () h1.le h2.le,
      fun p hp => swarmW04CMultiTube_framing_dual (T := TU) () hp⟩,
    fun p => by rw [hext_eq]; exact swarmW07_single_bijective_fderiv hextRaw_bij hgc_bij T_sc hTsη p,
    hMt_out_316, ?_, ?_, ?_, hImg_sub_F, hImg_disj_E,
    hMt_core_out, hMt_core_tube_mem, hMt_core_in, ?_, ?_, ?_⟩
  · -- `hMt_in_added` for `‖p.1‖ < 3/16`
    intro p hp
    by_cases h1 : s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2)‖
    · rw [swarmW04CMultiTube_framing_outside (T := TU) (fun _ => by
        change s * T_s.ρ₀ ≤ ‖(p.1 : Euc 2) - 0‖; rwa [sub_zero])]
      have hps : ‖(p.1 : Euc 2)‖ < s := by dsimp only [s]; linarith
      rw [show M_raw.framing p = extRaw (handleToEuc4 p) from rfl, hextRaw_in_SH p hps]
      obtain ⟨q, hq⟩ := hMrs_rng ⟨_, rfl⟩
      exact Or.inl (Or.inl ⟨liftS q, by
        change ‖s • (q.1 : Euc 2)‖ ≤ s
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]; nlinarith [norm_le_one_of_closedD2 q.1], hq⟩)
    · push Not at h1
      by_cases h2 : 1 / 2 * (s * T_s.ρ₀) ≤ ‖(p.1 : Euc 2)‖
      · rw [swarmW04CMultiTube_framing_tube (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
          (by change 1 / 2 * (s * T_s.ρ₀) ≤ ‖(p.1 : Euc 2) - 0‖; rwa [sub_zero])
          (by change ‖(p.1 : Euc 2) - 0‖ ≤ s * T_s.ρ₀; rw [sub_zero]; exact h1.le)]
        refine Or.inl (Or.inr (T_s.pipeChart.scaledEmbed_subset_imgBall T_s.pipe_scale.le ?_))
        have hu_norm : ‖(s * T_s.ρ₀)⁻¹ • ((p.1 : Euc 2) - 0)‖ = (s * T_s.ρ₀)⁻¹ * ‖(p.1 : Euc 2)‖ := by
          rw [sub_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hs_pos T_s.ρ₀_pos).le)]
        exact ⟨_, (swarmW04C_tube_bounds T_sc.η_pos T_sc.η_small
          (by rw [hu_norm, inv_mul_eq_div, le_div_iff₀ (mul_pos hs_pos T_s.ρ₀_pos)]; linarith)
          (by rw [hu_norm, inv_mul_eq_div, div_le_one (mul_pos hs_pos T_s.ρ₀_pos)]; exact h1.le)
          (by have := norm_le_one_of_closedD2 p.2; nlinarith [norm_nonneg (p.2 : Euc 2)])).1, rfl⟩
      · push Not at h2
        rw [swarmW04CMultiTube_framing_dual (T := TU) (hdisj := hdisjU) (hη := hηU) () (p := p)
          (by change ‖(p.1 : Euc 2) - 0‖ ≤ 1 / 2 * (s * T_s.ρ₀); rw [sub_zero]; exact h2.le)]
        let ys : SphereS2 := ⟨swarmW04CSpherePt T_sc p.1,
          sphereReflectTo_mem_sphere T_sc.u₀ (sphereS2HemisphereMinus_mem_sphere _)⟩
        let ws : ClosedD2 := ⟨swarmW04CFlip p.2.1, by
          rw [mem_closedBall_zero_iff, swarmW04C_norm_flip]; exact norm_le_one_of_closedD2 p.2⟩
        exact Or.inr ⟨(ys, ws), (g_clear.extMap_eq ys ws).symm⟩
  · -- `Disjoint (range M_tubed.framing) (stage3WhitneyObstacle P S.F')`
    rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩
    by_cases hp : ‖(p.1 : Euc 2)‖ < s
    · rw [hMt_eq_s p hp]; exact Set.disjoint_left.mp hMts_clear ⟨_, rfl⟩
    · push Not at hp
      rw [hMt_out_316 p (by dsimp only [s] at hp; linarith)]
      exact h_off_zero_clear p (norm_pos_iff.mp (lt_of_lt_of_le hs_pos hp))
  · -- `range M_tubed.framing ⊆ range D_mer.framing ∪ imgBall ∪ range g_clear.framing`
    intro y hy
    rcases swarmW04CMultiTube_range_subset (T := TU) (hdisj := hdisjU) (hη := hηU) hy with (h | h) | h
    · exact Or.inl (Or.inl (hrng_raw h))
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inl (Or.inr hj)
    · obtain ⟨_, hj⟩ := mem_iUnion.mp h; exact Or.inr hj
  · -- `htube_inj`
    intro x₁ hx₁ x₂ hx₂ hEq
    have h1s : ‖(x₁ : Euc 2)‖ < s := lt_of_lt_of_le hx₁.2 hρ_sc_lt_s.le
    have h2s : ‖(x₂ : Euc 2)‖ < s := lt_of_lt_of_le hx₂.2 hρ_sc_lt_s.le
    let q₁ : ClosedD2 := ⟨s⁻¹ • (x₁ : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact h1s.le⟩
    let q₂ : ClosedD2 := ⟨s⁻¹ • (x₂ : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact h2s.le⟩
    have hEq' : M_tubed_s.core q₁ = M_tubed_s.core q₂ :=
      (hMt_eq_s (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1s).symm.trans
        (hEq.trans (hMt_eq_s (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) h2s))
    have hq_eq : q₁ = q₂ := hts_inj
      ⟨by change 1 / 2 * T_s.ρ₀ ≤ ‖s⁻¹ • (x₁ : Euc 2)‖
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
          dsimp only [s]; linarith [hx₁.1],
       by change ‖s⁻¹ • (x₁ : Euc 2)‖ < T_s.ρ₀
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_lt_iff₀ hs_pos]
          dsimp only [s]; linarith [hx₁.2]⟩
      ⟨by change 1 / 2 * T_s.ρ₀ ≤ ‖s⁻¹ • (x₂ : Euc 2)‖
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
          dsimp only [s]; linarith [hx₂.1],
       by change ‖s⁻¹ • (x₂ : Euc 2)‖ < T_s.ρ₀
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_lt_iff₀ hs_pos]
          dsimp only [s]; linarith [hx₂.2]⟩
      hEq'
    exact Subtype.ext (smul_right_injective (Euc 2) (inv_ne_zero hs_pos.ne') (congrArg Subtype.val hq_eq))
  · -- `hD_tube_disj`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lo hEq
    by_cases h2s : ‖(x₂ : Euc 2)‖ < s
    · have h1s : ‖(x₁ : Euc 2)‖ < s := lt_of_lt_of_le hx₁_hi hρ_sc_lt_s.le
      let q₁ : ClosedD2 := ⟨s⁻¹ • (x₁ : Euc 2), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
        exact h1s.le⟩
      let q₂ : ClosedD2 := ⟨s⁻¹ • (x₂ : Euc 2), mem_closedBall_zero_iff.mpr <| by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
        exact h2s.le⟩
      have hEq' : M_tubed_s.core q₁ = M_tubed_s.core q₂ :=
        (hMt_eq_s (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1s).symm.trans
          (hEq.trans (hMt_eq_s (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) h2s))
      exact hDs_tube q₁ q₂
        (by change 1 / 2 * T_s.ρ₀ ≤ ‖s⁻¹ • (x₁ : Euc 2)‖
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
            dsimp only [s]; linarith)
        (by change ‖s⁻¹ • (x₁ : Euc 2)‖ < T_s.ρ₀
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_lt_iff₀ hs_pos]
            dsimp only [s]; linarith)
        (by change T_s.ρ₀ ≤ ‖s⁻¹ • (x₂ : Euc 2)‖
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
            dsimp only [s]; linarith)
        hEq'
    · push Not at h2s
      exact Set.disjoint_left.mp hImg_disj_out (hMt_core_tube_mem x₁ hx₁_lo hx₁_hi)
        ⟨(x₂, ⟨0, mem_closedBall_self zero_le_one⟩), h2s, (hMt_core_out x₂ hx₂_lo).symm.trans hEq.symm⟩
  · -- `hg_tube_disj`
    intro x₁ x₂ hx₁_lo hx₁_hi hx₂_lt hEq
    have h1s : ‖(x₁ : Euc 2)‖ < s := lt_of_lt_of_le hx₁_hi hρ_sc_lt_s.le
    have h2s : ‖(x₂ : Euc 2)‖ < s := lt_of_lt_of_le hx₂_lt (by nlinarith [hρ_sc_lt_s, T_s.ρ₀_pos, hs_pos])
    let q₁ : ClosedD2 := ⟨s⁻¹ • (x₁ : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact h1s.le⟩
    let q₂ : ClosedD2 := ⟨s⁻¹ • (x₂ : Euc 2), mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_le_one hs_pos]
      exact h2s.le⟩
    have hEq' : M_tubed_s.core q₁ = M_tubed_s.core q₂ :=
      (hMt_eq_s (x₁, ⟨0, mem_closedBall_self zero_le_one⟩) h1s).symm.trans
        (hEq.trans (hMt_eq_s (x₂, ⟨0, mem_closedBall_self zero_le_one⟩) h2s))
    exact hgs_tube q₁ q₂
      (by change 1 / 2 * T_s.ρ₀ ≤ ‖s⁻¹ • (x₁ : Euc 2)‖
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, le_div_iff₀ hs_pos]
          dsimp only [s]; linarith)
      (by change ‖s⁻¹ • (x₁ : Euc 2)‖ < T_s.ρ₀
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_lt_iff₀ hs_pos]
          dsimp only [s]; linarith)
      (by change ‖s⁻¹ • (x₂ : Euc 2)‖ < 1 / 2 * T_s.ρ₀
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_mul_eq_div, div_lt_iff₀ hs_pos]
          dsimp only [s]; linarith)
      hEq'

end CleanSingleMeridian

section InnerCapParamAndSign

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {K : Set M}

/-- Commutation of `swarmW12SphereFlipHomeo` with `swarmW10StereoAtInv`. -/
lemma swarmW12_sphereFlipHomeo_stereoAtInv (u₀ : SphereS2) (flip_b : Bool) (w : Euc 2) :
    swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ w) =
      swarmW10StereoAtInv u₀ (flipEuc2 flip_b w) :=
  Subtype.ext (swarmW12SphereFlipCLM_minus u₀ flip_b w)

/-- Closed-form inverse of `x ↦ swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ ((2 / ρ₀ ^ 2) • x))`. -/
def swarmW12InnerCapInv (u₀ : SphereS2) (flip_b : Bool) (ρ₀ : ℝ) (y : SphereS2) : Euc 2 :=
  (ρ₀ ^ 2 / 2) • flipEuc2 flip_b (swarmW10StereoAt u₀ y)

lemma swarmW12_innerCap_right_inv (u₀ : SphereS2) (flip_b : Bool) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    {y : SphereS2} (hy : y ≠ u₀) :
    swarmW12SphereFlipHomeo u₀ flip_b
        (swarmW10StereoAtInv u₀ ((2 / ρ₀ ^ 2) • swarmW12InnerCapInv u₀ flip_b ρ₀ y)) = y := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmW12InnerCapInv]
  rw [smul_smul, show (2 / ρ₀ ^ 2) * (ρ₀ ^ 2 / 2) = 1 by field_simp [hρ₀.ne'], one_smul,
    flipEuc2_involutive]
  exact swarmW10_stereoAt_right_inv u₀ hy

lemma swarmW12_innerCap_left_inv (u₀ : SphereS2) (flip_b : Bool) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀)
    (x : Euc 2) :
    swarmW12InnerCapInv u₀ flip_b ρ₀
        (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ ((2 / ρ₀ ^ 2) • x))) = x := by
  rw [swarmW12_sphereFlipHomeo_stereoAtInv]
  dsimp only [swarmW12InnerCapInv]
  rw [swarmW10_stereoAt_left_inv, flipEuc2_involutive, smul_smul,
    show (ρ₀ ^ 2 / 2) * (2 / ρ₀ ^ 2) = 1 by field_simp [hρ₀.ne'], one_smul]

private lemma swarmW12p_sphereReflectTo_sub (u₀ : SphereS2) (a b : Euc 3) :
    sphereReflectTo u₀ a - sphereReflectTo u₀ b = sphereReflectTo u₀ (a - b) := by
  unfold sphereReflectTo; split_ifs
  · rfl
  · dsimp only; rw [inner_sub_left, mul_sub, sub_div, sub_smul]; abel

lemma swarmW12_stereoAt_norm_le_of_dist_ge {u₀ y : SphereS2} {ρ : ℝ}
    (hρ : 0 < ρ) (hd : ρ ≤ dist y u₀) :
    ‖swarmW10StereoAt u₀ y‖ ≤ 2 / ρ := by
  have hy_ne : y ≠ u₀ := fun h => by rw [h, dist_self] at hd; linarith
  set w := swarmW10StereoAt u₀ y
  have hw : swarmW10StereoAtInv u₀ w = y := swarmW10_stereoAt_right_inv u₀ hy_ne
  have hdist : dist y u₀ = ‖sphereS2HemisphereMinus w - northPoleS2.1‖ := by
    rw [← hw]
    change ‖sphereReflectTo u₀ (sphereS2HemisphereMinus w) - u₀.1‖ = _
    rw [← sphereReflectTo_northPole u₀, swarmW12p_sphereReflectTo_sub, sphereReflectTo_norm]
  have hsq : ‖sphereS2HemisphereMinus w - northPoleS2.1‖ ^ 2 = 4 / stereoDenom w := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hdn : stereoDenom w ≠ 0 := (stereoDenom_pos w).ne'
    simp [sphereS2HemisphereMinus, northPoleS2]
    field_simp [hdn]; unfold stereoDenom; simp only [sq_abs]; ring
  have hden_eq : stereoDenom w = ‖w‖ ^ 2 + 1 := by
    unfold stereoDenom; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp; ring
  have hρsq : ρ ^ 2 ≤ 4 / (‖w‖ ^ 2 + 1) := by
    rw [← hden_eq, ← hsq, ← hdist]
    exact sq_le_sq' (by linarith [dist_nonneg (x := y) (y := u₀)]) hd
  rw [le_div_iff₀ (by positivity : 0 < ‖w‖ ^ 2 + 1)] at hρsq
  have hle_sq : ‖w‖ ^ 2 ≤ (2 / ρ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hρ)]; nlinarith [sq_pos_of_pos hρ]
  nlinarith [norm_nonneg w, div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hρ.le]

lemma swarmW12_innerCapInv_norm_lt {u₀ : SphereS2} {flip_b : Bool} {ρ₀ δ_pole : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hρ_small : ρ₀ < δ_pole / 2)
    {y : SphereS2} (hy : δ_pole ≤ dist y u₀) :
    ‖swarmW12InnerCapInv u₀ flip_b ρ₀ y‖ < 1 / 2 * ρ₀ := by
  dsimp only [swarmW12InnerCapInv]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), flipEuc2_norm]
  have hst : ‖swarmW10StereoAt u₀ y‖ ≤ 2 / δ_pole :=
    swarmW12_stereoAt_norm_le_of_dist_ge hδ hy
  have hlt : 2 / δ_pole < 1 / ρ₀ := by
    rw [div_lt_div_iff₀ hδ hρ₀]; linarith
  calc (ρ₀ ^ 2 / 2) * ‖swarmW10StereoAt u₀ y‖
      ≤ (ρ₀ ^ 2 / 2) * (2 / δ_pole) := mul_le_mul_of_nonneg_left hst (by positivity)
    _ < (ρ₀ ^ 2 / 2) * (1 / ρ₀) := mul_lt_mul_of_pos_left hlt (by positivity)
    _ = 1 / 2 * ρ₀ := by field_simp [hρ₀.ne']

lemma swarmW12_innerCap_seam_dist_lt {u₀ : SphereS2} {flip_b : Bool} {ρ₀ δ_pole : ℝ}
    (hρ₀ : 0 < ρ₀) (hδ : 0 < δ_pole) (hρ_small : ρ₀ < δ_pole / 2)
    {x : Euc 2} (hx : ‖x‖ = 1 / 2 * ρ₀) :
    dist (swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ ((2 / ρ₀ ^ 2) • x))) u₀ < δ_pole := by
  by_contra hge; push Not at hge
  have hlt := swarmW12_innerCapInv_norm_lt (flip_b := flip_b) hρ₀ hδ hρ_small hge
  rw [swarmW12_innerCap_left_inv u₀ flip_b hρ₀ x, hx] at hlt
  exact lt_irrefl _ hlt

private lemma swarmW12p_det_flipScale (flip_b : Bool) {c : ℝ} (hc : 0 < c) :
    let L : Euc 2 →L[ℝ] Euc 2 := c • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)
    LinearMap.det L.toLinearMap ≠ 0 ∧
    (if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1) = if flip_b then -1 else 1 := by
  intro L
  have hmat : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap =
      Matrix.of ![![c, 0], ![0, if flip_b then -c else c]] := by
    ext i j; fin_cases i <;> fin_cases j <;> cases flip_b <;>
      simp [L, flipEuc2CLE, flipEuc2, LinearMap.toMatrix_apply]
  have hdet : LinearMap.det L.toLinearMap = if flip_b then -(c * c) else c * c := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, hmat, Matrix.det_fin_two]
    cases flip_b <;> simp
  cases flip_b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hdet ⊢
    rw [hdet]; exact ⟨(mul_pos hc hc).ne', by simp [mul_pos hc hc]⟩
  · simp only [↓reduceIte] at hdet ⊢
    rw [hdet]
    have hneg : -(c * c) < 0 := neg_lt_zero.mpr (mul_pos hc hc)
    exact ⟨hneg.ne, by simp [not_lt.mpr hneg.le]⟩

/-- Constant orientation sign factor for an inner dual-sphere cap parametrization
`z ↦ G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • z))).1, v)`. -/
theorem swarmW12_inner_cap_transverseSign_factor
    (orient : SmoothOrientation4D M) (u₀ : SphereS2) (flip_b : Bool) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
        ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
        (∀ᶠ z in 𝓝 x, fMap z =
          G.extMap ((swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • z))).1, v)) →
        let p : SphereS2 :=
          swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x))
        manifoldTransverseSign4D orient fMap β x y =
          σ * manifoldTransverseSign4D orient
            (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
            (sphereLocalCoord4D p) y := by
  obtain ⟨σ₀, hσ₀, hspec⟩ := swarmW12_stereoAtInv_sign_const u₀
  let ε : ℤ := if flip_b then -1 else 1
  have hε : ε = 1 ∨ ε = -1 := by cases flip_b <;> simp [ε]
  refine ⟨σ₀ * ε, ?_, ?_⟩
  · rcases hσ₀ with rfl | rfl <;> rcases hε with h | h <;> rw [h] <;> decide
  · intro G v c hc fMap β x y hev
    let L : Euc 2 →L[ℝ] Euc 2 := c • (flipEuc2CLE flip_b : Euc 2 →L[ℝ] Euc 2)
    have hL_apply : ∀ z : Euc 2, L z = flipEuc2 flip_b (c • z) := fun z => by
      cases flip_b <;> ext i <;> fin_cases i <;> simp [L, flipEuc2CLE, flipEuc2, smul_eq_mul]
    set w := L x
    have hp_eq : swarmW12SphereFlipHomeo u₀ flip_b (swarmW10StereoAtInv u₀ (c • x)) =
        swarmW10StereoAtInv u₀ w := by
      rw [swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply x]
    obtain ⟨hτ_cd, hτ_w, hτ_ev, hτ_det, hτ_sgn⟩ := hspec w
    let p := swarmW10StereoAtInv u₀ w
    let τ : Euc 2 → Euc 2 := fun q =>
      let r := (swarmW10StereoAtInv u₀ q).1
      if 0 ≤ p.1 2 then WithLp.toLp 2 ![r 0 / (1 + r 2), r 1 / (1 + r 2)]
      else WithLp.toLp 2 ![r 0 / (1 - r 2), -(r 1 / (1 - r 2))]
    let α : Euc 2 → M := fun u => G.extMap (sphereLocalParam4D p u, v)
    let h : Euc 2 → Euc 2 := τ ∘ L
    have hev' : fMap =ᶠ[𝓝 x] α ∘ h := by
      filter_upwards [hev, L.continuous.continuousAt.preimage_mem_nhds hτ_ev] with z hz1 hz2
      rw [hz1, swarmW12_sphereFlipHomeo_stereoAtInv, ← hL_apply z]
      change G.extMap ((swarmW10StereoAtInv u₀ (L z)).1, v) =
        G.extMap (sphereLocalParam4D p (τ (L z)), v)
      rw [hz2]
    have hcongr : manifoldTransverseSign4D orient fMap β x y =
        manifoldTransverseSign4D orient (α ∘ h) β x y := by
      unfold manifoldTransverseSign4D
      rw [hev'.eq_of_nhds]
      unfold transverseSign
      have hfd : fderiv ℝ (chartAt Euc4 ((α ∘ h) x) ∘ fMap) x =
          fderiv ℝ (chartAt Euc4 ((α ∘ h) x) ∘ (α ∘ h)) x :=
        (hev'.fun_comp (chartAt Euc4 ((α ∘ h) x))).fderiv_eq
      simp only [transverseDiffMap, hfd]
      rfl
    have hα_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α :=
      G.contMDiff_extMap.comp ((swarmW12_contDiff_sphereLocalParam4D p).prodMk contDiff_const).contMDiff
    have hα_diff : DifferentiableAt ℝ (chartAt Euc4 (α (h x)) ∘ α) (h x) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 (α (h x))).open_source.mem_nhds (mem_chart_source _ _))).comp
          (h x) hα_sm.contMDiffAt)).differentiableAt (by simp)
    have hτ_diff : DifferentiableAt ℝ τ w := hτ_cd.differentiableAt (by simp)
    have hh_hfd : HasFDerivAt h ((fderiv ℝ τ w).comp L) x :=
      hτ_diff.hasFDerivAt.comp x L.hasFDerivAt
    have hdetL := swarmW12p_det_flipScale flip_b hc
    have hdet_h : LinearMap.det (fderiv ℝ h x).toLinearMap =
        LinearMap.det (fderiv ℝ τ w).toLinearMap * LinearMap.det L.toLinearMap := by
      rw [hh_hfd.fderiv]; exact LinearMap.det_comp _ _
    have hdet_ne : LinearMap.det (fderiv ℝ h x).toLinearMap ≠ 0 := by
      rw [hdet_h]; exact mul_ne_zero hτ_det hdetL.1
    have hsgn_h : (if 0 < LinearMap.det (fderiv ℝ h x).toLinearMap then (1 : ℤ) else -1) = σ₀ * ε := by
      have hε_eq : ε = if 0 < LinearMap.det L.toLinearMap then (1 : ℤ) else -1 := hdetL.2.symm
      rw [hdet_h, ← hτ_sgn, hε_eq]
      set a := LinearMap.det (fderiv ℝ τ w).toLinearMap
      set b := LinearMap.det L.toLinearMap
      by_cases ha : 0 < a <;> by_cases hb : 0 < b
      · have hm : 0 < a * b := mul_pos ha hb
        simp only [ha, hb, hm, ↓reduceIte]; norm_num
      · have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hdetL.1
        have hm : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_pos_of_neg ha hb').le
        simp only [ha, hb, hm, ↓reduceIte]; norm_num
      · have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hτ_det
        have hm : ¬ 0 < a * b := not_lt.mpr (mul_neg_of_neg_of_pos ha' hb).le
        simp only [ha, hb, hm, ↓reduceIte]; norm_num
      · have ha' : a < 0 := lt_of_le_of_ne (not_lt.mp ha) hτ_det
        have hb' : b < 0 := lt_of_le_of_ne (not_lt.mp hb) hdetL.1
        have hm : 0 < a * b := mul_pos_of_neg_of_neg ha' hb'
        simp only [ha, hb, hm, ↓reduceIte]; norm_num
    dsimp only
    rw [hp_eq, hcongr, manifoldTransverseSign4D_comp_diffeo_left orient hα_diff hh_hfd.differentiableAt hdet_ne,
      hsgn_h]
    change σ₀ * ε * manifoldTransverseSign4D orient α β (τ w) y =
      σ₀ * ε * manifoldTransverseSign4D orient α β (sphereLocalCoord4D p) y
    have hτ_w' : τ w = sphereLocalCoord4D p := hτ_w
    rw [hτ_w']

/-- Two-sided inner-cap sign transfer formula: `manifoldTransverseSign4D` between two inner caps
differs from the underlying dual-sphere pushoffs' `manifoldTransverseSign4D` by a **global constant**
sign `σ₁ * σ₂ ∈ {1, -1}`! -/
theorem swarmW12_inner_cap_transverseSign_eq
    (orient : SmoothOrientation4D M)
    {u₁ u₂ : SphereS2} {flip₁ flip₂ : Bool}
    {σ₁ σ₂ : ℤ}
    (hσ₁ : ∀ (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
      ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
      (∀ᶠ z in 𝓝 x, fMap z =
        G.extMap ((swarmW12SphereFlipHomeo u₁ flip₁ (swarmW10StereoAtInv u₁ (c • z))).1, v)) →
      let p := swarmW12SphereFlipHomeo u₁ flip₁ (swarmW10StereoAtInv u₁ (c • x))
      manifoldTransverseSign4D orient fMap β x y =
        σ₁ * manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y)
    (hσ₂ : ∀ (G : CInfFramedSphere M K) (v : Euc 2) {c : ℝ}, 0 < c →
      ∀ (fMap β : Euc 2 → M) (x y : Euc 2),
      (∀ᶠ z in 𝓝 x, fMap z =
        G.extMap ((swarmW12SphereFlipHomeo u₂ flip₂ (swarmW10StereoAtInv u₂ (c • z))).1, v)) →
      let p := swarmW12SphereFlipHomeo u₂ flip₂ (swarmW10StereoAtInv u₂ (c • x))
      manifoldTransverseSign4D orient fMap β x y =
        σ₂ * manifoldTransverseSign4D orient
          (fun u : Euc 2 => G.extMap (sphereLocalParam4D p u, v)) β
          (sphereLocalCoord4D p) y)
    (G₁ G₂ : CInfFramedSphere M K) (v₁ v₂ : Euc 2) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (fMap gMap : Euc 2 → M) (x y : Euc 2) (hEq : fMap x = gMap y)
    (hf : ∀ᶠ z in 𝓝 x, fMap z =
      G₁.extMap ((swarmW12SphereFlipHomeo u₁ flip₁ (swarmW10StereoAtInv u₁ (c₁ • z))).1, v₁))
    (hg : ∀ᶠ z in 𝓝 y, gMap z =
      G₂.extMap ((swarmW12SphereFlipHomeo u₂ flip₂ (swarmW10StereoAtInv u₂ (c₂ • z))).1, v₂)) :
    let p₁ := swarmW12SphereFlipHomeo u₁ flip₁ (swarmW10StereoAtInv u₁ (c₁ • x))
    let p₂ := swarmW12SphereFlipHomeo u₂ flip₂ (swarmW10StereoAtInv u₂ (c₂ • y))
    manifoldTransverseSign4D orient fMap gMap x y =
      (σ₁ * σ₂) * manifoldTransverseSign4D orient
        (fun u : Euc 2 => G₁.extMap (sphereLocalParam4D p₁ u, v₁))
        (fun u : Euc 2 => G₂.extMap (sphereLocalParam4D p₂ u, v₂))
        (sphereLocalCoord4D p₁) (sphereLocalCoord4D p₂) := by
  dsimp only
  set p₁ := swarmW12SphereFlipHomeo u₁ flip₁ (swarmW10StereoAtInv u₁ (c₁ • x))
  set p₂ := swarmW12SphereFlipHomeo u₂ flip₂ (swarmW10StereoAtInv u₂ (c₂ • y))
  have hp1_eq : G₁.extMap (sphereLocalParam4D p₁ (sphereLocalCoord4D p₁), v₁) = gMap y := by
    rw [swarmW12_sphereLocalParam4D_coord p₁, ← hf.self_of_nhds, hEq]
  have hp2_eq : G₂.extMap (sphereLocalParam4D p₂ (sphereLocalCoord4D p₂), v₂) =
      G₁.extMap (sphereLocalParam4D p₁ (sphereLocalCoord4D p₁), v₁) := by
    rw [swarmW12_sphereLocalParam4D_coord p₂, ← hg.self_of_nhds, hp1_eq]
  rw [hσ₁ G₁ v₁ hc₁ fMap gMap x y hf,
    ← manifoldTransverseSign4D_swap orient hp1_eq,
    hσ₂ G₂ v₂ hc₂ gMap (fun u : Euc 2 => G₁.extMap (sphereLocalParam4D p₁ u, v₁)) y
      (sphereLocalCoord4D p₁) hg,
    ← manifoldTransverseSign4D_swap orient hp2_eq]
  ring

end InnerCapParamAndSign

end Poincare4DModern.Core
